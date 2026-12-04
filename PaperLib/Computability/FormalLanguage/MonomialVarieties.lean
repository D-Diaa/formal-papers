module

public import PaperLib.Computability.FormalLanguage.SchutzenbergerDecomposition
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-!
# Language Varieties of $\mathbf{DA}$ and $\mathbf{DO}$

This module proves the full algebraic characterizations of Schützenberger (1976) and
Tesson and Thérien (2002, 2005) connecting unambiguous monomials and unambiguous district group
monomials to recognition by finite monoids in the pseudovarieties $\mathbf{DA}$ and
$\mathbf{DO}$, under standard Lean axioms.

## Main results

* `PaperLib.Language.exists_isInDA_recognizedBy_iff_unambiguous_monomial`: Schützenberger (1976)
  and Tesson and Thérien (2002): over a finite alphabet, a language is recognized by a finite
  monoid in $\mathbf{DA}$ if and only if it is a finite union of unambiguous monomial languages.
* `PaperLib.Language.exists_isInDO_recognizedBy_iff_unambiguous_districtGroupMonomial`: Tesson and
  Thérien (2005): over a finite alphabet, a language is recognized by a finite monoid in
  $\mathbf{DO}$ if and only if it is a finite union of unambiguous district group monomial
  languages.

## References

* M. P. Schützenberger, "Sur le produit de concaténation non ambigu", *Semigroup Forum* 13 (1976),
  47--75, doi:10.1007/BF02194922.
* P. Tesson and D. Thérien, "Diamonds are forever: the variety DA", in *Semigroups, Algorithms,
  Automata and Languages*, World Scientific, 2002, 475--499, doi:10.1142/9789812776884_0020.
* P. Tesson and D. Thérien, "Complete classifications for the communication complexity of regular
  languages", *Theory of Computing Systems* 38(2) (2005), 135--159,
  doi:10.1007/s00224-004-1190-z.

## Tags

unambiguous monomial, district group monomial, variety DA, variety DO, syntactic monoid
-/

public section

namespace PaperLib

namespace Language

section ConverseRecognition

open PaperLib.Monoid

variable {α : Type*}

/-- Word repetition `z^m = (List.replicate m z).flatten`. -/
private def repWord (z : List α) (m : ℕ) : List α :=
  (List.replicate m z).flatten

private theorem repWord_zero (z : List α) : repWord z 0 = [] := rfl

private theorem repWord_succ (z : List α) (m : ℕ) : repWord z (m + 1) = z ++ repWord z m := rfl

private theorem repWord_add (z : List α) (m n : ℕ) :
    repWord z (m + n) = repWord z m ++ repWord z n := by
  rw [repWord, List.replicate_add, List.flatten_append]; rfl

private theorem repWord_comm (z : List α) (m : ℕ) : z ++ repWord z m = repWord z m ++ z := by
  have : repWord z (1 + m) = repWord z (m + 1) := by rw [Nat.add_comm]
  rw [repWord_add, repWord_add] at this
  simpa [repWord] using this

private theorem mem_repWord {z : List α} {m : ℕ} {a : α} (ha : a ∈ repWord z m) : a ∈ z := by
  obtain ⟨u, hu, hau⟩ := List.mem_flatten.mp ha
  exact (List.mem_replicate.mp hu).2 ▸ hau

private theorem length_repWord (z : List α) (m : ℕ) : (repWord z m).length = m * z.length := by
  induction m with
  | zero => simp [repWord]
  | succ m ih => simp [repWord_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- A group language `K` on `B` has period dividing `Ω > 0` if inserting `v^Ω` anywhere inside a
word `p ++ q` preserves membership in `K` whenever `v ∈ B^*`. -/
private def HasSubalphabetPeriod (B : Set α) (K : _root_.Language α) (Ω : ℕ) : Prop :=
  K ≤ subalphabetStar B ∧
    ∀ ⦃p q v : List α⦄, v ∈ subalphabetStar B →
      (p ++ repWord v Ω ++ q ∈ K ↔ p ++ q ∈ K)

private theorem exists_period_of_isGroupLanguageOn {B : Set α} {K : _root_.Language α}
    (hK : IsGroupLanguageOn B K) :
    ∃ Ω : ℕ, 0 < Ω ∧ ∀ k ≥ 1, HasSubalphabetPeriod B K (Ω * k) := by
  obtain ⟨H, _, _, μ, P, hKP⟩ := hK
  obtain ⟨Ω, hΩ⟩ := exists_isIdempotentPower H
  refine ⟨Ω, hΩ.1, fun k hk ↦ ⟨?_, ?_⟩⟩
  · subst hKP
    rintro _ ⟨u, rfl, -⟩ a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact x.2
  · intro p q v hv
    have hΩk : IsIdempotentPower H (Ω * k) := hΩ.mul_right hk
    have hrep_lift : ∀ n : ℕ, ∃ hr : repWord v n ∈ subalphabetStar B,
        μ (FreeMonoid.ofList (liftSubalphabet (repWord v n) hr)) =
          μ (FreeMonoid.ofList (liftSubalphabet v hv)) ^ n := by
      intro n
      induction n with
      | zero => exact ⟨nil_mem_subalphabetStar B, by simp [repWord]⟩
      | succ n ih =>
        obtain ⟨hr, heq⟩ := ih
        have hsr : repWord v (n + 1) ∈ subalphabetStar B :=
          append_mem_subalphabetStar_iff.mpr ⟨hv, hr⟩
        refine ⟨hsr, ?_⟩
        change μ (FreeMonoid.ofList (liftSubalphabet (v ++ repWord v n) hsr)) = _
        rw [liftSubalphabet_append hv hr hsr, FreeMonoid.ofList_append, map_mul, heq, pow_succ']
    obtain ⟨hrv, hμv⟩ := hrep_lift (Ω * k)
    have hμv1 : μ (FreeMonoid.ofList (liftSubalphabet (repWord v (Ω * k)) hrv)) = 1 := by
      rw [hμv, hΩk.pow_eq_one_of_group]
    have mem_iff : ∀ {w : List α}, w ∈ K ↔
        ∃ hw : w ∈ subalphabetStar B, μ (FreeMonoid.ofList (liftSubalphabet w hw)) ∈ P := by
      intro w
      rw [hKP]
      refine ⟨fun ⟨u, hu, hP⟩ ↦ ?_, fun ⟨hw, hP⟩ ↦ ⟨liftSubalphabet w hw,
        map_val_liftSubalphabet w hw, hP⟩⟩
      subst hu
      have hwu : u.map Subtype.val ∈ subalphabetStar B := fun a ha ↦ by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact x.2
      exact ⟨hwu, by rwa [liftSubalphabet_map_val u hwu]⟩
    rw [mem_iff, mem_iff]
    constructor
    · rintro ⟨hall, hP⟩
      obtain ⟨hpv, hq⟩ := append_mem_subalphabetStar_iff.mp hall
      obtain ⟨hp, _⟩ := append_mem_subalphabetStar_iff.mp hpv
      refine ⟨append_mem_subalphabetStar_iff.mpr ⟨hp, hq⟩, ?_⟩
      rw [liftSubalphabet_append hpv hq, liftSubalphabet_append hp hrv] at hP
      rw [liftSubalphabet_append hp hq]
      simpa only [FreeMonoid.ofList_append, map_mul, hμv1, mul_one] using hP
    · rintro ⟨hpq, hP⟩
      obtain ⟨hp, hq⟩ := append_mem_subalphabetStar_iff.mp hpq
      have hpv := append_mem_subalphabetStar_iff.mpr ⟨hp, hrv⟩
      refine ⟨append_mem_subalphabetStar_iff.mpr ⟨hpv, hq⟩, ?_⟩
      rw [liftSubalphabet_append hpv hq, liftSubalphabet_append hp hrv]
      rw [liftSubalphabet_append hp hq] at hP
      simpa only [FreeMonoid.ofList_append, map_mul, hμv1, mul_one] using hP

/-- Cumulative boundary positions of pivots in a factor split `joinPivots u₀ (zip as us)`. -/
private theorem pigeonhole_block_in_factor :
    ∀ (pivs : List α) (u₀ : List α) (us : List (List α)) (pre suf z : List α) (m : ℕ),
      pivs.length = us.length →
      pivs.length + 1 ≤ m →
      joinPivots u₀ (List.zip pivs us) = pre ++ repWord z m ++ suf →
      ∃ i : Fin (us.length + 1),
        let ui := (u₀ :: us)[i.val]
        ∃ p q : List α, ui = p ++ z ++ q ∧
          ∃ k < m,
            (List.take i.val (u₀ :: us)).foldr (fun x acc ↦ x.length + 1 + acc) 0 + p.length =
              pre.length + k * z.length := by
  intro pivs u₀ us pre suf z m hlen hm hjoin
  induction pivs generalizing u₀ us pre m with
  | nil =>
    cases us with
    | nil =>
      simp only [List.zip_nil_left, joinPivots_nil] at hjoin
      have hm1 : 1 ≤ m := by simpa using hm
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm1
      rw [Nat.add_comm 1 m', repWord_succ] at hjoin
      exact ⟨⟨0, Nat.one_pos⟩, pre, repWord z m' ++ suf,
        by simpa [List.append_assoc] using hjoin, 0, by omega, by simp⟩
    | cons _ _ => cases hlen
  | cons a pivs ih =>
    cases us with
    | nil => cases hlen
    | cons u₁ us =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen hm
      simp only [List.zip_cons_cons, joinPivots_cons] at hjoin
      by_cases hfit : pre.length + z.length ≤ u₀.length
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm1
        rw [Nat.add_comm 1 m', repWord_succ] at hjoin
        have hpre : pre ++ z <+: u₀ := by
          have hp1 : pre ++ z <+: joinPivots u₀ (List.zip (a :: pivs) (u₁ :: us)) :=
            ⟨repWord z m' ++ suf, by
              simp only [List.zip_cons_cons, joinPivots_cons]
              simpa [List.append_assoc] using hjoin.symm⟩
          have hp2 : u₀ <+: joinPivots u₀ (List.zip (a :: pivs) (u₁ :: us)) := by
            simp only [List.zip_cons_cons, joinPivots_cons]
            exact ⟨[a] ++ joinPivots u₁ (List.zip pivs us), by simp [List.append_assoc]⟩
          exact List.prefix_of_prefix_length_le hp1 hp2 (by simpa using hfit)
        obtain ⟨q, hq⟩ := hpre
        exact ⟨⟨0, Nat.succ_pos _⟩, pre, q, by simpa [List.append_assoc] using hq.symm,
          0, by omega, by simp⟩
      · push Not at hfit
        by_cases hzero : z.length = 0
        · have hz : z = [] := List.eq_nil_of_length_eq_zero hzero
          subst hz
          have hpre_gt : u₀.length < pre.length := by omega
          have hrest_eq : joinPivots u₁ (List.zip pivs us) =
              pre.drop (u₀.length + 1) ++ repWord [] (m - 1) ++ suf := by
            have hd := congrArg (List.drop (u₀.length + 1)) hjoin
            have hlhs : (u₀ ++ [a] ++ joinPivots u₁ (List.zip pivs us)).drop (u₀.length + 1) =
                joinPivots u₁ (List.zip pivs us) := by
              rw [show u₀.length + 1 = (u₀ ++ [a]).length by simp, List.drop_left]
            have hrhs : (pre ++ repWord [] m ++ suf).drop (u₀.length + 1) =
                pre.drop (u₀.length + 1) ++ repWord [] (m - 1) ++ suf := by
              have hrep_nil : ∀ r, repWord ([] : List α) r = [] := fun r ↦ by
                induction r with | zero => rfl | succ r ihr => simp [repWord_succ, ihr]
              simp only [hrep_nil, List.append_nil]
              rw [List.drop_append_of_le_length (by omega)]
            exact hlhs ▸ hrhs ▸ hd
          obtain ⟨i, p, q, hui, k, hk, hpos⟩ :=
            ih u₁ us (pre.drop (u₀.length + 1)) (m - 1) hlen (by omega) hrest_eq
          refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.2⟩, p, q, hui, k, by omega, ?_⟩
          simp only [List.take_succ_cons, List.foldr_cons, List.length_nil, Nat.mul_zero,
            Nat.add_zero] at hpos ⊢
          have hpd : (pre.drop (u₀.length + 1)).length = pre.length - (u₀.length + 1) :=
            List.length_drop
          omega
        · have hzpos : 0 < z.length := Nat.pos_of_ne_zero hzero
          let k₀ : ℕ := if u₀.length < pre.length then 0
            else (u₀.length - pre.length) / z.length + 1
          have hk₀_le : k₀ ≤ m := by
            by_cases hlt : u₀.length < pre.length
            · simp [k₀, hlt]
            · simp only [k₀, hlt, ↓reduceIte]
              have hlt1 : u₀.length - pre.length < z.length := by omega
              have hdiv : (u₀.length - pre.length) / z.length = 0 := Nat.div_eq_of_lt hlt1
              omega
          have hge : u₀.length + 1 ≤ pre.length + k₀ * z.length := by
            by_cases hlt : u₀.length < pre.length
            · simp only [k₀, hlt, ↓reduceIte, Nat.zero_mul, Nat.add_zero]; omega
            · simp only [k₀, hlt, ↓reduceIte]
              have hlt1 : u₀.length - pre.length < z.length := by omega
              have hdiv : (u₀.length - pre.length) / z.length = 0 := Nat.div_eq_of_lt hlt1
              rw [hdiv]; simp; omega
          have hm_rem : pivs.length + 1 ≤ m - k₀ := by
            by_cases hlt : u₀.length < pre.length
            · simp only [k₀, hlt, ↓reduceIte, Nat.sub_zero]; omega
            · simp only [k₀, hlt, ↓reduceIte]
              have hdiv : (u₀.length - pre.length) / z.length = 0 :=
                Nat.div_eq_of_lt (by omega)
              rw [hdiv]; omega
          let pre' := (pre ++ repWord z k₀).drop (u₀.length + 1)
          have hpre'_len : pre'.length = pre.length + k₀ * z.length - (u₀.length + 1) := by
            simp [pre', length_repWord]
          have hrest_eq : joinPivots u₁ (List.zip pivs us) =
              pre' ++ repWord z (m - k₀) ++ suf := by
            have hsplit : m = k₀ + (m - k₀) := (Nat.add_sub_of_le hk₀_le).symm
            have hjoin' : u₀ ++ [a] ++ joinPivots u₁ (List.zip pivs us) =
                (pre ++ repWord z k₀) ++ (repWord z (m - k₀) ++ suf) := by
              conv_rhs => rw [List.append_assoc, ← List.append_assoc (repWord z k₀),
                ← repWord_add, ← hsplit]
              simpa [List.append_assoc] using hjoin
            have hd := congrArg (List.drop (u₀.length + 1)) hjoin'
            rw [show u₀.length + 1 = (u₀ ++ [a]).length by simp, List.drop_left] at hd
            rw [List.drop_append_of_le_length (by simp [length_repWord]; omega)] at hd
            simpa [pre', List.append_assoc] using hd
          obtain ⟨i, p, q, hui, k, hk, hpos⟩ :=
            ih u₁ us pre' (m - k₀) hlen hm_rem hrest_eq
          refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.2⟩, p, q, hui, k₀ + k, by omega, ?_⟩
          simp only [List.take_succ_cons, List.foldr_cons]
          have hmul : (k₀ + k) * z.length = k₀ * z.length + k * z.length := Nat.add_mul k₀ k _
          omega

/-- Helper extracting the slice between factor `i` and factor `j` (`i < j`) in `joinPivots`,
enabling the pumping/commutation contradiction against `IsUnambiguous`. -/
private theorem slice_replace_two (pivs : List α) (all : List (List α))
    (hlen : all.length = pivs.length + 1)
    {i j : ℕ} (hij : i < j) (hj : j < all.length)
    {p_i q_i p_j q_j : List α}
    (hi_eq : all[i] = p_i ++ q_i) (hj_eq : all[j] = p_j ++ q_j) :
    ∃ (pref V suff : List α),
      0 < V.length ∧
      pref.length =
        (all.take i).foldr (fun x acc ↦ x.length + 1 + acc) 0 + p_i.length ∧
      pref.length + V.length =
        (all.take j).foldr (fun x acc ↦ x.length + 1 + acc) 0 + p_j.length ∧
      (∀ (m_i m_j : List α),
        let all' := (all.set i (p_i ++ m_i ++ q_i)).set j (p_j ++ m_j ++ q_j)
        joinPivots (all'.head (List.ne_nil_of_length_pos (by simp [all', hlen])))
          (List.zip pivs all'.tail) =
          pref ++ m_i ++ V ++ m_j ++ suff) := by
  induction pivs generalizing all i j with
  | nil =>
    cases all with
    | nil => cases hlen
    | cons u₀ rest =>
      cases rest with
      | nil => simp at hj; omega
      | cons _ _ => simp at hlen
  | cons a pivs ih =>
    cases all with
    | nil => cases hlen
    | cons u₀ rest =>
      have hrest_len : rest.length = pivs.length + 1 := by simpa using hlen
      cases i with
      | zero =>
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
        have hj' : j' < rest.length := by simpa using hj
        change u₀ = p_i ++ q_i at hi_eq
        have hj_eq' : rest[j'] = p_j ++ q_j := hj_eq
        have hsplit_one : ∀ (ps : List α) (rs : List (List α))
            (hrs : rs.length = ps.length + 1)
            (idx : ℕ) (hidx : idx < rs.length) (pl qr : List α),
              rs[idx] = pl ++ qr →
              ∃ (L R : List α),
                L.length = (rs.take idx).foldr (fun x acc ↦ x.length + 1 + acc) 0 + pl.length ∧
                ∀ mid : List α,
                  let rs' := rs.set idx (pl ++ mid ++ qr)
                  joinPivots (rs'.head (List.ne_nil_of_length_pos (by simp [rs', hrs])))
                    (List.zip ps rs'.tail) =
                    L ++ mid ++ R := by
          intro ps
          induction ps with
          | nil =>
            intro rs hrs idx hidx pl qr hqr
            cases rs with
            | nil => cases hrs
            | cons r₀ rt =>
              cases rt with
              | nil =>
                have hidx0 : idx = 0 := by simpa using hidx
                subst hidx0
                change r₀ = pl ++ qr at hqr
                exact ⟨pl, qr, by simp, fun mid ↦ by simp [List.append_assoc]⟩
              | cons _ _ => simp at hrs
          | cons b ps ihp =>
            intro rs hrs idx hidx pl qr hqr
            cases rs with
            | nil => cases hrs
            | cons r₀ rt =>
              cases idx with
              | zero =>
                change r₀ = pl ++ qr at hqr
                refine ⟨pl, qr ++ [b] ++
                  joinPivots (rt.head (List.ne_nil_of_length_pos (by simp at hrs; omega)))
                  (List.zip ps rt.tail), by simp, fun mid ↦ ?_⟩
                cases rt with
                | nil => simp at hrs
                | cons r₁ rt' => simp [joinPivots_cons, hqr, List.append_assoc]
              | succ idx' =>
                obtain ⟨L, R, hLlen, hLmid⟩ :=
                  ihp rt (by simpa using hrs) idx' (by simpa using hidx) pl qr hqr
                refine ⟨r₀ ++ [b] ++ L, R, by simp [hLlen]; omega, fun mid ↦ ?_⟩
                have hset := hLmid mid
                cases rt with
                | nil => simp at hrs
                | cons r₁ rt' =>
                  cases idx' with
                  | zero =>
                    simp only [List.set_cons_succ, List.set_cons_zero, List.head_cons,
                      List.tail_cons, List.zip_cons_cons, joinPivots_cons] at hset ⊢
                    rw [hset]; simp [List.append_assoc]
                  | succ idx'' =>
                    simp only [List.set_cons_succ, List.head_cons,
                      List.tail_cons, List.zip_cons_cons, joinPivots_cons] at hset ⊢
                    rw [hset]; simp [List.append_assoc]
        obtain ⟨L, R, hLlen, hLmid⟩ := hsplit_one pivs rest hrest_len j' hj' p_j q_j hj_eq'
        refine ⟨p_i, q_i ++ [a] ++ L, R, by simp, by simp, ?_, fun m_i m_j ↦ ?_⟩
        · simp only [List.length_append, List.length_singleton, hLlen, List.take_succ_cons,
            List.foldr_cons, hi_eq]
          omega
        · have hset := hLmid m_j
          cases rest with
          | nil => simp at hrest_len
          | cons r₁ rt' =>
            cases j' with
            | zero =>
              simp only [List.set_cons_zero, List.set_cons_succ, List.head_cons, List.tail_cons,
                List.zip_cons_cons, joinPivots_cons] at hset ⊢
              rw [hset]; simp [List.append_assoc]
            | succ j'' =>
              simp only [List.set_cons_zero, List.set_cons_succ, List.head_cons, List.tail_cons,
                List.zip_cons_cons, joinPivots_cons] at hset ⊢
              rw [hset]; simp [List.append_assoc]
      | succ i' =>
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
        obtain ⟨pref, V, suff, hVpos, hplen, hpvlen, hrep⟩ :=
          ih rest hrest_len (Nat.lt_of_succ_lt_succ hij) (by simpa using hj) hi_eq hj_eq
        refine ⟨u₀ ++ [a] ++ pref, V, suff, hVpos,
          by simp only [List.length_append, List.length_singleton, hplen, List.take_succ_cons,
               List.foldr_cons]; omega,
          by simp only [List.length_append, List.length_singleton, List.take_succ_cons,
               List.foldr_cons]; omega,
          fun m_i m_j ↦ ?_⟩
        have hset := hrep m_i m_j
        cases rest with
        | nil => simp at hrest_len
        | cons r₁ rt' =>
          dsimp only at hset ⊢
          simp only [List.set_cons_succ, List.head_cons, List.tail_cons]
          let rs' := ((r₁ :: rt').set i' (p_i ++ m_i ++ q_i)).set j' (p_j ++ m_j ++ q_j)
          have hrs_ne : rs' ≠ [] := List.ne_nil_of_length_pos (by simp [rs'])
          change joinPivots u₀ (List.zip (a :: pivs) rs') = _
          rw [← List.cons_head_tail hrs_ne, List.zip_cons_cons, joinPivots_cons, hset]
          simp [List.append_assoc]

private theorem list_set_eq_self {β : Type*} (l : List β) (k : ℕ) (hk : k < l.length) (v : β)
    (hv : v = l[k]) : l.set k v = l :=
  List.ext_getElem (by simp) fun idx h1 h2 ↦ by
    rw [List.getElem_set]
    split_ifs with h
    · subst h; exact hv
    · rfl

private theorem length_alphabets_eq (D : DistrictGroupMonomial α) :
    D.alphabets.length = D.factors.length := by
  simp

/-- Replace the middle word `mid` inside `s ++ z^m ++ mid ++ z^m ++ t` when `D` is unambiguous and
every factor `K_i` has subalphabet period `Ω`. -/
private theorem middle_swap_of_unambiguous (D : DistrictGroupMonomial α)
    (hD : D.IsUnambiguous) {Ω : ℕ} (hΩ : 0 < Ω)
    (hper : ∀ i (hi : i < D.factors.length),
      HasSubalphabetPeriod (D.alphabets[i]'((length_alphabets_eq D).symm ▸ hi))
        (D.factors[i]'hi) Ω)
    {z mid mid' s t : List α} {m : ℕ}
    (hz : z ≠ []) (hm : D.degree + 1 ≤ m)
    (hmid : ∀ a ∈ mid, a ∈ z)
    (hmid'_ok : ∀ (B : Set α) (K : _root_.Language α),
      HasSubalphabetPeriod B K Ω → z ∈ subalphabetStar B →
      ∀ l r : List α, l ++ mid ++ r ∈ K → l ++ mid' ++ r ∈ K)
    (hmem : s ++ repWord z m ++ mid ++ repWord z m ++ t ∈ D.language) :
    s ++ repWord z m ++ mid' ++ repWord z m ++ t ∈ D.language := by
  have hz_pos : 0 < z.length := List.length_pos_iff.mpr hz
  obtain ⟨u₀, us, hu₀, hfa, hjoin⟩ := (mem_pivotedLanguage_iff _ _ _).mp hmem
  let pivs := D.langSteps.map Prod.fst
  have hpivs_len : pivs.length = us.length := by
    simpa [pivs, D.steps_length_eq_degree] using hfa.length_eq
  have hdeg_len : D.degree = pivs.length := by
    simp [pivs, D.steps_length_eq_degree]
  let all := u₀ :: us
  have hall_len : all.length = D.factors.length := by
    simp [all, ← hpivs_len, ← hdeg_len]
  have hall_mem : ∀ idx (hidx : idx < all.length),
      all[idx] ∈ D.factors[idx]'(hall_len ▸ hidx) := by
    intro idx hidx
    cases idx with
    | zero => exact hu₀
    | succ idx' =>
      have hget := List.forall₂_iff_get.mp hfa
      have hlt : idx' < us.length := Nat.lt_of_succ_lt_succ hidx
      have hltS : idx' < D.langSteps.length := hget.1.symm ▸ hlt
      have hm_i := hget.2 idx' hltS hlt
      simpa [all] using hm_i
  have valid_of_all : ∀ (xs : List (List α)) (hxs : xs.length = all.length),
      (∀ idx (hidx : idx < xs.length),
        xs[idx] ∈ D.factors[idx]'(by omega)) →
      ValidPivotedSplit D.headLang D.langSteps
        (xs.head (List.ne_nil_of_length_pos (by simp [hxs, all]))) xs.tail
        (joinPivots (xs.head (List.ne_nil_of_length_pos (by simp [hxs, all])))
          (List.zip pivs xs.tail)) := by
    intro xs hxs hmemx
    cases xs with
    | nil => simp [all] at hxs
    | cons x₀ xt =>
      have htl : xt.length = us.length := by simpa [all] using hxs
      refine ⟨hmemx 0 (Nat.succ_pos _), List.forall₂_iff_get.mpr ⟨?_, ?_⟩, rfl⟩
      · have hls : D.langSteps.length = pivs.length := (List.length_map _).symm
        exact hls.trans (hpivs_len.trans htl.symm)
      · intro idx h1 h2
        have hm := hmemx (idx + 1) (Nat.succ_lt_succ h2)
        simpa using hm
  have hjoinL : joinPivots u₀ (List.zip pivs us) =
      s ++ repWord z m ++ (mid ++ repWord z m ++ t) := by
    simpa [pivs, List.append_assoc] using hjoin
  obtain ⟨i, p_i, q_i, hui, k_i, hk_i, hpos_i⟩ :=
    pigeonhole_block_in_factor pivs u₀ us s (mid ++ repWord z m ++ t) z m
      hpivs_len (hdeg_len ▸ hm) hjoinL
  have hjoinR : joinPivots u₀ (List.zip pivs us) =
      (s ++ repWord z m ++ mid) ++ repWord z m ++ t := by
    simpa [pivs, List.append_assoc] using hjoin
  obtain ⟨j, p_j, q_j, huj, k_j, hk_j, hpos_j⟩ :=
    pigeonhole_block_in_factor pivs u₀ us (s ++ repWord z m ++ mid) t z m
      hpivs_len (hdeg_len ▸ hm) hjoinR
  have off_mono : ∀ a b : ℕ, a < b → b ≤ all.length →
      (all.take a).foldr (fun x acc ↦ x.length + 1 + acc) 0 +
        (if h : a < all.length then all[a].length else 0) <
      (all.take b).foldr (fun x acc ↦ x.length + 1 + acc) 0 := by
    have step : ∀ c (hc : c < all.length),
        (all.take (c + 1)).foldr (fun x acc ↦ x.length + 1 + acc) 0 =
          (all.take c).foldr (fun x acc ↦ x.length + 1 + acc) 0 + all[c].length + 1 := by
      intro c hc
      have htk : all.take (c + 1) = all.take c ++ [all[c]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hc, Option.toList_some]
      rw [htk, List.foldr_append, List.foldr_cons, List.foldr_nil]
      have hfold_add : ∀ (ls : List (List α)) (init : ℕ),
          ls.foldr (fun x acc ↦ x.length + 1 + acc) init =
            ls.foldr (fun x acc ↦ x.length + 1 + acc) 0 + init := by
        intro ls init
        induction ls with
        | nil => simp
        | cons x ls ihl => simp only [List.foldr_cons, ihl]; omega
      rw [hfold_add]; omega
    intro a b hab hbl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
    induction d with
    | zero =>
      have ha : a < all.length := by omega
      simp only [ha, ↓reduceDIte, Nat.add_zero, step a ha]
      omega
    | succ d ihd =>
      have h1 := ihd (by omega) (by omega)
      have hc : a.succ + d < all.length := by omega
      exact lt_of_lt_of_le h1 (by rw [show a.succ + (d + 1) =
        (a.succ + d) + 1 by omega, step _ hc]; omega)
  have hi_all : i.val < all.length := i.2
  have hj_all : j.val < all.length := j.2
  have hi_fac : i.val < D.factors.length := hall_len ▸ hi_all
  have hj_fac : j.val < D.factors.length := hall_len ▸ hj_all
  have hi_alp : i.val < D.alphabets.length := (length_alphabets_eq D).symm ▸ hi_fac
  have hj_alp : j.val < D.alphabets.length := (length_alphabets_eq D).symm ▸ hj_fac
  have hpos_lt :
      (all.take i.val).foldr (fun x acc ↦ x.length + 1 + acc) 0 + (p_i ++ z).length ≤
      (all.take j.val).foldr (fun x acc ↦ x.length + 1 + acc) 0 + p_j.length := by
    have hk_le : (k_i + 1) * z.length ≤ m * z.length := Nat.mul_le_mul_right _ hk_i
    change ((all.take i.val).foldr (fun x acc ↦ x.length + 1 + acc) 0) + p_i.length = _ at hpos_i
    change ((all.take j.val).foldr (fun x acc ↦ x.length + 1 + acc) 0) + p_j.length = _ at hpos_j
    simp only [List.length_append, length_repWord] at hpos_i hpos_j ⊢
    rw [Nat.add_mul, Nat.one_mul] at hk_le
    omega
  have hij_le : i.val ≤ j.val := by
    by_contra hgt
    push Not at hgt
    have hm_off := off_mono j.val i.val hgt (le_of_lt hi_all)
    simp only [hj_all, ↓reduceDIte] at hm_off
    have hpj_le : p_j.length ≤ all[j.val].length := by
      have hlen_j := congrArg List.length huj
      simp only [List.length_append] at hlen_j
      change p_j.length ≤ (u₀ :: us)[j.val].length
      omega
    simp only [List.length_append] at hpos_lt
    omega
  have hz_in_i : z ∈ subalphabetStar (D.alphabets[i.val]'hi_alp) := by
    have hsub := (hper i.val hi_fac).1 (hall_mem i.val hi_all)
    change (u₀ :: us)[i.val] ∈ _ at hsub
    rw [hui] at hsub
    exact (append_mem_subalphabetStar_iff.mp (append_mem_subalphabetStar_iff.mp hsub).1).2
  have hij_eq : i.val = j.val := by
    rcases lt_or_eq_of_le hij_le with hlt | heq
    · exfalso
      have hz_in_j : z ∈ subalphabetStar (D.alphabets[j.val]'hj_alp) := by
        have hsub := (hper j.val hj_fac).1 (hall_mem j.val hj_all)
        change (u₀ :: us)[j.val] ∈ _ at hsub
        rw [huj] at hsub
        exact (append_mem_subalphabetStar_iff.mp (append_mem_subalphabetStar_iff.mp hsub).1).2
      obtain ⟨pref, V, suff, hVpos, hplen, hpvlen, hrep⟩ :=
        slice_replace_two pivs all (by simp [all, hpivs_len]) hlt hj_all
          (p_i := p_i) (q_i := z ++ q_i) (p_j := p_j) (q_j := z ++ q_j)
          (by simpa [all, List.append_assoc] using hui)
          (by simpa [all, List.append_assoc] using huj)
      have hbase : joinPivots u₀ (List.zip pivs us) = pref ++ V ++ suff := by
        have h0 := hrep [] []
        have hset0 : (all.set i.val (p_i ++ [] ++ (z ++ q_i))).set j.val
            (p_j ++ [] ++ (z ++ q_j)) = all := by
          simp only [List.append_nil]
          have hs1 : all.set i.val (p_i ++ (z ++ q_i)) = all :=
            list_set_eq_self all i.val hi_all _ (by simpa [all, List.append_assoc] using hui.symm)
          have hs2 : all.set j.val (p_j ++ (z ++ q_j)) = all :=
            list_set_eq_self all j.val hj_all _ (by simpa [all, List.append_assoc] using huj.symm)
          rw [hs1, hs2]
        have hhead0 : ∀ hne : (all.set i.val (p_i ++ [] ++ (z ++ q_i))).set j.val
              (p_j ++ [] ++ (z ++ q_j)) ≠ [],
            ((all.set i.val (p_i ++ [] ++ (z ++ q_i))).set j.val
              (p_j ++ [] ++ (z ++ q_j))).head hne = u₀ := by
          simp only [hset0]; intro _; rfl
        have htail0 : ((all.set i.val (p_i ++ [] ++ (z ++ q_i))).set j.val
            (p_j ++ [] ++ (z ++ q_j))).tail = us := by
          rw [hset0]; rfl
        dsimp only at h0
        rw [hhead0, htail0] at h0
        simpa [List.append_assoc] using h0
      have hV_letters : ∀ a ∈ V, a ∈ z := by
        have hbig : pref ++ V ++ suff = s ++ (repWord z m ++ mid ++ repWord z m) ++ t := by
          simpa [List.append_assoc] using hbase.symm.trans hjoinL
        have hs_le : s.length ≤ pref.length := by
          change ((all.take i.val).foldr (fun x acc ↦ x.length + 1 + acc) 0) + p_i.length = _
            at hpos_i
          rw [hplen, hpos_i]; omega
        have hmid_end : pref.length + V.length ≤
            s.length + (repWord z m ++ mid ++ repWord z m).length := by
          change ((all.take j.val).foldr (fun x acc ↦ x.length + 1 + acc) 0) + p_j.length = _
            at hpos_j
          rw [hpvlen, hpos_j]
          simp only [List.length_append, length_repWord]
          have : k_j * z.length ≤ m * z.length := Nat.mul_le_mul_right _ (le_of_lt hk_j)
          omega
        have hV_eq : V = ((pref ++ V ++ suff).drop pref.length).take V.length := by
          rw [List.append_assoc, List.drop_left, List.take_left]
        intro a ha
        have hlen_sm : pref.length ≤ (s ++ (repWord z m ++ mid ++ repWord z m)).length := by
          rw [List.length_append]; omega
        have hlen_tk : V.length ≤
            ((s ++ (repWord z m ++ mid ++ repWord z m)).drop pref.length).length := by
          rw [List.length_drop, List.length_append]; omega
        have htk : V = ((s ++ (repWord z m ++ mid ++ repWord z m)).drop pref.length).take
            V.length := by
          calc
            V = ((pref ++ V ++ suff).drop pref.length).take V.length := hV_eq
            _ = _ := by rw [hbig, List.drop_append, List.take_append_of_le_length hlen_tk]
        rw [htk] at ha
        have ha2 : a ∈ (s ++ (repWord z m ++ mid ++ repWord z m)).drop pref.length :=
          List.mem_of_mem_take ha
        rw [List.drop_append, List.drop_eq_nil_of_le hs_le, List.nil_append] at ha2
        have ha3 : a ∈ repWord z m ++ mid ++ repWord z m := List.mem_of_mem_drop ha2
        simp only [List.mem_append] at ha3
        rcases ha3 with (hr1 | hm1) | hr2
        · exact mem_repWord hr1
        · exact hmid a hm1
        · exact mem_repWord hr2
      have hV_i : V ∈ subalphabetStar (D.alphabets[i.val]'hi_alp) :=
        fun a ha ↦ hz_in_i a (hV_letters a ha)
      have hV_j : V ∈ subalphabetStar (D.alphabets[j.val]'hj_alp) :=
        fun a ha ↦ hz_in_j a (hV_letters a ha)
      let all₁ := (all.set i.val (p_i ++ repWord V Ω ++ (z ++ q_i))).set j.val
        (p_j ++ [] ++ (z ++ q_j))
      let all₂ := (all.set i.val (p_i ++ [] ++ (z ++ q_i))).set j.val
        (p_j ++ repWord V Ω ++ (z ++ q_j))
      have hall₁_ne : all₁ ≠ [] := List.ne_nil_of_length_pos (by simp [all₁, all])
      have hall₂_ne : all₂ ≠ [] := List.ne_nil_of_length_pos (by simp [all₂, all])
      have hw_eq :
          joinPivots (all₁.head hall₁_ne) (List.zip pivs all₁.tail) =
          joinPivots (all₂.head hall₂_ne) (List.zip pivs all₂.tail) := by
        have hr1 := hrep (repWord V Ω) []
        have hr2 := hrep [] (repWord V Ω)
        dsimp only at hr1 hr2
        rw [hr1, hr2]
        simp only [List.append_nil, List.append_assoc]
        congr 1
        rw [← List.append_assoc (repWord V Ω) V suff, ← List.append_assoc V (repWord V Ω) suff,
          repWord_comm]
      have hmem_i_split : p_i ++ (z ++ q_i) ∈ D.factors[i.val]'hi_fac := by
        have hm0 := hall_mem i.val hi_all
        change (u₀ :: us)[i.val] ∈ _ at hm0
        rw [hui, List.append_assoc] at hm0; exact hm0
      have hmem_j_split : p_j ++ (z ++ q_j) ∈ D.factors[j.val]'hj_fac := by
        have hm0 := hall_mem j.val hj_all
        change (u₀ :: us)[j.val] ∈ _ at hm0
        rw [huj, List.append_assoc] at hm0; exact hm0
      have hv₁ := valid_of_all all₁ (by simp [all₁]) (by
        intro idx hidx
        simp only [all₁, List.getElem_set]
        split_ifs with h1 h2
        · subst h1; simpa using hmem_j_split
        · subst h2; exact ((hper i.val hi_fac).2 hV_i).mpr hmem_i_split
        · exact hall_mem idx (by simpa [all₁] using hidx))
      have hv₂ := valid_of_all all₂ (by simp [all₂]) (by
        intro idx hidx
        simp only [all₂, List.getElem_set]
        split_ifs with h1 h2
        · subst h1; exact ((hper j.val hj_fac).2 hV_j).mpr hmem_j_split
        · subst h2; simpa using hmem_i_split
        · exact hall_mem idx (by simpa [all₂] using hidx))
      rw [hw_eq] at hv₁
      have hD' : IsUnambiguousPivoted D.headLang D.langSteps := hD
      have heq_splits := hD' hv₁ hv₂
      have hall_eq : all₁ = all₂ := by
        have h1 : all₁ = all₁.head hall₁_ne :: all₁.tail := (List.cons_head_tail hall₁_ne).symm
        have h2 : all₂ = all₂.head hall₂_ne :: all₂.tail := (List.cons_head_tail hall₂_ne).symm
        rw [h1, h2, heq_splits.1, heq_splits.2]
      have hi_same := congrArg (fun xs ↦ (xs[i.val]?).map List.length) hall_eq
      have hne_ji : j.val ≠ i.val := hlt.ne'
      have hi1 : all₁[i.val]? = some (p_i ++ repWord V Ω ++ (z ++ q_i)) := by
        rw [List.getElem?_eq_getElem (by simp only [all₁, List.length_set]; exact hi_all)]
        simp [all₁, hne_ji]
      have hi2 : all₂[i.val]? = some (p_i ++ [] ++ (z ++ q_i)) := by
        rw [List.getElem?_eq_getElem (by simp only [all₂, List.length_set]; exact hi_all)]
        simp [all₂, hne_ji]
      rw [hi1, hi2] at hi_same
      simp only [Option.map_some, Option.some.injEq, List.length_append, List.length_nil,
        length_repWord] at hi_same
      have hmul_pos : 0 < Ω * V.length := Nat.mul_pos hΩ hVpos
      omega
    · exact heq
  -- Now `i = j`, so `mid` lies strictly inside `all[i.val]`!
  let off := (all.take i.val).foldr (fun x acc ↦ x.length + 1 + acc) 0
  have hoff_le : off ≤ (s ++ repWord z m).length := by
    change off + p_i.length = _ at hpos_i
    simp only [List.length_append, length_repWord] at hpos_i ⊢
    have : k_i * z.length ≤ m * z.length := Nat.mul_le_mul_right _ (le_of_lt hk_i)
    omega
  have hmid_le : (s ++ repWord z m).length + mid.length ≤ off + all[i.val].length := by
    have hij_fin : j = i := Fin.ext hij_eq.symm
    subst hij_fin
    change off + p_j.length = _ at hpos_j
    have hpj_le : p_j.length ≤ all[j.val].length := by
      have hlen_j := congrArg List.length huj
      simp only [List.length_append] at hlen_j
      change p_j.length ≤ (u₀ :: us)[j.val].length
      omega
    simp only [List.length_append] at hpos_j ⊢
    omega
  have hone : ∀ (ps : List α) (rs : List (List α)) (hrs : rs.length = ps.length + 1)
      (idx : ℕ) (hidx : idx < rs.length),
        ∃ (L R : List α),
          L.length = (rs.take idx).foldr (fun x acc ↦ x.length + 1 + acc) 0 ∧
          ∀ u' : List α,
            let rs' := rs.set idx u'
            joinPivots (rs'.head (List.ne_nil_of_length_pos (by simp [rs', hrs])))
              (List.zip ps rs'.tail) =
              L ++ u' ++ R := by
    intro ps
    induction ps with
    | nil =>
      intro rs hrs idx hidx
      cases rs with
      | nil => cases hrs
      | cons r₀ rt =>
        cases rt with
        | nil =>
          have : idx = 0 := by simpa using hidx
          subst this
          exact ⟨[], [], by simp, fun u' ↦ by simp⟩
        | cons _ _ => simp at hrs
    | cons b ps ihp =>
      intro rs hrs idx hidx
      cases rs with
      | nil => cases hrs
      | cons r₀ rt =>
        cases idx with
        | zero =>
          refine ⟨[], [b] ++
            joinPivots (rt.head (List.ne_nil_of_length_pos (by simp at hrs; omega)))
              (List.zip ps rt.tail), by simp, fun u' ↦ ?_⟩
          cases rt with
          | nil => simp at hrs
          | cons r₁ rt' => simp [joinPivots_cons, List.append_assoc]
        | succ idx' =>
          obtain ⟨L, R, hLl, hLr⟩ := ihp rt (by simpa using hrs) idx' (by simpa using hidx)
          refine ⟨r₀ ++ [b] ++ L, R, by simp [hLl]; omega, fun u' ↦ ?_⟩
          have hs := hLr u'
          cases rt with
          | nil => simp at hrs
          | cons r₁ rt' =>
            cases idx' with
            | zero =>
              simp only [List.set_cons_succ, List.set_cons_zero, List.head_cons, List.tail_cons,
                List.zip_cons_cons, joinPivots_cons] at hs ⊢
              rw [hs]; simp [List.append_assoc]
            | succ idx'' =>
              simp only [List.set_cons_succ, List.head_cons, List.tail_cons,
                List.zip_cons_cons, joinPivots_cons] at hs ⊢
              rw [hs]; simp [List.append_assoc]
  obtain ⟨L, R, hLl, hLr⟩ := hone pivs all (by simp [all, hpivs_len]) i.val hi_all
  have hfull : L ++ all[i.val] ++ R = (s ++ repWord z m) ++ mid ++ (repWord z m ++ t) := by
    have h0 := hLr all[i.val]
    have hself : all.set i.val all[i.val] = all := list_set_eq_self all i.val hi_all _ rfl
    have hhd : ∀ hne : all.set i.val all[i.val] ≠ [], (all.set i.val all[i.val]).head hne = u₀ := by
      simp only [hself]; intro _; rfl
    have htl : (all.set i.val all[i.val]).tail = us := by rw [hself]; rfl
    dsimp only at h0
    rw [hhd, htl] at h0
    simpa [pivs, List.append_assoc] using h0.symm.trans hjoin
  let d₁ := (s ++ repWord z m).length - off
  let l_part := all[i.val].take d₁
  let r_part := all[i.val].drop (d₁ + mid.length)
  have hsplit_ui : all[i.val] = l_part ++ mid ++ r_part := by
    have hmid_slice : (all[i.val].drop d₁).take mid.length = mid := by
      have hd := congrArg (fun w ↦ (w.drop (s ++ repWord z m).length).take mid.length) hfull
      have hlen_L : L.length ≤ (s ++ repWord z m).length := by rw [hLl]; exact hoff_le
      have hlen_md : mid.length ≤ (all[i.val].drop d₁).length := by
        rw [List.length_drop]; omega
      have hlhs : ((L ++ all[i.val] ++ R).drop (s ++ repWord z m).length).take mid.length =
          (all[i.val].drop d₁).take mid.length := by
        rw [List.drop_append, List.drop_append, List.drop_eq_nil_of_le hlen_L, List.nil_append,
          hLl, List.take_append_of_le_length hlen_md]
      have hrhs :
          (((s ++ repWord z m) ++ mid ++ (repWord z m ++ t)).drop (s ++ repWord z m).length).take
            mid.length = mid := by
        rw [List.append_assoc, List.drop_left, List.take_left]
      exact hlhs.symm.trans (hd.trans hrhs)
    calc
      all[i.val] = l_part ++ all[i.val].drop d₁ := (List.take_append_drop d₁ all[i.val]).symm
      _ = l_part ++ ((all[i.val].drop d₁).take mid.length ++
            (all[i.val].drop d₁).drop mid.length) := by
          congr 1; exact (List.take_append_drop mid.length (all[i.val].drop d₁)).symm
      _ = l_part ++ mid ++ r_part := by
          rw [hmid_slice, List.drop_drop, ← List.append_assoc]
  have hpref_eq : L ++ l_part = s ++ repWord z m := by
    have ht := congrArg (List.take (s ++ repWord z m).length) hfull
    rw [hsplit_ui] at ht
    have hlen_Ll : (L ++ l_part).length = (s ++ repWord z m).length := by
      have : l_part.length = d₁ := List.length_take_of_le (by omega)
      rw [List.length_append, hLl, this]; omega
    have hlhs : ((L ++ (l_part ++ mid ++ r_part) ++ R).take (L ++ l_part).length) =
        L ++ l_part := by
      rw [show L ++ (l_part ++ mid ++ r_part) ++ R = (L ++ l_part) ++ (mid ++ r_part ++ R) by
        simp [List.append_assoc], List.take_left]
    have hrhs : (((s ++ repWord z m) ++ mid ++ (repWord z m ++ t)).take
        (s ++ repWord z m).length) = s ++ repWord z m := by
      rw [List.append_assoc, List.take_left]
    rw [← hlen_Ll] at ht
    rw [hlhs] at ht
    rw [hlen_Ll, hrhs] at ht
    exact ht
  have hsuf_eq : r_part ++ R = repWord z m ++ t := by
    have hfull' : (L ++ l_part) ++ mid ++ (r_part ++ R) =
        (s ++ repWord z m) ++ mid ++ (repWord z m ++ t) := by
      rw [hsplit_ui] at hfull
      simpa [List.append_assoc] using hfull
    rw [hpref_eq] at hfull'
    exact List.append_cancel_left hfull'
  have hui'_mem : l_part ++ mid' ++ r_part ∈ D.factors[i.val]'hi_fac :=
    hmid'_ok _ _ (hper i.val hi_fac) hz_in_i l_part r_part (hsplit_ui ▸ hall_mem i.val hi_all)
  let all' := all.set i.val (l_part ++ mid' ++ r_part)
  have hv' := valid_of_all all' (by simp [all']) (by
    intro idx hidx
    simp only [all', List.getElem_set]
    split_ifs with heq
    · subst heq; exact hui'_mem
    · exact hall_mem idx (by simpa [all'] using hidx))
  have hw' : joinPivots (all'.head (List.ne_nil_of_length_pos (by simp [all', all])))
      (List.zip pivs all'.tail) =
      s ++ repWord z m ++ mid' ++ repWord z m ++ t := by
    rw [hLr (l_part ++ mid' ++ r_part)]
    calc
      L ++ (l_part ++ mid' ++ r_part) ++ R = (L ++ l_part) ++ mid' ++ (r_part ++ R) := by
        simp [List.append_assoc]
      _ = s ++ repWord z m ++ mid' ++ repWord z m ++ t := by
        rw [hpref_eq, hsuf_eq]; simp [List.append_assoc]
  rw [hw'] at hv'
  exact (mem_pivotedLanguage_iff _ _ _).mpr ⟨_, _, hv'⟩

/-- Regularity is closed under language multiplication (via powerset subset automaton). -/
private theorem isRegular_mul {L₁ L₂ : _root_.Language α}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) : (L₁ * L₂).IsRegular := by
  classical
  obtain ⟨Q₁, hF₁, d₁, rfl⟩ := h₁
  obtain ⟨Q₂, hF₂, d₂, rfl⟩ := h₂
  let dfa : DFA α (Q₁ × Set Q₂) :=
    { step := fun ⟨q₁, S⟩ a ↦
        let q₁' := d₁.step q₁ a
        let S' := (fun q₂ ↦ d₂.step q₂ a) '' S
        (q₁', if q₁' ∈ d₁.accept then insert d₂.start S' else S')
      start := (d₁.start, if d₁.start ∈ d₁.accept then {d₂.start} else ∅)
      accept := {p | (p.2 ∩ d₂.accept).Nonempty} }
  have heval : ∀ (q₀ : Q₁) (S₀ : Set Q₂) (w : List α),
      dfa.evalFrom (q₀, S₀) w =
        (d₁.evalFrom q₀ w,
          {q₂ | (∃ s ∈ S₀, d₂.evalFrom s w = q₂) ∨
            ∃ u v : List α, u ≠ [] ∧ u ++ v = w ∧ d₁.evalFrom q₀ u ∈ d₁.accept ∧
              d₂.evalFrom d₂.start v = q₂}) := by
    intro q₀ S₀ w
    induction w generalizing q₀ S₀ with
    | nil =>
      ext
      · rfl
      · simp
    | cons a w ih =>
      change dfa.evalFrom (dfa.step (q₀, S₀) a) w = _
      rw [ih]
      refine Prod.ext rfl ?_
      ext q₂
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro (⟨s, hs, hsw⟩ | ⟨u, v, hune, huv, huacc, hvq⟩)
        · by_cases hacc : d₁.step q₀ a ∈ d₁.accept
          · simp only [hacc, ↓reduceIte] at hs
            rcases Set.mem_insert_iff.mp hs with rfl | ⟨s₀, hs₀, rfl⟩
            · exact Or.inr ⟨[a], w, by simp, rfl, hacc, hsw⟩
            · exact Or.inl ⟨s₀, hs₀, hsw⟩
          · simp only [hacc, ↓reduceIte] at hs
            obtain ⟨s₀, hs₀, rfl⟩ := hs
            exact Or.inl ⟨s₀, hs₀, hsw⟩
        · exact Or.inr ⟨a :: u, v, by simp, by simp [huv], huacc, hvq⟩
      · rintro (⟨s₀, hs₀, hsw⟩ | ⟨u, v, hune, huv, huacc, hvq⟩)
        · refine Or.inl ⟨d₂.step s₀ a, ?_, hsw⟩
          split_ifs
          · exact Set.mem_insert_of_mem _ ⟨s₀, hs₀, rfl⟩
          · exact ⟨s₀, hs₀, rfl⟩
        · cases u with
          | nil => exact absurd rfl hune
          | cons b u' =>
            simp only [List.cons_append, List.cons.injEq] at huv
            obtain ⟨rfl, rfl⟩ := huv
            cases u' with
            | nil =>
              simp only [List.nil_append] at hvq ⊢
              refine Or.inl ⟨d₂.start, ?_, hvq⟩
              split_ifs with h
              · exact Set.mem_insert _ _
              · exact absurd huacc h
            | cons c u'' =>
              exact Or.inr ⟨c :: u'', v, by simp, rfl, huacc, hvq⟩
  have _ : Fintype (Q₁ × Set Q₂) := inferInstance
  refine ⟨Q₁ × Set Q₂, inferInstance, dfa, ?_⟩
  ext w
  change (dfa.evalFrom dfa.start w).2 ∈ {S : Set Q₂ | (S ∩ d₂.accept).Nonempty} ↔
    w ∈ d₁.accepts * d₂.accepts
  rw [heval]
  simp only [Set.Nonempty, Set.mem_inter_iff, _root_.Language.mem_mul]
  constructor
  · rintro ⟨q₂, (⟨s, hs, hsw⟩ | ⟨u, v, _, rfl, hu, hv⟩), hq₂⟩
    · split_ifs at hs with h0
      · rw [Set.mem_singleton_iff] at hs; subst hs
        exact ⟨[], h0, w, by change d₂.evalFrom d₂.start w ∈ d₂.accept; rwa [hsw], rfl⟩
      · cases hs
    · exact ⟨u, hu, v, by change d₂.evalFrom d₂.start v ∈ d₂.accept; rwa [hv], rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    by_cases hnil : u = []
    · subst hnil
      simp only [List.nil_append] at hv ⊢
      refine ⟨d₂.evalFrom d₂.start v, Or.inl ⟨d₂.start, ?_, rfl⟩, hv⟩
      split_ifs with h
      · exact Set.mem_singleton _
      · exact absurd hu h
    · exact ⟨d₂.evalFrom d₂.start v, Or.inr ⟨u, v, hnil, rfl, hu, rfl⟩, hv⟩

/-- Every singleton word language `{w}` is regular. -/
private theorem isRegular_singleton (w : List α) : ({w} : _root_.Language α).IsRegular := by
  classical
  let dfa : DFA α (Fin (w.length + 2)) :=
    { step := fun s a ↦
        if h : s.val < w.length then
          if a = w[s.val] then ⟨s.val + 1, by omega⟩ else ⟨w.length + 1, by omega⟩
        else ⟨w.length + 1, by omega⟩
      start := ⟨0, by omega⟩
      accept := {⟨w.length, by omega⟩} }
  have hdead : ∀ u : List α, dfa.evalFrom ⟨w.length + 1, by omega⟩ u =
    ⟨w.length + 1, by omega⟩ := by
    intro u
    induction u with
    | nil => rfl
    | cons a u ih =>
      have h1 : dfa.step ⟨w.length + 1, by omega⟩ a = ⟨w.length + 1, by omega⟩ := by
        simp [dfa]
      change dfa.evalFrom (dfa.step ⟨w.length + 1, by omega⟩ a) u = _
      rw [h1, ih]
  have heval : ∀ (k : ℕ) (hk : k ≤ w.length) (u : List α),
      dfa.evalFrom ⟨k, by omega⟩ u = ⟨w.length, by omega⟩ ↔ u = w.drop k := by
    intro k hk u
    induction u generalizing k with
    | nil =>
      simp only [DFA.evalFrom, Fin.ext_iff, List.nil_eq]
      exact ⟨fun h ↦ List.drop_eq_nil_of_le h.symm.le,
        fun h ↦ le_antisymm hk (List.drop_eq_nil_iff.mp h)⟩
    | cons a u ih =>
      change dfa.evalFrom (dfa.step ⟨k, by omega⟩ a) u = _ ↔ _
      by_cases hlt : k < w.length
      · have hdrop : w.drop k = w[k] :: w.drop (k + 1) := List.drop_eq_getElem_cons hlt
        rw [hdrop, List.cons.injEq]
        by_cases ha : a = w[k]
        · have hs : dfa.step ⟨k, by omega⟩ a = ⟨k + 1, by omega⟩ := by simp [dfa, hlt, ha]
          rw [hs, ih (k + 1) hlt]
          simp [ha]
        · have hs : dfa.step ⟨k, by omega⟩ a = ⟨w.length + 1, by omega⟩ := by simp [dfa, hlt, ha]
          rw [hs, hdead]
          simp [Fin.ext_iff, ha]
      · have hkeq : k = w.length := by omega
        have hs : dfa.step ⟨k, by omega⟩ a = ⟨w.length + 1, by omega⟩ := by simp [dfa, hlt]
        rw [hs, hdead, hkeq, List.drop_length]
        simp [Fin.ext_iff]
  refine ⟨Fin (w.length + 2), inferInstance, dfa, ?_⟩
  ext u
  change dfa.evalFrom ⟨0, by omega⟩ u = ⟨w.length, by omega⟩ ↔ u = w
  simpa using heval 0 (Nat.zero_le _) u

/-- Every district group monomial denotes a regular language. -/
theorem DistrictGroupMonomial.isRegular (D : DistrictGroupMonomial α) : D.language.IsRegular := by
  have go : ∀ (K₀ : _root_.Language α) (steps : List (α × _root_.Language α)),
      K₀.IsRegular → (∀ p ∈ steps, p.2.IsRegular) → (pivotedLanguage K₀ steps).IsRegular := by
    intro K₀ steps h₀ hs
    induction steps generalizing K₀ with
    | nil =>
      obtain ⟨Q, hF, d, hd⟩ := h₀
      refine ⟨Q, hF, d, hd.trans ?_⟩
      ext w
      rw [mem_pivotedLanguage_iff]
      refine ⟨fun hw ↦ ⟨w, [], hw, List.Forall₂.nil, by simp [joinPivots_nil]⟩, ?_⟩
      rintro ⟨u₀, us, hu₀, hfa, rfl⟩
      cases hfa
      simpa [joinPivots_nil] using hu₀
    | cons p rest ih =>
      rcases p with ⟨a, K₁⟩
      have hmul := isRegular_mul (isRegular_mul h₀ (isRegular_singleton [a]))
        (ih K₁ (hs _ List.mem_cons_self) fun q hq ↦ hs q (List.mem_cons_of_mem _ hq))
      obtain ⟨Q, hF, d, hd⟩ := hmul
      refine ⟨Q, hF, d, hd.trans ?_⟩
      ext w
      simp only [mem_pivotedLanguage_iff, _root_.Language.mem_mul]
      constructor
      · rintro ⟨_, ⟨u₀, hu₀, a', ha', rfl⟩, v, ⟨u₁, us, hu₁, hfa, rfl⟩, rfl⟩
        have : a' = [a] := ha'; subst this
        exact ⟨u₀, u₁ :: us, hu₀, List.Forall₂.cons hu₁ hfa, by simp [joinPivots_cons]⟩
      · rintro ⟨u₀, us, hu₀, hfa, rfl⟩
        cases hfa with
        | cons hu₁ hrest =>
          rename_i u₁ us'
          exact ⟨u₀ ++ [a], ⟨u₀, hu₀, [a], rfl, rfl⟩,
            joinPivots u₁ (List.zip (rest.map Prod.fst) us'),
            ⟨u₁, us', hu₁, hrest, rfl⟩, by simp [joinPivots_cons]⟩
  refine go D.headLang D.langSteps D.head_group.isRegular ?_
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  exact (D.steps_group t ht).isRegular

/-- Syntactic congruence of `L`: `u ≈ v` iff `∀ s t, s ++ u ++ t ∈ L ↔ s ++ v ++ t ∈ L`. -/
private def syntSetoid (L : _root_.Language α) : Setoid (FreeMonoid α) where
  r x y := ∀ s t : List α,
    s ++ FreeMonoid.toList x ++ t ∈ L ↔ s ++ FreeMonoid.toList y ++ t ∈ L
  iseqv :=
    { refl := fun _ _ _ ↦ Iff.rfl
      symm := fun h s t ↦ (h s t).symm
      trans := fun h₁ h₂ s t ↦ (h₁ s t).trans (h₂ s t) }

private def SyntMon (L : _root_.Language α) : Type _ :=
  Quotient (syntSetoid L)

private instance instMonoidSyntMon (L : _root_.Language α) : Monoid (SyntMon L) where
  one := Quotient.mk (syntSetoid L) 1
  mul := Quotient.map₂ (· * ·) fun x₁ x₂ hx y₁ y₂ hy s t ↦ by
    have h1 := hx s (FreeMonoid.toList y₁ ++ t)
    have h2 := hy (s ++ FreeMonoid.toList x₂) t
    have ha : ∀ u v : List α, s ++ (u ++ v) ++ t = s ++ u ++ (v ++ t) :=
      fun _ _ ↦ by simp [List.append_assoc]
    have hb : ∀ u v : List α, s ++ u ++ (v ++ t) = (s ++ u) ++ v ++ t :=
      fun _ _ ↦ by simp [List.append_assoc]
    simp only [FreeMonoid.toList_mul]
    rw [ha, h1, hb, h2, ← hb, ← ha]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    Quotient.sound fun s t ↦ by simp [FreeMonoid.toList_mul, List.append_assoc]
  one_mul a := Quotient.inductionOn a fun x ↦
    Quotient.sound fun s t ↦ by simp
  mul_one a := Quotient.inductionOn a fun x ↦
    Quotient.sound fun s t ↦ by simp

private def syntHom (L : _root_.Language α) : FreeMonoid α →* SyntMon L where
  toFun := Quotient.mk (syntSetoid L)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem recognizedBy_syntHom (L : _root_.Language α) : RecognizedBy L (syntHom L) := by
  refine ⟨syntHom L '' (FreeMonoid.ofList '' L), ?_⟩
  ext w
  change w ∈ L ↔ syntHom L (FreeMonoid.ofList w) ∈ syntHom L '' (FreeMonoid.ofList '' L)
  constructor
  · intro hw
    exact ⟨FreeMonoid.ofList w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
    have hrel := Quotient.exact (s := syntSetoid L) heq [] []
    have hu0 : u ∈ L := hu
    have hu' : [] ++ FreeMonoid.toList (FreeMonoid.ofList u) ++ [] ∈ L := by simpa using hu0
    simpa using hrel.mp hu'

private theorem finite_syntMon_of_isRegular {L : _root_.Language α} (hL : L.IsRegular) :
    Finite (SyntMon L) := by
  obtain ⟨Q, hF, dfa, rfl⟩ := hL
  let tr : FreeMonoid α → (Q → Q) := fun x q ↦ dfa.evalFrom q (FreeMonoid.toList x)
  let R := Set.range tr
  have : Finite (Q → Q) := Pi.finite
  have : Finite R := Subtype.finite
  have htr_rel : ∀ x y : FreeMonoid α, tr x = tr y → (syntSetoid dfa.accepts).r x y := by
    intro x y hxy s t
    have hq := congrFun hxy (dfa.eval s)
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    change dfa.evalFrom (tr x (dfa.eval s)) t ∈ dfa.accept ↔
      dfa.evalFrom (tr y (dfa.eval s)) t ∈ dfa.accept
    rw [hq]
  classical
  let sec : R → SyntMon dfa.accepts := fun r ↦ syntHom dfa.accepts (Classical.choose r.2)
  refine Finite.of_surjective sec fun m ↦ Quotient.inductionOn m fun x ↦ ?_
  refine ⟨⟨tr x, x, rfl⟩, Quotient.sound (htr_rel _ _ ?_)⟩
  exact Classical.choose_spec (⟨x, rfl⟩ : tr x ∈ R)

private theorem syntHom_pow_repWord (L : _root_.Language α) (z : List α) :
    ∀ m : ℕ, syntHom L (FreeMonoid.ofList z) ^ m = syntHom L (FreeMonoid.ofList (repWord z m))
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', repWord_succ, FreeMonoid.ofList_append, map_mul, syntHom_pow_repWord L z m]

/-- Shrink a finite monoid recognizer to `Type` (preserving `IsInDA` and `IsInDO`). -/
private theorem shrink_recognizer {L : _root_.Language α} {M : Type*} [Monoid M] [Finite M]
    (φ : FreeMonoid α →* M) (hrec : RecognizedBy L φ) :
    ∃ (N : Type) (hM : Monoid N) (_ : Finite N) (ψ : FreeMonoid α →* N),
      RecognizedBy L ψ ∧
      (@IsInDA M _ → @IsInDA N hM) ∧
      (@IsInDO M _ → @IsInDO N hM) := by
  cases nonempty_fintype M
  let n := Fintype.card M
  let e : M ≃ Fin n := Fintype.equivFin M
  let toEnd : M →* Function.End (Fin n) :=
    { toFun m x := e (m * e.symm x)
      map_one' := funext fun x ↦ by change e (1 * e.symm x) = x; simp
      map_mul' m₁ m₂ := funext fun x ↦ by
        change e ((m₁ * m₂) * e.symm x) = e (m₁ * e.symm (e (m₂ * e.symm x)))
        simp [mul_assoc] }
  have htoEnd_inj : Function.Injective toEnd := fun m₁ m₂ h ↦ by
    have h1 : e (m₁ * e.symm (e 1)) = e (m₂ * e.symm (e 1)) := congrFun h (e 1)
    simpa using e.injective h1
  let sub : Submonoid (Function.End (Fin n)) := MonoidHom.mrange toEnd
  have _ : Finite (Function.End (Fin n)) := Pi.finite
  have _ : Finite sub := Subtype.finite
  let f : M →* sub := MonoidHom.mrangeRestrict toEnd
  have hfinj : Function.Injective f := fun m₁ m₂ h ↦ htoEnd_inj (congrArg Subtype.val h)
  have hfsurj : Function.Surjective f := MonoidHom.mrangeRestrict_surjective toEnd
  obtain ⟨P, rfl⟩ := hrec
  have hrec' : RecognizedBy ((φ ∘ FreeMonoid.ofList) ⁻¹' P) (f.comp φ) := by
    refine ⟨f '' P, ?_⟩
    ext w
    change φ (FreeMonoid.ofList w) ∈ P ↔ f (φ (FreeMonoid.ofList w)) ∈ f '' P
    simp only [hfinj.mem_set_image]
  have hDA : IsInDA M → IsInDA sub := by
    rintro ⟨ω, ⟨hpos, hidem⟩, hda⟩
    refine ⟨ω, ⟨hpos, fun x ↦ ?_⟩, fun x y ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hfsurj x
      simpa only [← map_pow] using congrArg f (hidem a)
    · obtain ⟨a, rfl⟩ := hfsurj x
      obtain ⟨b, rfl⟩ := hfsurj y
      simpa only [← map_mul, ← map_pow] using congrArg f (hda a b)
  have hDO : IsInDO M → IsInDO sub := by
    rintro ⟨ω, ⟨hpos, hidem⟩, hdo⟩
    refine ⟨ω, ⟨hpos, fun x ↦ ?_⟩, fun x y ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hfsurj x
      simpa only [← map_pow] using congrArg f (hidem a)
    · obtain ⟨a, rfl⟩ := hfsurj x
      obtain ⟨b, rfl⟩ := hfsurj y
      simpa only [← map_mul, ← map_pow] using congrArg f (hdo a b)
  exact ⟨sub, inferInstance, inferInstance, f.comp φ, hrec', hDA, hDO⟩

/-- Every unambiguous district group monomial is recognized by a finite monoid in `DO`. -/
theorem DistrictGroupMonomial.exists_isInDO_recognizedBy (D : DistrictGroupMonomial α)
    (hD : D.IsUnambiguous) :
    ∃ (M : Type) (_ : Monoid M) (_ : Finite M) (φ : FreeMonoid α →* M),
      IsInDO M ∧ RecognizedBy D.language φ := by
  have : Finite (SyntMon D.language) := finite_syntMon_of_isRegular D.isRegular
  have hDO : IsInDO (SyntMon D.language) := by
    obtain ⟨ω₀, hω₀⟩ := exists_isIdempotentPower (SyntMon D.language)
    have hfac_grp : ∀ i (hi : i < D.factors.length),
        IsGroupLanguageOn (D.alphabets[i]'((length_alphabets_eq D).symm ▸ hi))
          (D.factors[i]'hi) := by
      intro i hi
      cases i with
      | zero => exact D.head_group
      | succ i' =>
        have hlt : i' < D.steps.length := by
          rw [D.steps_length_eq_degree]; simpa using hi
        simpa using D.steps_group D.steps[i'] (List.getElem_mem hlt)
    choose Ωi hΩi_pos hΩi_per using fun i : Fin D.factors.length ↦
      exists_period_of_isGroupLanguageOn (hfac_grp i.val i.2)
    let Ω : ℕ := ∏ i : Fin D.factors.length, Ωi i
    have hΩ_pos : 0 < Ω :=
      Finset.prod_induction Ωi (0 < ·) (fun _ _ ↦ Nat.mul_pos) Nat.one_pos fun i _ ↦ hΩi_pos i
    have hper_mult : ∀ (c : ℕ), 1 ≤ c → ∀ i (hi : i < D.factors.length),
        HasSubalphabetPeriod (D.alphabets[i]'((length_alphabets_eq D).symm ▸ hi))
          (D.factors[i]'hi) (Ω * c) := by
      intro c hc i hi
      let fi : Fin D.factors.length := ⟨i, hi⟩
      obtain ⟨q, hq⟩ : Ωi fi ∣ Ω := Finset.dvd_prod_of_mem Ωi (Finset.mem_univ fi)
      have hq_pos : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hp
        · simp [hq] at hΩ_pos
        · exact hp
      rw [hq, mul_assoc]
      exact hΩi_per fi (q * c) (Nat.mul_pos hq_pos hc)
    let ω : ℕ := ω₀ * (Ω * (D.degree + 1))
    have hω : IsIdempotentPower (SyntMon D.language) ω :=
      hω₀.mul_right (Nat.mul_pos hΩ_pos (Nat.succ_pos _))
    have hper_ω : ∀ i (hi : i < D.factors.length),
        HasSubalphabetPeriod (D.alphabets[i]'((length_alphabets_eq D).symm ▸ hi))
          (D.factors[i]'hi) ω := by
      rw [show ω = Ω * (ω₀ * (D.degree + 1)) by ring]
      exact hper_mult (ω₀ * (D.degree + 1)) (Nat.mul_pos hω₀.pos (Nat.succ_pos _))
    have hω_ge : D.degree + 1 ≤ ω := by
      have : 1 ≤ ω₀ * Ω := Nat.mul_pos hω₀.pos hΩ_pos
      calc
        D.degree + 1 = 1 * (D.degree + 1) := (Nat.one_mul _).symm
        _ ≤ (ω₀ * Ω) * (D.degree + 1) := Nat.mul_le_mul_right _ this
        _ = ω := by ring
    refine ⟨ω, hω, fun mx my ↦ Quotient.inductionOn₂ mx my fun fx fy ↦ ?_⟩
    let x := FreeMonoid.toList fx
    let y := FreeMonoid.toList fy
    let z := x ++ y
    let z' := y ++ x
    have hfx : fx = FreeMonoid.ofList x := (FreeMonoid.ofList_toList fx).symm
    have hfy : fy = FreeMonoid.ofList y := (FreeMonoid.ofList_toList fy).symm
    rw [hfx, hfy]
    change (syntHom D.language (FreeMonoid.ofList x) *
        syntHom D.language (FreeMonoid.ofList y)) ^ ω *
      (syntHom D.language (FreeMonoid.ofList y) *
        syntHom D.language (FreeMonoid.ofList x)) ^ ω *
      (syntHom D.language (FreeMonoid.ofList x) *
        syntHom D.language (FreeMonoid.ofList y)) ^ ω =
      (syntHom D.language (FreeMonoid.ofList x) *
        syntHom D.language (FreeMonoid.ofList y)) ^ ω
    conv_rhs =>
      rw [← hω.mul_self (syntHom D.language (FreeMonoid.ofList x) *
        syntHom D.language (FreeMonoid.ofList y))]
    simp only [← map_mul, ← FreeMonoid.ofList_append, syntHom_pow_repWord]
    refine Quotient.sound fun s t ↦ ?_
    by_cases hz : z = []
    · have hx : x = [] := (List.append_eq_nil_iff.mp hz).1
      have hy : y = [] := (List.append_eq_nil_iff.mp hz).2
      have hrep_nil : repWord ([] : List α) ω = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using length_repWord ([] : List α) ω)
      change s ++ ((repWord (x ++ y) ω ++ repWord (y ++ x) ω) ++ repWord (x ++ y) ω) ++ t ∈
          D.language ↔ s ++ (repWord (x ++ y) ω ++ repWord (x ++ y) ω) ++ t ∈ D.language
      simp [hx, hy, hrep_nil]
    · have hz'_sub : ∀ B : Set α, z ∈ subalphabetStar B → z' ∈ subalphabetStar B :=
        fun B hB a ha ↦ hB a (by
          simp only [z, z', List.mem_append] at ha ⊢; exact ha.symm)
      change s ++ ((repWord z ω ++ repWord z' ω) ++ repWord z ω) ++ t ∈ D.language ↔
        s ++ (repWord z ω ++ repWord z ω) ++ t ∈ D.language
      constructor
      · intro hmem
        have hm' := middle_swap_of_unambiguous D hD hω.pos hper_ω hz hω_ge
          (mid := repWord z' ω) (mid' := [])
          (fun a ha ↦ by
            have := mem_repWord ha
            simp only [z, z', List.mem_append] at this ⊢; exact this.symm)
          (fun B K hBK hzB l r hlr ↦ by simpa using (hBK.2 (hz'_sub B hzB)).mp hlr)
          (by simpa [List.append_assoc] using hmem)
        simpa [List.append_assoc] using hm'
      · intro hmem
        have hm' := middle_swap_of_unambiguous D hD hω.pos hper_ω hz hω_ge
          (mid := []) (mid' := repWord z' ω)
          (fun _ h ↦ absurd h List.not_mem_nil)
          (fun B K hBK hzB l r hlr ↦ (hBK.2 (hz'_sub B hzB)).mpr (by simpa using hlr))
          (by simpa [List.append_assoc] using hmem)
        simpa [List.append_assoc] using hm'
  obtain ⟨N, hM, hF, ψ, hrec, -, toDO⟩ :=
    shrink_recognizer (syntHom D.language) (recognizedBy_syntHom D.language)
  exact ⟨N, hM, hF, ψ, toDO hDO, hrec⟩

/-- Every unambiguous monomial is recognized by a finite monoid in `DA`. -/
theorem Monomial.exists_isInDA_recognizedBy (K : Monomial α) (hK : K.IsUnambiguous) :
    ∃ (M : Type) (_ : Monoid M) (_ : Finite M) (φ : FreeMonoid α →* M),
      IsInDA M ∧ RecognizedBy K.language φ := by
  let D := K.toDistrictGroupMonomial
  have hD : D.IsUnambiguous := K.toDistrictGroupMonomial_isUnambiguous_iff.mpr hK
  have hper1 : ∀ i (hi : i < D.factors.length),
      HasSubalphabetPeriod (D.alphabets[i]'((length_alphabets_eq D).symm ▸ hi))
        (D.factors[i]'hi) 1 := by
    have star_per : ∀ B : Set α, HasSubalphabetPeriod B (subalphabetStar B) 1 := fun B ↦
      ⟨Set.Subset.rfl, fun p q v hv ↦ by simp [repWord, hv]⟩
    intro i hi
    cases i with
    | zero => exact star_per K.headAlphabet
    | succ i' =>
      have hlt : i' < K.steps.length := by
        simpa [D] using hi
      simpa [D] using star_per K.steps[i'].2
  have : Finite (SyntMon K.language) :=
    finite_syntMon_of_isRegular (K.toDistrictGroupMonomial_language ▸ D.isRegular)
  have hDA : IsInDA (SyntMon K.language) := by
    obtain ⟨ω₀, hω₀⟩ := exists_isIdempotentPower (SyntMon K.language)
    let ω := ω₀ * (D.degree + 1)
    have hω : IsIdempotentPower (SyntMon K.language) ω := hω₀.mul_right (Nat.succ_pos _)
    have hω_ge : D.degree + 1 ≤ ω := Nat.le_mul_of_pos_left _ hω₀.pos
    refine ⟨ω, hω, fun mx my ↦ Quotient.inductionOn₂ mx my fun fx fy ↦ ?_⟩
    let x := FreeMonoid.toList fx
    let y := FreeMonoid.toList fy
    let z := x ++ y
    rw [(FreeMonoid.ofList_toList fx).symm, (FreeMonoid.ofList_toList fy).symm]
    change (syntHom K.language (FreeMonoid.ofList x) *
        syntHom K.language (FreeMonoid.ofList y)) ^ ω *
      syntHom K.language (FreeMonoid.ofList x) *
      (syntHom K.language (FreeMonoid.ofList x) *
        syntHom K.language (FreeMonoid.ofList y)) ^ ω =
      (syntHom K.language (FreeMonoid.ofList x) *
        syntHom K.language (FreeMonoid.ofList y)) ^ ω
    conv_rhs =>
      rw [← hω.mul_self (syntHom K.language (FreeMonoid.ofList x) *
        syntHom K.language (FreeMonoid.ofList y))]
    simp only [← map_mul, ← FreeMonoid.ofList_append, syntHom_pow_repWord]
    refine Quotient.sound fun s t ↦ ?_
    change s ++ ((repWord z ω ++ x) ++ repWord z ω) ++ t ∈ K.language ↔
      s ++ (repWord z ω ++ repWord z ω) ++ t ∈ K.language
    simp only [← K.toDistrictGroupMonomial_language]
    by_cases hz : z = []
    · have hx : x = [] := (List.append_eq_nil_iff.mp hz).1
      have hy : y = [] := (List.append_eq_nil_iff.mp hz).2
      have hrep_nil : repWord ([] : List α) ω = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using length_repWord ([] : List α) ω)
      simp [z, hx, hy, hrep_nil]
    · have hx_sub : ∀ B : Set α, z ∈ subalphabetStar B → x ∈ subalphabetStar B :=
        fun B hB a ha ↦ hB a (List.mem_append_left y ha)
      constructor
      · intro hmem
        have hm' := middle_swap_of_unambiguous D hD Nat.one_pos hper1 hz hω_ge
          (mid := x) (mid' := [])
          (fun a ha ↦ List.mem_append_left y ha)
          (fun B F hBF hzB l r hlr ↦ by
            simpa [repWord] using (hBF.2 (hx_sub B hzB)).mp (by simpa [repWord] using hlr))
          (by simpa [D, List.append_assoc] using hmem)
        simpa [D, List.append_assoc] using hm'
      · intro hmem
        have hm' := middle_swap_of_unambiguous D hD Nat.one_pos hper1 hz hω_ge
          (mid := []) (mid' := x)
          (fun _ h ↦ absurd h List.not_mem_nil)
          (fun B F hBF hzB l r hlr ↦ by
            simpa [repWord] using (hBF.2 (hx_sub B hzB)).mpr (by simpa using hlr))
          (by simpa [D, List.append_assoc] using hmem)
        simpa [D, List.append_assoc] using hm'
  obtain ⟨N, hM, hF, ψ, hrec, toDA, -⟩ :=
    shrink_recognizer (syntHom K.language) (recognizedBy_syntHom K.language)
  exact ⟨N, hM, hF, ψ, toDA hDA, hrec⟩

/-- Closure of `RecognizedBy` under binary union via product monoids. -/
private theorem recognizedBy_sup_prod {L₁ L₂ : _root_.Language α}
    {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    {φ₁ : FreeMonoid α →* M₁} {φ₂ : FreeMonoid α →* M₂}
    (h₁ : RecognizedBy L₁ φ₁) (h₂ : RecognizedBy L₂ φ₂) :
    RecognizedBy (L₁ ⊔ L₂) (MonoidHom.prod φ₁ φ₂) := by
  obtain ⟨P₁, rfl⟩ := h₁
  obtain ⟨P₂, rfl⟩ := h₂
  exact ⟨{p : M₁ × M₂ | p.1 ∈ P₁ ∨ p.2 ∈ P₂}, rfl⟩

/-- **Schützenberger (1976) and Tesson–Thérien (2002) theorem for $\mathbf{DA}$**: a language `L`
over a finite alphabet `α` is recognized by a finite monoid in $\mathbf{DA}$ if and only if `L` is
a finite union of unambiguous monomial languages. -/
theorem exists_isInDA_recognizedBy_iff_unambiguous_monomial [Finite α] (L : _root_.Language α) :
    (∃ (M : Type) (_ : Monoid M) (_ : Finite M) (φ : FreeMonoid α →* M),
      IsInDA M ∧ RecognizedBy L φ) ↔
    ∃ S : Set (Monomial α), S.Finite ∧ (∀ K ∈ S, K.IsUnambiguous) ∧
      L = ⋃ K ∈ S, K.language := by
  constructor
  · rintro ⟨M, hMon, hFin, φ, hDA, P, rfl⟩
    choose Sm hSm_fin hSm_un hSm_eq using fiber_unambiguous_monomial_of_isInDA hDA φ
    have : Finite P := Subtype.finite
    refine ⟨⋃ p : P, Sm p.1, Set.finite_iUnion fun p ↦ hSm_fin p.1, ?_, ?_⟩
    · intro K hK
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hK
      exact hSm_un p.1 K hp
    · refine Set.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      · have hfib : w ∈ ⋃ K ∈ Sm (φ (FreeMonoid.ofList w)), K.language := by
          rw [← hSm_eq]; rfl
        obtain ⟨K, hK, hwK⟩ := Set.mem_iUnion₂.mp hfib
        exact Set.mem_biUnion (Set.mem_iUnion.mpr ⟨⟨_, hw⟩, hK⟩) hwK
      · obtain ⟨K, hKp, hwK⟩ := Set.mem_iUnion₂.mp hw
        obtain ⟨p, hK⟩ := Set.mem_iUnion.mp hKp
        have hfib : w ∈ {u | φ (FreeMonoid.ofList u) = p.1} := by
          rw [hSm_eq p.1]; exact Set.mem_biUnion hK hwK
        change φ (FreeMonoid.ofList w) = p.1 at hfib
        change φ (FreeMonoid.ofList w) ∈ P
        exact hfib ▸ p.2
  · rintro ⟨S, hSfin, hSun, rfl⟩
    induction S, hSfin using Set.Finite.induction_on with
    | empty =>
      refine ⟨PUnit.{1}, inferInstance, inferInstance, 1, isInDA_punit, ∅, ?_⟩
      exact Set.Subset.antisymm
        (fun w hw ↦ by obtain ⟨_, h, _⟩ := Set.mem_iUnion₂.mp hw; cases h)
        (fun _ h ↦ h.elim)
    | @insert K S _ _ ih =>
      have hKun : K.IsUnambiguous := hSun K (Set.mem_insert K S)
      have hSun' : ∀ K' ∈ S, K'.IsUnambiguous :=
        fun K' hK' ↦ hSun K' (Set.mem_insert_of_mem K hK')
      obtain ⟨M₁, _, _, φ₁, hDA₁, hrec₁⟩ := K.exists_isInDA_recognizedBy hKun
      obtain ⟨M₂, _, _, φ₂, hDA₂, hrec₂⟩ := ih hSun'
      let restL : _root_.Language α := ⋃ K' ∈ S, K'.language
      have hrec := recognizedBy_sup_prod (L₁ := K.language) (L₂ := restL) hrec₁ hrec₂
      have hins : (⋃ K' ∈ insert K S, K'.language : _root_.Language α) = K.language ⊔ restL :=
        Set.biUnion_insert K S (fun K' ↦ (K'.language : Set (List α)))
      rw [← hins] at hrec
      exact ⟨M₁ × M₂, inferInstance, inferInstance, MonoidHom.prod φ₁ φ₂,
        hDA₁.prod hDA₂, hrec⟩

/-- **Tesson–Thérien (2005) theorem for $\mathbf{DO}$**: a language `L` over a finite alphabet `α`
is recognized by a finite monoid in $\mathbf{DO}$ if and only if `L` is a finite union of
unambiguous district group monomial languages. -/
theorem exists_isInDO_recognizedBy_iff_unambiguous_districtGroupMonomial [Finite α]
    (L : _root_.Language α) :
    (∃ (M : Type) (_ : Monoid M) (_ : Finite M) (φ : FreeMonoid α →* M),
      IsInDO M ∧ RecognizedBy L φ) ↔
    ∃ S : Set (DistrictGroupMonomial α), S.Finite ∧ (∀ D ∈ S, D.IsUnambiguous) ∧
      L = ⋃ D ∈ S, D.language := by
  constructor
  · rintro ⟨M, _, _, φ, hDO, P, rfl⟩
    choose Sm hSm_fin hSm_un hSm_eq using fiber_unambiguous_dgm_of_isInDO hDO φ
    have : Finite P := Subtype.finite
    refine ⟨⋃ p : P, Sm p.1, Set.finite_iUnion fun p ↦ hSm_fin p.1, ?_, ?_⟩
    · intro D hD
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hD
      exact hSm_un p.1 D hp
    · refine Set.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      · have hfib : w ∈ ⋃ D ∈ Sm (φ (FreeMonoid.ofList w)), D.language := by
          rw [← hSm_eq]; rfl
        obtain ⟨D, hD, hwD⟩ := Set.mem_iUnion₂.mp hfib
        exact Set.mem_biUnion (Set.mem_iUnion.mpr ⟨⟨_, hw⟩, hD⟩) hwD
      · obtain ⟨D, hDp, hwD⟩ := Set.mem_iUnion₂.mp hw
        obtain ⟨p, hD⟩ := Set.mem_iUnion.mp hDp
        have hfib : w ∈ {u | φ (FreeMonoid.ofList u) = p.1} := by
          rw [hSm_eq p.1]; exact Set.mem_biUnion hD hwD
        change φ (FreeMonoid.ofList w) = p.1 at hfib
        change φ (FreeMonoid.ofList w) ∈ P
        exact hfib ▸ p.2
  · rintro ⟨S, hSfin, hSun, rfl⟩
    induction S, hSfin using Set.Finite.induction_on with
    | empty =>
      refine ⟨PUnit.{1}, inferInstance, inferInstance, 1, isInDO_punit, ∅, ?_⟩
      exact Set.Subset.antisymm
        (fun w hw ↦ by obtain ⟨_, h, _⟩ := Set.mem_iUnion₂.mp hw; cases h)
        (fun _ h ↦ h.elim)
    | @insert D S _ _ ih =>
      have hDun : D.IsUnambiguous := hSun D (Set.mem_insert D S)
      have hSun' : ∀ D' ∈ S, D'.IsUnambiguous :=
        fun D' hD' ↦ hSun D' (Set.mem_insert_of_mem D hD')
      obtain ⟨M₁, _, _, φ₁, hDO₁, hrec₁⟩ := D.exists_isInDO_recognizedBy hDun
      obtain ⟨M₂, _, _, φ₂, hDO₂, hrec₂⟩ := ih hSun'
      let restL : _root_.Language α := ⋃ D' ∈ S, D'.language
      have hrec := recognizedBy_sup_prod (L₁ := D.language) (L₂ := restL) hrec₁ hrec₂
      have hins : (⋃ D' ∈ insert D S, D'.language : _root_.Language α) = D.language ⊔ restL :=
        Set.biUnion_insert D S (fun D' ↦ (D'.language : Set (List α)))
      rw [← hins] at hrec
      exact ⟨M₁ × M₂, inferInstance, inferInstance, MonoidHom.prod φ₁ φ₂,
        hDO₁.prod hDO₂, hrec⟩

end ConverseRecognition

end Language

end PaperLib
