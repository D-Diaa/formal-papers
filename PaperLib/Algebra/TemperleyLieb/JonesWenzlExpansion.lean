module

public import TauCeti.Algebra.TemperleyLieb.JonesWenzl

/-!
# Reduced Monomials, One-Defect Representations, and Single-Interval Jones–Wenzl Coefficients

This module develops standard reduced Temperley–Lieb monomials on `m` generators (`m + 1` strands),
proves that they span `TauCeti.TemperleyLieb R δ (m + 1)` over any commutative semiring `R`,
constructs the `m`-dimensional one-defect matrix representation
`TauCeti.TemperleyLieb.oneDefectRep`, and proves unconditionally the closed quantum-integer formula
and characteristic-`0` Frenkel–Khovanov rational specialization for the single-interval coefficients
`c(U_{1, k})` (`1 ≤ k ≤ m`) in every reduced-monomial expansion of
`TauCeti.TemperleyLieb.jonesWenzl δ (m + 1)`.

## Main declarations

* `TauCeti.TemperleyLieb.intervalU`, `TauCeti.TemperleyLieb.tlGenSeq`,
  `TauCeti.TemperleyLieb.tlInterval`: ascending interval products in monoids and
  `TemperleyLieb R δ (m + 1)`.
* `TauCeti.TemperleyLieb.ReducedMonomial`: finite type of standard reduced Temperley–Lieb monomials
  `U_{r_1, s_1} ⋯ U_{r_p, s_p}` (`1 ≤ r_j ≤ s_j ≤ m`, `r_1 > ⋯ > r_p`, `s_1 > ⋯ > s_p`), with
  `eval`, `toTL`, `aug_toTL`, and prefix/last/penultimate interval factorizations.
* `TauCeti.TemperleyLieb.exists_smul_toTL_eq_list_prod`, `TauCeti.TemperleyLieb.span_range_toTL`,
  `TauCeti.TemperleyLieb.exists_eq_sum_toTL`, `TauCeti.TemperleyLieb.jonesWenzlCoeff`: word-length
  reduction, module spanning of `TemperleyLieb R δ (m + 1)`, and canonical expansion of
  `jonesWenzl δ (m + 1)`.
* `TauCeti.TemperleyLieb.oneDefectWeight`, `TauCeti.TemperleyLieb.oneDefectGen`,
  `TauCeti.TemperleyLieb.oneDefectRep`, `TauCeti.TemperleyLieb.oneDefectRep_jonesWenzl`: rank-one
  `m`-dimensional representation of `TemperleyLieb R δ (m + 1)` and annihilation of
  `jonesWenzl δ (m + 1)`.
* `TauCeti.TemperleyLieb.coeff_singleInterval_one_of_jonesWenzl_eq_sum`,
  `TauCeti.TemperleyLieb.coeff_singleInterval_one_two_mul_of_jonesWenzl_eq_sum`,
  `TauCeti.TemperleyLieb.coeff_singleInterval_one_two_mul_ne_zero`: exact formula
  `(-1) ^ k * [m + 1 - k]_δ * [m + 1]_δ⁻¹` for `c(U_{1, k})` and non-zero specialization
  `(-ε) ^ k * (m + 1 - k) / (m + 1)` at `δ = 2 * ε` (`ε * ε = 1`) in characteristic `0`.
-/

@[expose] public section

namespace TauCeti.TemperleyLieb

/-! ### 1. Ascending interval products and one-indexed Temperley–Lieb intervals -/

section IntervalProduct

variable {A B : Type*} [Monoid A] [Monoid B]

/-- Ascending interval product `u r * u (r + 1) * ⋯ * u s` in a monoid `A` (`1` when `s < r`). -/
def intervalU (u : ℕ → A) (r s : ℕ) : A :=
  ((List.range (s + 1 - r)).map fun i ↦ u (r + i)).prod

theorem intervalU_def (u : ℕ → A) (r s : ℕ) :
    intervalU u r s = ((List.range (s + 1 - r)).map fun i ↦ u (r + i)).prod := rfl

@[simp, grind =]
theorem intervalU_self (u : ℕ → A) (r : ℕ) : intervalU u r r = u r := by simp [intervalU_def]

theorem intervalU_of_gt (u : ℕ → A) {r s : ℕ} (h : s < r) : intervalU u r s = 1 := by
  simp [intervalU_def, show s + 1 - r = 0 by omega]

/-- Splitting an ascending interval product at an intermediate index `r ≤ t ≤ s`. -/
theorem intervalU_split (u : ℕ → A) {r t s : ℕ} (hrt : r ≤ t) (hts : t ≤ s) :
    intervalU u r s = intervalU u r t * intervalU u (t + 1) s := by
  rw [intervalU_def, intervalU_def, intervalU_def,
    show s + 1 - r = (t + 1 - r) + (s + 1 - (t + 1)) by omega, List.range_add, List.map_append,
    List.prod_append, List.map_map]
  exact congrArg (intervalU u r t * ·)
    (congrArg List.prod (List.map_congr_left fun i _ ↦ congrArg u (by dsimp; omega)))

/-- Left peeling: `intervalU u r s = u r * intervalU u (r + 1) s` for `r ≤ s`. -/
theorem intervalU_cons (u : ℕ → A) {r s : ℕ} (hrs : r ≤ s) :
    intervalU u r s = u r * intervalU u (r + 1) s := by
  rw [intervalU_split u le_rfl hrs, intervalU_self]

/-- Right peeling: `intervalU u r s = intervalU u r (s - 1) * u s` for `r < s`. -/
theorem intervalU_concat (u : ℕ → A) {r s : ℕ} (hrs : r < s) :
    intervalU u r s = intervalU u r (s - 1) * u s := by
  have h := intervalU_split u (r := r) (t := s - 1) (s := s) (by omega) (by omega)
  rwa [show s - 1 + 1 = s by omega, intervalU_self] at h

theorem intervalU_succ_right_of_le (u : ℕ → A) {r k : ℕ} (hrk : r ≤ k) :
    intervalU u r (k + 1) = intervalU u r k * u (k + 1) := by
  simpa using intervalU_concat u (s := k + 1) (by omega)

/-- Factoring `u (k + 1)` on the right of `intervalU u r (k + 1)` for `r ≤ k + 1`. -/
theorem intervalU_succ_right (u : ℕ → A) {r k : ℕ} (hrk : r ≤ k + 1) :
    intervalU u r (k + 1) = (if r ≤ k then intervalU u r k else 1) * u (k + 1) := by
  split_ifs with h
  · exact intervalU_succ_right_of_le u h
  · obtain rfl : r = k + 1 := by omega
    simp

theorem intervalU_congr {u v : ℕ → A} {r s : ℕ} (h : ∀ j, r ≤ j → j ≤ s → u j = v j) :
    intervalU u r s = intervalU v r s :=
  congrArg List.prod <| List.map_congr_left fun i hi ↦ by
    rw [List.mem_range] at hi; exact h (r + i) (by omega) (by omega)

/-- Monoid homomorphisms preserve `intervalU`: `f (intervalU u r s) = intervalU (f ∘ u) r s`. -/
theorem map_intervalU {F : Type*} [FunLike F A B] [MonoidHomClass F A B]
    (f : F) (u : ℕ → A) (r s : ℕ) : f (intervalU u r s) = intervalU (f ∘ u) r s := by
  rw [intervalU_def, intervalU_def, map_list_prod, List.map_map]; rfl

theorem intervalU_mul_right_id (u : ℕ → A) {e₀ : A} {r s : ℕ} (hrs : r ≤ s)
    (hs : u s * e₀ = u s) : intervalU u r s * e₀ = intervalU u r s := by
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · simpa using hs
  · rw [intervalU_concat u hlt, mul_assoc, hs]

theorem left_id_mul_intervalU (u : ℕ → A) {e₀ : A} {r s : ℕ} (hrs : r ≤ s)
    (hr : e₀ * u r = u r) : e₀ * intervalU u r s = intervalU u r s := by
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · simpa using hr
  · rw [intervalU_cons u hrs, ← mul_assoc, hr]

/-- An element commuting with `u j` for all `r ≤ j ≤ s` commutes with `intervalU u r s`. -/
theorem commute_intervalU_right {x : A} {u : ℕ → A} {r s : ℕ}
    (hc : ∀ j, r ≤ j → j ≤ s → Commute x (u j)) : Commute x (intervalU u r s) := by
  by_cases hrs : r ≤ s
  · induction s, hrs using Nat.le_induction with
    | base => simpa using hc r le_rfl le_rfl
    | succ t hrt ih =>
      rw [intervalU_succ_right_of_le u hrt]
      exact (ih fun j hrj hjt ↦ hc j hrj (by omega)).mul_right (hc (t + 1) (by omega) le_rfl)
  · rw [intervalU_of_gt u (by omega)]; exact Commute.one_right x

/-- `intervalU u r s` commutes with `x` whenever every `u j` (`r ≤ j ≤ s`) commutes with `x`. -/
theorem commute_intervalU_left {x : A} {u : ℕ → A} {r s : ℕ}
    (hc : ∀ j, r ≤ j → j ≤ s → Commute (u j) x) : Commute (intervalU u r s) x :=
  (commute_intervalU_right fun j hrj hjs ↦ (hc j hrj hjs).symm).symm

end IntervalProduct

section TLInterval

variable {R : Type*} [CommSemiring R]

/-- One-indexed generator sequence in `TemperleyLieb R δ (m + 1)` (`0` outside `{1, …, m}`). -/
def tlGenSeq (δ : R) (m j : ℕ) : TemperleyLieb R δ (m + 1) :=
  if h : 1 ≤ j ∧ j ≤ m then e (n := m + 1) δ ⟨j - 1, by omega⟩ else 0

theorem tlGenSeq_def (δ : R) (m j : ℕ) :
    tlGenSeq δ m j = if h : 1 ≤ j ∧ j ≤ m then e (n := m + 1) δ ⟨j - 1, by omega⟩ else 0 := rfl

@[simp, grind =]
theorem tlGenSeq_of_bounds (δ : R) {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    tlGenSeq δ m j = e (n := m + 1) δ ⟨j - 1, by omega⟩ := by simp [tlGenSeq_def, hj1, hjm]

@[simp, grind =]
theorem aug_tlGenSeq (δ : R) (m j : ℕ) : aug (tlGenSeq δ m j) = 0 := by
  rw [tlGenSeq_def]; split_ifs <;> simp

/-- Ascending generator product `e_{r-1} e_r ⋯ e_{s-1}` in `TemperleyLieb R δ (m + 1)`. -/
def tlInterval (δ : R) (m r s : ℕ) : TemperleyLieb R δ (m + 1) := intervalU (tlGenSeq δ m) r s

theorem tlInterval_def (δ : R) (m r s : ℕ) :
    tlInterval δ m r s = intervalU (tlGenSeq δ m) r s := rfl

@[simp, grind =]
theorem tlInterval_self (δ : R) {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    tlInterval δ m r r = e (n := m + 1) δ ⟨r - 1, by omega⟩ := by
  rw [tlInterval_def, intervalU_self, tlGenSeq_of_bounds δ hr1 hrm]

@[simp, grind =]
theorem aug_tlInterval_of_le (δ : R) (m : ℕ) {r s : ℕ} (hrs : r ≤ s) :
    aug (tlInterval δ m r s) = 0 := by
  rw [tlInterval_def, intervalU_cons _ hrs, map_mul, aug_tlGenSeq, zero_mul]

private theorem tlGenSeq_mul_self (δ : R) (m a : ℕ) (ha1 : 1 ≤ a) (ham : a ≤ m) :
    tlGenSeq δ m a * tlGenSeq δ m a = δ • tlGenSeq δ m a := by
  rw [tlGenSeq_of_bounds δ ha1 ham, e_mul_self]

private theorem tlGenSeq_mul_adj (δ : R) (m a b : ℕ)
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) (hadj : a + 1 = b ∨ b + 1 = a) :
    tlGenSeq δ m a * tlGenSeq δ m b * tlGenSeq δ m a = tlGenSeq δ m a := by
  rw [tlGenSeq_of_bounds δ ha1 ham, tlGenSeq_of_bounds δ hb1 hbm]
  exact e_mul_e_mul_e (by simp; omega)

private theorem commute_tlGenSeq (δ : R) (m a b : ℕ)
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) (hdist : a + 2 ≤ b ∨ b + 2 ≤ a) :
    Commute (tlGenSeq δ m a) (tlGenSeq δ m b) := by
  rw [tlGenSeq_of_bounds δ ha1 ham, tlGenSeq_of_bounds δ hb1 hbm]
  exact commute_e (by simp; omega)

end TLInterval

/-! ### 2. Standard reduced Temperley–Lieb monomials -/

/-- Standard reduced Temperley–Lieb monomial in `m` generators: a list of intervals `(r_j, s_j)`
satisfying `1 ≤ r_j ≤ s_j ≤ m`, `r_1 > ⋯ > r_p`, and `s_1 > ⋯ > s_p`. -/
@[ext]
structure ReducedMonomial (m : ℕ) where
  /-- Strictly decreasing sequence of interval endpoints `(r_j, s_j)`. -/
  intervals : List (ℕ × ℕ)
  /-- Every interval `(r, s)` in `intervals` satisfies `1 ≤ r ≤ s ≤ m`. -/
  bounds_mem : ∀ p ∈ intervals, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ m
  /-- Left endpoints are strictly decreasing: `r_1 > r_2 > ⋯ > r_p`. -/
  isChain_fst : List.IsChain (· > ·) (intervals.map Prod.fst)
  /-- Right endpoints are strictly decreasing: `s_1 > s_2 > ⋯ > s_p`. -/
  isChain_snd : List.IsChain (· > ·) (intervals.map Prod.snd)
  deriving DecidableEq

namespace ReducedMonomial

section Combinatorics

variable {m : ℕ}

private instance : IsTrans ℕ (· > ·) := ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁⟩

theorem pairwise_fst (w : ReducedMonomial m) : w.intervals.Pairwise fun p q ↦ q.1 < p.1 :=
  List.pairwise_map.mp (List.isChain_iff_pairwise.mp w.isChain_fst)

theorem pairwise_snd (w : ReducedMonomial m) : w.intervals.Pairwise fun p q ↦ q.2 < p.2 :=
  List.pairwise_map.mp (List.isChain_iff_pairwise.mp w.isChain_snd)

/-- Candidate lists of intervals `(r_j, s_j)` with strictly decreasing left endpoints `≤ k`. -/
def candidateLists (m : ℕ) : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | r + 1 => candidateLists m r ++ ((List.range (m + 1)).filter (r + 1 ≤ ·)).flatMap fun s ↦
      (candidateLists m r).map ((r + 1, s) :: ·)

private theorem mem_candidateLists {L : List (ℕ × ℕ)} {k m : ℕ}
    (hbounds : ∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ m)
    (htop : ∀ p ∈ L, p.1 ≤ k) (hanti : L.Pairwise fun p q ↦ q.1 < p.1) :
    L ∈ candidateLists m k := by
  induction k generalizing L with
  | zero =>
    cases L with
    | nil => simp [candidateLists]
    | cons p ps =>
      have hp1 := (hbounds p List.mem_cons_self).1
      have hp0 := htop p List.mem_cons_self; omega
  | succ r ih =>
    rw [candidateLists, List.mem_append]
    cases L with
    | nil => exact Or.inl (ih (by simp) (by simp) List.Pairwise.nil)
    | cons p ps =>
      rcases Nat.lt_or_eq_of_le (htop p List.mem_cons_self) with hlt | heq
      · refine Or.inl (ih hbounds (fun q hq ↦ ?_) hanti)
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · have hqp := (List.pairwise_cons.mp hanti).1 q hq'; omega
      · right; rw [List.mem_flatMap]
        refine ⟨p.2, ?_, List.mem_map.mpr ⟨ps,
          ih (fun q hq ↦ hbounds q (List.mem_cons_of_mem p hq)) (fun q hq ↦ ?_)
            (List.pairwise_cons.mp hanti).2, congrArg (· :: ps) (Prod.ext heq.symm rfl)⟩⟩
        · rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
          have hpv := hbounds p List.mem_cons_self; omega
        · have hqp := (List.pairwise_cons.mp hanti).1 q hq; omega

/-- Standard reduced Temperley–Lieb monomials in `m` generators form a finite type. -/
instance instFintype (m : ℕ) : Fintype (ReducedMonomial m) where
  elems := (((candidateLists m m).filter fun L ↦
      decide ((∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ m) ∧
        List.IsChain (· > ·) (L.map Prod.fst) ∧ List.IsChain (· > ·) (L.map Prod.snd))).pmap
      (fun L hL ↦ ⟨L, hL.1, hL.2.1, hL.2.2⟩)
      fun _ hL ↦ of_decide_eq_true (List.mem_filter.mp hL).2).toFinset
  complete w := by
    rw [List.mem_toFinset, List.mem_pmap]
    refine ⟨w.intervals, List.mem_filter.mpr ⟨mem_candidateLists w.bounds_mem (fun p hp ↦ ?_)
      w.pairwise_fst, decide_eq_true ⟨w.bounds_mem, w.isChain_fst, w.isChain_snd⟩⟩, rfl⟩
    have hpv := w.bounds_mem p hp; omega

/-- The empty reduced monomial (`[]`), representing `1`. -/
def one : ReducedMonomial m := ⟨[], by simp, .nil, .nil⟩

@[simp, grind =]
theorem intervals_one : (one : ReducedMonomial m).intervals = [] := rfl

/-- Single-interval reduced monomial `[(r, s)]` for `1 ≤ r ≤ s ≤ m`. -/
def singleInterval (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) : ReducedMonomial m :=
  ⟨[(r, s)], by simp [hr1, hrs, hsm], .singleton r, .singleton s⟩

@[simp, grind =]
theorem intervals_singleInterval (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) :
    (singleInterval r s hr1 hrs hsm : ReducedMonomial m).intervals = [(r, s)] := rfl

@[simp]
theorem singleInterval_ne_one (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) :
    (singleInterval r s hr1 hrs hsm : ReducedMonomial m) ≠ one := by
  intro h; have := congrArg intervals h; simp at this

@[simp, grind =]
theorem singleInterval_eq_iff {r₁ s₁ r₂ s₂ : ℕ} (hr₁ : 1 ≤ r₁) (hs₁ : r₁ ≤ s₁) (hsm₁ : s₁ ≤ m)
    (hr₂ : 1 ≤ r₂) (hs₂ : r₂ ≤ s₂) (hsm₂ : s₂ ≤ m) :
    (singleInterval r₁ s₁ hr₁ hs₁ hsm₁ : ReducedMonomial m) =
      singleInterval r₂ s₂ hr₂ hs₂ hsm₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by simp [ReducedMonomial.ext_iff]

/-- Prepending `(r, s)` (`1 ≤ r ≤ s ≤ m`) to `w` when all intervals of `w` lie below `(r, s)`. -/
def cons (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m)
    (w : ReducedMonomial m) (hlt : ∀ p ∈ w.intervals, p.1 < r ∧ p.2 < s) : ReducedMonomial m where
  intervals := (r, s) :: w.intervals
  bounds_mem p hp := (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ⟨hr1, hrs, hsm⟩) (w.bounds_mem p)
  isChain_fst := List.isChain_iff_pairwise.mpr <| List.pairwise_map.mpr <|
    List.pairwise_cons.mpr ⟨fun p hp ↦ (hlt p hp).1, w.pairwise_fst⟩
  isChain_snd := List.isChain_iff_pairwise.mpr <| List.pairwise_map.mpr <|
    List.pairwise_cons.mpr ⟨fun p hp ↦ (hlt p hp).2, w.pairwise_snd⟩

@[simp, grind =]
theorem intervals_cons (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m)
    (w : ReducedMonomial m) (hlt : ∀ p ∈ w.intervals, p.1 < r ∧ p.2 < s) :
    (cons r s hr1 hrs hsm w hlt).intervals = (r, s) :: w.intervals := rfl

/-- Total generator count `∑ (s_j + 1 - r_j)` of a reduced monomial `w`. -/
def wordLength (w : ReducedMonomial m) : ℕ := (w.intervals.map fun p ↦ p.2 + 1 - p.1).sum

theorem wordLength_def (w : ReducedMonomial m) :
    w.wordLength = (w.intervals.map fun p ↦ p.2 + 1 - p.1).sum := rfl

@[simp, grind =]
theorem wordLength_one : (one : ReducedMonomial m).wordLength = 0 := rfl

@[simp, grind =]
theorem wordLength_singleInterval (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) :
    (singleInterval r s hr1 hrs hsm : ReducedMonomial m).wordLength = s + 1 - r := by
  simp [wordLength_def]

@[simp, grind =]
theorem wordLength_cons (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m)
    (w : ReducedMonomial m) (hlt : ∀ p ∈ w.intervals, p.1 < r ∧ p.2 < s) :
    (cons r s hr1 hrs hsm w hlt).wordLength = (s + 1 - r) + w.wordLength := by simp [wordLength_def]

theorem exists_eq_cons_of_ne_one {w : ReducedMonomial m} (hw : w ≠ one) :
    ∃ (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) (w' : ReducedMonomial m)
      (hlt : ∀ p ∈ w'.intervals, p.1 < r ∧ p.2 < s), w = cons r s hr1 hrs hsm w' hlt := by
  cases hL : w.intervals with
  | nil => exact False.elim (hw (ReducedMonomial.ext hL))
  | cons p ps =>
    obtain ⟨hr1, hrs, hsm⟩ := w.bounds_mem p (by simp [hL])
    have hpf := w.pairwise_fst; have hps := w.pairwise_snd
    rw [hL, List.pairwise_cons] at hpf hps
    exact ⟨p.1, p.2, hr1, hrs, hsm, ⟨ps, fun q hq ↦ w.bounds_mem q (by simp [hL, hq]),
      List.isChain_iff_pairwise.mpr (List.pairwise_map.mpr hpf.2),
      List.isChain_iff_pairwise.mpr (List.pairwise_map.mpr hps.2)⟩,
      fun q hq ↦ ⟨hpf.1 q hq, hps.1 q hq⟩, ReducedMonomial.ext hL⟩

end Combinatorics

section EvaluationAndFactorization

variable {m : ℕ}

/-- Evaluates `w = U_{r_1, s_1} ⋯ U_{r_p, s_p}` on `u : ℕ → A` in a monoid `A`. -/
def eval {A : Type*} [Monoid A] (w : ReducedMonomial m) (u : ℕ → A) : A :=
  (w.intervals.map fun p ↦ intervalU u p.1 p.2).prod

theorem eval_def {A : Type*} [Monoid A] (w : ReducedMonomial m) (u : ℕ → A) :
    w.eval u = (w.intervals.map fun p ↦ intervalU u p.1 p.2).prod := rfl

@[simp, grind =]
theorem eval_one {A : Type*} [Monoid A] (u : ℕ → A) : (one : ReducedMonomial m).eval u = 1 := rfl

@[simp, grind =]
theorem eval_singleInterval {A : Type*} [Monoid A] (r s : ℕ)
    (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) (u : ℕ → A) :
    (singleInterval r s hr1 hrs hsm : ReducedMonomial m).eval u = intervalU u r s := by
  simp [eval_def]

@[simp, grind =]
theorem eval_cons {A : Type*} [Monoid A] (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m)
    (w : ReducedMonomial m) (hlt : ∀ p ∈ w.intervals, p.1 < r ∧ p.2 < s) (u : ℕ → A) :
    (cons r s hr1 hrs hsm w hlt).eval u = intervalU u r s * w.eval u := by simp [eval_def]

/-- Functoriality of `ReducedMonomial.eval` along any monoid homomorphism `f : A → B`. -/
theorem map_eval {A B F : Type*} [Monoid A] [Monoid B] [FunLike F A B] [MonoidHomClass F A B]
    (f : F) (w : ReducedMonomial m) (u : ℕ → A) : f (w.eval u) = w.eval (f ∘ u) := by
  rw [eval_def, eval_def, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ ↦ map_intervalU f u p.1 p.2)

theorem eval_congr {A : Type*} [Monoid A] (w : ReducedMonomial m) {u v : ℕ → A}
    (h : ∀ j, 1 ≤ j → j ≤ m → u j = v j) : w.eval u = w.eval v :=
  congrArg List.prod <| List.map_congr_left fun p hp ↦ by
    obtain ⟨hr1, _, hsm⟩ := w.bounds_mem p hp
    exact intervalU_congr fun j hrj hjs ↦ h j (le_trans hr1 hrj) (le_trans hjs hsm)

/-- Canonical realization of `w : ReducedMonomial m` in `TemperleyLieb R δ (m + 1)`. -/
def toTL {R : Type*} [CommSemiring R] (w : ReducedMonomial m) (δ : R) :
    TemperleyLieb R δ (m + 1) := w.eval (tlGenSeq δ m)

theorem toTL_def {R : Type*} [CommSemiring R] (w : ReducedMonomial m) (δ : R) :
    w.toTL δ = w.eval (tlGenSeq δ m) := rfl

@[simp, grind =]
theorem toTL_one {R : Type*} [CommSemiring R] (δ : R) :
    (one : ReducedMonomial m).toTL δ = 1 := rfl

@[simp, grind =]
theorem toTL_singleInterval {R : Type*} [CommSemiring R]
    (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) (δ : R) :
    (singleInterval r s hr1 hrs hsm : ReducedMonomial m).toTL δ = tlInterval δ m r s :=
  eval_singleInterval r s hr1 hrs hsm (tlGenSeq δ m)

@[simp, grind =]
theorem toTL_cons {R : Type*} [CommSemiring R]
    (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m)
    (w : ReducedMonomial m) (hlt : ∀ p ∈ w.intervals, p.1 < r ∧ p.2 < s) (δ : R) :
    (cons r s hr1 hrs hsm w hlt).toTL δ = tlInterval δ m r s * w.toTL δ :=
  eval_cons r s hr1 hrs hsm w hlt (tlGenSeq δ m)

/-- Homomorphic image of `w.toTL δ` equals `w.eval u` when `u j = f (e δ ⟨j - 1, _⟩)`. -/
theorem map_toTL_eq_eval {R A F : Type*} [CommSemiring R] [Monoid A] {δ : R}
    [FunLike F (TemperleyLieb R δ (m + 1)) A] [MonoidHomClass F (TemperleyLieb R δ (m + 1)) A]
    (f : F) (w : ReducedMonomial m) {u : ℕ → A}
    (hu : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m), f (e (n := m + 1) δ ⟨j - 1, by omega⟩) = u j) :
    f (w.toTL δ) = w.eval u := by
  rw [toTL_def, map_eval]
  exact eval_congr w fun j hj1 hjm ↦ by simp [tlGenSeq_of_bounds δ hj1 hjm, hu j hj1 hjm]

/-- Augmentation of `w.toTL δ` in `TemperleyLieb R δ (m + 1)`: `1` on `.one` and `0` otherwise. -/
@[simp, grind =]
theorem aug_toTL {R : Type*} [CommSemiring R] (w : ReducedMonomial m) (δ : R) :
    aug (w.toTL δ) = if w = one then 1 else 0 := by
  by_cases hw : w = one
  · subst hw; simp
  · obtain ⟨r, s, _, hrs, _, w', hlt, rfl⟩ := exists_eq_cons_of_ne_one hw
    simp [hw, aug_tlInterval_of_le δ m hrs]

/-- First interval `(r_1, s_1)` of `w` (defaulting to `(0, 0)` when `w = .one`). -/
def headInterval (w : ReducedMonomial m) : ℕ × ℕ := w.intervals.headD (0, 0)

@[simp, grind =]
theorem headInterval_singleInterval (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) :
    (singleInterval r s hr1 hrs hsm : ReducedMonomial m).headInterval = (r, s) := rfl

@[simp, grind =]
theorem headInterval_cons (r s : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m)
    (w : ReducedMonomial m) (hlt : ∀ p ∈ w.intervals, p.1 < r ∧ p.2 < s) :
    (cons r s hr1 hrs hsm w hlt).headInterval = (r, s) := rfl

theorem bounds_headInterval {w : ReducedMonomial m} (hw : w ≠ one) :
    1 ≤ w.headInterval.1 ∧ w.headInterval.1 ≤ w.headInterval.2 ∧ w.headInterval.2 ≤ m := by
  obtain ⟨r, s, hr1, hrs, hsm, w', hlt, rfl⟩ := exists_eq_cons_of_ne_one hw
  exact ⟨hr1, hrs, hsm⟩

/-- If `w ≠ .one` has head left endpoint `r_1 = 1`, then `w = singleInterval 1 w.headInterval.2`. -/
theorem eq_singleInterval_one_of_headInterval_fst_eq_one {w : ReducedMonomial m}
    (hw : w ≠ one) (hr1 : w.headInterval.1 = 1) :
    w = singleInterval 1 w.headInterval.2 le_rfl
      (hr1 ▸ (bounds_headInterval hw).2.1) (bounds_headInterval hw).2.2 := by
  obtain ⟨r, s, _, hrs, hsm, w', hlt, rfl⟩ := exists_eq_cons_of_ne_one hw
  simp only [headInterval_cons] at hr1 ⊢; subst hr1; apply ReducedMonomial.ext
  cases hL : w'.intervals with
  | nil => simp [hL]
  | cons q qs =>
    have hq1 := (w'.bounds_mem q (by simp [hL])).1
    have hql := (hlt q (by simp [hL])).1; omega

/-- Prefix of all intervals of `w` except the last one. -/
def prefixIntervals (w : ReducedMonomial m) : List (ℕ × ℕ) := w.intervals.dropLast

/-- Last interval `(r_p, s_p)` of `w` (defaulting to `(0, 0)` when `w = .one`). -/
def lastInterval (w : ReducedMonomial m) : ℕ × ℕ := w.intervals.getLastD (0, 0)

/-- Intervals of `w` preceding the penultimate interval. -/
def prePenultIntervals (w : ReducedMonomial m) : List (ℕ × ℕ) := w.prefixIntervals.dropLast

/-- Penultimate interval `(r_{p-1}, s_{p-1})` of `w` (defaulting to `(0, 0)` when `p < 2`). -/
def penultInterval (w : ReducedMonomial m) : ℕ × ℕ := w.prefixIntervals.getLastD (0, 0)

private theorem dropLast_append_getLastD {α : Type*} {L : List α} (hL : L ≠ []) (d : α) :
    L.dropLast ++ [L.getLastD d] = L := by
  cases L with
  | nil => contradiction
  | cons a tl =>
    rw [List.getLastD_cons, ← List.getLast_eq_getLastD hL, List.dropLast_append_getLast]

theorem intervals_eq_prefixIntervals_append_lastInterval {w : ReducedMonomial m} (hw : w ≠ one) :
    w.intervals = w.prefixIntervals ++ [w.lastInterval] :=
  (dropLast_append_getLastD (fun h ↦ hw (ReducedMonomial.ext h)) (0, 0)).symm

theorem bounds_lastInterval {w : ReducedMonomial m} (hw : w ≠ one) :
    1 ≤ w.lastInterval.1 ∧ w.lastInterval.1 ≤ w.lastInterval.2 ∧ w.lastInterval.2 ≤ m :=
  w.bounds_mem w.lastInterval
    (by rw [intervals_eq_prefixIntervals_append_lastInterval hw]; simp)

theorem bounds_and_lt_of_mem_prefixIntervals {w : ReducedMonomial m} (hw : w ≠ one)
    {p : ℕ × ℕ} (hp : p ∈ w.prefixIntervals) :
    2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ m ∧ w.lastInterval.1 < p.1 ∧ w.lastInterval.2 < p.2 := by
  obtain ⟨_, hp12, hpm⟩ := w.bounds_mem p (List.dropLast_subset w.intervals hp)
  have hpf := w.pairwise_fst; have hps := w.pairwise_snd
  rw [intervals_eq_prefixIntervals_append_lastInterval hw, List.pairwise_append] at hpf hps
  have hl1 := (bounds_lastInterval hw).1
  have hlt1 := hpf.2.2 p hp w.lastInterval (by simp)
  exact ⟨by omega, hp12, hpm, hlt1, hps.2.2 p hp w.lastInterval (by simp)⟩

/-- Factoring `w.eval u` into the product over `w.prefixIntervals` times `intervalU u r_p s_p`. -/
theorem eval_eq_prod_prefixIntervals_mul_lastInterval {A : Type*} [Monoid A]
    {w : ReducedMonomial m} (hw : w ≠ one) (u : ℕ → A) :
    w.eval u =
      (w.prefixIntervals.map fun p ↦ intervalU u p.1 p.2).prod *
        intervalU u w.lastInterval.1 w.lastInterval.2 := by
  rw [eval_def, intervals_eq_prefixIntervals_append_lastInterval hw, List.map_append,
    List.prod_append]; simp

theorem eval_mul_right_id {A : Type*} [Monoid A] {w : ReducedMonomial m} (hw : w ≠ one)
    (u : ℕ → A) {e₀ : A} (he₀ : ∀ j, 1 ≤ j → j ≤ m → u j * e₀ = u j) :
    w.eval u * e₀ = w.eval u := by
  obtain ⟨hl1, hl12, hlm⟩ := bounds_lastInterval hw
  rw [eval_eq_prod_prefixIntervals_mul_lastInterval hw u, mul_assoc,
    intervalU_mul_right_id u hl12 (he₀ w.lastInterval.2 (le_trans hl1 hl12) hlm)]

theorem left_id_mul_eval {A : Type*} [Monoid A] {w : ReducedMonomial m} (hw : w ≠ one)
    (u : ℕ → A) {e₀ : A} (he₀ : ∀ j, 1 ≤ j → j ≤ m → e₀ * u j = u j) :
    e₀ * w.eval u = w.eval u := by
  obtain ⟨r, s, hr1, hrs, hsm, w', hlt, rfl⟩ := exists_eq_cons_of_ne_one hw
  rw [eval_cons, ← mul_assoc, left_id_mul_intervalU u hrs (he₀ r hr1 (le_trans hrs hsm))]

private theorem prefixIntervals_ne_nil_of_lastInterval_eq {w : ReducedMonomial m} {r s : ℕ}
    (hw : w ≠ one) (hlast : w.lastInterval = (r, s))
    (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) (hne : w ≠ singleInterval r s hr1 hrs hsm) :
    w.prefixIntervals ≠ [] := fun hnil ↦ hne <| ReducedMonomial.ext <| by
  rw [intervals_eq_prefixIntervals_append_lastInterval hw, hnil, hlast]; rfl

/-- If `w ≠ .one` has last interval `(r, k)` and `w ≠ singleInterval r k`, then
`k + 1 ≤ w.penultInterval.2`. -/
theorem add_one_le_penultInterval_snd {w : ReducedMonomial m} {r k : ℕ}
    (hw : w ≠ one) (hlast : w.lastInterval = (r, k))
    (hr1 : 1 ≤ r) (hrs : r ≤ k) (hsm : k ≤ m) (hne : w ≠ singleInterval r k hr1 hrs hsm) :
    k + 1 ≤ w.penultInterval.2 := by
  have hpref := prefixIntervals_ne_nil_of_lastInterval_eq hw hlast hr1 hrs hsm hne
  have hmem : w.penultInterval ∈ w.prefixIntervals := by
    have h := (dropLast_append_getLastD hpref (0, 0)).symm
    change w.prefixIntervals.getLastD (0, 0) ∈ w.prefixIntervals; rw [h]; simp
  have hlt := (bounds_and_lt_of_mem_prefixIntervals hw hmem).2.2.2.2
  rw [hlast] at hlt; omega

/-- Right-end factorization of `w.eval u` when `w ≠ .one`, `w.lastInterval = (1, k)`,
`w ≠ singleInterval 1 k`, and `w.penultInterval.2 ≤ k + 1`, isolating `u (k + 1) * intervalU u 1 k`
on the right. -/
theorem eval_eq_mul_gen_add_one_mul_intervalU {A : Type*} [Monoid A]
    {w : ReducedMonomial m} {k : ℕ} (hw : w ≠ one) (hlast : w.lastInterval = (1, k))
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hne : w ≠ singleInterval 1 k le_rfl hk1 hkm)
    (hle : w.penultInterval.2 ≤ k + 1) (u : ℕ → A) :
    w.eval u =
      ((w.prePenultIntervals.map fun p ↦ intervalU u p.1 p.2).prod *
        (if w.penultInterval.1 ≤ k then intervalU u w.penultInterval.1 k else 1)) *
        u (k + 1) * intervalU u 1 k := by
  have hpref := prefixIntervals_ne_nil_of_lastInterval_eq hw hlast le_rfl hk1 hkm hne
  have hge := add_one_le_penultInterval_snd hw hlast le_rfl hk1 hkm hne
  have hsnd : w.penultInterval.2 = k + 1 := by omega
  have hdecomp : w.prefixIntervals = w.prePenultIntervals ++ [w.penultInterval] :=
    (dropLast_append_getLastD hpref (0, 0)).symm
  have hmem : w.penultInterval ∈ w.prefixIntervals := by rw [hdecomp]; simp
  have hpen_le : w.penultInterval.1 ≤ k + 1 :=
    hsnd ▸ (bounds_and_lt_of_mem_prefixIntervals hw hmem).2.1
  rw [eval_eq_prod_prefixIntervals_mul_lastInterval hw u, hlast, hdecomp, List.map_append,
    List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hsnd,
    intervalU_succ_right u hpen_le, mul_assoc]

end EvaluationAndFactorization

end ReducedMonomial

/-! ### 3. Word-length reduction and spanning of `TemperleyLieb R δ (m + 1)` -/

section Spanning

variable {R : Type*} [CommSemiring R]

private def IsGenWordLe (δ : R) (m L : ℕ) (x : TemperleyLieb R δ (m + 1)) : Prop :=
  ∃ l : List (Fin m), x = (l.map (e (n := m + 1) δ)).prod ∧ l.length ≤ L

private theorem isGenWordLe_one (δ : R) (m : ℕ) : IsGenWordLe δ m 0 1 := ⟨[], by simp, le_rfl⟩

private theorem isGenWordLe_tlGenSeq (δ : R) {m : ℕ} (a : ℕ) (ha1 : 1 ≤ a) (ham : a ≤ m) :
    IsGenWordLe δ m 1 (tlGenSeq δ m a) :=
  ⟨[⟨a - 1, by omega⟩], by simp [tlGenSeq_of_bounds δ ha1 ham], le_rfl⟩

private theorem IsGenWordLe.mul {δ : R} {m L₁ L₂ : ℕ} {x y : TemperleyLieb R δ (m + 1)}
    (hx : IsGenWordLe δ m L₁ x) (hy : IsGenWordLe δ m L₂ y) :
    IsGenWordLe δ m (L₁ + L₂) (x * y) := by
  obtain ⟨l₁, rfl, h₁⟩ := hx; obtain ⟨l₂, rfl, h₂⟩ := hy
  exact ⟨l₁ ++ l₂, by simp, by rw [List.length_append]; omega⟩

private theorem isGenWordLe_tlInterval (δ : R) {m : ℕ} (r s : ℕ)
    (h : r ≤ s → 1 ≤ r ∧ s ≤ m) : IsGenWordLe δ m (s + 1 - r) (tlInterval δ m r s) := by
  by_cases hrs : r ≤ s
  · obtain ⟨hr1, hsm⟩ := h hrs; clear h
    induction s, hrs using Nat.le_induction with
    | base =>
      rw [show r + 1 - r = 1 by omega, tlInterval_def, intervalU_self]
      exact isGenWordLe_tlGenSeq δ r hr1 hsm
    | succ t hrt ih =>
      rw [tlInterval_def, intervalU_succ_right_of_le _ hrt, ← tlInterval_def]
      obtain ⟨l, hl, hlen⟩ :=
        (ih (by omega)).mul (isGenWordLe_tlGenSeq δ (t + 1) (by omega) hsm)
      exact ⟨l, hl, by omega⟩
  · rw [tlInterval_def, intervalU_of_gt _ (by omega), show s + 1 - r = 0 by omega]
    exact isGenWordLe_one δ m

private theorem isGenWordLe_toTL (δ : R) {m : ℕ} (w : ReducedMonomial m) :
    IsGenWordLe δ m w.wordLength (w.toTL δ) := by
  induction hlen : w.intervals.length generalizing w with
  | zero =>
    obtain rfl : w = .one := ReducedMonomial.ext (List.length_eq_zero_iff.mp hlen)
    exact isGenWordLe_one δ m
  | succ d ih =>
    obtain ⟨r, s, hr1, hrs, hsm, w', hlt, rfl⟩ :=
      ReducedMonomial.exists_eq_cons_of_ne_one (w := w) fun h ↦ by simp [h] at hlen
    simp only [ReducedMonomial.intervals_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [ReducedMonomial.toTL_cons, ReducedMonomial.wordLength_cons]
    exact (isGenWordLe_tlInterval δ r s fun _ ↦ ⟨hr1, hsm⟩).mul (ih w' hlen)

private theorem tlInterval_mul_same_left (δ : R) (m : ℕ) {a s₁ s₂ : ℕ}
    (ha1 : 1 ≤ a) (hs₂ : a ≤ s₂) (hs₁ : s₂ < s₁) (hs₁m : s₁ ≤ m) :
    tlInterval δ m a s₁ * tlInterval δ m a s₂ =
      tlGenSeq δ m a * tlInterval δ m (a + 2) s₁ * tlInterval δ m (a + 1) s₂ := by
  have h1 : tlInterval δ m a s₁ =
      tlGenSeq δ m a * tlGenSeq δ m (a + 1) * tlInterval δ m (a + 2) s₁ := by
    rw [tlInterval_def, intervalU_cons _ (by omega), intervalU_cons _ (by omega), ← tlInterval_def,
      mul_assoc]
  have h2 : tlInterval δ m a s₂ = tlGenSeq δ m a * tlInterval δ m (a + 1) s₂ := intervalU_cons _ hs₂
  have hcomm : Commute (tlInterval δ m (a + 2) s₁) (tlGenSeq δ m a) :=
    commute_intervalU_left fun j hj₁ hj₂ ↦
      commute_tlGenSeq δ m j a (by omega) (le_trans hj₂ hs₁m) ha1 (by omega) (Or.inr (by omega))
  have hadj := tlGenSeq_mul_adj δ m a (a + 1) ha1 (by omega) (by omega) (by omega) (Or.inl rfl)
  calc
    tlInterval δ m a s₁ * tlInterval δ m a s₂
      = (tlGenSeq δ m a * tlGenSeq δ m (a + 1)) *
          (tlInterval δ m (a + 2) s₁ * tlGenSeq δ m a) * tlInterval δ m (a + 1) s₂ := by
        rw [h1, h2]; simp only [mul_assoc]
    _ = tlGenSeq δ m a * tlInterval δ m (a + 2) s₁ * tlInterval δ m (a + 1) s₂ := by
        rw [hcomm.eq]; simp only [← mul_assoc]; rw [hadj]

private theorem tlGenSeq_mul_tlInterval_interior (δ : R) (m : ℕ) {r s a : ℕ}
    (hr1 : 1 ≤ r) (hra : r < a) (has : a ≤ s) (hsm : s ≤ m) :
    tlGenSeq δ m a * tlInterval δ m r s =
      tlInterval δ m r (a - 2) * tlGenSeq δ m a * tlInterval δ m (a + 1) s := by
  have hadj := tlGenSeq_mul_adj δ m a (a - 1) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega))
  rcases eq_or_lt_of_le (show r + 1 ≤ a by omega) with rfl | hlt
  · have hsplit : tlInterval δ m r s =
        tlGenSeq δ m r * tlGenSeq δ m (r + 1) * tlInterval δ m (r + 2) s := by
      rw [tlInterval_def, intervalU_cons _ (by omega), intervalU_cons _ has, ← tlInterval_def,
        mul_assoc]
    have hzero : tlInterval δ m r (r - 1) = 1 := intervalU_of_gt _ (by omega)
    rw [show r + 1 - 2 = r - 1 by omega, hzero, one_mul, hsplit, ← mul_assoc, ← mul_assoc]
    rw [show r + 1 - 1 = r by omega] at hadj; rw [hadj]
  · have htail : tlInterval δ m (a - 1) s =
        tlGenSeq δ m (a - 1) * tlGenSeq δ m a * tlInterval δ m (a + 1) s := by
      rw [tlInterval_def, intervalU_cons _ (by omega), show a - 1 + 1 = a by omega,
        intervalU_cons _ has, ← tlInterval_def, mul_assoc]
    have hsplit : tlInterval δ m r s =
        tlInterval δ m r (a - 2) * tlGenSeq δ m (a - 1) *
          tlGenSeq δ m a * tlInterval δ m (a + 1) s := by
      rw [tlInterval_def, intervalU_split _ (r := r) (t := a - 2) (by omega) (by omega),
        show a - 2 + 1 = a - 1 by omega, ← tlInterval_def, ← tlInterval_def, htail]
      simp only [mul_assoc]
    have hcomm : Commute (tlGenSeq δ m a) (tlInterval δ m r (a - 2)) :=
      commute_intervalU_right fun j hj₁ hj₂ ↦
        commute_tlGenSeq δ m a j (by omega) (by omega) (le_trans hr1 hj₁) (by omega)
          (Or.inr (by omega))
    calc
      tlGenSeq δ m a * tlInterval δ m r s
        = (tlGenSeq δ m a * tlInterval δ m r (a - 2)) *
            tlGenSeq δ m (a - 1) * tlGenSeq δ m a * tlInterval δ m (a + 1) s := by
          rw [hsplit]; simp only [mul_assoc]
      _ = tlInterval δ m r (a - 2) * tlGenSeq δ m a * tlInterval δ m (a + 1) s := by
          rw [hcomm.eq, mul_assoc (tlInterval δ m r (a - 2)),
            mul_assoc (tlInterval δ m r (a - 2)) (_ * _), hadj]

private theorem tlGenSeq_mul_toTL_step (δ : R) {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (w : ReducedMonomial m) :
    (∃ (r : R) (y : TemperleyLieb R δ (m + 1)),
      tlGenSeq δ m a * w.toTL δ = r • y ∧ IsGenWordLe δ m w.wordLength y) ∨
    (∃ w' : ReducedMonomial m,
      tlGenSeq δ m a * w.toTL δ = w'.toTL δ ∧ w'.wordLength = w.wordLength + 1 ∧
      (∀ p ∈ w'.intervals, (p.1 = a ∨ ∃ q ∈ w.intervals, p.1 = q.1) ∧
        (p.2 = a ∨ ∃ q ∈ w.intervals, p.2 = q.2))) := by
  induction hlen : w.intervals.length generalizing w with
  | zero =>
    obtain rfl : w = .one := ReducedMonomial.ext (List.length_eq_zero_iff.mp hlen)
    right; refine ⟨ReducedMonomial.singleInterval a a ha1 le_rfl ham, ?_, by simp, fun p hp ↦ ?_⟩
    · rw [ReducedMonomial.toTL_singleInterval, tlInterval_def, intervalU_self,
        ReducedMonomial.toTL_one, mul_one]
    · simp only [ReducedMonomial.intervals_singleInterval, List.mem_singleton] at hp
      subst hp; exact ⟨Or.inl rfl, Or.inl rfl⟩
  | succ d ih =>
    obtain ⟨r₁, s₁, hr₁, hrs₁, hs₁m, w₁, hlt₁, rfl⟩ :=
      ReducedMonomial.exists_eq_cons_of_ne_one (w := w) fun h ↦ by simp [h] at hlen
    simp only [ReducedMonomial.intervals_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen
    rcases (by omega :
        a + 2 ≤ r₁ ∨ a + 1 = r₁ ∨ a = r₁ ∨ (r₁ < a ∧ a ≤ s₁) ∨ s₁ < a) with
      hcase1 | hcase2 | rfl | ⟨hra, has⟩ | hcase5
    · have hcomm : Commute (tlGenSeq δ m a) (tlInterval δ m r₁ s₁) :=
        commute_intervalU_right fun j hj₁ hj₂ ↦
          commute_tlGenSeq δ m a j ha1 ham (le_trans hr₁ hj₁) (le_trans hj₂ hs₁m)
            (Or.inl (by omega))
      have hmul : tlGenSeq δ m a * (ReducedMonomial.cons r₁ s₁ hr₁ hrs₁ hs₁m w₁ hlt₁).toTL δ =
          tlInterval δ m r₁ s₁ * (tlGenSeq δ m a * w₁.toTL δ) := by
        rw [ReducedMonomial.toTL_cons, ← mul_assoc, hcomm.eq, mul_assoc]
      rcases ih w₁ hlen with ⟨c, y, hy_eq, hy_len⟩ | ⟨w₁', hw₁'_eq, hw₁'_len, hw₁'_end⟩
      · left; refine ⟨c, tlInterval δ m r₁ s₁ * y, by rw [hmul, hy_eq, mul_smul_comm], ?_⟩
        rw [ReducedMonomial.wordLength_cons]
        exact (isGenWordLe_tlInterval δ r₁ s₁ fun _ ↦ ⟨hr₁, hs₁m⟩).mul hy_len
      · right
        have hlt' : ∀ p ∈ w₁'.intervals, p.1 < r₁ ∧ p.2 < s₁ := fun p hp ↦ by
          obtain ⟨hfst, hsnd⟩ := hw₁'_end p hp
          exact ⟨hfst.elim (by omega) fun ⟨q, hq, hqe⟩ ↦ hqe ▸ (hlt₁ q hq).1,
            hsnd.elim (by omega) fun ⟨q, hq, hqe⟩ ↦ hqe ▸ (hlt₁ q hq).2⟩
        refine ⟨ReducedMonomial.cons r₁ s₁ hr₁ hrs₁ hs₁m w₁' hlt',
          by rw [hmul, hw₁'_eq, ReducedMonomial.toTL_cons],
          by rw [ReducedMonomial.wordLength_cons, ReducedMonomial.wordLength_cons, hw₁'_len]; omega,
          fun p hp ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Or.inr ⟨(r₁, s₁), List.mem_cons_self, rfl⟩,
            Or.inr ⟨(r₁, s₁), List.mem_cons_self, rfl⟩⟩
        · obtain ⟨hfst, hsnd⟩ := hw₁'_end p hp'
          exact ⟨hfst.imp id fun ⟨q, hq, hqe⟩ ↦ ⟨q, List.mem_cons_of_mem _ hq, hqe⟩,
            hsnd.imp id fun ⟨q, hq, hqe⟩ ↦ ⟨q, List.mem_cons_of_mem _ hq, hqe⟩⟩
    · by_cases hall : ∀ q ∈ w₁.intervals, q.1 < a
      · right
        refine ⟨ReducedMonomial.cons a s₁ ha1 (by omega) hs₁m w₁
          (fun q hq ↦ ⟨hall q hq, (hlt₁ q hq).2⟩), ?_,
          by rw [ReducedMonomial.wordLength_cons, ReducedMonomial.wordLength_cons]; omega,
          fun p hp ↦ ?_⟩
        · rw [ReducedMonomial.toTL_cons, ReducedMonomial.toTL_cons, ← mul_assoc, ← hcase2,
            tlInterval_def, ← intervalU_cons _ (by omega), ← tlInterval_def]
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨Or.inl rfl, Or.inr ⟨(r₁, s₁), List.mem_cons_self, rfl⟩⟩
          · exact ⟨Or.inr ⟨p, List.mem_cons_of_mem _ hp', rfl⟩,
              Or.inr ⟨p, List.mem_cons_of_mem _ hp', rfl⟩⟩
      · left; push Not at hall; obtain ⟨q₀, hq₀, haq₀⟩ := hall
        obtain ⟨r₂, s₂, hr₂, hrs₂, hs₂m, w₂, hlt₂, rfl⟩ :=
          ReducedMonomial.exists_eq_cons_of_ne_one (w := w₁) fun h ↦ by simp [h] at hq₀
        have hr₂_lt_r₁ := (hlt₁ (r₂, s₂) List.mem_cons_self).1
        have hs₂_lt_s₁ := (hlt₁ (r₂, s₂) List.mem_cons_self).2
        have hq₀_le : q₀.1 ≤ r₂ :=
          (List.mem_cons.mp hq₀).elim (fun h ↦ by simp [h]) fun hq₀' ↦ le_of_lt (hlt₂ q₀ hq₀').1
        have hr₂_eq : r₂ = a := by omega
        refine ⟨1, tlGenSeq δ m a * tlInterval δ m (a + 2) s₁ *
          tlInterval δ m (a + 1) s₂ * w₂.toTL δ, ?_, ?_⟩
        · rw [one_smul, ReducedMonomial.toTL_cons, ReducedMonomial.toTL_cons, ← mul_assoc,
            ← hcase2, tlInterval_def, ← intervalU_cons _ (by omega), ← tlInterval_def, hr₂_eq,
            ← mul_assoc, tlInterval_mul_same_left δ m ha1 (hr₂_eq ▸ hrs₂) hs₂_lt_s₁ hs₁m]
        · obtain ⟨l, hl, hll⟩ := (((isGenWordLe_tlGenSeq δ a ha1 ham).mul
            (isGenWordLe_tlInterval δ (a + 2) s₁ fun _ ↦ ⟨by omega, hs₁m⟩)).mul
            (isGenWordLe_tlInterval δ (a + 1) s₂ fun _ ↦ ⟨by omega, hs₂m⟩)).mul
            (isGenWordLe_toTL δ w₂)
          exact ⟨l, hl, by
            rw [ReducedMonomial.wordLength_cons, ReducedMonomial.wordLength_cons]; omega⟩
    · left
      set w₀ := ReducedMonomial.cons a s₁ hr₁ hrs₁ hs₁m w₁ hlt₁
      refine ⟨δ, w₀.toTL δ, ?_, isGenWordLe_toTL δ w₀⟩
      rw [ReducedMonomial.toTL_cons, tlInterval_def, intervalU_cons _ hrs₁, ← tlInterval_def,
        ← mul_assoc, ← mul_assoc, tlGenSeq_mul_self δ m a ha1 ham, smul_mul_assoc, smul_mul_assoc]
    · left
      refine ⟨1, tlInterval δ m r₁ (a - 2) * tlGenSeq δ m a *
        tlInterval δ m (a + 1) s₁ * w₁.toTL δ, ?_, ?_⟩
      · rw [one_smul, ReducedMonomial.toTL_cons, ← mul_assoc,
          tlGenSeq_mul_tlInterval_interior δ m hr₁ hra has hs₁m]
      · obtain ⟨l, hl, hll⟩ := (((isGenWordLe_tlInterval δ r₁ (a - 2) fun _ ↦
            ⟨hr₁, by omega⟩).mul (isGenWordLe_tlGenSeq δ a ha1 ham)).mul
          (isGenWordLe_tlInterval δ (a + 1) s₁ fun _ ↦ ⟨by omega, hs₁m⟩)).mul
          (isGenWordLe_toTL δ w₁)
        exact ⟨l, hl, by rw [ReducedMonomial.wordLength_cons]; omega⟩
    · right
      set w₀ := ReducedMonomial.cons r₁ s₁ hr₁ hrs₁ hs₁m w₁ hlt₁
      have hlt_a : ∀ p ∈ w₀.intervals, p.1 < a ∧ p.2 < a := fun p hp ↦
        (List.mem_cons.mp hp).elim (fun h ↦ by subst h; exact ⟨by omega, hcase5⟩) fun hp' ↦ by
          have hp1 := hlt₁ p hp'; exact ⟨by omega, by omega⟩
      refine ⟨ReducedMonomial.cons a a ha1 le_rfl ham w₀ hlt_a,
        ((ReducedMonomial.toTL_cons a a ha1 le_rfl ham w₀ hlt_a δ).trans
          (by rw [tlInterval_def, intervalU_self])).symm,
        by rw [ReducedMonomial.wordLength_cons, show a + 1 - a = 1 by omega]; omega, fun p hp ↦
          (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ⟨Or.inl rfl, Or.inl rfl⟩)
            fun hp' ↦ ⟨Or.inr ⟨p, hp', rfl⟩, Or.inr ⟨p, hp', rfl⟩⟩⟩

/-- Every generator word `(l.map (e δ)).prod` in `TemperleyLieb R δ (m + 1)` reduces to
`r • w.toTL δ` for some `r : R` and `w : ReducedMonomial m` with `w.wordLength ≤ l.length`. -/
theorem exists_smul_toTL_eq_list_prod (δ : R) {m : ℕ} (l : List (Fin m)) :
    ∃ (r : R) (w : ReducedMonomial m),
      (l.map (e (n := m + 1) δ)).prod = r • w.toTL δ ∧ w.wordLength ≤ l.length := by
  suffices ∀ L (l : List (Fin m)), l.length ≤ L →
      ∃ (r : R) (w : ReducedMonomial m),
        (l.map (e (n := m + 1) δ)).prod = r • w.toTL δ ∧ w.wordLength ≤ l.length from
    this l.length l le_rfl
  intro L; induction L with
  | zero =>
    intro l hl; obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    exact ⟨1, .one, by simp, le_rfl⟩
  | succ L ih =>
    intro l hl; cases l with
    | nil => exact ⟨1, .one, by simp, le_rfl⟩
    | cons i tl =>
      simp only [List.length_cons] at hl
      obtain ⟨r₀, w₀, hw₀_eq, hw₀_len⟩ := ih tl (by omega)
      have hi_seq : e (n := m + 1) δ i = tlGenSeq δ m (i.val + 1) := by
        rw [tlGenSeq_of_bounds δ (by omega) (by omega)]; simp
      rcases tlGenSeq_mul_toTL_step δ (a := i.val + 1) (by omega) (by omega) w₀ with
        ⟨r₁, _, hy_eq, l₁, rfl, hl₁_len⟩ | ⟨w', hw'_eq, hw'_len, _⟩
      · obtain ⟨r₂, w, hw_eq, hw_len⟩ := ih l₁ (by omega)
        refine ⟨r₀ * r₁ * r₂, w, ?_, by simp; omega⟩
        rw [List.map_cons, List.prod_cons, hw₀_eq, mul_smul_comm, hi_seq, hy_eq, hw_eq,
          smul_smul, smul_smul, mul_assoc]
      · refine ⟨r₀, w', ?_, by simp [hw'_len]; omega⟩
        rw [List.map_cons, List.prod_cons, hw₀_eq, mul_smul_comm, hi_seq, hw'_eq]

/-- Standard reduced monomials `{w.toTL δ | w : ReducedMonomial m}` span
`TemperleyLieb R δ (m + 1)` over any commutative semiring `R`. -/
theorem span_range_toTL (δ : R) (m : ℕ) :
    Submodule.span R (Set.range fun w : ReducedMonomial m ↦ w.toTL δ) = ⊤ := by
  let W := Submodule.span R (Set.range fun l : List (Fin m) ↦ (l.map (e (n := m + 1) δ)).prod)
  have hW_le : W ≤ Submodule.span R (Set.range fun w : ReducedMonomial m ↦ w.toTL δ) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨l, rfl⟩; dsimp only
    obtain ⟨r, w, hw_eq, _⟩ := exists_smul_toTL_eq_list_prod δ l
    rw [hw_eq]; exact Submodule.smul_mem _ r (Submodule.subset_span ⟨w, rfl⟩)
  refine top_unique fun x _ ↦ hW_le ?_
  have hmul : ∀ u ∈ W, ∀ y : TemperleyLieb R δ (m + 1), u * y ∈ W := fun u hu y ↦ by
    induction y using TemperleyLieb.induction generalizing u with
    | e i =>
      refine Submodule.span_induction (fun _ hs ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by simpa [add_mul] using W.add_mem ha hb)
        (fun r a _ ha ↦ by simpa [smul_mul_assoc] using W.smul_mem r ha) hu
      obtain ⟨l, rfl⟩ := hs
      let i' : Fin m := ⟨i.val, i.isLt⟩
      have hconcat : (l.map (e (n := m + 1) δ)).prod * e (n := m + 1) δ i' =
          ((l ++ [i']).map (e (n := m + 1) δ)).prod := by simp
      change (l.map (e (n := m + 1) δ)).prod * e (n := m + 1) δ i' ∈ W
      rw [hconcat]; exact Submodule.subset_span ⟨l ++ [i'], rfl⟩
    | algebraMap r =>
      have hr : u * algebraMap R (TemperleyLieb R δ (m + 1)) r = r • u := by
        rw [← Algebra.commutes, Algebra.smul_def]
      rw [hr]; exact W.smul_mem r hu
    | add a b ha hb => simpa [mul_add] using W.add_mem (ha u hu) (hb u hu)
    | mul a b ha hb => simpa [mul_assoc] using hb (u * a) (ha u hu)
  simpa using hmul 1 (Submodule.subset_span ⟨[], by simp⟩) x

/-- Every reduced-monomial expansion `x = ∑ w, c w • w.toTL δ` satisfies `c .one = aug x`. -/
theorem coeff_one_eq_aug_of_eq_sum {δ : R} {m : ℕ} {x : TemperleyLieb R δ (m + 1)}
    {c : ReducedMonomial m → R} (hx : x = ∑ w : ReducedMonomial m, c w • w.toTL δ) :
    c .one = aug x := by
  have h := congrArg aug hx
  simp only [map_sum, map_smul, ReducedMonomial.aug_toTL, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h.symm

/-- Every `x : TemperleyLieb R δ (m + 1)` expands as `∑ w : ReducedMonomial m, c w • w.toTL δ`
with `c .one = aug x`. -/
theorem exists_eq_sum_toTL (δ : R) (m : ℕ) (x : TemperleyLieb R δ (m + 1)) :
    ∃ c : ReducedMonomial m → R,
      x = ∑ w : ReducedMonomial m, c w • w.toTL δ ∧ c .one = aug x := by
  have hx : x ∈ Submodule.span R (Set.range fun w : ReducedMonomial m ↦ w.toTL δ) := by
    rw [span_range_toTL]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
  exact ⟨c, hc.symm, coeff_one_eq_aug_of_eq_sum hc.symm⟩

end Spanning

section JonesWenzlSpanning

variable {R : Type*} [CommRing R]

theorem coeff_one_of_jonesWenzl_eq_sum {δ : R} {m : ℕ} {c : ReducedMonomial m → R}
    (hj : jonesWenzl δ (m + 1) = ∑ w : ReducedMonomial m, c w • w.toTL δ) : c .one = 1 :=
  (coeff_one_eq_aug_of_eq_sum hj).trans (aug_jonesWenzl (m + 1))

/-- Unconditional existence of a reduced-monomial expansion of `jonesWenzl δ (m + 1)` with
`c .one = 1`. -/
theorem exists_jonesWenzl_eq_sum_toTL (δ : R) (m : ℕ) :
    ∃ c : ReducedMonomial m → R,
      jonesWenzl δ (m + 1) = ∑ w : ReducedMonomial m, c w • w.toTL δ ∧ c .one = 1 := by
  obtain ⟨c, hc, hc1⟩ := exists_eq_sum_toTL δ m (jonesWenzl δ (m + 1))
  exact ⟨c, hc, hc1.trans (aug_jonesWenzl (m + 1))⟩

/-- Canonical chosen reduced-monomial coefficient function for `jonesWenzl δ (m + 1)`. -/
noncomputable def jonesWenzlCoeff (δ : R) (m : ℕ) : ReducedMonomial m → R :=
  (exists_jonesWenzl_eq_sum_toTL δ m).choose

/-- Canonical reduced-monomial expansion of `jonesWenzl δ (m + 1)`. -/
theorem sum_jonesWenzlCoeff_smul (δ : R) (m : ℕ) :
    ∑ w : ReducedMonomial m, jonesWenzlCoeff δ m w • w.toTL δ = jonesWenzl δ (m + 1) :=
  (exists_jonesWenzl_eq_sum_toTL δ m).choose_spec.1.symm

/-- The identity reduced monomial `.one` has coefficient `1` in `jonesWenzlCoeff δ m`. -/
@[simp, grind =]
theorem jonesWenzlCoeff_one (δ : R) (m : ℕ) : jonesWenzlCoeff δ m .one = 1 :=
  (exists_jonesWenzl_eq_sum_toTL δ m).choose_spec.2

end JonesWenzlSpanning

/-! ### 4. The `m`-dimensional one-defect representation and single-interval coefficients -/

section OneDefectDef

variable {R : Type*} [CommSemiring R]

/-- Scalar transition weight of the one-defect representation (`δ` on `l = j`, `1` on `|l - j| = 1`,
and `0` on `|l - j| ≥ 2`). -/
def oneDefectWeight (δ : R) {m : ℕ} (j l : Fin m) : R :=
  if l = j then δ else if ((l : ℤ) - (j : ℤ)).natAbs = 1 then 1 else 0

theorem oneDefectWeight_def (δ : R) {m : ℕ} (j l : Fin m) :
    oneDefectWeight δ j l =
      if l = j then δ else if ((l : ℤ) - (j : ℤ)).natAbs = 1 then 1 else 0 := rfl

@[simp, grind =]
theorem oneDefectWeight_self (δ : R) {m : ℕ} (j : Fin m) : oneDefectWeight δ j j = δ := by
  simp [oneDefectWeight_def]

theorem oneDefectWeight_of_adj (δ : R) {m : ℕ} {j l : Fin m}
    (h : (j : ℕ) + 1 = l ∨ (l : ℕ) + 1 = j) : oneDefectWeight δ j l = 1 := by
  have hne : l ≠ j := fun hlj ↦ by subst hlj; omega
  simp [oneDefectWeight_def, hne, show ((l : ℤ) - (j : ℤ)).natAbs = 1 by omega]

theorem oneDefectWeight_of_dist (δ : R) {m : ℕ} {j l : Fin m}
    (h : (j : ℕ) + 2 ≤ l ∨ (l : ℕ) + 2 ≤ j) : oneDefectWeight δ j l = 0 := by
  have hne : l ≠ j := fun hlj ↦ by subst hlj; omega
  simp [oneDefectWeight_def, hne, show ((l : ℤ) - (j : ℤ)).natAbs ≠ 1 by omega]

private def rankOneRow {m : ℕ} (i : Fin m) (v : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun a l ↦ if a = i then v l else 0

private theorem rankOneRow_mul_rankOneRow {m : ℕ} (i k : Fin m) (v w : Fin m → R) :
    rankOneRow i v * rankOneRow k w = v k • rankOneRow i w := by
  ext a l; simp only [rankOneRow, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with ha <;> simp [mul_ite, Finset.mem_univ]

/-- Generator matrix `E_j(δ) ∈ Matrix (Fin m) (Fin m) R` of the one-defect representation. -/
def oneDefectGen (δ : R) {m : ℕ} (j : Fin m) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun a l ↦ if a = j then oneDefectWeight δ j l else 0

theorem oneDefectGen_def (δ : R) {m : ℕ} (j : Fin m) :
    oneDefectGen δ j = Matrix.of fun a l ↦ if a = j then oneDefectWeight δ j l else 0 := rfl

private theorem oneDefectGen_eq_rankOneRow (δ : R) {m : ℕ} (j : Fin m) :
    oneDefectGen δ j = rankOneRow j (oneDefectWeight δ j) := rfl

/-- Quadratic Temperley–Lieb relation `E_j * E_j = δ • E_j`. -/
theorem oneDefectGen_mul_self (δ : R) {m : ℕ} (j : Fin m) :
    oneDefectGen δ j * oneDefectGen δ j = δ • oneDefectGen δ j := by
  rw [oneDefectGen_eq_rankOneRow, rankOneRow_mul_rankOneRow, oneDefectWeight_self]

/-- Adjacent zig-zag relation `E_i * E_j * E_i = E_i` when `|i - j| = 1`. -/
theorem oneDefectGen_mul_adj (δ : R) {m : ℕ} {i j : Fin m}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    oneDefectGen δ i * oneDefectGen δ j * oneDefectGen δ i = oneDefectGen δ i := by
  rw [oneDefectGen_eq_rankOneRow δ i, oneDefectGen_eq_rankOneRow δ j,
    rankOneRow_mul_rankOneRow, smul_mul_assoc, rankOneRow_mul_rankOneRow,
    oneDefectWeight_of_adj δ h, oneDefectWeight_of_adj δ h.symm, one_smul, one_smul]

/-- Distant annihilation `E_i * E_j = 0` when `|i - j| ≥ 2`. -/
theorem oneDefectGen_mul_eq_zero_of_dist (δ : R) {m : ℕ} {i j : Fin m}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : oneDefectGen δ i * oneDefectGen δ j = 0 := by
  rw [oneDefectGen_eq_rankOneRow, oneDefectGen_eq_rankOneRow, rankOneRow_mul_rankOneRow,
    oneDefectWeight_of_dist δ h, zero_smul]

/-- The `m`-dimensional one-defect matrix representation of `TemperleyLieb R δ (m + 1)`. -/
def oneDefectRep (δ : R) (m : ℕ) :
    TemperleyLieb R δ (m + 1) →ₐ[R] Matrix (Fin m) (Fin m) R :=
  lift (n := m + 1) (fun j : Fin m ↦ oneDefectGen δ j)
    (fun j ↦ oneDefectGen_mul_self δ j) (fun h ↦ oneDefectGen_mul_adj δ h)
    fun h ↦ by rw [oneDefectGen_mul_eq_zero_of_dist δ h, oneDefectGen_mul_eq_zero_of_dist δ h.symm]

/-- `oneDefectRep δ m` sends `e δ j` to `oneDefectGen δ j`. -/
@[simp, grind =]
theorem oneDefectRep_e (δ : R) {m : ℕ} (j : Fin m) :
    oneDefectRep δ m (e (n := m + 1) δ j) = oneDefectGen δ j := lift_e (n := m + 1) _ _ _ _ j

/-- Action of `oneDefectRep δ m (e δ j)` on standard basis vector `Pi.single l 1`. -/
theorem oneDefectRep_mulVec_single {m : ℕ} [DecidableEq (Fin m)] (δ : R) (j l : Fin m) :
    Matrix.mulVec (oneDefectRep δ m (e (n := m + 1) δ j)) (Pi.single l 1) =
      oneDefectWeight δ j l • Pi.single j 1 := by
  ext a; simp [oneDefectGen_def, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, eq_comm]

/-- Image of `tlInterval δ m r s` (`1 ≤ r ≤ s ≤ m`) under `oneDefectRep`. -/
theorem oneDefectRep_tlInterval (δ : R) {m r s : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m)
    (a l : Fin m) :
    oneDefectRep δ m (tlInterval δ m r s) a l =
      if a = ⟨r - 1, by omega⟩ then oneDefectWeight δ ⟨s - 1, by omega⟩ l else 0 := by
  suffices oneDefectRep δ m (tlInterval δ m r s) =
      rankOneRow ⟨r - 1, by omega⟩ (oneDefectWeight δ ⟨s - 1, by omega⟩) by
    simpa [rankOneRow] using congrFun₂ this a l
  induction s, hrs using Nat.le_induction with
  | base => rw [tlInterval_self δ hr1 hsm, oneDefectRep_e, oneDefectGen_eq_rankOneRow]
  | succ t hrt ih =>
    rw [tlInterval_def, intervalU_succ_right_of_le _ hrt, ← tlInterval_def, map_mul, ih (by omega),
      tlGenSeq_of_bounds δ (by omega) hsm, oneDefectRep_e, oneDefectGen_eq_rankOneRow,
      rankOneRow_mul_rankOneRow,
      oneDefectWeight_of_adj δ (j := ⟨t - 1, by omega⟩) (l := ⟨t + 1 - 1, by omega⟩)
        (Or.inl (by simp; omega)),
      one_smul]

/-- Every column of `oneDefectRep δ m (w.toTL δ)` (`w ≠ .one`) vanishes outside row
`w.headInterval.1 - 1`. -/
theorem oneDefectRep_toTL_eq_zero_of_row_ne (δ : R) {m : ℕ} {w : ReducedMonomial m}
    (hw : w ≠ .one) {a : Fin m} (ha : a.val ≠ w.headInterval.1 - 1) (l : Fin m) :
    oneDefectRep δ m (w.toTL δ) a l = 0 := by
  obtain ⟨r, s, hr1, hrs, hsm, w', hlt, rfl⟩ := ReducedMonomial.exists_eq_cons_of_ne_one hw
  simp only [ReducedMonomial.headInterval_cons] at ha
  rw [ReducedMonomial.toTL_cons, map_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [oneDefectRep_tlInterval δ hr1 hrs hsm a t]
  simp [show a ≠ ⟨r - 1, by omega⟩ from fun h ↦ ha (congrArg Fin.val h)]

/-- Row `0` of `oneDefectRep δ m (w.toTL δ)` vanishes outside
`{.one} ∪ {singleInterval 1 k | 1 ≤ k ≤ m}`. -/
theorem oneDefectRep_toTL_zero_row_eq_zero (δ : R) {m : ℕ} (hm : 0 < m)
    {w : ReducedMonomial m} (hw : w ≠ .one)
    (hnot : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m),
      w ≠ ReducedMonomial.singleInterval 1 k le_rfl hk1 hkm)
    (l : Fin m) : oneDefectRep δ m (w.toTL δ) ⟨0, hm⟩ l = 0 := by
  refine oneDefectRep_toTL_eq_zero_of_row_ne δ hw (fun h0 ↦ ?_) l
  simp only at h0; obtain ⟨hr1, hrs, hsm⟩ := w.bounds_headInterval hw
  have heq1 : w.headInterval.1 = 1 := by omega
  exact hnot w.headInterval.2 (heq1 ▸ hrs) hsm
    (w.eq_singleInterval_one_of_headInterval_fst_eq_one hw heq1)

end OneDefectDef

section SingleIntervalCoeff

variable {R : Type*} [CommRing R]

private theorem chebyshev_recurrence_eq_qInt (δ : R) {m : ℕ} {z : ℕ → R}
    (hrec : ∀ t, 1 ≤ t → t ≤ m → z (t - 1) + δ * z t + z (t + 1) = 0)
    (hend : z (m + 1) = 0) {d : ℕ} (hd : d ≤ m + 1) :
    z (m + 1 - d) = (-1 : R) ^ (m + 1 - d) * qInt R δ d * ((-1 : R) ^ m * z m) := by
  let u : ℕ → R := fun n ↦ (-1 : R) ^ (m + 1 - n) * z (m + 1 - n)
  suffices ∀ n ≤ m + 1, u n = qInt R δ n * u 1 by
    have hsign : (-1 : R) ^ (m + 1 - d) * (-1 : R) ^ (m + 1 - d) = 1 := by rw [← mul_pow]; simp
    calc
      z (m + 1 - d) = (-1 : R) ^ (m + 1 - d) * u d := by
        dsimp only [u]; rw [← mul_assoc, hsign, one_mul]
      _ = (-1 : R) ^ (m + 1 - d) * qInt R δ d * ((-1 : R) ^ m * z m) := by
        rw [this d hd]; dsimp only [u]; simp only [Nat.add_sub_cancel, mul_assoc]
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; rcases n with _ | _ | k
    · dsimp only [u]; simp [hend]
    · simp
    · have hstep := hrec (m - k) (by omega) (by omega)
      have hp1 : (-1 : R) ^ (m - k) = -((-1 : R) ^ (m - k - 1)) := by
        conv_lhs => rw [show m - k = (m - k - 1) + 1 by omega, pow_succ]
        ring
      have hp2 : (-1 : R) ^ (m - k + 1) = (-1 : R) ^ (m - k - 1) := by
        rw [show m - k + 1 = (m - k - 1) + 2 by omega, pow_add]; ring
      have hu_rec : u (k + 2) = δ * u (k + 1) - u k := by
        dsimp only [u]
        rw [show m + 1 - (k + 2) = m - k - 1 by omega, show m + 1 - (k + 1) = m - k by omega,
          show m + 1 - k = m - k + 1 by omega, hp1, hp2]
        linear_combination (-1 : R) ^ (m - k - 1) * hstep
      rw [hu_rec, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega), qInt_add_two]; ring

private theorem sum_fin_ite_succ {m : ℕ} (v : Fin m → R) (c : R) (a : ℕ) :
    ∑ s : Fin m, (if s.val + 1 = a then c else 0) * v s =
      if ha : 1 ≤ a ∧ a ≤ m then c * v ⟨a - 1, by omega⟩ else 0 := by
  split_ifs with ha
  · have hiff (s : Fin m) : s.val + 1 = a ↔ s = ⟨a - 1, by omega⟩ :=
      ⟨fun h ↦ Fin.ext (by simp; omega), fun h ↦ by subst h; simp; omega⟩
    simp [hiff, ite_mul]
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [show s.val + 1 ≠ a by have := s.isLt; omega]

private theorem sum_oneDefectWeight_mul_eq (δ : R) {m : ℕ} (v : Fin m → R) (x₀ : R)
    {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) :
    let x : ℕ → R := fun k ↦
      if k = 0 then x₀ else if hk : k ≤ m then v ⟨k - 1, by omega⟩ else 0
    (if t = 1 then x₀ else 0) + ∑ s : Fin m, oneDefectWeight δ ⟨t - 1, by omega⟩ s * v s =
      x (t - 1) + δ * x t + x (t + 1) := by
  intro x
  have hw_decomp (s : Fin m) : oneDefectWeight δ ⟨t - 1, by omega⟩ s =
      (if s.val + 1 = t - 1 then 1 else 0) + (if s.val + 1 = t then δ else 0) +
        (if s.val + 1 = t + 1 then 1 else 0) := by
    rcases (by omega : s.val + 1 = t - 1 ∨ s.val + 1 = t ∨ s.val + 1 = t + 1 ∨
        (s.val + 2 ≤ t - 1 ∨ t + 1 ≤ s.val)) with h1 | h2 | h3 | h4
    · rw [oneDefectWeight_of_adj δ (Or.inr (by simp; omega)), ite_eq_left h1,
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
    · rw [show s = ⟨t - 1, by omega⟩ from Fin.ext (by simp; omega), oneDefectWeight_self]
      simp [show t - 1 + 1 = t by omega, show t ≠ t - 1 by omega]
    · rw [oneDefectWeight_of_adj δ (Or.inl (by simp; omega)), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left h3, add_zero, zero_add]
    · rw [oneDefectWeight_of_dist δ (by simp; omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
  simp_rw [hw_decomp, add_mul, Finset.sum_add_distrib, sum_fin_ite_succ]
  have hprev : (if t = 1 then x₀ else 0) +
      (if ha : 1 ≤ t - 1 ∧ t - 1 ≤ m then 1 * v ⟨t - 1 - 1, by omega⟩ else 0) = x (t - 1) := by
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · simp [x]
    · simp [x, show 1 ≤ t - 1 ∧ t - 1 ≤ m from ⟨by omega, by omega⟩,
        show t - 1 ≠ 0 by omega, show t ≠ 1 by omega]
  have hcurr : (if ha : 1 ≤ t ∧ t ≤ m then δ * v ⟨t - 1, by omega⟩ else 0) = δ * x t := by
    simp [x, ht1, htm, show t ≠ 0 by omega]
  have hnext : (if ha : 1 ≤ t + 1 ∧ t + 1 ≤ m then 1 * v ⟨t + 1 - 1, by omega⟩ else 0) =
      x (t + 1) := by by_cases htm' : t + 1 ≤ m <;> simp [x, htm']
  linear_combination hprev + hcurr + hnext

/-- Whenever `[1]_δ, …, [m + 1]_δ` are units in `R`, `oneDefectRep δ m` annihilates
`jonesWenzl δ (m + 1)`. -/
theorem oneDefectRep_jonesWenzl {δ : R} {m : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 (m + 1), IsUnit (qInt R δ k)) :
    oneDefectRep δ m (jonesWenzl δ (m + 1)) = 0 := by
  ext a l; have ha_lt : a.val < m := a.isLt
  set M := oneDefectRep δ m (jonesWenzl δ (m + 1))
  let x : ℕ → R := fun k ↦ if k = 0 then 0 else if hk : k ≤ m then M ⟨k - 1, by omega⟩ l else 0
  have hrec : ∀ t, 1 ≤ t → t ≤ m → x (t - 1) + δ * x t + x (t + 1) = 0 := fun t ht1 htm ↦ by
    let j : Fin m := ⟨t - 1, by omega⟩
    have he : oneDefectRep δ m (e (n := m + 1) δ j * jonesWenzl δ (m + 1)) = 0 := by
      rw [e_mul_jonesWenzl h j, map_zero]
    rw [map_mul, oneDefectRep_e] at he
    have hsum := sum_oneDefectWeight_mul_eq δ (fun s ↦ M s l) 0 ht1 htm
    simp only [ite_self, zero_add] at hsum
    rw [← hsum]; simpa [oneDefectGen_def, Matrix.mul_apply] using congrFun₂ he j l
  have hend : x (m + 1) = 0 := by simp [x]
  have h0 := chebyshev_recurrence_eq_qInt δ hrec hend (d := m + 1) le_rfl
  rw [Nat.sub_self, pow_zero, one_mul, show x 0 = 0 by simp [x]] at h0
  have hxm_zero : (-1 : R) ^ m * x m = 0 := (h (m + 1) (by simp)).mul_right_eq_zero.mp h0.symm
  have hval := chebyshev_recurrence_eq_qInt δ hrec hend (d := m - a.val) (by omega)
  rw [hxm_zero, mul_zero, show m + 1 - (m - a.val) = a.val + 1 by omega] at hval
  simpa [x, show a.val + 1 ≠ 0 by omega, show a.val + 1 ≤ m by omega] using hval

/-- **Unconditional single-interval Jones–Wenzl coefficient formula**: when `[1]_δ, …, [m + 1]_δ`
are units in `R`, every expansion `jonesWenzl δ (m + 1) = ∑ w : ReducedMonomial m, c w • w.toTL δ`
has `c (singleInterval 1 k) = (-1) ^ k * qInt R δ (m + 1 - k) * Ring.inverse (qInt R δ (m + 1))`
for `1 ≤ k ≤ m`. -/
theorem coeff_singleInterval_one_of_jonesWenzl_eq_sum {δ : R} {m : ℕ}
    (h : ∀ j ∈ Finset.Icc 1 (m + 1), IsUnit (qInt R δ j)) {c : ReducedMonomial m → R}
    (hj : jonesWenzl δ (m + 1) = ∑ w : ReducedMonomial m, c w • w.toTL δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    c (ReducedMonomial.singleInterval 1 k le_rfl hk1 hkm) =
      (-1 : R) ^ k * qInt R δ (m + 1 - k) * Ring.inverse (qInt R δ (m + 1)) := by
  have hm : 0 < m := by omega
  have hc1 : c .one = 1 := coeff_one_of_jonesWenzl_eq_sum hj
  let f1 (s : Fin m) : ReducedMonomial m :=
    ReducedMonomial.singleInterval 1 (s.val + 1) le_rfl (by omega) (by have := s.isLt; omega)
  let v : Fin m → R := fun s ↦ c (f1 s)
  let y : ℕ → R := fun n ↦ if n = 0 then 1 else if hn : n ≤ m then v ⟨n - 1, by omega⟩ else 0
  have hy_rec : ∀ t, 1 ≤ t → t ≤ m → y (t - 1) + δ * y t + y (t + 1) = 0 := fun t ht1 htm ↦ by
    let col : Fin m := ⟨t - 1, by omega⟩; let row0 : Fin m := ⟨0, hm⟩
    have hzero : oneDefectRep δ m (jonesWenzl δ (m + 1)) row0 col = 0 := by
      rw [oneDefectRep_jonesWenzl h]; rfl
    rw [hj, map_sum, Matrix.sum_apply] at hzero
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul] at hzero
    let S₁ : Finset (ReducedMonomial m) := Finset.univ.image f1
    have hnot_one : (.one : ReducedMonomial m) ∉ S₁ := by
      simp only [S₁, f1, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨s, hs⟩; exact ReducedMonomial.singleInterval_ne_one _ _ _ _ _ hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.one : ReducedMonomial m)),
      ← Finset.sum_sdiff (show S₁ ⊆ Finset.univ.erase .one from fun w hw ↦
        Finset.mem_erase.mpr ⟨fun he ↦ hnot_one (he ▸ hw), Finset.mem_univ w⟩)] at hzero
    have hother : ∑ w ∈ Finset.univ.erase .one \ S₁,
        c w * oneDefectRep δ m (w.toTL δ) row0 col = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        rw [Finset.mem_sdiff, Finset.mem_erase] at hw
        have hnot_s : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m),
            w ≠ ReducedMonomial.singleInterval 1 r le_rfl hr1 hrm := fun r hr1 hrm hweq ↦
          hw.2 <| Finset.mem_image.mpr ⟨⟨r - 1, by omega⟩, Finset.mem_univ _,
            by rw [hweq]; simp [f1, show r - 1 + 1 = r by omega]⟩
        rw [oneDefectRep_toTL_zero_row_eq_zero δ hm hw.1.1 hnot_s col, mul_zero]
    rw [hother, zero_add] at hzero
    have hinj : Function.Injective f1 := fun s₁ s₂ hs ↦ by
      simp only [f1, ReducedMonomial.singleInterval_eq_iff, true_and] at hs
      exact Fin.ext (by omega)
    have hS₁_sum : ∑ w ∈ S₁, c w * oneDefectRep δ m (w.toTL δ) row0 col =
        ∑ s : Fin m, oneDefectWeight δ col s * v s := by
      rw [Finset.sum_image fun s₁ _ s₂ _ hs ↦ hinj hs]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs_lt : s.val < m := s.isLt
      rw [show (f1 s).toTL δ = tlInterval δ m 1 (s.val + 1) from
          ReducedMonomial.toTL_singleInterval _ _ _ _ _ _,
        oneDefectRep_tlInterval δ le_rfl (by omega) (by omega) row0 col]
      simp only [Nat.sub_self, row0, ↓reduceIte, Nat.add_sub_cancel]
      have hsymm : oneDefectWeight δ s col = oneDefectWeight δ col s := by
        simp only [oneDefectWeight_def, eq_comm]
        rw [show ((col : ℤ) - (s : ℤ)).natAbs = ((s : ℤ) - (col : ℤ)).natAbs by omega]
      rw [hsymm, mul_comm]
    have hone_entry : c .one * oneDefectRep δ m ((.one : ReducedMonomial m).toTL δ) row0 col =
        if t = 1 then 1 else 0 := by
      rw [hc1, one_mul, ReducedMonomial.toTL_one, map_one, Matrix.one_apply]
      simp [show (row0 = col) ↔ t = 1 from
        ⟨fun hrc ↦ by have := congrArg Fin.val hrc; simp [row0, col] at this; omega,
          fun ht1_eq ↦ Fin.ext (by simp [row0, col, ht1_eq])⟩]
    rwa [hone_entry, hS₁_sum, sum_oneDefectWeight_mul_eq δ v 1 ht1 htm] at hzero
  have hy_end : y (m + 1) = 0 := by simp [y]
  have h0 := chebyshev_recurrence_eq_qInt δ hy_rec hy_end (d := m + 1) le_rfl
  rw [Nat.sub_self, pow_zero, one_mul, show y 0 = 1 by simp [y]] at h0
  have hym : (-1 : R) ^ m * y m = Ring.inverse (qInt R δ (m + 1)) := by
    have := congrArg (Ring.inverse (qInt R δ (m + 1)) * ·) h0.symm
    rwa [← mul_assoc, Ring.inverse_mul_cancel _ (h (m + 1) (by simp)), one_mul, mul_one] at this
  have hval := chebyshev_recurrence_eq_qInt δ hy_rec hy_end (d := m + 1 - k) (by omega)
  rw [show m + 1 - (m + 1 - k) = k by omega, hym] at hval
  have hyk : y k = c (ReducedMonomial.singleInterval 1 k le_rfl hk1 hkm) := by
    simp only [y, show k ≠ 0 by omega, ↓reduceIte, hkm, ↓reduceDIte, v, f1]
    congr 1; simp [show k - 1 + 1 = k by omega]
  exact hyk ▸ hval

/-- Single-interval formula specialized to `jonesWenzlCoeff δ m`. -/
theorem jonesWenzlCoeff_singleInterval_one {δ : R} {m : ℕ}
    (h : ∀ j ∈ Finset.Icc 1 (m + 1), IsUnit (qInt R δ j)) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    jonesWenzlCoeff δ m (ReducedMonomial.singleInterval 1 k le_rfl hk1 hkm) =
      (-1 : R) ^ k * qInt R δ (m + 1 - k) * Ring.inverse (qInt R δ (m + 1)) :=
  coeff_singleInterval_one_of_jonesWenzl_eq_sum h (sum_jonesWenzlCoeff_smul δ m).symm hk1 hkm

end SingleIntervalCoeff

section FrenkelKhovanov

variable {K : Type*} [Field K] [CharZero K]

private theorem eq_one_or_eq_neg_one_of_mul_self_eq_one {F : Type*} [Field F] {ε : F}
    (hε : ε * ε = 1) : ε = 1 ∨ ε = -1 := by
  have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
  exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

/-- Over `[Field K] [CharZero K]`, if `ε * ε = 1`, then `qInt K (2 * ε) j` is a unit for
`1 ≤ j ≤ m + 1`. -/
theorem isUnit_qInt_two_mul_of_mul_self_eq_one {ε : K} (hε : ε * ε = 1) {m j : ℕ}
    (hj : j ∈ Finset.Icc 1 (m + 1)) : IsUnit (qInt K (2 * ε) j) := by
  rw [Finset.mem_Icc] at hj
  have hj_ne : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases eq_one_or_eq_neg_one_of_mul_self_eq_one hε with rfl | rfl
  · simpa [mul_one] using hj_ne.isUnit
  · rw [show (2 : K) * (-1) = -2 by ring, qInt_neg_two_left]
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hj_ne).isUnit

/-- **Frenkel–Khovanov single-interval coefficient formula**: over `[Field K] [CharZero K]` at
`δ = 2 * ε` (`ε * ε = 1`), every reduced-monomial expansion of `jonesWenzl (2 * ε) (m + 1)`
satisfies `c (singleInterval 1 k) = (-ε) ^ k * (m + 1 - k) / (m + 1)` for `1 ≤ k ≤ m`. -/
theorem coeff_singleInterval_one_two_mul_of_jonesWenzl_eq_sum {ε : K} (hε : ε * ε = 1) {m : ℕ}
    {c : ReducedMonomial m → K}
    (hj : jonesWenzl (2 * ε) (m + 1) = ∑ w : ReducedMonomial m, c w • w.toTL (2 * ε))
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    c (ReducedMonomial.singleInterval 1 k le_rfl hk1 hkm) =
      (-ε) ^ k * ((m + 1 - k : ℕ) : K) / ((m + 1 : ℕ) : K) := by
  have hu : ∀ j ∈ Finset.Icc 1 (m + 1), IsUnit (qInt K (2 * ε) j) :=
    fun j hj' ↦ isUnit_qInt_two_mul_of_mul_self_eq_one hε hj'
  rw [coeff_singleInterval_one_of_jonesWenzl_eq_sum hu hj hk1 hkm, Ring.inverse_eq_inv']
  rcases eq_one_or_eq_neg_one_of_mul_self_eq_one hε with rfl | rfl
  · simp [div_eq_mul_inv, mul_assoc]
  · rw [show (2 : K) * (-1) = -2 by ring, qInt_neg_two_left, qInt_neg_two_left, neg_neg, one_pow,
      one_mul, mul_inv, ← inv_pow, inv_neg, inv_one]
    have hsign_prod : (-1 : K) ^ k * (-1 : K) ^ (m + 1 - k + 1) * (-1 : K) ^ (m + 1 + 1) = 1 := by
      rw [← pow_add, show k + (m + 1 - k + 1) = m + 1 + 1 by omega, ← mul_pow]; simp
    calc
      (-1 : K) ^ k * ((-1 : K) ^ (m + 1 - k + 1) * ((m + 1 - k : ℕ) : K)) *
          ((-1 : K) ^ (m + 1 + 1) * ((m + 1 : ℕ) : K)⁻¹)
        = ((-1 : K) ^ k * (-1 : K) ^ (m + 1 - k + 1) * (-1 : K) ^ (m + 1 + 1)) *
            (((m + 1 - k : ℕ) : K) / ((m + 1 : ℕ) : K)) := by rw [div_eq_mul_inv]; ring
      _ = ((m + 1 - k : ℕ) : K) / ((m + 1 : ℕ) : K) := by rw [hsign_prod, one_mul]

/-- **Frenkel–Khovanov non-vanishing**: over `[Field K] [CharZero K]` at `δ = 2 * ε` (`ε * ε = 1`),
`c (singleInterval 1 k) ≠ 0` for `1 ≤ k ≤ m`. -/
theorem coeff_singleInterval_one_two_mul_ne_zero {ε : K} (hε : ε * ε = 1) {m : ℕ}
    {c : ReducedMonomial m → K}
    (hj : jonesWenzl (2 * ε) (m + 1) = ∑ w : ReducedMonomial m, c w • w.toTL (2 * ε))
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    c (ReducedMonomial.singleInterval 1 k le_rfl hk1 hkm) ≠ 0 := by
  rw [coeff_singleInterval_one_two_mul_of_jonesWenzl_eq_sum hε hj hk1 hkm]
  have hε_ne : -ε ≠ 0 := neg_ne_zero.mpr fun h0 ↦ by simp [h0] at hε
  exact div_ne_zero (mul_ne_zero (pow_ne_zero k hε_ne) (Nat.cast_ne_zero.mpr (by omega)))
    (Nat.cast_ne_zero.mpr (by omega))

/-- Specialization of `jonesWenzlCoeff` at `δ = 2 * ε` (`ε * ε = 1`) in characteristic `0`. -/
theorem jonesWenzlCoeff_singleInterval_one_two_mul {ε : K} (hε : ε * ε = 1) {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    jonesWenzlCoeff (2 * ε) m (ReducedMonomial.singleInterval 1 k le_rfl hk1 hkm) =
      (-ε) ^ k * ((m + 1 - k : ℕ) : K) / ((m + 1 : ℕ) : K) :=
  coeff_singleInterval_one_two_mul_of_jonesWenzl_eq_sum hε
    (sum_jonesWenzlCoeff_smul (2 * ε) m).symm hk1 hkm

/-- Non-vanishing of `jonesWenzlCoeff (2 * ε) m (singleInterval 1 k)` in characteristic `0`. -/
theorem jonesWenzlCoeff_singleInterval_one_two_mul_ne_zero {ε : K} (hε : ε * ε = 1) {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    jonesWenzlCoeff (2 * ε) m (ReducedMonomial.singleInterval 1 k le_rfl hk1 hkm) ≠ 0 :=
  coeff_singleInterval_one_two_mul_ne_zero hε (sum_jonesWenzlCoeff_smul (2 * ε) m).symm hk1 hkm

end FrenkelKhovanov

/-! ### 5. Corner-idempotent transport and non-vacuity witnesses -/

section CornerTransport

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

theorem commute_algHom_of_idempotent_absorb {δ : R} {m : ℕ}
    (F : TemperleyLieb R δ (m + 1) →ₐ[R] A) {e₀ : A}
    (hl : ∀ i : Fin m, e₀ * F (e (n := m + 1) δ i) = F (e (n := m + 1) δ i))
    (hr : ∀ i : Fin m, F (e (n := m + 1) δ i) * e₀ = F (e (n := m + 1) δ i))
    (x : TemperleyLieb R δ (m + 1)) : Commute e₀ (F x) := by
  induction x using TemperleyLieb.induction with
  | e i => exact (hl i).trans (hr i).symm
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r e₀
  | add x y hx hy => rw [map_add]; exact hx.add_right hy
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy

/-- When `[1]_δ, …, [m + 1]_δ` are units and `e₀ : A` is an idempotent absorbing every `F (e δ i)`,
`F (jonesWenzl δ (m + 1)) * e₀` is an idempotent in `e₀ A e₀`. -/
theorem isIdempotentElem_map_jonesWenzl_mul_idempotent {δ : R} {m : ℕ}
    (h : ∀ j ∈ Finset.Icc 1 (m + 1), IsUnit (qInt R δ j))
    (F : TemperleyLieb R δ (m + 1) →ₐ[R] A) {e₀ : A} (he₀ : IsIdempotentElem e₀)
    (hl : ∀ i : Fin m, e₀ * F (e (n := m + 1) δ i) = F (e (n := m + 1) δ i))
    (hr : ∀ i : Fin m, F (e (n := m + 1) δ i) * e₀ = F (e (n := m + 1) δ i)) :
    IsIdempotentElem (F (jonesWenzl δ (m + 1)) * e₀) := by
  have hc := commute_algHom_of_idempotent_absorb F hl hr (jonesWenzl δ (m + 1))
  rw [IsIdempotentElem, mul_assoc, ← mul_assoc e₀, hc.eq, mul_assoc (F _), he₀.eq, ← mul_assoc,
    ← map_mul, (isIdempotentElem_jonesWenzl h).eq]

theorem map_e_mul_map_jonesWenzl_mul_idempotent {δ : R} {m : ℕ}
    (h : ∀ j ∈ Finset.Icc 1 (m + 1), IsUnit (qInt R δ j))
    (F : TemperleyLieb R δ (m + 1) →ₐ[R] A) (e₀ : A) (i : Fin m) :
    F (e (n := m + 1) δ i) * (F (jonesWenzl δ (m + 1)) * e₀) = 0 := by
  rw [← mul_assoc, ← map_mul, e_mul_jonesWenzl h i, map_zero, zero_mul]

theorem map_jonesWenzl_mul_idempotent_mul_map_e {δ : R} {m : ℕ}
    (h : ∀ j ∈ Finset.Icc 1 (m + 1), IsUnit (qInt R δ j))
    (F : TemperleyLieb R δ (m + 1) →ₐ[R] A) {e₀ : A}
    (hl : ∀ j : Fin m, e₀ * F (e (n := m + 1) δ j) = F (e (n := m + 1) δ j)) (i : Fin m) :
    F (jonesWenzl δ (m + 1)) * e₀ * F (e (n := m + 1) δ i) = 0 := by
  rw [mul_assoc, hl i, ← map_mul, jonesWenzl_mul_e h i, map_zero]

/-- Reduced-monomial expansion of `F (jonesWenzl δ (m + 1)) * e₀` in any corner algebra
`e₀ A e₀`. -/
theorem map_jonesWenzl_mul_idempotent_eq_sum {δ : R} {m : ℕ}
    (F : TemperleyLieb R δ (m + 1) →ₐ[R] A) (e₀ : A) {u : ℕ → A}
    (hu : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m), F (e (n := m + 1) δ ⟨j - 1, by omega⟩) = u j)
    {c : ReducedMonomial m → R}
    (hj : jonesWenzl δ (m + 1) = ∑ w : ReducedMonomial m, c w • w.toTL δ) :
    F (jonesWenzl δ (m + 1)) * e₀ = ∑ w : ReducedMonomial m, c w • (w.eval u * e₀) := by
  rw [hj, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [map_smul, smul_mul_assoc, ReducedMonomial.map_toTL_eq_eval F w hu]

end CornerTransport

section Witnesses

/-- Non-vacuity witness on `ℤ`: `oneDefectRep (2 : ℤ) 2` maps `e 2 0` to a non-zero `2 × 2` matrix.
-/
theorem oneDefectRep_e_ne_zero_int :
    oneDefectRep (2 : ℤ) 2 (e (n := 3) (2 : ℤ) 0) ≠ 0 := by
  intro h; have h01 := congrFun₂ h 0 1; simp [oneDefectGen_def, oneDefectWeight_def] at h01

/-- Concrete characteristic-`0` witness on `ℚ`: in `TemperleyLieb ℚ 2 3` (`m = 2`, `ε = 1`), the
`U_{1, 1}` coefficient of `jonesWenzl 2 3` equals `-2 / 3`. -/
theorem jonesWenzlCoeff_singleInterval_one_rat :
    jonesWenzlCoeff (2 : ℚ) 2 (ReducedMonomial.singleInterval 1 1 le_rfl le_rfl (by decide)) =
      -2 / 3 := by
  have h := jonesWenzlCoeff_singleInterval_one_two_mul (K := ℚ) (ε := 1) (by norm_num)
    (m := 2) (k := 1) le_rfl (by decide)
  norm_num at h ⊢; exact h

end Witnesses

end TauCeti.TemperleyLieb
