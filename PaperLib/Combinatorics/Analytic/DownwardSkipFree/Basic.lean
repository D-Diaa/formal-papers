module

public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.PowerSeries.Log

import TauCeti.RingTheory.PowerSeries.Geometric
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Downward Skip-Free Walks, Cycle Lemma, and Formal Wiener–Hopf Factorization

This module develops the enumerative and algebraic theory of one-dimensional downward skip-free
(DSF) walks with arbitrary step-weight function $p : \mathbb{Z} \to R$ over a commutative ring $R$:
the excursion generating series $U(s)$, the division-free and $\mathbb{Q}$-algebra cycle lemma,
strict and non-strict arch series, the formal Wiener–Hopf factorization in
$R((u))\llbracket s \rrbracket$, and logarithmic generating identities.

## Main declarations

- `Combinatorics.DsfSteps`, `Combinatorics.DsfSteps.pos`, `Combinatorics.DsfSteps.final`,
  `Combinatorics.DsfSteps.weight`, `Combinatorics.DsfSteps.IsExcursion`,
  `Combinatorics.DsfSteps.IsBridge`, `Combinatorics.DsfSteps.IsArch`,
  `Combinatorics.DsfSteps.IsStrictArch`, `Combinatorics.dsfWalksFinal`,
  `Combinatorics.dsfExcursions`, `Combinatorics.dsfBridges`, `Combinatorics.dsfArches`,
  `Combinatorics.dsfStrictArches`.
- `Combinatorics.dsfLaurent`, `Combinatorics.dsfCoeff`, `Combinatorics.dsfCoeff_eq_sum_dsfSteps`.
- `Combinatorics.dsfShiftSeries`, `Combinatorics.dsfExcursionSeries`,
  `Combinatorics.dsfExcursionSeries_eq`, `Combinatorics.eq_dsfExcursionSeries_iff`,
  `Combinatorics.coeff_dsfExcursionSeries`.
- `Combinatorics.nsmul_coeff_pow_dsfExcursionSeries`, `Combinatorics.coeff_pow_dsfExcursionSeries`,
  `Combinatorics.sum_dsfCoeff_neg_eq`, `Combinatorics.X_mul_derivative_dsfExcursionSeries`.
- `Combinatorics.strictArchSeries`, `Combinatorics.archZeroSeries`, `Combinatorics.archSeries`,
  `Combinatorics.dsfExcursionSeries_eq_X_mul_archZero`, `Combinatorics.wienerHopf_strictArch`,
  `Combinatorics.wienerHopf_arch`, `Combinatorics.wienerHopf_inv_strictArch`,
  `Combinatorics.wienerHopf_inv_arch`, `Combinatorics.logOf_archZeroSeries`,
  `Combinatorics.sum_div_dsfCoeff_neg`, `Combinatorics.sum_div_dsfCoeff_pos_eq_neg_logOf`.
-/

@[expose] public section

open scoped Finset LaurentSeries PowerSeries
open PowerSeries (C X coeff constantCoeff HasSubst)

namespace Combinatorics

/-! ### Combinatorial DSF walks and step-weight Laurent series -/

section DsfWalks

/-- An `n`-step downward skip-free (DSF) walk starting at `0`, represented by its increments
`s : Fin n → ℤ` satisfying `-1 ≤ s i` for every step `i`. -/
abbrev DsfSteps (n : ℕ) : Type := { s : Fin n → ℤ // ∀ i : Fin n, -1 ≤ s i }

/-- The position of an `n`-step DSF walk after `k` steps (clamped at `n` for `k ≥ n`). -/
def DsfSteps.pos {n : ℕ} (w : DsfSteps n) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), w.1 i

/-- The final position of an `n`-step DSF walk, equal to the sum of all its increments. -/
def DsfSteps.final {n : ℕ} (w : DsfSteps n) : ℤ := ∑ i : Fin n, w.1 i

/-- The multiplicative weight `∏ i, p (w.1 i)` of an `n`-step DSF walk under `p : ℤ → R`. -/
def DsfSteps.weight {R : Type*} [CommSemiring R] (p : ℤ → R) {n : ℕ} (w : DsfSteps n) : R :=
  ∏ i : Fin n, p (w.1 i)

/-- A DSF walk is an *excursion* (Łukasiewicz walk) if `1 ≤ n`, it ends at `-1`, and stays
nonnegative strictly before the end. -/
def DsfSteps.IsExcursion {n : ℕ} (w : DsfSteps n) : Prop :=
  1 ≤ n ∧ w.final = -1 ∧ ∀ k < n, 0 ≤ w.pos k

/-- A DSF walk is a *bridge* if it starts and ends at `0`. -/
def DsfSteps.IsBridge {n : ℕ} (w : DsfSteps n) : Prop := w.final = 0

/-- A DSF walk is an *arch* of tilt `h : ℕ` if it ends at `h` and stays at positions `≥ h` at every
strictly intermediate step `0 < k < n`. -/
def DsfSteps.IsArch {n : ℕ} (w : DsfSteps n) (h : ℕ) : Prop :=
  w.final = (h : ℤ) ∧ ∀ k, 0 < k → k < n → (h : ℤ) ≤ w.pos k

/-- A DSF walk is a *strict arch* of tilt `h : ℕ` if `1 ≤ n`, it ends at `h`, and stays strictly
above `h` at every strictly intermediate step `0 < k < n`. -/
def DsfSteps.IsStrictArch {n : ℕ} (w : DsfSteps n) (h : ℕ) : Prop :=
  1 ≤ n ∧ w.final = (h : ℤ) ∧ ∀ k, 0 < k → k < n → (h : ℤ) < w.pos k

/-- A DSF walk is a *strict drop* of depth `k : ℕ` if it ends at `-k` and stays strictly above `-k`
strictly before the end. -/
def DsfSteps.IsStrictDrop {n : ℕ} (w : DsfSteps n) (k : ℕ) : Prop :=
  w.final = -(k : ℤ) ∧ ∀ m < n, -(k : ℤ) < w.pos m

/-- The empty `0`-step DSF walk. -/
def DsfSteps.nil : DsfSteps 0 := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩

@[simp, grind =] theorem DsfSteps.pos_zero {n : ℕ} (w : DsfSteps n) : w.pos 0 = 0 := by
  simp [DsfSteps.pos]

@[simp, grind =] theorem DsfSteps.pos_of_le {n : ℕ} (w : DsfSteps n) {k : ℕ} (hk : n ≤ k) :
    w.pos k = w.final := by
  simp only [DsfSteps.pos, DsfSteps.final]; congr 1; ext i; simp [lt_of_lt_of_le i.isLt hk]

theorem DsfSteps.pos_self {n : ℕ} (w : DsfSteps n) : w.pos n = w.final :=
  w.pos_of_le le_rfl

@[simp] theorem DsfSteps.final_nil : DsfSteps.nil.final = 0 := rfl

@[simp] theorem DsfSteps.weight_nil {R : Type*} [CommSemiring R] (p : ℤ → R) :
    DsfSteps.nil.weight p = 1 := rfl

theorem DsfSteps.pos_succ {n : ℕ} (w : DsfSteps n) {k : ℕ} (hk : k < n) :
    w.pos (k + 1) = w.pos k + w.1 ⟨k, hk⟩ := by
  simp only [DsfSteps.pos]
  have hf : Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hf, Finset.sum_insert (by simp), add_comm]

theorem DsfSteps.neg_le_final {n : ℕ} (w : DsfSteps n) : -(n : ℤ) ≤ w.final :=
  calc -(n : ℤ) = ∑ _i : Fin n, (-1 : ℤ) := by simp
    _ ≤ ∑ i : Fin n, w.1 i := Finset.sum_le_sum fun i _ ↦ w.2 i

theorem DsfSteps.step_le_final_add {n : ℕ} (w : DsfSteps n) (i : Fin n) :
    w.1 i ≤ w.final + (n : ℤ) - 1 := by
  have hrest : -((n : ℤ) - 1) ≤ ∑ j ∈ Finset.univ.erase i, w.1 j := by
    calc -((n : ℤ) - 1) = ∑ _j ∈ Finset.univ.erase i, (-1 : ℤ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
          have : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos i).ne'; omega
      _ ≤ ∑ j ∈ Finset.univ.erase i, w.1 j := Finset.sum_le_sum fun j _ ↦ w.2 j
  have hsum : w.1 i + ∑ j ∈ Finset.univ.erase i, w.1 j = w.final :=
    Finset.add_sum_erase Finset.univ w.1 (Finset.mem_univ i)
  omega

theorem DsfSteps.isExcursion_iff_isStrictDrop_one {n : ℕ} (w : DsfSteps n) :
    w.IsExcursion ↔ w.IsStrictDrop 1 := by
  refine ⟨fun ⟨_, hf, hp⟩ ↦ ⟨by simpa using hf, fun m hm ↦ by have := hp m hm; omega⟩,
    fun ⟨hf, hp⟩ ↦ ⟨?_, by simpa using hf, fun m hm ↦ by have := hp m hm; omega⟩⟩
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0; simp [DsfSteps.final] at hf

theorem DsfSteps.isStrictDrop_zero_iff {n : ℕ} (w : DsfSteps n) : w.IsStrictDrop 0 ↔ n = 0 :=
  ⟨fun ⟨_, hp⟩ ↦ by by_contra hn; have := hp 0 (Nat.pos_of_ne_zero hn); simp at this,
    fun h ↦ by subst h; exact ⟨by simp [DsfSteps.final], fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩⟩

/-- Positive and negative non-vacuity witnesses for DSF walk predicates on nontrivial walks. -/
theorem dsfSteps_predicates_witnesses :
    (∃ w : DsfSteps 1, w.IsExcursion) ∧ (∃ w : DsfSteps 1, ¬ w.IsExcursion) ∧
    (∃ w : DsfSteps 2, w.IsBridge) ∧ (∃ w : DsfSteps 1, ¬ w.IsBridge) ∧
    (∃ w : DsfSteps 1, w.IsStrictArch 1) ∧ (∃ w : DsfSteps 2, ¬ w.IsStrictArch 1) ∧
    (∃ w : DsfSteps 2, w.IsArch 0) ∧ (∃ w : DsfSteps 2, ¬ w.IsArch 0) := by
  let down1 : DsfSteps 1 := ⟨fun _ ↦ -1, fun _ ↦ le_rfl⟩
  let up1 : DsfSteps 1 := ⟨fun _ ↦ 1, fun _ ↦ by norm_num⟩
  let peak : DsfSteps 2 := ⟨fun i ↦ if i.1 = 0 then 1 else -1, fun i ↦ by fin_cases i <;> norm_num⟩
  let dip : DsfSteps 2 := ⟨fun i ↦ if i.1 = 0 then -1 else 1, fun i ↦ by fin_cases i <;> norm_num⟩
  have hpf : peak.final = 0 := by simp [peak, DsfSteps.final, Fin.sum_univ_two]
  have hp1 : peak.pos 1 = 1 := by
    rw [DsfSteps.pos_succ _ (by omega : 0 < 2), DsfSteps.pos_zero, zero_add]; rfl
  have hd1 : dip.pos 1 = -1 := by
    rw [DsfSteps.pos_succ _ (by omega : 0 < 2), DsfSteps.pos_zero, zero_add]; rfl
  exact ⟨⟨down1, le_rfl, by simp [down1, DsfSteps.final], fun k hk ↦ by
      rw [show k = 0 by omega]; simp⟩,
    ⟨up1, fun h ↦ by have := h.2.1; simp [up1, DsfSteps.final] at this⟩,
    ⟨peak, hpf⟩, ⟨up1, by simp [up1, DsfSteps.IsBridge, DsfSteps.final]⟩,
    ⟨up1, le_rfl, by simp [up1, DsfSteps.final], fun _ _ _ ↦ by omega⟩,
    ⟨peak, fun h ↦ by have := h.2.1; rw [hpf] at this; omega⟩,
    ⟨peak, hpf, fun k _ _ ↦ by rw [show k = 1 by omega, hp1]; omega⟩,
    ⟨dip, fun h ↦ by have := h.2 1 (by omega) (by omega); rw [hd1] at this; omega⟩⟩

/-- The finite set of all `n`-step DSF walks with final position `h`. -/
noncomputable def dsfWalksFinal (n : ℕ) (h : ℤ) : Finset (DsfSteps n) :=
  ((Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-1 : ℤ) (h + (n : ℤ) - 1)).attach.image
    fun x ↦ (⟨x.1, fun i ↦ (Finset.mem_Icc.mp ((Fintype.mem_piFinset (t := fun _ : Fin n ↦
      Finset.Icc (-1 : ℤ) (h + (n : ℤ) - 1))).mp x.2 i)).1⟩ : DsfSteps n))
    |>.filter fun w ↦ w.final = h

@[simp, grind =] theorem mem_dsfWalksFinal {n : ℕ} {h : ℤ} {w : DsfSteps n} :
    w ∈ dsfWalksFinal n h ↔ w.final = h := by
  simp only [dsfWalksFinal, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun ⟨_, hf⟩ ↦ hf, fun hf ↦ ⟨⟨w.1, fun i ↦ ⟨w.2 i, hf ▸ w.step_le_final_add i⟩, rfl⟩, hf⟩⟩

/-- The finite set of `n`-step DSF excursions. -/
noncomputable def dsfExcursions (n : ℕ) : Finset (DsfSteps n) := by
  classical exact (dsfWalksFinal n (-1)).filter DsfSteps.IsExcursion

/-- The finite set of `n`-step DSF bridges. -/
noncomputable def dsfBridges (n : ℕ) : Finset (DsfSteps n) := dsfWalksFinal n 0

/-- The finite set of `n`-step DSF arches of tilt `h`. -/
noncomputable def dsfArches (n h : ℕ) : Finset (DsfSteps n) := by
  classical exact (dsfWalksFinal n (h : ℤ)).filter fun w ↦ w.IsArch h

/-- The finite set of `n`-step strict DSF arches of tilt `h`. -/
noncomputable def dsfStrictArches (n h : ℕ) : Finset (DsfSteps n) := by
  classical exact (dsfWalksFinal n (h : ℤ)).filter fun w ↦ w.IsStrictArch h

/-- The finite set of `n`-step strict drops of depth `k`. -/
noncomputable def dsfStrictDrops (n k : ℕ) : Finset (DsfSteps n) := by
  classical exact (dsfWalksFinal n (-(k : ℤ))).filter fun w ↦ w.IsStrictDrop k

@[simp, grind =] theorem mem_dsfExcursions {n : ℕ} {w : DsfSteps n} :
    w ∈ dsfExcursions n ↔ w.IsExcursion := by
  classical simpa [dsfExcursions] using fun h ↦ h.2.1

@[simp, grind =] theorem mem_dsfBridges {n : ℕ} {w : DsfSteps n} :
    w ∈ dsfBridges n ↔ w.IsBridge := by simp [dsfBridges, DsfSteps.IsBridge]

@[simp, grind =] theorem mem_dsfArches {n h : ℕ} {w : DsfSteps n} :
    w ∈ dsfArches n h ↔ w.IsArch h := by classical simpa [dsfArches] using fun hx ↦ hx.1

@[simp, grind =] theorem mem_dsfStrictArches {n h : ℕ} {w : DsfSteps n} :
    w ∈ dsfStrictArches n h ↔ w.IsStrictArch h := by
  classical simpa [dsfStrictArches] using fun hx ↦ hx.2.1

@[simp, grind =] theorem mem_dsfStrictDrops {n k : ℕ} {w : DsfSteps n} :
    w ∈ dsfStrictDrops n k ↔ w.IsStrictDrop k := by
  classical simpa [dsfStrictDrops] using fun hx ↦ hx.1

/-- The step-weight formal Laurent series $P(u) = \sum_{j \ge -1} p_j u^j \in R((u))$. -/
def dsfLaurent {R : Type*} [Zero R] (p : ℤ → R) : HahnSeries ℤ R :=
  HahnSeries.ofSuppBddBelow (fun j : ℤ ↦ if -1 ≤ j then p j else 0)
    ⟨-1, fun j hj ↦ by by_contra hlt; exact hj (ite_eq_right hlt)⟩

theorem dsfLaurent_def {R : Type*} [Zero R] (p : ℤ → R) :
    dsfLaurent p = HahnSeries.ofSuppBddBelow (fun j : ℤ ↦ if -1 ≤ j then p j else 0)
      ⟨-1, fun j hj ↦ by by_contra hlt; exact hj (ite_eq_right hlt)⟩ := rfl

@[simp, grind =] theorem coeff_dsfLaurent {R : Type*} [Zero R] (p : ℤ → R) (j : ℤ) :
    (dsfLaurent p).coeff j = if -1 ≤ j then p j else 0 :=
  congrFun HahnSeries.coeff_ofSuppBddBelow j

/-- The walk-weight coefficient $P_{\ell, h} := [u^h] P(u)^\ell$. -/
noncomputable def dsfCoeff {R : Type*} [CommSemiring R] (p : ℤ → R) (ℓ : ℕ) (h : ℤ) : R :=
  (dsfLaurent p ^ ℓ).coeff h

theorem dsfCoeff_def {R : Type*} [CommSemiring R] (p : ℤ → R) (ℓ : ℕ) (h : ℤ) :
    dsfCoeff p ℓ h = (dsfLaurent p ^ ℓ).coeff h := rfl

@[simp] theorem dsfCoeff_zero {R : Type*} [CommSemiring R] (p : ℤ → R) (h : ℤ) :
    dsfCoeff p 0 h = if h = 0 then 1 else 0 := by
  rw [dsfCoeff_def, pow_zero, HahnSeries.coeff_one]; by_cases hh : h = 0 <;> simp [hh]

theorem dsfCoeff_eq_zero_of_lt_neg {R : Type*} [CommSemiring R] (p : ℤ → R) (ℓ : ℕ) {h : ℤ}
    (hh : h < -(ℓ : ℤ)) : dsfCoeff p ℓ h = 0 := by
  induction ℓ generalizing h with
  | zero => rw [dsfCoeff_zero, ite_eq_right (by omega)]
  | succ ℓ ih =>
    rw [dsfCoeff_def, pow_succ, HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = h := (Finset.mem_antidiagonal.mp hx).2.2
    by_cases h2 : -1 ≤ x.2
    · rw [← dsfCoeff_def, ih (by omega : x.1 < -(ℓ : ℤ)), zero_mul]
    · rw [coeff_dsfLaurent, ite_eq_right h2, mul_zero]

private theorem dsfCoeff_succ {R : Type*} [CommSemiring R] (p : ℤ → R) (ℓ : ℕ) (h : ℤ) :
    dsfCoeff p (ℓ + 1) h =
      ∑ b ∈ Finset.Icc (-1 : ℤ) (h + (ℓ : ℤ)), dsfCoeff p ℓ (h - b) * p b := by
  rw [dsfCoeff_def, pow_succ, HahnSeries.coeff_mul]
  let S := (Finset.Icc (-1 : ℤ) (h + (ℓ : ℤ))).image fun b ↦ (h - b, b)
  have hsub : Finset.antidiagonal (dsfLaurent p ^ ℓ).isPWO_support
      (dsfLaurent p).isPWO_support h ⊆ S := fun x hx ↦ by
    rcases Finset.mem_antidiagonal.mp hx with ⟨hx1, hx2, hsum⟩
    have hb1 : -1 ≤ x.2 := by by_contra hlt; exact hx2 (by rw [coeff_dsfLaurent, ite_eq_right hlt])
    have ha : -(ℓ : ℤ) ≤ x.1 := by
      by_contra hlt; exact hx1 (dsfCoeff_eq_zero_of_lt_neg p ℓ (by omega))
    exact Finset.mem_image.mpr ⟨x.2, Finset.mem_Icc.mpr ⟨hb1, by omega⟩, Prod.ext (by omega) rfl⟩
  rw [Finset.sum_subset hsub fun x hxS hx ↦ by
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, not_and_or, not_not] at hx
      rcases hx with h1 | h2 | h3
      · rw [h1, zero_mul]
      · rw [h2, mul_zero]
      · rcases Finset.mem_image.mp hxS with ⟨b, _, rfl⟩; exact absurd (sub_add_cancel h b) h3,
    Finset.sum_image fun _ _ _ _ heq ↦ congrArg Prod.snd heq]
  exact Finset.sum_congr rfl fun b hb ↦ by
    rw [dsfCoeff_def, coeff_dsfLaurent, ite_eq_left (Finset.mem_Icc.mp hb).1]

private lemma DsfSteps.eq_nil (w : DsfSteps 0) : w = DsfSteps.nil :=
  Subtype.ext (funext fun i ↦ Fin.elim0 i)

/-- **Combinatorial expansion of `dsfCoeff`.** For every commutative semiring $R$, step-weight
function $p : \mathbb{Z} \to R$, length $\ell \in \mathbb{N}$, and endpoint $h \in \mathbb{Z}$,
$P_{\ell, h} = [u^h] P(u)^\ell$ equals the finite sum of walk weights over all $\ell$-step DSF
walks ending at $h$. -/
theorem dsfCoeff_eq_sum_dsfSteps {R : Type*} [CommSemiring R] (p : ℤ → R) (ℓ : ℕ) (h : ℤ) :
    dsfCoeff p ℓ h = ∑ w ∈ dsfWalksFinal ℓ h, w.weight p := by
  induction ℓ generalizing h with
  | zero =>
    rw [dsfCoeff_zero]; by_cases hh : h = 0
    · subst hh; rw [ite_eq_left rfl, show dsfWalksFinal 0 0 = {DsfSteps.nil} from by
        ext w; simp [w.eq_nil], Finset.sum_singleton, DsfSteps.weight_nil]
    · rw [ite_eq_right hh, show dsfWalksFinal 0 h = ∅ from by
        ext w; simp [mem_dsfWalksFinal, show w.final = 0 from by simp [DsfSteps.final], Ne.symm hh],
        Finset.sum_empty]
  | succ ℓ ih =>
    rw [dsfCoeff_succ]; simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_sigma' (Finset.Icc (-1 : ℤ) (h + (ℓ : ℤ)))
      (fun b ↦ dsfWalksFinal ℓ (h - b)) (fun b w ↦ w.weight p * p b)]
    refine Finset.sum_bij (fun x hx ↦ (⟨Fin.snoc x.2.1 x.1, fun i ↦ Fin.lastCases
      (by simpa using (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1).1)
      (fun j ↦ by simpa using x.2.2 j) i⟩ : DsfSteps (ℓ + 1)))
      (fun x hx ↦ mem_dsfWalksFinal.mpr (by
        have hw := mem_dsfWalksFinal.mp (Finset.mem_sigma.mp hx).2
        simp only [DsfSteps.final, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        have : ∑ i : Fin ℓ, x.2.1 i = h - x.1 := hw; omega))
      (fun ⟨b₁, w₁⟩ _ ⟨b₂, w₂⟩ _ heq ↦ by
        have hval := congrArg Subtype.val heq
        obtain rfl : b₁ = b₂ := by simpa using congrFun hval (Fin.last ℓ)
        obtain rfl : w₁ = w₂ := Subtype.ext (funext fun j ↦ by simpa using congrFun hval j.castSucc)
        rfl)
      (fun w hw ↦ by
        have hfin := mem_dsfWalksFinal.mp hw
        let b : ℤ := w.1 (Fin.last ℓ)
        let u : DsfSteps ℓ := ⟨fun i ↦ w.1 i.castSucc, fun i ↦ w.2 i.castSucc⟩
        have hu : u.final = h - b := by
          have : w.final = u.final + b := by simp [DsfSteps.final, u, b, Fin.sum_univ_castSucc]
          omega
        exact ⟨⟨b, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨w.2 (Fin.last ℓ),
          by change b ≤ h + (ℓ : ℤ); have := u.neg_le_final; omega⟩, mem_dsfWalksFinal.mpr hu⟩,
          Subtype.ext (funext fun i ↦ Fin.lastCases (by simp [b]) (fun j ↦ by simp [u]) i)⟩)
      (fun ⟨b, w⟩ _ ↦ by simp [DsfSteps.weight, Fin.prod_univ_castSucc])

end DsfWalks

/-! ### Walk concatenation, first-passage decompositions, and excursion series -/

section WalkDecompositions

private def DsfSteps.join {n r : ℕ} (hr : r ≤ n) (w₁ : DsfSteps r) (w₂ : DsfSteps (n - r)) :
    DsfSteps n :=
  ⟨fun i ↦ if hi : i.1 < r then w₁.1 ⟨i.1, hi⟩ else w₂.1 ⟨i.1 - r, by omega⟩,
    fun i ↦ by dsimp only; split_ifs <;> [exact w₁.2 _; exact w₂.2 _]⟩

private def DsfSteps.take {n : ℕ} (w : DsfSteps n) (r : ℕ) (hr : r ≤ n) : DsfSteps r :=
  ⟨fun i ↦ w.1 ⟨i.1, lt_of_lt_of_le i.isLt hr⟩, fun i ↦ w.2 ⟨i.1, lt_of_lt_of_le i.isLt hr⟩⟩

private def DsfSteps.drop {n : ℕ} (w : DsfSteps n) (r : ℕ) (hr : r ≤ n) : DsfSteps (n - r) :=
  ⟨fun i ↦ w.1 ⟨r + i.1, by omega⟩, fun i ↦ w.2 ⟨r + i.1, by omega⟩⟩

private def DsfSteps.cons {n : ℕ} (j : ℤ) (hj : -1 ≤ j) (w : DsfSteps n) : DsfSteps (n + 1) :=
  ⟨Fin.cons j w.1, fun i ↦ Fin.cases hj (fun k ↦ w.2 k) i⟩

private theorem DsfSteps.pos_join_left {n r : ℕ} (hr : r ≤ n) (w₁ : DsfSteps r)
    (w₂ : DsfSteps (n - r)) {k : ℕ} (hk : k ≤ r) : (DsfSteps.join hr w₁ w₂).pos k = w₁.pos k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [DsfSteps.pos_succ _ (by omega : k < n), ih (by omega), DsfSteps.pos_succ _ (by omega)]
    simp [DsfSteps.join, show k < r by omega]

private theorem DsfSteps.pos_join_right {n r : ℕ} (hr : r ≤ n) (w₁ : DsfSteps r)
    (w₂ : DsfSteps (n - r)) {k : ℕ} (hk : k ≤ n - r) :
    (DsfSteps.join hr w₁ w₂).pos (r + k) = w₁.final + w₂.pos k := by
  induction k with
  | zero => simpa using DsfSteps.pos_join_left hr w₁ w₂ le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, DsfSteps.pos_succ _ (by omega : r + k < n), ih (by omega),
      DsfSteps.pos_succ _ (by omega : k < n - r), add_assoc]
    simp [DsfSteps.join, show ¬ r + k < r by omega]

private theorem DsfSteps.final_join {n r : ℕ} (hr : r ≤ n) (w₁ : DsfSteps r)
    (w₂ : DsfSteps (n - r)) : (DsfSteps.join hr w₁ w₂).final = w₁.final + w₂.final := by
  have := DsfSteps.pos_join_right hr w₁ w₂ le_rfl
  rwa [Nat.add_sub_of_le hr, DsfSteps.pos_self, DsfSteps.pos_self] at this

private theorem DsfSteps.weight_join {R : Type*} [CommSemiring R] (p : ℤ → R) {n r : ℕ}
    (hr : r ≤ n) (w₁ : DsfSteps r) (w₂ : DsfSteps (n - r)) :
    (DsfSteps.join hr w₁ w₂).weight p = w₁.weight p * w₂.weight p := by
  rw [DsfSteps.weight,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < r)]
  congr 1
  · refine Finset.prod_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi ↦ by simp [DsfSteps.join, (Finset.mem_filter.mp hi).2])
  · refine Finset.prod_bij
      (fun i hi ↦ (⟨i.1 - r, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - r)))
      (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - r = i₂.1 - r := congrArg Fin.val h; exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨r + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Fin.ext (by simp)⟩) (fun i hi ↦ by simp [DsfSteps.join, (Finset.mem_filter.mp hi).2])

private theorem DsfSteps.pos_take {n : ℕ} (w : DsfSteps n) {r : ℕ} (hr : r ≤ n) {k : ℕ}
    (hk : k ≤ r) : (w.take r hr).pos k = w.pos k := by
  induction k with
  | zero => simp
  | succ k ih => rw [DsfSteps.pos_succ _ (by omega : k < r), ih (by omega), DsfSteps.pos_succ]; rfl

private theorem DsfSteps.pos_drop {n : ℕ} (w : DsfSteps n) {r : ℕ} (hr : r ≤ n) {k : ℕ}
    (hk : k ≤ n - r) : (w.drop r hr).pos k = w.pos (r + k) - w.pos r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [DsfSteps.pos_succ _ (by omega : k < n - r), ih (by omega), ← Nat.add_assoc,
      DsfSteps.pos_succ _ (by omega : r + k < n)]; simp only [DsfSteps.drop]; ring

private theorem DsfSteps.pos_cons_succ {n : ℕ} (j : ℤ) (hj : -1 ≤ j) (w : DsfSteps n) {k : ℕ}
    (hk : k ≤ n) : (w.cons j hj).pos (k + 1) = j + w.pos k := by
  induction k with
  | zero => simp [DsfSteps.pos_succ _ (Nat.zero_lt_succ n), DsfSteps.cons]
  | succ k ih =>
    rw [DsfSteps.pos_succ _ (by omega : k + 1 < n + 1), ih (by omega),
      DsfSteps.pos_succ _ (by omega : k < n), add_assoc]; rfl

private theorem DsfSteps.exists_pos_eq_neg {n : ℕ} (w : DsfSteps n) {t : ℕ} (ht : t ≤ n) {m : ℕ}
    (hm : w.pos t ≤ -(m : ℤ)) : ∃ r ≤ t, w.pos r = -(m : ℤ) := by
  induction t with
  | zero => simp at hm; exact ⟨0, le_rfl, by simp [show m = 0 by omega]⟩
  | succ t ih =>
    by_cases hp : w.pos t ≤ -(m : ℤ)
    · obtain ⟨r, hr, heq⟩ := ih (by omega) hp; exact ⟨r, by omega, heq⟩
    · have := w.pos_succ (by omega : t < n); have := w.2 ⟨t, by omega⟩
      exact ⟨t + 1, le_rfl, by omega⟩

private theorem DsfSteps.exists_first_neg {n : ℕ} (w : DsfSteps n) {m : ℕ}
    (hm : w.final ≤ -(m : ℤ)) :
    ∃ r ≤ n, w.pos r = -(m : ℤ) ∧ ∀ j < r, -(m : ℤ) < w.pos j := by
  classical
  have hex : ∃ r, r ≤ n ∧ w.pos r = -(m : ℤ) := w.exists_pos_eq_neg le_rfl (by simpa using hm)
  have hr := Nat.find_spec hex
  refine ⟨Nat.find hex, hr.1, hr.2, fun j hj ↦ ?_⟩
  by_contra hle
  obtain ⟨r', hr'j, hr'eq⟩ := w.exists_pos_eq_neg (by omega : j ≤ n) (not_lt.mp hle)
  exact Nat.find_min hex (lt_of_le_of_lt hr'j hj) ⟨by omega, hr'eq⟩

private theorem uniq_join_split {n r₁ r₂ : ℕ} (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n)
    {w₁ : DsfSteps r₁} {u₁ : DsfSteps (n - r₁)} {w₂ : DsfSteps r₂} {u₂ : DsfSteps (n - r₂)}
    (heq : DsfSteps.join hr₁ w₁ u₁ = DsfSteps.join hr₂ w₂ u₂)
    (h12 : r₁ < r₂ → w₁.final ≠ w₂.pos r₁) (h21 : r₂ < r₁ → w₂.final ≠ w₁.pos r₂) : r₁ = r₂ := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := congrArg (fun x : DsfSteps n ↦ x.pos r₁) heq
    rw [DsfSteps.pos_join_left hr₁ w₁ u₁ le_rfl, DsfSteps.pos_self,
      DsfSteps.pos_join_left hr₂ w₂ u₂ (le_of_lt hlt)] at h; exact h12 hlt h
  · have h := congrArg (fun x : DsfSteps n ↦ x.pos r₂) heq
    rw [DsfSteps.pos_join_left hr₁ w₁ u₁ (le_of_lt hgt), DsfSteps.pos_join_left hr₂ w₂ u₂ le_rfl,
      DsfSteps.pos_self] at h; exact h21 hgt h.symm

private theorem sum_concat_split {R : Type*} [CommSemiring R] (p : ℤ → R) (n : ℕ)
    (S : Finset (DsfSteps n)) (A B : ∀ k : ℕ, Finset (DsfSteps k))
    (hclosed : ∀ r (hr : r ≤ n) (w₁ : DsfSteps r) (w₂ : DsfSteps (n - r)),
      w₁ ∈ A r → w₂ ∈ B (n - r) → DsfSteps.join hr w₁ w₂ ∈ S)
    (huniq : ∀ r₁ (hr₁ : r₁ ≤ n) (w₁ : DsfSteps r₁) (u₁ : DsfSteps (n - r₁))
      r₂ (hr₂ : r₂ ≤ n) (w₂ : DsfSteps r₂) (u₂ : DsfSteps (n - r₂)),
      w₁ ∈ A r₁ → u₁ ∈ B (n - r₁) → w₂ ∈ A r₂ → u₂ ∈ B (n - r₂) →
      DsfSteps.join hr₁ w₁ u₁ = DsfSteps.join hr₂ w₂ u₂ → r₁ = r₂)
    (hdecomp : ∀ w ∈ S, ∃ r : ℕ, ∃ hr : r ≤ n, w.take r hr ∈ A r ∧ w.drop r hr ∈ B (n - r)) :
    (∑ w ∈ S, w.weight p) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ w₁ ∈ A ij.1, w₁.weight p) * (∑ w₂ ∈ B ij.2, w₂.weight p) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (∑ w₁ ∈ A i, w₁.weight p) * (∑ w₂ ∈ B j, w₂.weight p)) n]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [show (∑ r ∈ Finset.range (n + 1),
        ∑ w₁ ∈ A r, ∑ w₂ ∈ B (n - r), w₁.weight p * w₂.weight p) =
      ∑ x ∈ (Finset.range (n + 1)).sigma (fun r ↦ (A r).product (B (n - r))),
        x.2.1.weight p * x.2.2.weight p from by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_product (s := A r) (t := B (n - r))
      (f := fun xy : DsfSteps r × DsfSteps (n - r) ↦ xy.1.weight p * xy.2.weight p)).symm]
  symm
  refine Finset.sum_bij (fun x hx ↦ DsfSteps.join
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)) x.2.1 x.2.2)
    (fun ⟨r, w₁, w₂⟩ hx ↦ let h1 := Finset.mem_sigma.mp hx; let h2 := Finset.mem_product.mp h1.2
      hclosed r (Nat.lt_succ_iff.mp (Finset.mem_range.mp h1.1)) w₁ w₂ h2.1 h2.2)
    (fun ⟨r₁, w₁, u₁⟩ hx₁ ⟨r₂, w₂, u₂⟩ hx₂ heq ↦ by
      have hm₁ := Finset.mem_sigma.mp hx₁; have hp₁ := Finset.mem_product.mp hm₁.2
      have hm₂ := Finset.mem_sigma.mp hx₂; have hp₂ := Finset.mem_product.mp hm₂.2
      have hr₁ : r₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁.1)
      have hr₂ : r₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂.1)
      obtain rfl := huniq r₁ hr₁ w₁ u₁ r₂ hr₂ w₂ u₂ hp₁.1 hp₁.2 hp₂.1 hp₂.2 heq
      have hval := congrArg Subtype.val heq
      obtain rfl : w₁ = w₂ := Subtype.ext (funext fun j ↦ by
        simpa [DsfSteps.join, j.isLt] using congrFun hval ⟨j.1, lt_of_lt_of_le j.isLt hr₁⟩)
      obtain rfl : u₁ = u₂ := Subtype.ext (funext fun j ↦ by
        simpa [DsfSteps.join, show ¬ r₁ + j.1 < r₁ by omega] using
          congrFun hval ⟨r₁ + j.1, by omega⟩)
      rfl)
    (fun w hw ↦ by
      obtain ⟨r, hrn, hw₁, hw₂⟩ := hdecomp w hw
      refine ⟨⟨r, w.take r hrn, w.drop r hrn⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrn), Finset.mem_product.mpr ⟨hw₁, hw₂⟩⟩,
        Subtype.ext (funext fun i ↦ by
          dsimp only [DsfSteps.join]; split_ifs with hi
          · rfl
          · simp [DsfSteps.drop, Nat.add_sub_of_le (not_lt.mp hi)])⟩)
    (fun ⟨r, w₁, w₂⟩ hx ↦ (DsfSteps.weight_join p
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)) w₁ w₂).symm)

private theorem sum_first_step_strictDrop {R : Type*} [CommSemiring R] (p : ℤ → R) {h : ℤ}
    (hh : -1 ≤ h) (n : ℕ) (S : Finset (DsfSteps (n + 1)))
    (hS : ∀ w : DsfSteps (n + 1), w ∈ S ↔ w.final = h ∧ ∀ m, 0 < m → m < n + 1 → h < w.pos m) :
    (∑ w ∈ S, w.weight p) =
      ∑ k ∈ Finset.range (n + 1), p (h + (k : ℤ)) * ∑ t ∈ dsfStrictDrops n k, t.weight p := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' (Finset.range (n + 1)) (fun k ↦ dsfStrictDrops n k)
    (fun k t ↦ p (h + (k : ℤ)) * t.weight p)]
  symm
  refine Finset.sum_bij (fun x _ ↦ x.2.cons (h + (x.1 : ℤ)) (by omega))
    (fun x hx ↦ by
      have hd := mem_dsfStrictDrops.mp (Finset.mem_sigma.mp hx).2
      rw [hS]; refine ⟨?_, fun m hm1 hm2 ↦ ?_⟩
      · simp only [DsfSteps.final, DsfSteps.cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        change h + x.1 + x.2.final = h; rw [hd.1]; ring
      · rcases m with _ | m
        · omega
        · rw [DsfSteps.pos_cons_succ _ _ x.2 (by omega : m ≤ n)]; have := hd.2 m (by omega); omega)
    (fun ⟨k₁, t₁⟩ _ ⟨k₂, t₂⟩ _ heq ↦ by
      have hval := congrArg Subtype.val heq
      obtain rfl : k₁ = k₂ := by have := congrFun hval 0; simp [DsfSteps.cons] at this; omega
      obtain rfl : t₁ = t₂ := Subtype.ext (funext fun i ↦ by
        simpa [DsfSteps.cons] using congrFun hval i.succ)
      rfl)
    (fun w hw ↦ by
      rcases (hS w).mp hw with ⟨hfin, hpos⟩; let j : ℤ := w.1 0
      have hj_ge : h ≤ j := by
        rcases n with _ | n'
        · have hf : w.final = j := by simp [DsfSteps.final, j]
          omega
        · have h1 := hpos 1 (by omega) (by omega)
          have hp1 : w.pos 1 = j := by
            rw [DsfSteps.pos_succ _ (by omega), DsfSteps.pos_zero, zero_add]; rfl
          omega
      let k : ℕ := (j - h).toNat
      let t : DsfSteps n := ⟨fun i ↦ w.1 i.succ, fun i ↦ w.2 i.succ⟩
      have ht_fin : t.final = -(k : ℤ) := by
        have : w.final = j + t.final := by simp [DsfSteps.final, j, t, Fin.sum_univ_succ]
        omega
      have ht_drop : t.IsStrictDrop k := ⟨ht_fin, fun m hm ↦ by
        have hw_eq : w = t.cons j (w.2 0) :=
          Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        have hp : w.pos (m + 1) = j + t.pos m := by
          conv_lhs => rw [hw_eq]; exact DsfSteps.pos_cons_succ j (w.2 0) t (le_of_lt hm)
        have := hpos (m + 1) (by omega) (by omega); omega⟩
      have hkn : k < n + 1 := by have hneg : -(n : ℤ) ≤ t.final := t.neg_le_final; omega
      refine ⟨⟨k, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hkn,
        mem_dsfStrictDrops.mpr ht_drop⟩, Subtype.ext (funext fun i ↦
          Fin.cases (by simp [DsfSteps.cons, j, k]; omega) (fun _ ↦ rfl) i)⟩)
    (fun x _ ↦ by simp [DsfSteps.weight, DsfSteps.cons, Fin.prod_univ_succ])

end WalkDecompositions

section ExcursionSeries

/-- The shifted step-weight formal power series $\phi_p(X) := \sum_{k=0}^\infty p_{k-1} X^k \in
R\llbracket X \rrbracket$. -/
noncomputable def dsfShiftSeries {R : Type*} (p : ℤ → R) : R⟦X⟧ :=
  PowerSeries.mk fun k : ℕ ↦ p ((k : ℤ) - 1)

theorem dsfShiftSeries_def {R : Type*} (p : ℤ → R) :
    dsfShiftSeries p = PowerSeries.mk fun k : ℕ ↦ p ((k : ℤ) - 1) := rfl

variable {R : Type*} [CommRing R]

@[simp, grind =] theorem coeff_dsfShiftSeries (p : ℤ → R) (k : ℕ) :
    coeff k (dsfShiftSeries p) = p ((k : ℤ) - 1) := PowerSeries.coeff_mk k _

@[simp, grind =] theorem constantCoeff_dsfShiftSeries (p : ℤ → R) :
    constantCoeff (dsfShiftSeries p) = p (-1) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dsfShiftSeries]; norm_num

/-- The excursion generating series $U(s) \in R\llbracket s \rrbracket$, defined unconditionally
as `PowerSeries.implicitTreeSeries (dsfShiftSeries p)`. -/
noncomputable def dsfExcursionSeries (p : ℤ → R) : R⟦X⟧ :=
  PowerSeries.implicitTreeSeries (dsfShiftSeries p)

theorem dsfExcursionSeries_def (p : ℤ → R) :
    dsfExcursionSeries p = PowerSeries.implicitTreeSeries (dsfShiftSeries p) := rfl

@[simp, grind =] theorem constantCoeff_dsfExcursionSeries (p : ℤ → R) :
    constantCoeff (dsfExcursionSeries p) = 0 :=
  PowerSeries.constantCoeff_implicitTreeSeries (dsfShiftSeries p)

theorem hasSubst_dsfExcursionSeries (p : ℤ → R) : HasSubst (dsfExcursionSeries p) :=
  PowerSeries.hasSubst_implicitTreeSeries (dsfShiftSeries p)

@[simp] theorem coeff_one_dsfExcursionSeries (p : ℤ → R) :
    coeff 1 (dsfExcursionSeries p) = p (-1) := by
  rw [dsfExcursionSeries_def, PowerSeries.coeff_one_implicitTreeSeries,
    constantCoeff_dsfShiftSeries]

/-- **Functional equation for the excursion series.** Over any commutative ring $R$,
$U(s) = s \sum_{k=0}^\infty p_{k-1} U(s)^k$. -/
theorem dsfExcursionSeries_eq (p : ℤ → R) :
    dsfExcursionSeries p = X * (dsfShiftSeries p).subst (dsfExcursionSeries p) :=
  PowerSeries.implicitTreeSeries_eq_X_mul_subst (dsfShiftSeries p)

/-- **Characterization of the excursion series.** $U = \mathrm{dsfExcursionSeries}\ p$ iff
$U(0) = 0$ and $U(s) = s \cdot \phi_p(U(s))$. -/
theorem eq_dsfExcursionSeries_iff (p : ℤ → R) {U : R⟦X⟧} :
    U = dsfExcursionSeries p ↔ constantCoeff U = 0 ∧ U = X * (dsfShiftSeries p).subst U :=
  PowerSeries.eq_implicitTreeSeries_iff (dsfShiftSeries p)

/-- **Existence and uniqueness of the excursion series** over any commutative ring $R$. -/
theorem existsUnique_dsfExcursionSeries (p : ℤ → R) :
    ∃! U : R⟦X⟧, constantCoeff U = 0 ∧ U = X * (dsfShiftSeries p).subst U :=
  PowerSeries.existsUnique_eq_X_mul_subst_of_commRing (dsfShiftSeries p)

@[simp] theorem map_dsfShiftSeries {S : Type*} [CommRing S] (f : R →+* S) (p : ℤ → R) :
    (dsfShiftSeries p).map f = dsfShiftSeries (fun j ↦ f (p j)) := by ext k; simp

@[simp] theorem map_dsfExcursionSeries {S : Type*} [CommRing S] (f : R →+* S) (p : ℤ → R) :
    (dsfExcursionSeries p).map f = dsfExcursionSeries (fun j ↦ f (p j)) := by
  rw [dsfExcursionSeries_def, PowerSeries.map_implicitTreeSeries, map_dsfShiftSeries,
    dsfExcursionSeries_def]

private noncomputable def combExcursionSeries (p : ℤ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w ∈ dsfExcursions n, w.weight p

private theorem coeff_pow_combExcursionSeries (p : ℤ → R) (k n : ℕ) :
    coeff n (combExcursionSeries p ^ k) = ∑ w ∈ dsfStrictDrops n k, w.weight p := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]; by_cases hn : n = 0
    · subst hn; simp [show dsfStrictDrops 0 0 = {DsfSteps.nil} from by
        ext w; simp [DsfSteps.isStrictDrop_zero_iff, w.eq_nil]]
    · simp [hn, show dsfStrictDrops n 0 = ∅ from by
        ext w; simp [DsfSteps.isStrictDrop_zero_iff, hn]]
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul]; simp_rw [ih, combExcursionSeries, PowerSeries.coeff_mk]
    symm
    refine sum_concat_split p n (dsfStrictDrops n (k + 1)) dsfExcursions
      (fun s ↦ dsfStrictDrops s k)
      (fun r hr w₁ w₂ hw₁ hw₂ ↦ by
        rw [mem_dsfExcursions] at hw₁; rw [mem_dsfStrictDrops] at hw₂ ⊢
        refine ⟨by rw [DsfSteps.final_join, hw₁.2.1, hw₂.1]; push_cast; ring, fun m hm ↦ ?_⟩
        by_cases hmr : m < r
        · rw [DsfSteps.pos_join_left hr w₁ w₂ (le_of_lt hmr)]; have := hw₁.2.2 m hmr; omega
        · rw [show m = r + (m - r) by omega, DsfSteps.pos_join_right hr w₁ w₂ (by omega), hw₁.2.1]
          have := hw₂.2 (m - r) (by omega); omega)
      (fun r₁ hr₁ w₁ _ r₂ hr₂ w₂ _ hw₁ _ hw₂ _ heq ↦ uniq_join_split hr₁ hr₂ heq
        (fun hlt ↦ by have := ((DsfSteps.isExcursion_iff_isStrictDrop_one _).mp
                        (mem_dsfExcursions.mp hw₁)).1
                      have := ((DsfSteps.isExcursion_iff_isStrictDrop_one _).mp
                        (mem_dsfExcursions.mp hw₂)).2 r₁ hlt; omega)
        (fun hgt ↦ by have := ((DsfSteps.isExcursion_iff_isStrictDrop_one _).mp
                        (mem_dsfExcursions.mp hw₂)).1
                      have := ((DsfSteps.isExcursion_iff_isStrictDrop_one _).mp
                        (mem_dsfExcursions.mp hw₁)).2 r₂ hgt; omega))
      (fun w hw ↦ by
        have hd := mem_dsfStrictDrops.mp hw
        obtain ⟨r, hrn, hrpos, hrmin⟩ := w.exists_first_neg (m := 1) (by have := hd.1; omega)
        refine ⟨r, hrn, mem_dsfExcursions.mpr ((DsfSteps.isExcursion_iff_isStrictDrop_one _).mpr
          ⟨by rw [← DsfSteps.pos_self, DsfSteps.pos_take w hrn le_rfl, hrpos],
            fun m hm ↦ by rw [DsfSteps.pos_take w hrn (le_of_lt hm)]; exact hrmin m hm⟩),
          mem_dsfStrictDrops.mpr ⟨by
            rw [← DsfSteps.pos_self, DsfSteps.pos_drop w hrn le_rfl, Nat.add_sub_of_le hrn,
              DsfSteps.pos_self, hd.1, hrpos]; push_cast; ring, fun m hm ↦ by
            rw [DsfSteps.pos_drop w hrn (le_of_lt hm), hrpos]
            have := hd.2 (r + m) (by omega); push_cast at this ⊢; omega⟩⟩)

private theorem combExcursionSeries_eq_dsfExcursionSeries (p : ℤ → R) :
    combExcursionSeries p = dsfExcursionSeries p := by
  rw [eq_dsfExcursionSeries_iff]
  have hE0 : constantCoeff (combExcursionSeries p) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, combExcursionSeries, PowerSeries.coeff_mk]
    simp [show dsfExcursions 0 = ∅ from by ext w; simp [DsfSteps.IsExcursion]]
  refine ⟨hE0, PowerSeries.ext fun m ↦ ?_⟩
  rcases m with _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hE0, PowerSeries.coeff_zero_X_mul]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_subst_eq_sum_range _ hE0 n]
    simp_rw [coeff_dsfShiftSeries, smul_eq_mul, coeff_pow_combExcursionSeries]
    rw [combExcursionSeries, PowerSeries.coeff_mk,
      sum_first_step_strictDrop p (h := -1) le_rfl n (dsfExcursions (n + 1)) (fun w ↦ by
        rw [mem_dsfExcursions, DsfSteps.IsExcursion]
        refine ⟨fun ⟨_, hf, hp⟩ ↦ ⟨hf, fun m _ hm ↦ by have := hp m hm; omega⟩,
          fun ⟨hf, hp⟩ ↦ ⟨by omega, hf, fun m hm ↦ ?_⟩⟩
        rcases m with _ | m
        · simp
        · have := hp (m + 1) (by omega) hm; omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm (-1 : ℤ) (k : ℤ), sub_eq_add_neg]

/-- **Combinatorial agreement for powers of the excursion series.** For every $k, n \in \mathbb{N}$,
$[s^n] U(s)^k$ equals the sum of weights of all $n$-step strict drops of depth $k$. -/
theorem coeff_pow_dsfExcursionSeries_eq_sum_strictDrops (p : ℤ → R) (k n : ℕ) :
    coeff n (dsfExcursionSeries p ^ k) = ∑ w ∈ dsfStrictDrops n k, w.weight p := by
  rw [← combExcursionSeries_eq_dsfExcursionSeries, coeff_pow_combExcursionSeries]

/-- **Combinatorial agreement for the excursion series.** For every $n \in \mathbb{N}$, $[s^n] U(s)$
equals the sum of weights of all $n$-step DSF excursions. -/
theorem coeff_dsfExcursionSeries (p : ℤ → R) (n : ℕ) :
    coeff n (dsfExcursionSeries p) = ∑ w ∈ dsfExcursions n, w.weight p := by
  rw [← combExcursionSeries_eq_dsfExcursionSeries, combExcursionSeries, PowerSeries.coeff_mk]

end ExcursionSeries

/-! ### Cycle lemma and negative-endpoint / bridge generating series -/

section CycleLemma

variable {R : Type*} [CommRing R]

private theorem coe_dsfShiftSeries (p : ℤ → R) :
    (dsfShiftSeries p : LaurentSeries R) = HahnSeries.single 1 1 * dsfLaurent p := by
  ext k; rw [PowerSeries.coeff_coe, HahnSeries.coeff_single_mul, one_mul, coeff_dsfLaurent]
  by_cases hk : k < 0
  · rw [ite_eq_left hk, ite_eq_right (by omega)]
  · rw [ite_eq_right hk, ite_eq_left (by omega), coeff_dsfShiftSeries]; congr 1; omega

/-- Coefficient bridge: $[X^m] \phi_p(X)^\ell = P_{\ell, m - \ell}$. -/
theorem coeff_pow_dsfShiftSeries (p : ℤ → R) (ℓ m : ℕ) :
    coeff m (dsfShiftSeries p ^ ℓ) = dsfCoeff p ℓ ((m : ℤ) - (ℓ : ℤ)) := by
  have hpow : ((dsfShiftSeries p ^ ℓ : R⟦X⟧) : LaurentSeries R) =
      HahnSeries.single (ℓ : ℤ) 1 * dsfLaurent p ^ ℓ := by
    rw [PowerSeries.coe_pow, coe_dsfShiftSeries, mul_pow, HahnSeries.single_pow, one_pow,
      nsmul_eq_mul, mul_one]
  simpa only [PowerSeries.coeff_coe, show ¬ ((m : ℤ) < 0) by omega, ↓reduceIte, Int.natAbs_natCast,
    HahnSeries.coeff_single_mul, one_mul, dsfCoeff_def] using
    congrArg (fun f : LaurentSeries R ↦ f.coeff (m : ℤ)) hpow

/-- **Division-free cycle lemma.** Over any commutative ring $R$, for all $k \ge 1$ and $\ell \in
\mathbb{N}$, $\ell \cdot [s^\ell] U(s)^k = k \cdot P_{\ell, -k}$. -/
theorem nsmul_coeff_pow_dsfExcursionSeries (p : ℤ → R) {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    ℓ • coeff ℓ (dsfExcursionSeries p ^ k) = k • dsfCoeff p ℓ (-(k : ℤ)) := by
  rcases ℓ with _ | n
  · rw [zero_smul, dsfCoeff_zero, ite_eq_right (by omega), smul_zero]
  · by_cases hkn : k ≤ n + 1
    · rw [dsfExcursionSeries_def,
        PowerSeries.nsmul_coeff_succ_implicitTreeSeries_pow (dsfShiftSeries p) hk hkn,
        coeff_pow_dsfShiftSeries]; congr 2; omega
    · have h1 : coeff (n + 1) (dsfExcursionSeries p ^ k) = 0 := PowerSeries.X_pow_dvd_iff.mp
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_dsfExcursionSeries p)) k)
        (n + 1) (by omega)
      rw [h1, dsfCoeff_eq_zero_of_lt_neg p (n + 1) (by omega), smul_zero, smul_zero]

/-- **Cycle lemma over a commutative $\mathbb{Q}$-algebra.** For all $k \ge 1$ and $\ell \ge 1$,
$[s^\ell] U(s)^k = \frac{k}{\ell} P_{\ell, -k}$. -/
theorem coeff_pow_dsfExcursionSeries [Algebra ℚ R] (p : ℤ → R) {k ℓ : ℕ} (hk : 1 ≤ k)
    (hℓ : 1 ≤ ℓ) :
    coeff ℓ (dsfExcursionSeries p ^ k) = ((k : ℚ) / (ℓ : ℚ)) • dsfCoeff p ℓ (-(k : ℤ)) := by
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := nsmul_coeff_pow_dsfExcursionSeries p hk ℓ
  have hcast : ∀ m : ℕ, ∀ r : R, m • r = (m : ℚ) • r := fun m r ↦ by
    rw [nsmul_eq_mul, Algebra.smul_def, map_natCast]
  rw [hcast ℓ, hcast k] at h
  have hinv := congrArg ((ℓ : ℚ)⁻¹ • ·) h
  rwa [smul_smul, inv_mul_cancel₀ hℓ0, one_smul, smul_smul, ← div_eq_inv_mul] at hinv

private theorem sum_dsfCoeff_neg_one (p : ℤ → R) :
    PowerSeries.mk (fun ℓ ↦ dsfCoeff p ℓ (-1)) = X * d⁄dX (dsfExcursionSeries p) := by
  ext ℓ; rcases ℓ with _ | n
  · rw [PowerSeries.coeff_mk, dsfCoeff_zero, ite_eq_right (by omega), PowerSeries.coeff_zero_X_mul]
  · rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    have h := nsmul_coeff_pow_dsfExcursionSeries p (k := 1) le_rfl (n + 1)
    rw [pow_one, one_smul, Nat.cast_one, nsmul_eq_mul, mul_comm] at h
    simpa [Nat.cast_succ] using h.symm

private theorem dsfCoeff_neg_decomp (p : ℤ → R) {m : ℕ} (b : ℤ) (hb : b ≤ -(m : ℤ)) (n : ℕ) :
    dsfCoeff p n b =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff ij.1 (dsfExcursionSeries p ^ m) * dsfCoeff p ij.2 (b + (m : ℤ)) := by
  rw [dsfCoeff_eq_sum_dsfSteps]
  simp_rw [coeff_pow_dsfExcursionSeries_eq_sum_strictDrops, dsfCoeff_eq_sum_dsfSteps]
  refine sum_concat_split p n (dsfWalksFinal n b) (fun r ↦ dsfStrictDrops r m)
    (fun s ↦ dsfWalksFinal s (b + (m : ℤ)))
    (fun r _ w₁ w₂ hw₁ hw₂ ↦ mem_dsfWalksFinal.mpr (by
      rw [DsfSteps.final_join, (mem_dsfStrictDrops.mp hw₁).1, mem_dsfWalksFinal.mp hw₂]; ring))
    (fun r₁ hr₁ w₁ _ r₂ hr₂ w₂ _ hw₁ _ hw₂ _ heq ↦ uniq_join_split hr₁ hr₂ heq
      (fun hlt ↦ by have := (mem_dsfStrictDrops.mp hw₁).1
                    have := (mem_dsfStrictDrops.mp hw₂).2 r₁ hlt; omega)
      (fun hgt ↦ by have := (mem_dsfStrictDrops.mp hw₂).1
                    have := (mem_dsfStrictDrops.mp hw₁).2 r₂ hgt; omega))
    (fun w hw ↦ by
      have hfin := mem_dsfWalksFinal.mp hw
      obtain ⟨r, hrn, hrpos, hrmin⟩ := w.exists_first_neg (m := m) (hfin ▸ hb)
      exact ⟨r, hrn, mem_dsfStrictDrops.mpr
        ⟨by rw [← DsfSteps.pos_self, DsfSteps.pos_take w hrn le_rfl, hrpos],
          fun j hj ↦ by rw [DsfSteps.pos_take w hrn (le_of_lt hj)]; exact hrmin j hj⟩,
        mem_dsfWalksFinal.mpr (by
          rw [← DsfSteps.pos_self, DsfSteps.pos_drop w hrn le_rfl, Nat.add_sub_of_le hrn,
            DsfSteps.pos_self, hfin, hrpos]; ring)⟩)

/-- **Bridge differential identity.** Over any commutative ring $R$,
$s U'(s) = U(s) \sum_{\ell \ge 0} P_{\ell, 0} s^\ell$. -/
theorem X_mul_derivative_dsfExcursionSeries (p : ℤ → R) :
    X * d⁄dX (dsfExcursionSeries p) =
      dsfExcursionSeries p * PowerSeries.mk (fun ℓ ↦ dsfCoeff p ℓ 0) := by
  rw [← sum_dsfCoeff_neg_one]; ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    dsfCoeff_neg_decomp p (m := 1) (-1) (by norm_num) n]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [pow_one, PowerSeries.coeff_mk]; norm_num

/-- **Negative-endpoint generating series.** Over any commutative ring $R$ and for every $k \ge 1$,
$\sum_{\ell \ge 0} P_{\ell, -k} s^\ell = s U(s)^{k - 1} U'(s)$. -/
theorem sum_dsfCoeff_neg_eq (p : ℤ → R) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun ℓ ↦ dsfCoeff p ℓ (-(k : ℤ))) =
      X * dsfExcursionSeries p ^ (k - 1) * d⁄dX (dsfExcursionSeries p) := by
  rw [show X * dsfExcursionSeries p ^ (k - 1) * d⁄dX (dsfExcursionSeries p) =
      dsfExcursionSeries p ^ (k - 1) * (X * d⁄dX (dsfExcursionSeries p)) by ring,
    ← sum_dsfCoeff_neg_one]
  ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    dsfCoeff_neg_decomp p (m := k - 1) (-(k : ℤ)) (by omega) n]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [PowerSeries.coeff_mk]; congr 2; omega

end CycleLemma

/-! ### Arches, formal Wiener–Hopf factorization, and logarithmic identities -/

section ArchesWienerHopf

variable {R : Type*} [CommRing R]

/-- The strict arch generating series $A_h^>(s) = s \sum_{k \ge 0} p_{h + k} U(s)^k \in
R\llbracket s \rrbracket$ of tilt $h \in \mathbb{N}$. -/
noncomputable def strictArchSeries (p : ℤ → R) (h : ℕ) : R⟦X⟧ :=
  X * (PowerSeries.mk fun k : ℕ ↦ p ((h : ℤ) + k)).subst (dsfExcursionSeries p)

theorem strictArchSeries_def (p : ℤ → R) (h : ℕ) :
    strictArchSeries p h =
      X * (PowerSeries.mk fun k : ℕ ↦ p ((h : ℤ) + k)).subst (dsfExcursionSeries p) := rfl

@[simp, grind =] theorem constantCoeff_strictArchSeries (p : ℤ → R) (h : ℕ) :
    constantCoeff (strictArchSeries p h) = 0 := by simp [strictArchSeries]

/-- **Combinatorial agreement for strict arches.** -/
theorem coeff_strictArchSeries (p : ℤ → R) (h n : ℕ) :
    coeff n (strictArchSeries p h) = ∑ w ∈ dsfStrictArches n h, w.weight p := by
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_strictArchSeries]
    simp [show dsfStrictArches 0 h = ∅ from by ext w; simp [DsfSteps.IsStrictArch]]
  · rw [strictArchSeries_def, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_dsfExcursionSeries p) n]
    simp_rw [PowerSeries.coeff_mk, smul_eq_mul, coeff_pow_dsfExcursionSeries_eq_sum_strictDrops]
    exact (sum_first_step_strictDrop p (h := (h : ℤ)) (by omega) n (dsfStrictArches (n + 1) h)
      (fun w ↦ by rw [mem_dsfStrictArches, DsfSteps.IsStrictArch]; simp)).symm

private theorem X_mul_subst_shift (p : ℤ → R) (a : ℤ) :
    X * (PowerSeries.mk fun k : ℕ ↦ p (a + k)).subst (dsfExcursionSeries p) =
      X * C (p a) + dsfExcursionSeries p *
        (X * (PowerSeries.mk fun k : ℕ ↦ p (a + 1 + k)).subst (dsfExcursionSeries p)) := by
  have hshift : (PowerSeries.mk fun k : ℕ ↦ p (a + k)) =
      C (p a) + X * PowerSeries.mk fun k : ℕ ↦ p (a + 1 + k) := by
    ext k; rcases k with _ | k
    · simp
    · simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_succ_C, zero_add,
        PowerSeries.coeff_succ_X_mul]; congr 1; push_cast; ring
  have hU := hasSubst_dsfExcursionSeries p
  have hsub := congrArg (X * PowerSeries.substAlgHom hU ·) hshift
  simp only [map_add, map_mul, PowerSeries.coe_substAlgHom, PowerSeries.subst_C,
    PowerSeries.subst_X hU] at hsub
  change X * (PowerSeries.mk fun k : ℕ ↦ p (a + k)).subst (dsfExcursionSeries p) =
    X * (C (p a) + dsfExcursionSeries p *
      (PowerSeries.mk fun k : ℕ ↦ p (a + 1 + k)).subst (dsfExcursionSeries p)) at hsub
  rw [hsub]; ring

/-- Recurrence relating consecutive strict arch series:
$A_h^>(s) - U(s) A_{h+1}^>(s) = s \, p_h$. -/
theorem strictArchSeries_sub_mul_succ (p : ℤ → R) (h : ℕ) :
    strictArchSeries p h - dsfExcursionSeries p * strictArchSeries p (h + 1) = X * C (p h) := by
  have h1 := X_mul_subst_shift p (h : ℤ)
  rw [show (PowerSeries.mk fun k : ℕ ↦ p ((h : ℤ) + 1 + k)) =
      PowerSeries.mk fun k : ℕ ↦ p (((h + 1 : ℕ) : ℤ) + k) by ext k; simp] at h1
  change strictArchSeries p h = X * C (p h) + dsfExcursionSeries p * strictArchSeries p (h + 1)
    at h1
  linear_combination h1

/-- Relation $U(s) (1 - A_0^>(s)) = s \, p_{-1}$ over any commutative ring $R$. -/
theorem dsfExcursionSeries_mul_one_sub_strictArchZero (p : ℤ → R) :
    dsfExcursionSeries p * (1 - strictArchSeries p 0) = X * C (p (-1)) := by
  have h1 := X_mul_subst_shift p (-1)
  rw [show (PowerSeries.mk fun k : ℕ ↦ p (-1 + (k : ℤ))) = dsfShiftSeries p by
      ext k; simp [sub_eq_add_neg, add_comm],
    show (PowerSeries.mk fun k : ℕ ↦ p (-1 + 1 + (k : ℤ))) =
      PowerSeries.mk fun k : ℕ ↦ p (((0 : ℕ) : ℤ) + k) by ext k; simp,
    ← dsfExcursionSeries_eq] at h1
  change dsfExcursionSeries p = X * C (p (-1)) + dsfExcursionSeries p * strictArchSeries p 0 at h1
  linear_combination h1

/-- The tilt-$0$ arch generating series $A_0^\ge(s) := (1 - A_0^>(s))^{-1} \in R\llbracket s
\rrbracket$. -/
noncomputable def archZeroSeries (p : ℤ → R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (1 - strictArchSeries p 0) 1

theorem archZeroSeries_def (p : ℤ → R) :
    archZeroSeries p = PowerSeries.invOfUnit (1 - strictArchSeries p 0) 1 := rfl

theorem one_sub_strictArchZero_mul_archZeroSeries (p : ℤ → R) :
    (1 - strictArchSeries p 0) * archZeroSeries p = 1 :=
  PowerSeries.mul_invOfUnit (1 - strictArchSeries p 0) 1 (by simp)

theorem archZeroSeries_mul_one_sub_strictArchZero (p : ℤ → R) :
    archZeroSeries p * (1 - strictArchSeries p 0) = 1 :=
  PowerSeries.invOfUnit_mul (1 - strictArchSeries p 0) 1 (by simp)

@[simp, grind =] theorem constantCoeff_archZeroSeries (p : ℤ → R) :
    constantCoeff (archZeroSeries p) = 1 := by
  simpa using congrArg (constantCoeff (R := R)) (one_sub_strictArchZero_mul_archZeroSeries p)

/-- **Excursion–arch identity.** Over any commutative ring $R$, $U(s) = s \, p_{-1} A_0^\ge(s)$. -/
theorem dsfExcursionSeries_eq_X_mul_archZero (p : ℤ → R) :
    dsfExcursionSeries p = X * C (p (-1)) * archZeroSeries p := by
  calc dsfExcursionSeries p
      = (dsfExcursionSeries p * (1 - strictArchSeries p 0)) * archZeroSeries p := by
          rw [mul_assoc, one_sub_strictArchZero_mul_archZeroSeries, mul_one]
    _ = X * C (p (-1)) * archZeroSeries p := by rw [dsfExcursionSeries_mul_one_sub_strictArchZero]

/-- The tilt-$h$ arch generating series $A_h^\ge(s) \in R\llbracket s \rrbracket$, equal to
$A_0^\ge(s)$ for $h = 0$ and $A_h^>(s) A_0^\ge(s)$ for $h \ge 1$. -/
noncomputable def archSeries (p : ℤ → R) (h : ℕ) : R⟦X⟧ :=
  if h = 0 then archZeroSeries p else strictArchSeries p h * archZeroSeries p

theorem archSeries_def (p : ℤ → R) (h : ℕ) :
    archSeries p h = if h = 0 then archZeroSeries p else strictArchSeries p h * archZeroSeries p :=
  rfl

@[simp] theorem archSeries_zero (p : ℤ → R) : archSeries p 0 = archZeroSeries p := by
  simp [archSeries]

theorem archSeries_of_pos (p : ℤ → R) {h : ℕ} (hh : 1 ≤ h) :
    archSeries p h = strictArchSeries p h * archZeroSeries p := by
  rw [archSeries_def, ite_eq_right (by omega)]

@[simp] theorem constantCoeff_archSeries_of_pos (p : ℤ → R) {h : ℕ} (hh : 1 ≤ h) :
    constantCoeff (archSeries p h) = 0 := by
  rw [archSeries_of_pos p hh, map_mul, constantCoeff_strictArchSeries, zero_mul]

/-- If `p j = 0` for all `j > d`, then `strictArchSeries p h = 0` for all `h > d`. -/
theorem strictArchSeries_eq_zero_of_lt (p : ℤ → R) (d : ℕ)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) {h : ℕ} (hh : d < h) :
    strictArchSeries p h = 0 := by
  rw [strictArchSeries, show (PowerSeries.mk fun k : ℕ ↦ p ((h : ℤ) + k)) = 0 from by
    ext k; simp [hbd ((h : ℤ) + k) (by omega)]]
  simp

/-- If `p j = 0` for all `j > d`, then `archSeries p h = 0` for all `h > d`. -/
theorem archSeries_eq_zero_of_lt (p : ℤ → R) (d : ℕ)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) {h : ℕ} (hh : d < h) :
    archSeries p h = 0 := by
  rw [archSeries_of_pos p (by omega), strictArchSeries_eq_zero_of_lt p d hbd hh, zero_mul]

private theorem sum_arches_split (p : ℤ → R) (h n : ℕ) (hn : 1 ≤ n ∨ 1 ≤ h) :
    (∑ w ∈ dsfArches n h, w.weight p) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ w₁ ∈ dsfStrictArches ij.1 h, w₁.weight p) * (∑ w₂ ∈ dsfArches ij.2 0, w₂.weight p) := by
  refine sum_concat_split p n (dsfArches n h) (fun r ↦ dsfStrictArches r h) (fun s ↦ dsfArches s 0)
    (fun r hr w₁ w₂ hw₁ hw₂ ↦ by
      rw [mem_dsfStrictArches] at hw₁; rw [mem_dsfArches] at hw₂ ⊢
      refine ⟨by rw [DsfSteps.final_join, hw₁.2.1, hw₂.1]; simp, fun k hk1 hk2 ↦ ?_⟩
      by_cases hkr : k < r
      · rw [DsfSteps.pos_join_left hr w₁ w₂ (le_of_lt hkr)]; have := hw₁.2.2 k hk1 hkr; omega
      · rw [show k = r + (k - r) by omega, DsfSteps.pos_join_right hr w₁ w₂ (by omega), hw₁.2.1]
        by_cases hk0 : k = r
        · subst hk0; simp
        · have := hw₂.2 (k - r) (by omega) (by omega); omega)
    (fun r₁ hr₁ w₁ _ r₂ hr₂ w₂ _ hw₁ _ hw₂ _ heq ↦ by
      rw [mem_dsfStrictArches] at hw₁ hw₂
      exact uniq_join_split hr₁ hr₂ heq
        (fun hlt ↦ by have := hw₁.1; have := hw₁.2.1; have := hw₂.2.2 r₁ (by omega) hlt; omega)
        (fun hgt ↦ by have := hw₂.1; have := hw₂.2.1; have := hw₁.2.2 r₂ (by omega) hgt; omega))
    (fun w hw ↦ by
      classical
      have ha := mem_dsfArches.mp hw
      have hn' : 1 ≤ n := by
        rcases hn with h1 | h2
        · exact h1
        · by_contra h0; have hn0 : n = 0 := by omega
          subst hn0; have hf := ha.1; simp [DsfSteps.final] at hf; omega
      have hex : ∃ r, 0 < r ∧ r ≤ n ∧ w.pos r = (h : ℤ) :=
        ⟨n, by omega, le_rfl, by rw [DsfSteps.pos_self, ha.1]⟩
      have hr := Nat.find_spec hex
      refine ⟨Nat.find hex, hr.2.1, mem_dsfStrictArches.mpr ⟨hr.1,
          by rw [← DsfSteps.pos_self, DsfSteps.pos_take w hr.2.1 le_rfl, hr.2.2], fun k hk1 hk2 ↦ by
          rw [DsfSteps.pos_take w hr.2.1 (le_of_lt hk2)]
          have hge := ha.2 k hk1 (by omega)
          have hne : w.pos k ≠ (h : ℤ) := fun h0 ↦ Nat.find_min hex hk2 ⟨hk1, by omega, h0⟩
          omega⟩,
        mem_dsfArches.mpr ⟨by
          rw [← DsfSteps.pos_self, DsfSteps.pos_drop w hr.2.1 le_rfl, Nat.add_sub_of_le hr.2.1,
            DsfSteps.pos_self, ha.1, hr.2.2]; simp, fun k hk1 hk2 ↦ by
          rw [DsfSteps.pos_drop w hr.2.1 (le_of_lt hk2), hr.2.2]
          have := ha.2 (Nat.find hex + k) (by omega) (by omega); omega⟩⟩)

/-- **Combinatorial agreement for tilt-$0$ arches.** -/
theorem coeff_archZeroSeries (p : ℤ → R) (n : ℕ) :
    coeff n (archZeroSeries p) = ∑ w ∈ dsfArches n 0, w.weight p := by
  let A : R⟦X⟧ := PowerSeries.mk fun m ↦ ∑ w ∈ dsfArches m 0, w.weight p
  suffices hA : (1 - strictArchSeries p 0) * A = 1 by
    have heq : A = archZeroSeries p := by
      calc A = (archZeroSeries p * (1 - strictArchSeries p 0)) * A := by
            rw [archZeroSeries_mul_one_sub_strictArchZero, one_mul]
        _ = archZeroSeries p := by rw [mul_assoc, hA, mul_one]
    rw [← heq, PowerSeries.coeff_mk]
  ext m; rcases m with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_one,
      constantCoeff_strictArchSeries, sub_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_left rfl, show dsfArches 0 0 = {DsfSteps.nil} from by
        ext w; simp [DsfSteps.IsArch, w.eq_nil], Finset.sum_singleton, DsfSteps.weight_nil]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      sub_eq_zero, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp_rw [coeff_strictArchSeries, A, PowerSeries.coeff_mk]
    exact sum_arches_split p 0 (m + 1) (Or.inl (Nat.succ_pos m))

/-- **Combinatorial agreement for arches of any tilt $h \in \mathbb{N}$.** -/
theorem coeff_archSeries (p : ℤ → R) (h n : ℕ) :
    coeff n (archSeries p h) = ∑ w ∈ dsfArches n h, w.weight p := by
  rcases h with _ | h'
  · rw [archSeries_zero, coeff_archZeroSeries]
  · rw [archSeries_of_pos p (Nat.succ_pos h'), PowerSeries.coeff_mul]
    simp_rw [coeff_strictArchSeries, coeff_archZeroSeries]
    exact (sum_arches_split p (h' + 1) n (Or.inr (Nat.succ_pos h'))).symm

/-- Bundles a family `F : ℕ → R⟦X⟧` into $\sum_{h \ge 0} F_h(s) u^h \in R((u))\llbracket s
\rrbracket$. -/
noncomputable def ofNatPowerSeries (F : ℕ → R⟦X⟧) : (HahnSeries ℤ R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    HahnSeries.ofSuppBddBelow (fun h : ℤ ↦ if 0 ≤ h then coeff n (F h.toNat) else 0)
      ⟨0, fun h hh ↦ by by_contra hlt; exact hh (ite_eq_right hlt)⟩

@[simp, grind =] theorem coeff_ofNatPowerSeries (F : ℕ → R⟦X⟧) (n : ℕ) (h : ℤ) :
    (coeff n (ofNatPowerSeries F)).coeff h = if 0 ≤ h then coeff n (F h.toNat) else 0 := by
  rw [ofNatPowerSeries, PowerSeries.coeff_mk]; exact congrFun HahnSeries.coeff_ofSuppBddBelow h

/-- The bivariate strict arch series $\sum_{h \ge 0} A_h^>(s) u^h \in R((u))\llbracket s
\rrbracket$. -/
noncomputable def dsfStrictArchBivar (p : ℤ → R) : (HahnSeries ℤ R)⟦X⟧ :=
  ofNatPowerSeries (strictArchSeries p)

/-- The bivariate positive-tilt arch series $\sum_{h \ge 1} A_h^\ge(s) u^h \in
R((u))\llbracket s \rrbracket$. -/
noncomputable def dsfPosArchBivar (p : ℤ → R) : (HahnSeries ℤ R)⟦X⟧ :=
  ofNatPowerSeries (fun h ↦ if h = 0 then 0 else archSeries p h)

/-- The bivariate excursion term $U(s) u^{-1} \in R((u))\llbracket s \rrbracket$. -/
noncomputable def dsfExcursionBivar (p : ℤ → R) : (HahnSeries ℤ R)⟦X⟧ :=
  C (HahnSeries.single (-1 : ℤ) (1 : R)) *
    (dsfExcursionSeries p).map (HahnSeries.C : R →+* HahnSeries ℤ R)

@[simp] theorem constantCoeff_dsfStrictArchBivar (p : ℤ → R) :
    constantCoeff (dsfStrictArchBivar p) = 0 := by
  ext h; rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, dsfStrictArchBivar,
    coeff_ofNatPowerSeries, HahnSeries.coeff_zero]
  split_ifs <;> simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp] theorem constantCoeff_dsfPosArchBivar (p : ℤ → R) :
    constantCoeff (dsfPosArchBivar p) = 0 := by
  ext h; rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, dsfPosArchBivar,
    coeff_ofNatPowerSeries, HahnSeries.coeff_zero]
  split_ifs with h0 h1
  · simp
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_archSeries_of_pos p (Nat.pos_of_ne_zero h1)
  · rfl

@[simp] theorem constantCoeff_dsfExcursionBivar (p : ℤ → R) :
    constantCoeff (dsfExcursionBivar p) = 0 := by
  rw [dsfExcursionBivar, map_mul, PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_dsfExcursionSeries, map_zero,
    mul_zero]

/-- Coefficient extraction for `dsfPosArchBivar`. -/
theorem coeff_dsfPosArchBivar (p : ℤ → R) (n : ℕ) (h : ℤ) :
    (coeff n (dsfPosArchBivar p)).coeff h =
      if 0 ≤ h then coeff n (if h.toNat = 0 then 0 else archSeries p h.toNat) else 0 := by
  rw [dsfPosArchBivar, coeff_ofNatPowerSeries]

/-- Coefficient extraction for `dsfExcursionBivar`. -/
theorem coeff_dsfExcursionBivar (p : ℤ → R) (n : ℕ) (h : ℤ) :
    (coeff n (dsfExcursionBivar p)).coeff h =
      if h = -1 then coeff n (dsfExcursionSeries p) else 0 := by
  rw [dsfExcursionBivar, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    HahnSeries.coeff_single_mul, one_mul, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hh : h = -1
  · subst hh; simp
  · rw [ite_eq_right hh, ite_eq_right (by omega)]

/-- Coefficient extraction for `dsfExcursionBivar p * ofNatPowerSeries F`. -/
theorem coeff_dsfExcursionBivar_mul_ofNat (p : ℤ → R) (F : ℕ → R⟦X⟧) (n : ℕ) (h : ℤ) :
    (coeff n (dsfExcursionBivar p * ofNatPowerSeries F)).coeff h =
      if 0 ≤ h + 1 then coeff n (dsfExcursionSeries p * F (h + 1).toNat) else 0 := by
  rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  have hterm : ∀ ij : ℕ × ℕ,
      (coeff ij.1 (dsfExcursionBivar p) * coeff ij.2 (ofNatPowerSeries F)).coeff h =
        if 0 ≤ h + 1 then coeff ij.1 (dsfExcursionSeries p) * coeff ij.2 (F (h + 1).toNat)
        else 0 := fun ij ↦ by
    have heq : coeff ij.1 (dsfExcursionBivar p) =
        HahnSeries.single (-1 : ℤ) (coeff ij.1 (dsfExcursionSeries p)) := by
      ext k; rw [coeff_dsfExcursionBivar, HahnSeries.coeff_single]
      by_cases hk : k = -1 <;> simp [hk]
    rw [heq, HahnSeries.coeff_single_mul, sub_neg_eq_add, coeff_ofNatPowerSeries]
    split_ifs <;> simp
  simp_rw [hterm]; split_ifs with h0 <;> [rw [PowerSeries.coeff_mul]; simp]

/-- Coefficient extraction for `dsfExcursionBivar p * dsfPosArchBivar p`. -/
theorem coeff_dsfExcursionBivar_mul_dsfPosArchBivar (p : ℤ → R) (n : ℕ) (h : ℤ) :
    (coeff n (dsfExcursionBivar p * dsfPosArchBivar p)).coeff h =
      if 0 ≤ h + 1 then
        coeff n (dsfExcursionSeries p *
          (if (h + 1).toNat = 0 then 0 else archSeries p (h + 1).toNat))
      else 0 :=
  coeff_dsfExcursionBivar_mul_ofNat p _ n h

/-- **Formal Wiener–Hopf factorization (strict arch form).** Over any commutative ring $R$, in
$R((u))\llbracket s \rrbracket$,
$1 - s P(u) = \bigl(1 - U(s) u^{-1}\bigr) \bigl(1 - \sum_{h \ge 0} A_h^>(s) u^h\bigr)$. -/
theorem wienerHopf_strictArch (p : ℤ → R) :
    (1 : (HahnSeries ℤ R)⟦X⟧) - X * C (dsfLaurent p) =
      (1 - dsfExcursionBivar p) * (1 - dsfStrictArchBivar p) := by
  ext n h
  rw [show (1 - dsfExcursionBivar p) * (1 - dsfStrictArchBivar p) =
      1 - dsfExcursionBivar p - dsfStrictArchBivar p +
        dsfExcursionBivar p * dsfStrictArchBivar p by ring]
  simp only [map_sub, map_add, HahnSeries.coeff_sub, HahnSeries.coeff_add, dsfStrictArchBivar,
    coeff_dsfExcursionBivar_mul_ofNat, coeff_ofNatPowerSeries, coeff_dsfExcursionBivar]
  have hlhs : (coeff n (X * C (dsfLaurent p))).coeff h =
      coeff n (X * C (if -1 ≤ h then p h else 0)) := by
    rcases n with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C,
        PowerSeries.coeff_C]; by_cases hk : k = 0 <;> simp [hk, coeff_dsfLaurent]
  rw [hlhs]; by_cases hlt : h < -1
  · rw [ite_eq_right (by omega : ¬ -1 ≤ h), ite_eq_right (by omega : ¬ h = -1),
      ite_eq_right (by omega : ¬ 0 ≤ h), ite_eq_right (by omega : ¬ 0 ≤ h + 1)]; simp
  · by_cases hm1 : h = -1
    · subst hm1; rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -1),
        ite_eq_left (by omega : (0 : ℤ) ≤ -1 + 1), show (-1 + 1 : ℤ).toNat = 0 from rfl]
      have hU := congrArg (coeff n) (dsfExcursionSeries_mul_one_sub_strictArchZero p)
      rw [mul_sub, mul_one, map_sub] at hU; linear_combination hU
    · have h0 : 0 ≤ h := by omega
      rw [ite_eq_left (by omega : -1 ≤ h), ite_eq_right hm1, ite_eq_left h0,
        ite_eq_left (by omega : 0 ≤ h + 1), show (h + 1).toNat = h.toNat + 1 by omega]
      have hrec := congrArg (coeff n) (strictArchSeries_sub_mul_succ p h.toNat)
      rw [map_sub, Int.toNat_of_nonneg h0] at hrec; linear_combination hrec

private theorem one_sub_strictArchBivar_eq (p : ℤ → R) :
    1 - dsfStrictArchBivar p =
      (1 - (strictArchSeries p 0).map (HahnSeries.C : R →+* HahnSeries ℤ R)) *
        (1 - dsfPosArchBivar p) := by
  ext n h
  have hmul : ∀ G : (HahnSeries ℤ R)⟦X⟧,
      (coeff n (((1 - strictArchSeries p 0).map (HahnSeries.C : R →+* HahnSeries ℤ R)) *
        G)).coeff h =
        coeff n ((1 - strictArchSeries p 0) * PowerSeries.mk fun k ↦ (coeff k G).coeff h) := by
    intro G; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, HahnSeries.C_apply,
        HahnSeries.coeff_single_mul, sub_zero]
  rw [show 1 - (strictArchSeries p 0).map (HahnSeries.C : R →+* HahnSeries ℤ R) =
      (1 - strictArchSeries p 0).map (HahnSeries.C : R →+* HahnSeries ℤ R) by simp, hmul]
  have hG : (PowerSeries.mk fun k ↦ (coeff k (1 - dsfPosArchBivar p)).coeff h) =
      if h = 0 then 1 else if 0 < h then -archSeries p h.toNat else 0 := by
    ext k; rw [PowerSeries.coeff_mk, map_sub, HahnSeries.coeff_sub, dsfPosArchBivar,
      coeff_ofNatPowerSeries]
    by_cases hz : h = 0
    · subst hz; cases k <;> simp
    · by_cases hpos : 0 < h
      · rw [ite_eq_right hz, ite_eq_left hpos, ite_eq_left (le_of_lt hpos),
          ite_eq_right (by omega : h.toNat ≠ 0)]; cases k <;> simp [HahnSeries.coeff_one, hz]
      · rw [ite_eq_right hz, ite_eq_right hpos, ite_eq_right (by omega : ¬ 0 ≤ h)]
        cases k <;> simp [HahnSeries.coeff_one, hz]
  rw [hG, map_sub, HahnSeries.coeff_sub, dsfStrictArchBivar, coeff_ofNatPowerSeries]
  by_cases hz : h = 0
  · subst hz; rw [ite_eq_left rfl, mul_one, ite_eq_left le_rfl]
    cases n <;> simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · by_cases hpos : 0 < h
    · rw [ite_eq_right hz, ite_eq_left hpos, ite_eq_left (le_of_lt hpos),
        archSeries_of_pos p (by omega : 1 ≤ h.toNat),
        show (1 - strictArchSeries p 0) * -(strictArchSeries p h.toNat * archZeroSeries p) =
          -strictArchSeries p h.toNat by
          calc _ = -(((1 - strictArchSeries p 0) * archZeroSeries p) *
                strictArchSeries p h.toNat) := by ring
            _ = -strictArchSeries p h.toNat := by
                rw [one_sub_strictArchZero_mul_archZeroSeries, one_mul], map_neg]
      cases n <;> simp [HahnSeries.coeff_one, hz]
    · rw [ite_eq_right hz, ite_eq_right hpos, ite_eq_right (by omega : ¬ 0 ≤ h), mul_zero,
        map_zero]; cases n <;> simp [HahnSeries.coeff_one, hz]

/-- **Formal Wiener–Hopf factorization (arch form, division-free).** Over any commutative ring $R$,
$A_0^\ge(s) (1 - s P(u)) = \bigl(1 - U(s) u^{-1}\bigr) \bigl(1 - \sum_{h \ge 1} A_h^\ge(s)
u^h\bigr)$ in $R((u))\llbracket s \rrbracket$. -/
theorem wienerHopf_arch (p : ℤ → R) :
    (archZeroSeries p).map (HahnSeries.C : R →+* HahnSeries ℤ R) *
        ((1 : (HahnSeries ℤ R)⟦X⟧) - X * C (dsfLaurent p)) =
      (1 - dsfExcursionBivar p) * (1 - dsfPosArchBivar p) := by
  rw [wienerHopf_strictArch, one_sub_strictArchBivar_eq]
  have hinv : (archZeroSeries p).map (HahnSeries.C : R →+* HahnSeries ℤ R) *
      (1 - (strictArchSeries p 0).map (HahnSeries.C : R →+* HahnSeries ℤ R)) = 1 := by
    rw [show 1 - (strictArchSeries p 0).map (HahnSeries.C : R →+* HahnSeries ℤ R) =
      (1 - strictArchSeries p 0).map (HahnSeries.C : R →+* HahnSeries ℤ R) by simp, ← map_mul,
      archZeroSeries_mul_one_sub_strictArchZero, map_one]
  calc _ = ((archZeroSeries p).map (HahnSeries.C : R →+* HahnSeries ℤ R) *
            (1 - (strictArchSeries p 0).map (HahnSeries.C : R →+* HahnSeries ℤ R))) *
            ((1 - dsfExcursionBivar p) * (1 - dsfPosArchBivar p)) := by ring
    _ = (1 - dsfExcursionBivar p) * (1 - dsfPosArchBivar p) := by rw [hinv, one_mul]

private theorem geom_eq_of_mul_factors {A : Type*} [CommRing A] {P F₁ F₂ G : A⟦X⟧}
    (hgeom : G * P = 1) (hF₁ : constantCoeff F₁ = 1) (hF₂ : constantCoeff F₂ = 1)
    {M : A⟦X⟧} (hfac : M * P = F₁ * F₂) :
    G = M * PowerSeries.invOfUnit F₁ 1 * PowerSeries.invOfUnit F₂ 1 := by
  have h1 := PowerSeries.mul_invOfUnit F₁ 1 hF₁; have h2 := PowerSeries.mul_invOfUnit F₂ 1 hF₂
  calc G = G * ((F₁ * PowerSeries.invOfUnit F₁ 1) * (F₂ * PowerSeries.invOfUnit F₂ 1)) := by
          rw [h1, h2, mul_one, mul_one]
    _ = (G * P) * (M * PowerSeries.invOfUnit F₁ 1 * PowerSeries.invOfUnit F₂ 1) := by
          rw [show (F₁ * PowerSeries.invOfUnit F₁ 1) * (F₂ * PowerSeries.invOfUnit F₂ 1) =
              (F₁ * F₂) * (PowerSeries.invOfUnit F₁ 1 * PowerSeries.invOfUnit F₂ 1) by ring,
            ← hfac]; ring
    _ = M * PowerSeries.invOfUnit F₁ 1 * PowerSeries.invOfUnit F₂ 1 := by rw [hgeom, one_mul]

/-- **Inverse formal Wiener–Hopf factorization (strict arch form).** -/
theorem wienerHopf_inv_strictArch (p : ℤ → R) :
    PowerSeries.mk (fun ℓ ↦ dsfLaurent p ^ ℓ) =
      PowerSeries.invOfUnit (1 - dsfExcursionBivar p) 1 *
        PowerSeries.invOfUnit (1 - dsfStrictArchBivar p) 1 := by
  have hgeom : PowerSeries.mk (fun ℓ ↦ dsfLaurent p ^ ℓ) *
      ((1 : (HahnSeries ℤ R)⟦X⟧) - X * C (dsfLaurent p)) = 1 := by
    simpa [mul_comm X (C (dsfLaurent p))] using
      TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (dsfLaurent p)
  simpa only [one_mul] using geom_eq_of_mul_factors hgeom (by simp) (by simp)
    (M := 1) (by rw [one_mul]; exact wienerHopf_strictArch p)

/-- **Inverse formal Wiener–Hopf factorization (arch form).** -/
theorem wienerHopf_inv_arch (p : ℤ → R) :
    PowerSeries.mk (fun ℓ ↦ dsfLaurent p ^ ℓ) =
      (archZeroSeries p).map (HahnSeries.C : R →+* HahnSeries ℤ R) *
        PowerSeries.invOfUnit (1 - dsfExcursionBivar p) 1 *
        PowerSeries.invOfUnit (1 - dsfPosArchBivar p) 1 := by
  have hgeom : PowerSeries.mk (fun ℓ ↦ dsfLaurent p ^ ℓ) *
      ((1 : (HahnSeries ℤ R)⟦X⟧) - X * C (dsfLaurent p)) = 1 := by
    simpa [mul_comm X (C (dsfLaurent p))] using
      TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (dsfLaurent p)
  exact geom_eq_of_mul_factors hgeom (by simp) (by simp) (wienerHopf_arch p)

private theorem coeff_pow_dsfExcursionBivar (p : ℤ → R) (m n : ℕ) (h : ℤ) :
    (coeff n (dsfExcursionBivar p ^ m)).coeff h =
      if h = -(m : ℤ) then coeff n (dsfExcursionSeries p ^ m) else 0 := by
  have hpow : dsfExcursionBivar p ^ m =
      C (HahnSeries.single (-(m : ℤ)) (1 : R)) *
        (dsfExcursionSeries p ^ m).map (HahnSeries.C : R →+* HahnSeries ℤ R) := by
    rw [dsfExcursionBivar, mul_pow, ← map_pow C, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
      ← map_pow]; simp
  rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, HahnSeries.coeff_single_mul, one_mul,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hh : h = -(m : ℤ)
  · subst hh; simp
  · rw [ite_eq_right hh, ite_eq_right (by omega)]

private theorem coeff_pow_dsfPosArchBivar_of_le_zero (p : ℤ → R) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    {h : ℤ} (hh : h ≤ 0) : (coeff n (dsfPosArchBivar p ^ m)).coeff h = 0 := by
  induction m generalizing n h with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [pow_one, dsfPosArchBivar, coeff_ofNatPowerSeries]
      by_cases h0 : 0 ≤ h
      · rw [ite_eq_left h0, show h = 0 by omega]; simp
      · rw [ite_eq_right h0]
    | succ m' =>
      rw [pow_succ, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun ij _ ↦ ?_; rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = h := (Finset.mem_antidiagonal.mp hab).2.2
      by_cases hb : ab.2 ≤ 0
      · rw [dsfPosArchBivar, coeff_ofNatPowerSeries]
        by_cases hb0 : 0 ≤ ab.2
        · rw [ite_eq_left hb0, show ab.2 = 0 by omega]; simp
        · rw [ite_eq_right hb0, mul_zero]
      · rw [ih (by omega) ij.1 (by omega : ab.1 ≤ 0), zero_mul]

section LogIdentities

variable [Algebra ℚ R]

/-- Coefficient of `algebraMap ℚ (HahnSeries ℤ R) q * f`. -/
theorem hahn_coeff_algebraMap_mul (q : ℚ) (f : HahnSeries ℤ R) (h : ℤ) :
    (algebraMap ℚ (HahnSeries ℤ R) q * f).coeff h = q • f.coeff h := by
  have halg : algebraMap ℚ (HahnSeries ℤ R) q = HahnSeries.C (algebraMap ℚ R q) :=
    congrFun (congrArg DFunLike.coe (Subsingleton.elim (algebraMap ℚ (HahnSeries ℤ R))
      ((HahnSeries.C : R →+* HahnSeries ℤ R).comp (algebraMap ℚ R)))) q
  rw [halg, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, Algebra.smul_def]

/-- Coefficient extraction for `-PowerSeries.logOf (1 - F)` when `constantCoeff F = 0`. -/
theorem coeff_neg_logOf_one_sub {A : Type*} [CommRing A] [Algebra ℚ A]
    {F : A⟦X⟧} (hF : constantCoeff F = 0) (n : ℕ) :
    coeff n (-PowerSeries.logOf (1 - F)) =
      ∑ m ∈ Finset.Icc 1 n, algebraMap ℚ A (m : ℚ)⁻¹ * coeff n (F ^ m) := by
  have hF0 : constantCoeff (-F) = 0 := by simp [hF]
  rw [PowerSeries.logOf_eq, sub_sub_cancel_left, map_neg,
    PowerSeries.coeff_subst_eq_sum_range _ hF0 n, ← Finset.sum_neg_distrib]
  have h0 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h0, Finset.sum_insert (by simp), PowerSeries.coeff_log, ite_eq_left rfl, zero_smul, neg_zero,
    zero_add]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  rw [PowerSeries.coeff_log, ite_eq_right hm0, smul_eq_mul,
    show (-F) ^ m = C ((-1 : A) ^ m) * F ^ m by
      rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul],
    PowerSeries.coeff_C_mul, ← mul_assoc, ← neg_mul]
  congr 1; rw [show (-1 : A) ^ m = algebraMap ℚ A ((-1 : ℚ) ^ m) by simp, ← map_mul, ← map_neg]
  congr 1; have hsq : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
  rw [div_mul_eq_mul_div, hsq, neg_div, neg_neg, one_div]

private theorem coeff_neg_logOf_one_sub_dsfExcursionBivar (p : ℤ → R) (n : ℕ) (h : ℤ) :
    (coeff n (-PowerSeries.logOf (1 - dsfExcursionBivar p))).coeff h =
      if h < 0 then (h.natAbs : ℚ)⁻¹ • coeff n (dsfExcursionSeries p ^ h.natAbs) else 0 := by
  rw [coeff_neg_logOf_one_sub (constantCoeff_dsfExcursionBivar p), HahnSeries.coeff_sum]
  simp_rw [hahn_coeff_algebraMap_mul, coeff_pow_dsfExcursionBivar]
  by_cases hneg : h < 0
  · rw [ite_eq_left hneg]; by_cases hle : h.natAbs ≤ n
    · rw [Finset.sum_eq_single h.natAbs]
      · rw [ite_eq_left (by omega : h = -(h.natAbs : ℤ))]
      · intro m _ hm; rw [ite_eq_right (by omega), smul_zero]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hmem
    · rw [Finset.sum_eq_zero fun m hm ↦ by
        have := (Finset.mem_Icc.mp hm).2; rw [ite_eq_right (by omega), smul_zero]]
      have hdvd : (X : R⟦X⟧) ^ h.natAbs ∣ dsfExcursionSeries p ^ h.natAbs :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_dsfExcursionSeries p)) _
      rw [PowerSeries.X_pow_dvd_iff.mp hdvd n (by omega), smul_zero]
  · rw [ite_eq_right hneg]; exact Finset.sum_eq_zero fun m hm ↦ by
      have := (Finset.mem_Icc.mp hm).1; rw [ite_eq_right (by omega), smul_zero]

/-- Nonpositive-exponent coefficients of `-PowerSeries.logOf (1 - dsfPosArchBivar p)` vanish. -/
theorem coeff_neg_logOf_one_sub_dsfPosArchBivar_of_le_zero (p : ℤ → R) (n : ℕ) {h : ℤ}
    (hh : h ≤ 0) : (coeff n (-PowerSeries.logOf (1 - dsfPosArchBivar p))).coeff h = 0 := by
  rw [coeff_neg_logOf_one_sub (constantCoeff_dsfPosArchBivar p), HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun m hm ↦ by
    rw [hahn_coeff_algebraMap_mul,
      coeff_pow_dsfPosArchBivar_of_le_zero p (Finset.mem_Icc.mp hm).1 n hh, smul_zero]

private theorem logOf_wienerHopf_master (p : ℤ → R) :
    PowerSeries.mk (fun ℓ ↦ algebraMap ℚ (HahnSeries ℤ R) (ℓ : ℚ)⁻¹ * dsfLaurent p ^ ℓ) =
      (PowerSeries.logOf (archZeroSeries p)).map (HahnSeries.C : R →+* HahnSeries ℤ R) +
        (-PowerSeries.logOf (1 - dsfExcursionBivar p)) +
        (-PowerSeries.logOf (1 - dsfPosArchBivar p)) := by
  have hwh := congrArg PowerSeries.logOf (wienerHopf_arch p)
  have hA0 : constantCoeff ((archZeroSeries p).map (HahnSeries.C : R →+* HahnSeries ℤ R)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_archZeroSeries, map_one]
  rw [PowerSeries.logOf_mul hA0 (by simp), PowerSeries.logOf_mul (by simp) (by simp)] at hwh
  have hlogP : PowerSeries.logOf ((1 : (HahnSeries ℤ R)⟦X⟧) - X * C (dsfLaurent p)) =
      -(PowerSeries.mk fun ℓ ↦
          algebraMap ℚ (HahnSeries ℤ R) (ℓ : ℚ)⁻¹ * dsfLaurent p ^ ℓ) := by
    rw [mul_comm X (C (dsfLaurent p)), PowerSeries.logOf_one_sub_C_mul_X]
    ext ℓ h; rw [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_mk, HahnSeries.coeff_neg,
      @Algebra.smul_def ℚ (HahnSeries ℤ R)]; simp [mul_neg]
  have hlogA : PowerSeries.logOf ((archZeroSeries p).map (HahnSeries.C : R →+* HahnSeries ℤ R)) =
      (PowerSeries.logOf (archZeroSeries p)).map (HahnSeries.C : R →+* HahnSeries ℤ R) := by
    have hsub : HasSubst (archZeroSeries p - 1) := .of_constantCoeff_zero' (by simp)
    rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq,
      show (archZeroSeries p).map (HahnSeries.C : R →+* HahnSeries ℤ R) - 1 =
        (archZeroSeries p - 1).map (HahnSeries.C : R →+* HahnSeries ℤ R) by simp,
      ← PowerSeries.map_log (HahnSeries.C : R →+* HahnSeries ℤ R), PowerSeries.map,
      PowerSeries.map_subst hsub]; rfl
  rw [hlogP, hlogA] at hwh; linear_combination -hwh

/-- **Logarithmic bridge identity.** Over any commutative $\mathbb{Q}$-algebra $R$,
$\sum_{\ell \ge 1} \frac{P_{\ell, 0}}{\ell} s^\ell = \log A_0^\ge(s)$. -/
theorem logOf_archZeroSeries (p : ℤ → R) :
    PowerSeries.mk (fun ℓ ↦ (ℓ : ℚ)⁻¹ • dsfCoeff p ℓ 0) = PowerSeries.logOf (archZeroSeries p) := by
  ext ℓ
  have h := congrArg (fun F : (HahnSeries ℤ R)⟦X⟧ ↦ (coeff ℓ F).coeff 0) (logOf_wienerHopf_master p)
  simp only [PowerSeries.coeff_mk, map_add, HahnSeries.coeff_add,
    coeff_neg_logOf_one_sub_dsfExcursionBivar, lt_irrefl, ↓reduceIte,
    coeff_neg_logOf_one_sub_dsfPosArchBivar_of_le_zero p ℓ le_rfl, add_zero,
    PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single_same] at h
  simpa [hahn_coeff_algebraMap_mul, dsfCoeff_def] using h

/-- **Logarithmic negative-endpoint identity.** Over any commutative $\mathbb{Q}$-algebra $R$ and
for every $h \ge 1$, $\sum_{\ell \ge 1} \frac{P_{\ell, -h}}{\ell} s^\ell = \frac{1}{h} U(s)^h$. -/
theorem sum_div_dsfCoeff_neg (p : ℤ → R) {h : ℕ} (hh : 1 ≤ h) :
    PowerSeries.mk (fun ℓ ↦ (ℓ : ℚ)⁻¹ • dsfCoeff p ℓ (-(h : ℤ))) =
      (h : ℚ)⁻¹ • (dsfExcursionSeries p ^ h) := by
  ext ℓ
  have h' := congrArg (fun F : (HahnSeries ℤ R)⟦X⟧ ↦ (coeff ℓ F).coeff (-(h : ℤ)))
    (logOf_wienerHopf_master p)
  have hlt : -(h : ℤ) < 0 := by omega
  have hne : -(h : ℤ) ≠ 0 := by omega
  simp only [PowerSeries.coeff_mk, map_add, HahnSeries.coeff_add,
    coeff_neg_logOf_one_sub_dsfExcursionBivar, hlt, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
    coeff_neg_logOf_one_sub_dsfPosArchBivar_of_le_zero p ℓ (le_of_lt hlt), add_zero,
    PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hne, zero_add] at h'
  simpa [hahn_coeff_algebraMap_mul, dsfCoeff_def] using h'

/-- **Logarithmic positive-endpoint identity.** Over any commutative $\mathbb{Q}$-algebra $R$, for
all $\ell \in \mathbb{N}$ and $h \ge 1$,
$\frac{P_{\ell, h}}{\ell} = [u^h][s^\ell]\bigl(-\log(1 - \sum_{r \ge 1} A_r^\ge(s) u^r)\bigr)$. -/
theorem sum_div_dsfCoeff_pos_eq_neg_logOf (p : ℤ → R) (ℓ : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    (ℓ : ℚ)⁻¹ • dsfCoeff p ℓ (h : ℤ) =
      (coeff ℓ (-PowerSeries.logOf (1 - dsfPosArchBivar p))).coeff (h : ℤ) := by
  have h' := congrArg (fun F : (HahnSeries ℤ R)⟦X⟧ ↦ (coeff ℓ F).coeff (h : ℤ))
    (logOf_wienerHopf_master p)
  have hnotneg : ¬ ((h : ℤ) < 0) := by omega
  have hne : (h : ℤ) ≠ 0 := by omega
  simp only [PowerSeries.coeff_mk, map_add, HahnSeries.coeff_add,
    coeff_neg_logOf_one_sub_dsfExcursionBivar, hnotneg, ↓reduceIte, PowerSeries.coeff_map,
    HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hne, zero_add] at h'
  simpa [hahn_coeff_algebraMap_mul, dsfCoeff_def] using h'

/-- Bivariate form of the logarithmic positive-endpoint identity in $R((u))\llbracket s
\rrbracket$. -/
theorem ofNatPowerSeries_div_dsfCoeff_eq_neg_logOf (p : ℤ → R) :
    ofNatPowerSeries (fun h ↦ if h = 0 then 0 else
        PowerSeries.mk fun ℓ ↦ (ℓ : ℚ)⁻¹ • dsfCoeff p ℓ (h : ℤ)) =
      -PowerSeries.logOf (1 - dsfPosArchBivar p) := by
  ext ℓ h; rw [coeff_ofNatPowerSeries]
  by_cases hpos : 0 < h
  · rw [ite_eq_left (le_of_lt hpos), ite_eq_right (by omega : h.toNat ≠ 0), PowerSeries.coeff_mk,
      ← Int.toNat_of_nonneg (le_of_lt hpos)]
    exact sum_div_dsfCoeff_pos_eq_neg_logOf p ℓ (by omega)
  · rw [coeff_neg_logOf_one_sub_dsfPosArchBivar_of_le_zero p ℓ (by omega : h ≤ 0)]
    by_cases h0 : 0 ≤ h
    · rw [show h = 0 by omega]; simp
    · rw [ite_eq_right h0]

end LogIdentities

end ArchesWienerHopf

end Combinatorics
