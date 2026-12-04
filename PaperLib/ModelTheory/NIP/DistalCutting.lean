module

public import PaperLib.ModelTheory.Classification.DistalCell
public import PaperLib.ModelTheory.Classification.DistalTheory
public import Mathlib.ModelTheory.Definability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Distal Cuttings, Multipartite Distal Regularity, and Strong Erdős–Hajnal

This module develops the generalized `1 / m`-cutting sample lemma for weak distal cell
decompositions, the multipartite distal regularity lemma via iterated cuttings and common
refinements, and the resulting multipartite strong Erdős–Hajnal theorem for arbitrary finitary
parameter-definable relations in structures whose partitioned formulas admit weak distal cell
decompositions, all under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.Language.distalCuttingSampleSize`,
  `PaperLib.FirstOrder.Language.distalCuttingSampleSize_def`,
  `PaperLib.FirstOrder.Language.distalCuttingSampleSize_pos`:
  explicit sample-size bound for `1 / m`-cuttings.

## Main results

- `PaperLib.FirstOrder.Language.Formula.IsWeakDistalDecompIn.exists_eps_good_sample`:
  existence of a bounded sample `B₀ ⊆ B` whose uncrossed cells cover `M^α` and are each crossed
  by at most a `1 / m` fraction of `B`.
- `Formula.exists_multipartite_regular_partition_of_forall_admitsWeakDistalDecompIn`:
  multipartite distal regularity lemma producing uniform-size coordinate partitions with at most a
  `1 / m` fraction of tuples lying in non-homogeneous product boxes.
- `PaperLib.FirstOrder.Language.hasStrongErdosHajnal_of_forall_admitsWeakDistalDecompIn`:
  every finitary `n`-partite parameter-definable relation in a structure admitting weak distal cell
  decompositions satisfies `Set.HasStrongErdosHajnal`.

## References

- A. Chernikov and S. Starchenko, *Regularity lemma for distal structures*, J. Eur. Math. Soc.
  20 (2018), 2437–2466, https://doi.org/10.4171/JEMS/816.
-/

public section

universe u v w u₁ u₂

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Generalized `1 / m`-Cutting Sample Lemma -/

section CuttingSample

/-- Explicit sample-size bound
`t₀ = s · r^(r + 1) · m^r · (r + 1)^(r + 1) · (m - 1)^(r + 1) + r + 1`
for a `1 / m`-cutting from a weak distal cell decomposition of length `s` and maximum cell
parameter arity `r`. -/
def distalCuttingSampleSize (s r m : ℕ) : ℕ :=
  s * r ^ (r + 1) * m ^ r * (r + 1) ^ (r + 1) * (m - 1) ^ (r + 1) + r + 1

/-- Definitional equality for `distalCuttingSampleSize`. -/
theorem distalCuttingSampleSize_def (s r m : ℕ) :
    distalCuttingSampleSize s r m =
      s * r ^ (r + 1) * m ^ r * (r + 1) ^ (r + 1) * (m - 1) ^ (r + 1) + r + 1 := by rfl

/-- Positivity of `distalCuttingSampleSize s r m`. -/
theorem distalCuttingSampleSize_pos (s r m : ℕ) : 0 < distalCuttingSampleSize s r m := by
  rw [distalCuttingSampleSize_def]; omega

private theorem choose_le_pow (n q : ℕ) : n.choose q ≤ n ^ q := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    cases n with
    | zero => simp
    | succ n =>
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos q)
      have h1 : (n + 1).choose (q + 1) * (q + 1) = (n + 1) * n.choose q := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq n q).symm
      rw [h1, pow_succ']
      exact ((Nat.mul_le_mul_left _ (ih n)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) q))).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))

private theorem pow_le_choose_mul_pow_self (t k : ℕ) (hkt : k ≤ t) :
    t ^ k ≤ t.choose k * k ^ k := by
  have haux : ∀ m : ℕ, m ≤ k → t ^ m * (k.choose m * m.factorial) ≤
      (t.choose m * m.factorial) * k ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmk : m ≤ k := Nat.le_of_succ_le hm
      have hk_s : k.choose (m + 1) * (m + 1).factorial =
          k.choose m * m.factorial * (k - m) := by
        rw [Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq]; ring
      have ht_s : t.choose (m + 1) * (m + 1).factorial =
          t.choose m * m.factorial * (t - m) := by
        rw [Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq]; ring
      have hineq : t * (k - m) ≤ (t - m) * k := by zify [hmk, hkt, hmk.trans hkt]; nlinarith
      rw [pow_succ t, hk_s, ht_s, pow_succ k]
      calc t ^ m * t * (k.choose m * m.factorial * (k - m))
          = (t ^ m * (k.choose m * m.factorial)) * (t * (k - m)) := by ring
        _ ≤ ((t.choose m * m.factorial) * k ^ m) * ((t - m) * k) := Nat.mul_le_mul (ih hmk) hineq
        _ = t.choose m * m.factorial * (t - m) * (k ^ m * k) := by ring
  have h := haux k le_rfl; simp only [Nat.choose_self, one_mul] at h
  exact Nat.le_of_mul_le_mul_right (h.trans_eq (by ring)) (Nat.factorial_pos k)

private theorem choose_mul_pow_le_add_pow (a t k : ℕ) (hkt : k ≤ t) :
    t.choose k * a ^ (t - k) ≤ (a + 1) ^ t := by
  have hsum : (1 + a) ^ t = ∑ i ∈ Finset.range (t + 1), 1 ^ i * a ^ (t - i) * t.choose i :=
    add_pow 1 a t
  have hle := Finset.single_le_sum (f := fun i ↦ 1 ^ i * a ^ (t - i) * t.choose i)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkt))
  rw [one_pow, one_mul, mul_comm] at hle
  rwa [add_comm a 1, hsum]

private theorem distalCuttingSampleSize_exp_lt (s r m : ℕ) (hm : 2 ≤ m) :
    s * r ^ (r + 1) * (m * distalCuttingSampleSize s r m) ^ r *
        (m - 1) ^ distalCuttingSampleSize s r m <
      m ^ distalCuttingSampleSize s r m := by
  let t₀ := distalCuttingSampleSize s r m
  have ht_ge : r + 1 ≤ t₀ := by dsimp only [t₀, distalCuttingSampleSize]; omega
  have ht_gt : s * r ^ (r + 1) * m ^ r * (r + 1) ^ (r + 1) * (m - 1) ^ (r + 1) < t₀ := by
    dsimp only [t₀, distalCuttingSampleSize]; omega
  have hm_eq : (m - 1) + 1 = m := by omega
  have hchoose : t₀.choose (r + 1) * (m - 1) ^ (t₀ - (r + 1)) ≤ m ^ t₀ := by
    simpa only [hm_eq] using choose_mul_pow_le_add_pow (m - 1) t₀ (r + 1) ht_ge
  have hpow : t₀ ^ (r + 1) * (m - 1) ^ t₀ ≤
      m ^ t₀ * ((r + 1) ^ (r + 1) * (m - 1) ^ (r + 1)) := by
    have hsplit : (m - 1) ^ t₀ = (m - 1) ^ (t₀ - (r + 1)) * (m - 1) ^ (r + 1) := by
      rw [← pow_add, Nat.sub_add_cancel ht_ge]
    calc t₀ ^ (r + 1) * (m - 1) ^ t₀
        = t₀ ^ (r + 1) * ((m - 1) ^ (t₀ - (r + 1)) * (m - 1) ^ (r + 1)) := by rw [hsplit]
      _ ≤ (t₀.choose (r + 1) * (r + 1) ^ (r + 1)) *
            ((m - 1) ^ (t₀ - (r + 1)) * (m - 1) ^ (r + 1)) :=
          Nat.mul_le_mul_right _ (pow_le_choose_mul_pow_self t₀ (r + 1) ht_ge)
      _ = (t₀.choose (r + 1) * (m - 1) ^ (t₀ - (r + 1))) *
            ((r + 1) ^ (r + 1) * (m - 1) ^ (r + 1)) := by ring
      _ ≤ m ^ t₀ * ((r + 1) ^ (r + 1) * (m - 1) ^ (r + 1)) :=
          Nat.mul_le_mul_right _ hchoose
  have hpos_rhs : 0 < t₀ ^ (r + 1) * (m - 1) ^ t₀ :=
    Nat.mul_pos (Nat.pow_pos (distalCuttingSampleSize_pos s r m)) (Nat.pow_pos (by omega))
  refine Nat.lt_of_mul_lt_mul_right (a := t₀ * ((r + 1) ^ (r + 1) * (m - 1) ^ (r + 1))) ?_
  calc s * r ^ (r + 1) * (m * t₀) ^ r * (m - 1) ^ t₀ *
        (t₀ * ((r + 1) ^ (r + 1) * (m - 1) ^ (r + 1)))
      = (s * r ^ (r + 1) * m ^ r * (r + 1) ^ (r + 1) * (m - 1) ^ (r + 1)) *
          (t₀ ^ (r + 1) * (m - 1) ^ t₀) := by rw [mul_pow, pow_succ]; ring
    _ < t₀ * (t₀ ^ (r + 1) * (m - 1) ^ t₀) := Nat.mul_lt_mul_of_pos_right ht_gt hpos_rhs
    _ ≤ t₀ * (m ^ t₀ * ((r + 1) ^ (r + 1) * (m - 1) ^ (r + 1))) := Nat.mul_le_mul_left t₀ hpow
    _ = m ^ t₀ * (t₀ * ((r + 1) ^ (r + 1) * (m - 1) ^ (r + 1))) := by ring

private theorem card_bad_completions_bound {γ : Type*} [DecidableEq γ]
    {B : Finset γ} {t₀ : ℕ} {U G : Finset γ} :
    (Finset.univ.filter fun d : Fin t₀ → B ↦
      U ⊆ Finset.univ.image (fun i ↦ (d i).1) ∧ ∀ i, (d i).1 ∈ G).card ≤
      t₀ ^ U.card * G.card ^ (t₀ - U.card) := by
  let S : Finset (Fin t₀ → B) :=
    Finset.univ.filter fun d ↦ U ⊆ Finset.univ.image (fun i ↦ (d i).1) ∧ ∀ i, (d i).1 ∈ G
  let idxOf : ∀ (d : S) (u : U), Fin t₀ := fun d u ↦
    Classical.choose (Finset.mem_image.mp ((Finset.mem_filter.mp d.2).2.1 u.2))
  have hspec : ∀ (d : S) (u : U), (d.1 (idxOf d u)).1 = u.1 := fun d u ↦
    (Classical.choose_spec (Finset.mem_image.mp ((Finset.mem_filter.mp d.2).2.1 u.2))).2
  have hinj : ∀ d : S, Function.Injective (idxOf d) := fun d _ _ h ↦
    Subtype.ext (by rw [← hspec d _, ← hspec d _, h])
  have hfiber : ∀ f : U → Fin t₀,
      (S.attach.filter fun d ↦ idxOf d = f).card ≤ G.card ^ (t₀ - U.card) := fun f ↦ by
    by_cases hf : Function.Injective f
    · let J : Finset (Fin t₀) := Finset.univ \ Finset.univ.image f
      have hJ : J.card = t₀ - U.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
          Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
      let F := S.attach.filter fun d ↦ idxOf d = f
      let res : F → (J → G) := fun d j ↦
        ⟨(d.1.1 j.1).1, (Finset.mem_filter.mp d.1.2).2.2 j.1⟩
      have hle := Fintype.card_le_of_injective res fun d₁ d₂ hres ↦ by
        have hf₁ : idxOf d₁.1 = f := (Finset.mem_filter.mp d₁.2).2
        have hf₂ : idxOf d₂.1 = f := (Finset.mem_filter.mp d₂.2).2
        refine Subtype.ext (Subtype.ext (funext fun j ↦ Subtype.ext ?_))
        by_cases hj : j ∈ Finset.univ.image f
        · rcases Finset.mem_image.mp hj with ⟨u, -, rfl⟩
          have h1 := hspec d₁.1 u; have h2 := hspec d₂.1 u
          rw [hf₁] at h1; rw [hf₂] at h2; rw [h1, h2]
        · exact congrArg
            (fun g : J → G ↦ (g ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1) hres
      have hF : Fintype.card F = F.card := Fintype.card_coe F
      have hJG : Fintype.card (J → G) = G.card ^ (t₀ - U.card) := by simp [hJ]
      rwa [hF, hJG] at hle
    · have hemp : (S.attach.filter fun d ↦ idxOf d = f) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun d _ hdf ↦ hf (hdf ▸ hinj d)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hsum : S.card = ∑ f : U → Fin t₀, (S.attach.filter fun d ↦ idxOf d = f).card := by
    rw [← Finset.card_attach, Finset.card_eq_sum_card_fiberwise
      (f := idxOf) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hsum]
  exact (Finset.sum_le_sum fun f _ ↦ hfiber f).trans_eq (by simp [Finset.sum_const])

private theorem card_tuples_with_support_card_le {γ : Type*} [DecidableEq γ]
    (B : Finset γ) (k q r : ℕ) (hkr : k ≤ r) (hq : 1 ≤ q) (hqr : q ≤ r) :
    (Finset.univ.filter fun b : Fin k → B ↦
      (Finset.univ.image (fun j ↦ (b j).1)).card = q).card ≤ B.card ^ q * r ^ r := by
  let supp : (Fin k → B) → Finset γ := fun b ↦ Finset.univ.image (fun j ↦ (b j).1)
  let W : Finset (Fin k → B) := Finset.univ.filter fun b ↦ (supp b).card = q
  have hmem : ∀ b ∈ W, supp b ∈ B.powersetCard q := fun b hb ↦ Finset.mem_powersetCard.mpr
    ⟨fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; exact (b j).2,
      (Finset.mem_filter.mp hb).2⟩
  have hfiber : ∀ U ∈ B.powersetCard q, (W.filter fun b ↦ supp b = U).card ≤ r ^ r := fun U hU ↦ by
    have hUcard : U.card = q := (Finset.mem_powersetCard.mp hU).2
    let F := W.filter fun b ↦ supp b = U
    let toU : F → (Fin k → U) := fun b j ↦ ⟨(b.1 j).1,
      (Finset.mem_filter.mp b.2).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hle := Fintype.card_le_of_injective toU fun _ _ h ↦
      Subtype.ext (funext fun j ↦ Subtype.ext (congrArg (fun g : Fin k → U ↦ (g j).1) h))
    have hF : Fintype.card F = F.card := Fintype.card_coe F
    have hUfun : Fintype.card (Fin k → U) = q ^ k := by simp [hUcard]
    rw [hF, hUfun] at hle
    exact hle.trans ((Nat.pow_le_pow_left hqr k).trans (Nat.pow_le_pow_right (by omega) hkr))
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  refine (Finset.sum_le_sum hfiber).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  exact Nat.mul_le_mul_right _ (choose_le_pow B.card q)

private theorem le_foldr_max_of_mem_cells {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} :
    ∀ {Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))} {c},
      c ∈ Ψ → c.1 + 1 ≤ (Ψ.map fun c ↦ c.1 + 1).foldr max 1
  | [], _, hc => by cases hc
  | _ :: _, _, hc => by
    rcases List.mem_cons.mp hc with rfl | htl
    · exact le_max_left _ _
    · exact (le_foldr_max_of_mem_cells htl).trans (le_max_right _ _)

private def cellNonCross {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M]
    (c : Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))) (bBar : Fin (c.1 + 1) → β → M)
    (d : β → M) : Prop :=
  (∀ a : α → M, c.2.Realize (Sum.elim a (fun p ↦ bBar p.1 p.2)) → φ.Realize (Sum.elim a d)) ∨
  (∀ a : α → M, c.2.Realize (Sum.elim a (fun p ↦ bBar p.1 p.2)) → ¬ φ.Realize (Sum.elim a d))

/-- **Generalized `1 / m`-Cutting Sample Lemma**: given a weak distal cell decomposition `Ψ` of
`φ : L.Formula (α ⊕ β)` in `M`, a denominator `m ≥ 2`, and a nonempty finite parameter set
`B ⊆ M^β`, there exists a nonempty sample `B₀ ⊆ B` of cardinality at most
`distalCuttingSampleSize s r m` such that every `a : α → M` is covered by a `B₀`-uncrossed cell
from `Ψ` with parameters in `B₀`, and every `B₀`-uncrossed cell from `Ψ` with parameters in `B₀`
is uncrossed on a subset `G ⊆ B` satisfying `(m - 1) * B.card ≤ m * G.card`. -/
theorem Formula.IsWeakDistalDecompIn.exists_eps_good_sample {L : Language.{u, v}}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))}
    (hΨ : φ.IsWeakDistalDecompIn M Ψ)
    {m : ℕ} (hm : 2 ≤ m) (B : Finset (β → M)) (hB : B.Nonempty) :
    ∃ B₀ : Finset (β → M), B₀ ⊆ B ∧ B₀.Nonempty ∧
      B₀.card ≤ distalCuttingSampleSize Ψ.length ((Ψ.map fun c ↦ c.1 + 1).foldr max 1) m ∧
      (∀ a : α → M, ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → B₀,
        c.2.Realize (Sum.elim a (fun p ↦ (bBar p.1).1 p.2)) ∧
        ∀ d ∈ B₀,
          (∀ a' : α → M, c.2.Realize (Sum.elim a' (fun p ↦ (bBar p.1).1 p.2)) →
            φ.Realize (Sum.elim a' d)) ∨
          (∀ a' : α → M, c.2.Realize (Sum.elim a' (fun p ↦ (bBar p.1).1 p.2)) →
            ¬ φ.Realize (Sum.elim a' d))) ∧
      (∀ c ∈ Ψ, ∀ bBar : Fin (c.1 + 1) → B₀,
        (∀ d ∈ B₀,
          (∀ a : α → M, c.2.Realize (Sum.elim a (fun p ↦ (bBar p.1).1 p.2)) →
            φ.Realize (Sum.elim a d)) ∨
          (∀ a : α → M, c.2.Realize (Sum.elim a (fun p ↦ (bBar p.1).1 p.2)) →
            ¬ φ.Realize (Sum.elim a d))) →
        ∃ G : Finset (β → M), G ⊆ B ∧ (m - 1) * B.card ≤ m * G.card ∧
          ∀ d ∈ G,
            (∀ a : α → M, c.2.Realize (Sum.elim a (fun p ↦ (bBar p.1).1 p.2)) →
              φ.Realize (Sum.elim a d)) ∨
            (∀ a : α → M, c.2.Realize (Sum.elim a (fun p ↦ (bBar p.1).1 p.2)) →
              ¬ φ.Realize (Sum.elim a d))) := by
  classical
  set s := Ψ.length
  set r := (Ψ.map fun c ↦ c.1 + 1).foldr max 1
  let t₀ := distalCuttingSampleSize s r m
  have ht_ge : r + 1 ≤ t₀ := by dsimp only [t₀, distalCuttingSampleSize]; omega
  let cellAt (i : Fin s) : Σ k : ℕ, L.Formula (α ⊕ (Fin (k + 1) × β)) := Ψ.get (Fin.cast rfl i)
  have hcell_le : ∀ i : Fin s, (cellAt i).1 + 1 ≤ r :=
    fun i ↦ le_foldr_max_of_mem_cells (List.get_mem _ _)
  let nonCross (i : Fin s) (b : Fin ((cellAt i).1 + 1) → B) : Finset (β → M) :=
    B.filter (cellNonCross φ (cellAt i) fun j ↦ (b j).1)
  let isBad (i : Fin s) (b : Fin ((cellAt i).1 + 1) → B) : Prop :=
    m * (nonCross i b).card < (m - 1) * B.card
  let suppB {k : ℕ} (b : Fin k → B) : Finset (β → M) := Finset.univ.image (fun j ↦ (b j).1)
  let badSamples (i : Fin s) (b : Fin ((cellAt i).1 + 1) → B) : Finset (Fin t₀ → B) :=
    Finset.univ.filter fun d ↦ suppB b ⊆ suppB d ∧ ∀ k, (d k).1 ∈ nonCross i b
  have hbad_bound : ∀ (i : Fin s) (q : Fin r),
      ∀ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
        (suppB b).card = q.1 + 1 ∧ isBad i b),
        m ^ t₀ * (badSamples i b).card ≤
          (m * t₀) ^ (q.1 + 1) * (m - 1) ^ (t₀ - (q.1 + 1)) * B.card ^ (t₀ - (q.1 + 1)) := by
    intro i q b hb
    have hbq : (suppB b).card = q.1 + 1 := (Finset.mem_filter.mp hb).2.1
    have hbbad : m * (nonCross i b).card < (m - 1) * B.card := (Finset.mem_filter.mp hb).2.2
    have hqt : q.1 + 1 ≤ t₀ := by have := q.2; omega
    have hcard_le : (badSamples i b).card ≤
        t₀ ^ (q.1 + 1) * (nonCross i b).card ^ (t₀ - (q.1 + 1)) := by
      simpa [badSamples, suppB, hbq] using
        card_bad_completions_bound (B := B) (t₀ := t₀) (U := suppB b) (G := nonCross i b)
    have hmpow : m ^ t₀ = m ^ (q.1 + 1) * m ^ (t₀ - (q.1 + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hqt]
    rw [hmpow]; refine (Nat.mul_le_mul_left _ hcard_le).trans ?_
    have hmul : m ^ (q.1 + 1) * m ^ (t₀ - (q.1 + 1)) *
          (t₀ ^ (q.1 + 1) * (nonCross i b).card ^ (t₀ - (q.1 + 1))) =
        (m * t₀) ^ (q.1 + 1) * (m * (nonCross i b).card) ^ (t₀ - (q.1 + 1)) := by
      rw [mul_pow, mul_pow]; ring
    rw [hmul]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbbad.le _)).trans_eq (by rw [mul_pow]; ring)
  let allBad : Finset (Fin t₀ → B) :=
    Finset.univ.biUnion fun i : Fin s ↦
      (Finset.univ.filter fun b : Fin ((cellAt i).1 + 1) → B ↦ isBad i b).biUnion (badSamples i)
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin t₀ → B)).card := by
    have hBt_pos : 0 < B.card ^ t₀ := Nat.pow_pos (Finset.card_pos.mpr hB)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    refine Nat.lt_of_mul_lt_mul_left (a := m ^ t₀) ?_
    have hstep1 : allBad.card ≤ ∑ i : Fin s,
        ∑ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦ isBad i b),
          (badSamples i b).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
    have hpart : ∀ i : Fin s,
        ∑ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦ isBad i b),
          (badSamples i b).card =
        ∑ q : Fin r, ∑ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
            (suppB b).card = q.1 + 1 ∧ isBad i b), (badSamples i b).card := fun i ↦ by
      let Fi := Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦ isBad i b)
      let qOf : (Fin ((cellAt i).1 + 1) → B) → Fin r := fun b ↦
        ⟨(suppB b).card - 1, by
          have : 1 ≤ (suppB b).card :=
            Finset.card_pos.mpr ⟨(b 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
          have : (suppB b).card ≤ r := (Finset.card_image_le.trans (by simp)).trans (hcell_le i)
          omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to (s := Fi) (t := Finset.univ) (g := qOf)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext b; simp only [Fi, qOf, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      have : 1 ≤ (suppB b).card :=
        Finset.card_pos.mpr ⟨(b 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      exact ⟨fun ⟨hb1, _⟩ ↦ ⟨by omega, hb1⟩, fun ⟨_, hb1⟩ ↦ ⟨hb1, by omega⟩⟩
    have hmul_le : m ^ t₀ * allBad.card ≤
        B.card ^ t₀ * (s * r ^ (r + 1) * (m * t₀) ^ r * (m - 1) ^ t₀) := by
      calc m ^ t₀ * allBad.card
          ≤ ∑ i : Fin s, ∑ q : Fin r,
              ∑ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
                (suppB b).card = q.1 + 1 ∧ isBad i b), m ^ t₀ * (badSamples i b).card := by
            simpa only [Finset.mul_sum] using Nat.mul_le_mul_left (m ^ t₀)
              (hstep1.trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ hpart i)))
        _ ≤ ∑ i : Fin s, ∑ q : Fin r,
              ∑ _ ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
                (suppB b).card = q.1 + 1 ∧ isBad i b),
                (m * t₀) ^ (q.1 + 1) * (m - 1) ^ (t₀ - (q.1 + 1)) *
                  B.card ^ (t₀ - (q.1 + 1)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q _ ↦
              Finset.sum_le_sum fun b hb ↦ hbad_bound i q b hb
        _ ≤ ∑ _ : Fin s, ∑ _ : Fin r, B.card ^ t₀ * (r ^ r * (m * t₀) ^ r * (m - 1) ^ t₀) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
            simp only [Finset.sum_const, smul_eq_mul]
            have hsub : (Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
                (suppB b).card = q.1 + 1 ∧ isBad i b)).card ≤ B.card ^ (q.1 + 1) * r ^ r :=
              (Finset.card_le_card fun b hb ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩).trans
                (card_tuples_with_support_card_le B ((cellAt i).1 + 1) (q.1 + 1) r
                  (hcell_le i) (Nat.succ_pos _) q.2)
            have hqt : q.1 + 1 ≤ t₀ := by have := q.2; omega
            have hBpow : B.card ^ (q.1 + 1) * B.card ^ (t₀ - (q.1 + 1)) = B.card ^ t₀ := by
              rw [← pow_add, Nat.add_sub_of_le hqt]
            have hmt : (m * t₀) ^ (q.1 + 1) ≤ (m * t₀) ^ r :=
              Nat.pow_le_pow_right (Nat.mul_pos (by omega) (distalCuttingSampleSize_pos s r m)) q.2
            have hm1pow : (m - 1) ^ (t₀ - (q.1 + 1)) ≤ (m - 1) ^ t₀ :=
              Nat.pow_le_pow_right (by omega) (Nat.sub_le t₀ _)
            calc (Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
                  (suppB b).card = q.1 + 1 ∧ isBad i b)).card *
                  ((m * t₀) ^ (q.1 + 1) * (m - 1) ^ (t₀ - (q.1 + 1)) *
                    B.card ^ (t₀ - (q.1 + 1)))
                ≤ (B.card ^ (q.1 + 1) * r ^ r) *
                    ((m * t₀) ^ (q.1 + 1) * (m - 1) ^ (t₀ - (q.1 + 1)) *
                      B.card ^ (t₀ - (q.1 + 1))) := Nat.mul_le_mul_right _ hsub
              _ = B.card ^ t₀ * (r ^ r * ((m * t₀) ^ (q.1 + 1) *
                    (m - 1) ^ (t₀ - (q.1 + 1)))) := by rw [← hBpow]; ring
              _ ≤ B.card ^ t₀ * (r ^ r * ((m * t₀) ^ r * (m - 1) ^ t₀)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hmt hm1pow))
              _ = B.card ^ t₀ * (r ^ r * (m * t₀) ^ r * (m - 1) ^ t₀) := by ring
        _ = B.card ^ t₀ * (s * r ^ (r + 1) * (m * t₀) ^ r * (m - 1) ^ t₀) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ]
            ring
    exact (hmul_le.trans_lt
      (Nat.mul_lt_mul_of_pos_left (distalCuttingSampleSize_exp_lt s r m hm) hBt_pos)).trans_eq
      (mul_comm _ _)
  obtain ⟨dStar, hdStar⟩ : (Finset.univ \ allBad).Nonempty := Finset.nonempty_iff_ne_empty.mpr
    fun hemp ↦ (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).not_gt hallBad_lt
  let B₀ : Finset (β → M) := suppB dStar
  have hB₀_sub : B₀ ⊆ B := fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; exact (dStar j).2
  have hB₀_ne : B₀.Nonempty :=
    ⟨(dStar ⟨0, distalCuttingSampleSize_pos s r m⟩).1,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨B₀, hB₀_sub, hB₀_ne, Finset.card_image_le.trans (by simp [t₀]), ?_, ?_⟩
  · intro a
    obtain ⟨c, hc, bBar, hbBar, ha, hconst⟩ := hΨ.2 B₀ hB₀_ne a
    refine ⟨c, hc, fun j ↦ ⟨bBar j, hbBar j⟩, ha, fun d hd ↦ ?_⟩
    by_cases hφ : φ.Realize (Sum.elim a d)
    · exact Or.inl fun a' ha' ↦ (hconst a' d hd ha').mpr hφ
    · exact Or.inr fun a' ha' hφ' ↦ hφ ((hconst a' d hd ha').mp hφ')
  · intro c hc bBar hno_cross
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hc
    let i : Fin s := ⟨idx.1, idx.2⟩
    have hci : cellAt i = c := hidx; cases hci
    let bB : Fin ((cellAt i).1 + 1) → B := fun j ↦ ⟨(bBar j).1, hB₀_sub (bBar j).2⟩
    refine ⟨nonCross i bB, Finset.filter_subset _ B, ?_, fun _ hd ↦ (Finset.mem_filter.mp hd).2⟩
    by_contra! hbad
    refine (Finset.mem_sdiff.mp hdStar).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨bB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; exact (bBar j).2,
          fun k ↦ Finset.mem_filter.mpr ⟨(dStar k).2,
            hno_cross (dStar k).1 (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩⟩⟩⟩)

end CuttingSample

/-! ### 2. Multipartite Distal Regularity Lemma -/

section MultipartiteRegularity

private def splitSigmaFin {n : ℕ} (d : Fin (n + 1) → ℕ) :
    (Σ i : Fin (n + 1), Fin (d i)) ≃ Fin (d 0) ⊕ (Σ i : Fin n, Fin (d i.succ)) where
  toFun p :=
    p.1.cases (motive := fun i ↦ Fin (d i) → Fin (d 0) ⊕ (Σ i' : Fin n, Fin (d i'.succ)))
      Sum.inl (fun i' j ↦ Sum.inr ⟨i', j⟩) p.2
  invFun := Sum.elim (fun j ↦ ⟨0, j⟩) (fun p ↦ ⟨p.1.succ, p.2⟩)
  left_inv := by
    rintro ⟨i, j⟩; revert j
    refine Fin.cases ?_ ?_ i
    · intro j; rfl
    · intro i' j; rfl
  right_inv := by rintro (j | ⟨i, j⟩) <;> rfl

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → ℕ) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f); omega

private lemma sum_prod_filter_part {n K : ℕ} {X : Fin n → Type*}
    (W : ∀ i, Finset (X i)) (part : ∀ i, X i → Fin K) :
    ∑ f : Fin n → Fin K, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card =
      ∏ i : Fin n, (W i).card := by
  classical
  have hpi : ∑ f : Fin n → Fin K, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card =
      ∏ i : Fin n, ∑ t : Fin K, ((W i).filter (fun x ↦ part i x = t)).card := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (i : Fin n) (t : Fin K) ↦
        ((W i).filter (fun x ↦ part i x = t)).card)).symm
  rw [hpi]
  exact Finset.prod_congr rfl fun i _ ↦
    (Finset.card_eq_sum_card_fiberwise (f := part i) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma sum_prod_refine_fiber {n K₁ K₂ : ℕ} {X : Fin n → Type*}
    (W : ∀ i, Finset (X i)) (p₁ : ∀ i, X i → Fin K₁) (p₂ : ∀ i, X i → Fin K₂)
    (proj : Fin K₂ → Fin K₁) (hproj : ∀ i x, proj (p₂ i x) = p₁ i x)
    (S : Finset (Fin n → Fin K₁)) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin K₂ ↦ (fun i ↦ proj (h i)) ∈ S),
        ∏ i : Fin n, ((W i).filter (fun x ↦ p₂ i x = h i)).card =
      ∑ g ∈ S, ∏ i : Fin n, ((W i).filter (fun x ↦ p₁ i x = g i)).card := by
  classical
  let H := Finset.univ.filter (fun h : Fin n → Fin K₂ ↦ (fun i ↦ proj (h i)) ∈ S)
  rw [← Finset.sum_fiberwise_of_maps_to (s := H) (t := S)
    (g := fun h i ↦ proj (h i)) (fun h hh ↦ (Finset.mem_filter.mp hh).2)]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hfib : H.filter (fun h ↦ (fun i ↦ proj (h i)) = g) =
      Fintype.piFinset (fun i ↦ Finset.univ.filter (fun t : Fin K₂ ↦ proj t = g i)) := by
    ext h
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun ⟨_, heq⟩ i ↦ heq i,
      fun heq ↦ ⟨by rwa [show (fun i ↦ proj (h i)) = g from funext heq], heq⟩⟩
  have hps := Finset.prod_univ_sum
    (t := fun i : Fin n ↦ Finset.univ.filter (fun t : Fin K₂ ↦ proj t = g i))
    (f := fun (i : Fin n) (t : Fin K₂) ↦ ((W i).filter (fun x ↦ p₂ i x = t)).card)
  rw [hfib, ← hps]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcard := Finset.card_eq_sum_card_fiberwise (s := (W i).filter (fun x ↦ p₁ i x = g i))
    (t := Finset.univ.filter (fun t : Fin K₂ ↦ proj t = g i)) (f := p₂ i) fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hproj i x, hx.2]
  rw [hcard]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hproj_t : proj t = g i := (Finset.mem_filter.mp ht).2
  congr 1; ext x; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hx, hpt⟩ ↦ ⟨⟨hx, by rw [← hproj i x, hpt, hproj_t]⟩, hpt⟩,
    fun ⟨⟨hx, _⟩, hpt⟩ ↦ ⟨hx, hpt⟩⟩

private lemma sum_prod_bad_le_of_good {n K m : ℕ} {X : Fin n → Type*}
    (W : ∀ i, Finset (X i)) (part : ∀ i, X i → Fin K)
    (good : Finset (Fin n → Fin K))
    (hgood : (m - 1) * (∏ i : Fin n, (W i).card) ≤
      m * ∑ f ∈ good, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card) :
    m * ∑ f ∈ Finset.univ \ good, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card ≤
      ∏ i : Fin n, (W i).card := by
  classical
  set P := ∏ i : Fin n, (W i).card
  set G := ∑ f ∈ good, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card
  set B := ∑ f ∈ Finset.univ \ good, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card
  have htot : G + B = P := by
    have h1 := Finset.sum_sdiff (s₁ := good) (s₂ := Finset.univ)
      (f := fun f : Fin n → Fin K ↦ ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card)
      (Finset.subset_univ good)
    rw [add_comm] at h1; simpa only [G, B, P, sum_prod_filter_part] using h1
  rcases m with _ | m'
  · simp
  · have h1 : m' * (G + B) ≤ (m' + 1) * G := by simpa [htot] using hgood
    have h2 : (m' + 1) * B ≤ G + B := by nlinarith
    simpa [htot] using h2

private lemma lift_regular_partition {n K₁ K₂ m : ℕ} {X : Fin n → Type*} {R : Set (∀ i, X i)}
    (hK : K₁ ≤ K₂) (W : ∀ i, Finset (X i))
    (part : ∀ i, X i → Fin K₁) (good : Finset (Fin n → Fin K₁))
    (hhom : ∀ f ∈ good, Set.IsRelHomogeneous R
      (fun i ↦ ((W i).filter (fun x ↦ part i x = f i) : Set (X i))))
    (hcard : (m - 1) * (∏ i : Fin n, (W i).card) ≤
      m * ∑ f ∈ good, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card) :
    ∃ (part' : ∀ i, X i → Fin K₂) (good' : Finset (Fin n → Fin K₂)),
      (∀ f ∈ good', Set.IsRelHomogeneous R
        (fun i ↦ ((W i).filter (fun x ↦ part' i x = f i) : Set (X i)))) ∧
      (m - 1) * (∏ i : Fin n, (W i).card) ≤
        m * ∑ f ∈ good', ∏ i : Fin n, ((W i).filter (fun x ↦ part' i x = f i)).card := by
  classical
  let emb : (Fin n → Fin K₁) → (Fin n → Fin K₂) := fun f i ↦ Fin.castLE hK (f i)
  have hemb : Function.Injective emb := fun _ _ h ↦
    funext fun i ↦ Fin.castLE_injective hK (congrFun h i)
  let part' : ∀ i, X i → Fin K₂ := fun i x ↦ Fin.castLE hK (part i x)
  have hfib : ∀ (f : Fin n → Fin K₁) (i : Fin n),
      (W i).filter (fun x ↦ part' i x = emb f i) = (W i).filter (fun x ↦ part i x = f i) := by
    intro f i; ext x; simp only [Finset.mem_filter, part', emb, (Fin.castLE_injective hK).eq_iff]
  refine ⟨part', good.image emb, ?_, ?_⟩
  · intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    simpa only [hfib f] using hhom f hf
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb h)]; simpa only [hfib] using hcard

private lemma sum_prod_piFinset_card_le {n K : ℕ} {X : Fin n → Type*}
    (W : ∀ i, Finset (X i)) (part : ∀ i, X i → Fin K)
    (S : Finset (Fin n → Fin K)) (T : Finset (∀ i, X i))
    (hsub : ∀ h ∈ S, ∀ w ∈ Fintype.piFinset (fun i ↦ (W i).filter (fun x ↦ part i x = h i)),
      w ∈ T) :
    ∑ h ∈ S, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = h i)).card ≤ T.card := by
  classical
  let box (h : Fin n → Fin K) : Finset (∀ i, X i) :=
    Fintype.piFinset fun i ↦ (W i).filter (fun x ↦ part i x = h i)
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n → Fin K)) box := by
    intro h₁ _ h₂ _ hne; change Disjoint (box h₁) (box h₂)
    rw [Finset.disjoint_left]; intro w hw₁ hw₂; apply hne; funext i
    have h1 := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hw₁) i)).2
    have h2 := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hw₂) i)).2
    exact h1.symm.trans h2
  have hcard_eq : (S.biUnion box).card =
      ∑ h ∈ S, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = h i)).card := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun h _ ↦ Fintype.card_piFinset _
  rw [← hcard_eq]
  refine Finset.card_le_card fun w hw ↦ ?_
  rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwb⟩; exact hsub h hh w hwb

/-- **Multipartite Distal Regularity Lemma**: if every partitioned formula
`φ : L.Formula (Fin p ⊕ Fin q)` admits a weak distal cell decomposition in `M`, then for every
`n`-partite formula `φ : L.Formula ((Σ i : Fin n, Fin (d i)) ⊕ Fin k)` and every denominator
`m ≥ 1`, there exists a uniform partition bound `K ≥ 1` (independent of parameters `c` and finite
vertex sets `W`) such that every family `W : ∀ i : Fin n, Finset (Fin (d i) → M)` can be
partitioned into `K` fibers per coordinate so that homogeneous product boxes cover at least an
`(m - 1) / m` fraction of `∏ i, (W i).card`. -/
theorem Formula.exists_multipartite_regular_partition_of_forall_admitsWeakDistalDecompIn
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hcell : ∀ (p q : ℕ) (φ : L.Formula (Fin p ⊕ Fin q)), φ.AdmitsWeakDistalDecompIn M)
    {n : ℕ} (d : Fin n → ℕ) (k : ℕ)
    (φ : L.Formula ((Σ i : Fin n, Fin (d i)) ⊕ Fin k))
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (c : Fin k → M) (W : ∀ i : Fin n, Finset (Fin (d i) → M)),
        ∃ (part : ∀ i : Fin n, (Fin (d i) → M) → Fin K)
          (good : Finset (Fin n → Fin K)),
          (∀ f ∈ good,
            Set.IsRelHomogeneous
              {x : ∀ i : Fin n, Fin (d i) → M |
                φ.Realize (Sum.elim (fun p ↦ x p.1 p.2) c)}
              (fun i ↦ ((W i).filter (fun x ↦ part i x = f i) : Set (Fin (d i) → M)))) ∧
          (m - 1) * (∏ i : Fin n, (W i).card) ≤
            m * ∑ f ∈ good, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card := by
  classical
  induction n generalizing k m with
  | zero =>
    refine ⟨1, le_rfl, fun _ _ ↦ ⟨fun i ↦ Fin.elim0 i, Finset.univ, fun _ _ ↦ ?_, ?_⟩⟩
    · exact Set.isRelHomogeneous_of_forall_subsingleton _ fun i ↦ Fin.elim0 i
    · simp
  | succ n ih =>
    let dTail : Fin n → ℕ := fun i ↦ d i.succ
    let qTot : ℕ := Fintype.card ((Σ i : Fin n, Fin (dTail i)) ⊕ Fin k)
    let eRight : ((Σ i : Fin n, Fin (dTail i)) ⊕ Fin k) ≃ Fin qTot := Fintype.equivFin _
    let eFull : ((Σ i : Fin (n + 1), Fin (d i)) ⊕ Fin k) ≃ Fin (d 0) ⊕ Fin qTot :=
      (_root_.Equiv.sumCongr (splitSigmaFin d) (_root_.Equiv.refl (Fin k))).trans
        ((_root_.Equiv.sumAssoc _ _ _).trans
          (_root_.Equiv.sumCongr (_root_.Equiv.refl (Fin (d 0))) eRight))
    let φSplit : L.Formula (Fin (d 0) ⊕ Fin qTot) := φ.relabel eFull
    let packRight (w : ∀ i : Fin n, Fin (dTail i) → M) (c : Fin k → M) : Fin qTot → M :=
      Sum.elim (fun p ↦ w p.1 p.2) c ∘ eRight.symm
    have hpack_inj : ∀ c : Fin k → M, Function.Injective (fun w ↦ packRight w c) := by
      intro c w₁ w₂ h; funext i j
      simpa [packRight] using congrFun h (eRight (Sum.inl ⟨i, j⟩))
    have hφSplit_real : ∀ (a : Fin (d 0) → M) (w : ∀ i : Fin n, Fin (dTail i) → M)
        (c : Fin k → M),
        φSplit.Realize (Sum.elim a (packRight w c)) ↔
          φ.Realize (Sum.elim (fun p ↦ (Fin.cases a w : ∀ i, Fin (d i) → M) p.1 p.2) c) := by
      intro a w c; rw [Formula.realize_relabel]
      refine Eq.to_iff (congrArg φ.Realize ?_); ext x
      rcases x with ⟨i, j⟩ | t
      · revert j; refine Fin.cases ?_ ?_ i
        · intro j; rfl
        · intro i' j; simp [eFull, splitSigmaFin, packRight]
      · simp [eFull, packRight]
    obtain ⟨Ψ, hΨ⟩ := hcell (d 0) qTot φSplit
    set s := Ψ.length; set r := (Ψ.map fun c ↦ c.1 + 1).foldr max 1
    have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hΨ.1 |>.ne')
    let T := distalCuttingSampleSize s r (2 * m)
    have hT_pos : 1 ≤ T := distalCuttingSampleSize_pos s r (2 * m)
    let M₀ := s * T ^ r
    have hM₀_pos : 1 ≤ M₀ := Nat.mul_pos hs_pos (Nat.pow_pos hT_pos)
    let cellAt (idx : Fin s) : Σ r₀ : ℕ, L.Formula (Fin (d 0) ⊕ (Fin (r₀ + 1) × Fin qTot)) :=
      Ψ.get (Fin.cast rfl idx)
    have hcell_le : ∀ idx : Fin s, (cellAt idx).1 + 1 ≤ r :=
      fun idx ↦ le_foldr_max_of_mem_cells (List.get_mem _ _)
    let kCell (idx : Fin s) : ℕ := Fintype.card ((Fin ((cellAt idx).1 + 1) × Fin qTot) ⊕ Fin k)
    let eParam (idx : Fin s) :
        ((Fin ((cellAt idx).1 + 1) × Fin qTot) ⊕ Fin k) ≃ Fin (kCell idx) :=
      Fintype.equivFin _
    let gCell (idx : Fin s) :
        Fin (d 0) ⊕ (Fin ((cellAt idx).1 + 1) × Fin qTot) →
          ((Σ i : Fin n, Fin (dTail i)) ⊕ Fin (kCell idx)) ⊕ Fin (d 0) :=
      Sum.elim Sum.inr (fun p ↦ Sum.inl (Sum.inr (eParam idx (Sum.inl p))))
    let gPhi (idx : Fin s) :
        ((Σ i : Fin (n + 1), Fin (d i)) ⊕ Fin k) →
          ((Σ i : Fin n, Fin (dTail i)) ⊕ Fin (kCell idx)) ⊕ Fin (d 0) :=
      Sum.elim
        (fun p ↦ p.1.cases (motive := fun i ↦ Fin (d i) →
            ((Σ i' : Fin n, Fin (dTail i')) ⊕ Fin (kCell idx)) ⊕ Fin (d 0))
          Sum.inr (fun i' j ↦ Sum.inl (Sum.inl ⟨i', j⟩)) p.2)
        (fun t ↦ Sum.inl (Sum.inr (eParam idx (Sum.inr t))))
    let ψSign (idx : Fin s) (b : Bool) :
        L.Formula ((Σ i : Fin n, Fin (dTail i)) ⊕ Fin (kCell idx)) :=
      let body := BoundedFormula.relabel (gPhi idx) φ
      ((BoundedFormula.relabel (gCell idx) (cellAt idx).2).imp (if b then body else body.not)).alls
    let packParam (idx : Fin s) (bBar : Fin ((cellAt idx).1 + 1) → Fin qTot → M)
        (c : Fin k → M) : Fin (kCell idx) → M :=
      Sum.elim (fun p ↦ bBar p.1 p.2) c ∘ (eParam idx).symm
    have hψSign_real : ∀ (idx : Fin s) (b : Bool)
        (bBar : Fin ((cellAt idx).1 + 1) → Fin qTot → M) (c : Fin k → M)
        (w : ∀ i : Fin n, Fin (dTail i) → M),
        (ψSign idx b).Realize (Sum.elim (fun p ↦ w p.1 p.2) (packParam idx bBar c)) ↔
          ∀ a : Fin (d 0) → M, (cellAt idx).2.Realize (Sum.elim a (fun p ↦ bBar p.1 p.2)) →
            if b then φSplit.Realize (Sum.elim a (packRight w c))
            else ¬ φSplit.Realize (Sum.elim a (packRight w c)) := by
      intro idx b bBar c w
      rw [BoundedFormula.realize_alls]
      refine forall_congr' fun a ↦ ?_
      have hfin0 : a ∘ Fin.natAdd (d 0) = default := Subsingleton.elim _ _
      have hcellEq :
          (BoundedFormula.relabel (gCell idx) (cellAt idx).2).Realize
              (Sum.elim (fun p ↦ w p.1 p.2) (packParam idx bBar c)) a ↔
            (cellAt idx).2.Realize (Sum.elim a (fun p ↦ bBar p.1 p.2)) := by
        rw [BoundedFormula.realize_relabel, hfin0]
        refine Eq.to_iff (congrArg (fun f ↦ (cellAt idx).2.Realize f) ?_)
        ext (j | p) <;> simp [gCell, packParam]
      have hphiEq :
          (BoundedFormula.relabel (gPhi idx) φ).Realize
              (Sum.elim (fun p ↦ w p.1 p.2) (packParam idx bBar c)) a ↔
            φSplit.Realize (Sum.elim a (packRight w c)) := by
        rw [BoundedFormula.realize_relabel, hfin0, hφSplit_real]
        refine Eq.to_iff (congrArg (fun f ↦ φ.Realize f) ?_)
        ext (⟨i, j⟩ | t)
        · revert j; refine Fin.cases ?_ ?_ i <;> intro j <;> simp [gPhi]
        · simp [gPhi, packParam]
      cases b <;> simp [hcellEq, hphiEq]
    have hIH : ∀ (idx : Fin s) (b : Bool), ∃ K : ℕ, 1 ≤ K ∧
        ∀ (c' : Fin (kCell idx) → M) (W' : ∀ i : Fin n, Finset (Fin (dTail i) → M)),
          ∃ (part : ∀ i : Fin n, (Fin (dTail i) → M) → Fin K) (good : Finset (Fin n → Fin K)),
            (∀ f ∈ good,
              Set.IsRelHomogeneous
                {x : ∀ i : Fin n, Fin (dTail i) → M |
                  (ψSign idx b).Realize (Sum.elim (fun p ↦ x p.1 p.2) c')}
                (fun i ↦ ((W' i).filter (fun x ↦ part i x = f i) : Set (Fin (dTail i) → M)))) ∧
            (4 * m - 1) * (∏ i : Fin n, (W' i).card) ≤
              (4 * m) * ∑ f ∈ good,
                ∏ i : Fin n, ((W' i).filter (fun x ↦ part i x = f i)).card :=
      fun idx b ↦ ih dTail (kCell idx) (ψSign idx b) (m := 4 * m) (by omega)
    let KIdx (p : Fin s × Bool) : ℕ := Classical.choose (hIH p.1 p.2)
    let KMax : ℕ := max 1 (Finset.univ.sup KIdx)
    have hKMax_pos : 1 ≤ KMax := le_max_left _ _
    have hKIdx_le : ∀ idx b, KIdx (idx, b) ≤ KMax := fun idx b ↦
      (Finset.le_sup (f := KIdx) (Finset.mem_univ (idx, b))).trans (le_max_right _ _)
    let KRef : ℕ := KMax ^ (2 * M₀)
    let K : ℕ := max M₀ KRef
    have hK_pos : 1 ≤ K := hM₀_pos.trans (le_max_left _ _)
    refine ⟨K, hK_pos, fun c W ↦ ?_⟩
    let Rφ : Set (∀ i : Fin (n + 1), Fin (d i) → M) :=
      {x | φ.Realize (Sum.elim (fun p ↦ x p.1 p.2) c)}
    by_cases hemp : ∃ i : Fin (n + 1), W i = ∅
    · rcases hemp with ⟨i₀, hi₀⟩
      refine ⟨fun _ _ ↦ ⟨0, hK_pos⟩, Finset.univ,
        fun _ _ ↦ Set.isRelHomogeneous_of_exists_eq_empty Rφ ⟨i₀, by simp [hi₀]⟩, ?_⟩
      have hzero : ∏ i : Fin (n + 1), (W i).card = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hzero]; simp
    · push Not at hemp
      let WTail : ∀ i : Fin n, Finset (Fin (dTail i) → M) := fun i ↦ W i.succ
      let WBox : Finset (∀ i : Fin n, Fin (dTail i) → M) := Fintype.piFinset WTail
      have hWBox_card : WBox.card = ∏ i : Fin n, (WTail i).card := Fintype.card_piFinset WTail
      have hWBox_ne : WBox.Nonempty :=
        ⟨fun i ↦ (hemp i.succ).choose, Fintype.mem_piFinset.mpr fun i ↦ (hemp i.succ).choose_spec⟩
      let B : Finset (Fin qTot → M) := WBox.image (fun w ↦ packRight w c)
      have hB_card : B.card = WBox.card := Finset.card_image_of_injective WBox (hpack_inj c)
      obtain ⟨B₀, hB₀_sub, hB₀_ne, hB₀_card, hB₀_cover, hB₀_good⟩ :=
        Formula.IsWeakDistalDecompIn.exists_eps_good_sample hΨ (m := 2 * m) (by omega)
          B (hWBox_ne.image _)
      let bDef : B₀ := ⟨hB₀_ne.choose, hB₀_ne.choose_spec⟩
      let eB₀ : B₀ ≃ Fin B₀.card := (Fintype.equivFin B₀).trans
        (Fin.castOrderIso (Fintype.card_coe B₀)).toEquiv
      let enumB₀ : Fin T → B₀ := fun t ↦ if ht : t.1 < B₀.card then eB₀.symm ⟨t.1, ht⟩ else bDef
      have henum_surj : Function.Surjective enumB₀ := fun x ↦
        ⟨⟨(eB₀ x).1, lt_of_lt_of_le (eB₀ x).2 hB₀_card⟩, by simp [enumB₀, (eB₀ x).2]⟩
      let Slot := Fin s × (Fin r → Fin T)
      let eSlot : Slot ≃ Fin M₀ := Fintype.equivFinOfCardEq (by simp [Slot, M₀])
      let slotBBar (q : Slot) : Fin ((cellAt q.1).1 + 1) → B₀ :=
        fun j ↦ enumB₀ (q.2 ⟨j.1, lt_of_lt_of_le j.2 (hcell_le q.1)⟩)
      let slotValid (q : Slot) : Prop :=
        ∀ d ∈ B₀, cellNonCross φSplit (cellAt q.1) (fun j ↦ (slotBBar q j).1) d
      have hcover_slot : ∀ a : Fin (d 0) → M, ∃ q : Slot,
          slotValid q ∧
          (cellAt q.1).2.Realize (Sum.elim a (fun p ↦ (slotBBar q p.1).1 p.2)) := by
        intro a
        obtain ⟨cell, hcell_mem, bBar, ha_real, hnc⟩ := hB₀_cover a
        obtain ⟨idx0, hidx0⟩ := List.mem_iff_get.mp hcell_mem
        let idx : Fin s := ⟨idx0.1, idx0.2⟩
        have hci : cellAt idx = cell := hidx0; cases hci
        let τ : Fin r → Fin T := fun k ↦
          if hk : k.1 < (cellAt idx).1 + 1 then (henum_surj (bBar ⟨k.1, hk⟩)).choose
          else ⟨0, hT_pos⟩
        have hbEq : (fun p : Fin ((cellAt idx).1 + 1) × Fin qTot ↦
              (slotBBar (idx, τ) p.1).1 p.2) = (fun p ↦ (bBar p.1).1 p.2) := by
          funext ⟨j, v⟩
          simp only [slotBBar, τ, j.2, ↓reduceDIte]
          exact congrFun (congrArg Subtype.val (henum_surj (bBar j)).choose_spec) v
        refine ⟨(idx, τ), ?_, ?_⟩
        · intro d hd; simpa only [cellNonCross, hbEq] using hnc d hd
        · simpa only [hbEq] using ha_real
      let part0 : (Fin (d 0) → M) → Slot := fun a ↦ Classical.choose (hcover_slot a)
      have hpart0_spec : ∀ a, slotValid (part0 a) ∧
          (cellAt (part0 a).1).2.Realize (Sum.elim a (fun p ↦ (slotBBar (part0 a) p.1).1 p.2)) :=
        fun a ↦ Classical.choose_spec (hcover_slot a)
      have hpartS_ex : ∀ (q : Slot) (b : Bool),
          ∃ (part : ∀ i : Fin n, (Fin (dTail i) → M) → Fin KMax)
            (good : Finset (Fin n → Fin KMax)),
            (∀ f ∈ good,
              Set.IsRelHomogeneous
                {w : ∀ i : Fin n, Fin (dTail i) → M |
                  (ψSign q.1 b).Realize
                    (Sum.elim (fun p ↦ w p.1 p.2)
                      (packParam q.1 (fun j ↦ (slotBBar q j).1) c))}
                (fun i ↦ ((WTail i).filter (fun x ↦ part i x = f i) : Set (Fin (dTail i) → M)))) ∧
            (4 * m - 1) * (∏ i : Fin n, (WTail i).card) ≤
              (4 * m) * ∑ f ∈ good,
                ∏ i : Fin n, ((WTail i).filter (fun x ↦ part i x = f i)).card := by
        intro q b
        obtain ⟨part, good, hhom, hcard⟩ :=
          (Classical.choose_spec (hIH q.1 b)).2 (packParam q.1 (fun j ↦ (slotBBar q j).1) c) WTail
        exact lift_regular_partition (hKIdx_le q.1 b) WTail part good hhom hcard
      let partS (q : Slot) (b : Bool) := Classical.choose (hpartS_ex q b)
      let goodS (q : Slot) (b : Bool) := Classical.choose (Classical.choose_spec (hpartS_ex q b))
      have hS_spec (q : Slot) (b : Bool) :=
        Classical.choose_spec (Classical.choose_spec (hpartS_ex q b))
      let eRef : ((Slot × Bool) → Fin KMax) ≃ Fin KRef :=
        Fintype.equivFinOfCardEq (by simp [KRef, Slot, M₀, mul_comm])
      let partTail : ∀ i : Fin n, (Fin (dTail i) → M) → Fin KRef :=
        fun i x ↦ eRef fun p ↦ partS p.1 p.2 i x
      let projS (q : Slot) (b : Bool) (t : Fin KRef) : Fin KMax := eRef.symm t (q, b)
      have hprojS : ∀ q b i x, projS q b (partTail i x) = partS q b i x := fun q b i x ↦ by
        simp [projS, partTail]
      let W0q (q : Slot) : Finset (Fin (d 0) → M) := (W 0).filter (fun a ↦ part0 a = q)
      let boxTail (h : Fin n → Fin KRef) (i : Fin n) : Finset (Fin (dTail i) → M) :=
        (WTail i).filter (fun x ↦ partTail i x = h i)
      let badTail (q : Slot) : Finset (Fin n → Fin KRef) :=
        Finset.univ.filter fun h ↦
          ¬ Set.IsRelHomogeneous Rφ
            (Fin.cases (W0q q : Set (Fin (d 0) → M))
              (fun i ↦ (boxTail h i : Set (Fin (dTail i) → M))))
      have hbad_q : ∀ q : Slot,
          (W0q q).card * (m * ∑ h ∈ badTail q, ∏ i : Fin n, (boxTail h i).card) ≤
            (W0q q).card * WBox.card := by
        intro q
        by_cases hW0q : W0q q = ∅
        · simp [hW0q]
        · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hW0q
          have hq_valid : slotValid q := by
            have hEq : part0 a₀ = q := (Finset.mem_filter.mp ha₀).2
            simpa only [hEq] using (hpart0_spec a₀).1
          refine Nat.mul_le_mul_left _ ?_
          obtain ⟨G, hG_sub, hG_card, hG_nc⟩ :=
            hB₀_good (cellAt q.1) (List.get_mem _ _) (slotBBar q) hq_valid
          let badSign (b : Bool) : Finset (Fin n → Fin KRef) :=
            Finset.univ.filter fun h ↦ (fun i ↦ projS q b (h i)) ∈ Finset.univ \ goodS q b
          let badCross : Finset (Fin n → Fin KRef) :=
            (badTail q).filter fun h ↦
              (fun i ↦ projS q true (h i)) ∈ goodS q true ∧
              (fun i ↦ projS q false (h i)) ∈ goodS q false
          have hbad_sub : badTail q ⊆ (badSign true ∪ badSign false) ∪ badCross := by
            intro h hh
            by_cases hp : (fun i ↦ projS q true (h i)) ∈ goodS q true
            · by_cases hn : (fun i ↦ projS q false (h i)) ∈ goodS q false
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, hp, hn⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩))
          have hSign_le : ∀ b : Bool,
              4 * m * ∑ h ∈ badSign b, ∏ i : Fin n, (boxTail h i).card ≤ WBox.card := fun b ↦ by
            rw [show ∑ h ∈ badSign b, ∏ i : Fin n, (boxTail h i).card =
                ∑ g ∈ Finset.univ \ goodS q b,
                  ∏ i : Fin n, ((WTail i).filter (fun x ↦ partS q b i x = g i)).card from
              sum_prod_refine_fiber WTail (partS q b) partTail (projS q b) (hprojS q b) _,
              hWBox_card]
            exact sum_prod_bad_le_of_good WTail (partS q b) (goodS q b) (hS_spec q b).2
          have hCross_le :
              2 * m * ∑ h ∈ badCross, ∏ i : Fin n, (boxTail h i).card ≤ WBox.card := by
            let Tbad := WBox.filter fun w ↦ packRight w c ∉ G
            have hTbad_card : Tbad.card ≤ (B \ G).card := by
              rw [← Finset.card_image_of_injective Tbad (hpack_inj c)]
              refine Finset.card_le_card fun b hb ↦ ?_
              rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
              rcases Finset.mem_filter.mp hw with ⟨hwBox, hwG⟩
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hwBox, hwG⟩
            have hBG_le : 2 * m * (B \ G).card ≤ B.card := by
              rw [Finset.card_sdiff_of_subset hG_sub]
              have hGle : G.card ≤ B.card := Finset.card_le_card hG_sub
              zify [hGle, (show 1 ≤ 2 * m by omega)] at hG_card ⊢; linarith
            have hsum_Tbad : ∑ h ∈ badCross, ∏ i : Fin n, (boxTail h i).card ≤ Tbad.card := by
              refine sum_prod_piFinset_card_le WTail partTail badCross Tbad fun h hh w hw ↦ ?_
              have hwBox : w ∈ WBox := Fintype.mem_piFinset.mpr fun i ↦
                (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hw) i)).1
              refine Finset.mem_filter.mpr ⟨hwBox, fun hwG ↦ ?_⟩
              rcases Finset.mem_filter.mp hh with ⟨hhBad, hhPos, hhNeg⟩
              have hnotHom := (Finset.mem_filter.mp hhBad).2
              have hW0q_cell : ∀ a ∈ W0q q,
                  (cellAt q.1).2.Realize (Sum.elim a (fun p ↦ (slotBBar q p.1).1 p.2)) := by
                intro a ha
                have hEq : part0 a = q := (Finset.mem_filter.mp ha).2
                exact hEq ▸ (hpart0_spec a).2
              have hhom_of : ∀ (b : Bool), (fun i ↦ projS q b (h i)) ∈ goodS q b →
                  (∀ a : Fin (d 0) → M,
                    (cellAt q.1).2.Realize (Sum.elim a (fun p ↦ (slotBBar q p.1).1 p.2)) →
                      if b then φSplit.Realize (Sum.elim a (packRight w c))
                      else ¬ φSplit.Realize (Sum.elim a (packRight w c))) → False := by
                intro b hhb hwReal
                have hsubB : ∀ i : Fin n, (boxTail h i : Set (Fin (dTail i) → M)) ⊆
                    ((WTail i).filter (fun x ↦ partS q b i x = projS q b (h i)) :
                      Set (Fin (dTail i) → M)) := fun i x hx ↦ by
                  rcases Finset.mem_filter.mp hx with ⟨hxW, hxp⟩
                  exact Finset.mem_filter.mpr ⟨hxW, by rw [← hprojS q b i x, hxp]⟩
                have hhomB := ((hS_spec q b).1 _ hhb).mono hsubB
                have hwS : (ψSign q.1 b).Realize
                    (Sum.elim (fun p ↦ w p.1 p.2) (packParam q.1 (fun j ↦ (slotBBar q j).1) c)) :=
                  (hψSign_real q.1 b (fun j ↦ (slotBBar q j).1) c w).mpr hwReal
                let Ubox : ∀ i : Fin (n + 1), Set (Fin (d i) → M) :=
                  Fin.cases (W0q q : Set (Fin (d 0) → M))
                    (fun i' ↦ (boxTail h i' : Set (Fin (dTail i') → M)))
                have hall : ∀ (x : ∀ i : Fin (n + 1), Fin (d i) → M),
                    (∀ i, x i ∈ Ubox i) → if b then x ∈ Rφ else x ∉ Rφ := by
                  intro x hx
                  have hxTailS : (ψSign q.1 b).Realize
                      (Sum.elim (fun p ↦ x p.1.succ p.2)
                        (packParam q.1 (fun j ↦ (slotBBar q j).1) c)) := by
                    rw [Set.isRelHomogeneous_iff] at hhomB
                    rcases hhomB with hallS | hnoneS
                    · exact hallS (fun i ↦ x i.succ) fun i ↦ hx i.succ
                    · exact absurd hwS (hnoneS w (Fintype.mem_piFinset.mp hw))
                  have hreal := (hψSign_real q.1 b (fun j ↦ (slotBBar q j).1) c
                    (fun i ↦ x i.succ)).mp hxTailS (x 0) (hW0q_cell (x 0) (hx 0))
                  have hxEq : (Fin.cases (x 0) (fun i ↦ x i.succ) : ∀ i, Fin (d i) → M) = x := by
                    funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
                  cases b <;> simpa only [hφSplit_real, hxEq, Rφ, Set.mem_ofPred_eq] using hreal
                apply hnotHom; rw [Set.isRelHomogeneous_iff]
                cases b
                · exact Or.inr fun x hx ↦ hall x hx
                · exact Or.inl fun x hx ↦ hall x hx
              rcases hG_nc (packRight w c) hwG with hpos_w | hneg_w
              · exact hhom_of true hhPos hpos_w
              · exact hhom_of false hhNeg hneg_w
            exact ((Nat.mul_le_mul_left _ (hsum_Tbad.trans hTbad_card)).trans hBG_le).trans_eq
              hB_card
          have hsum_le : ∑ h ∈ badTail q, ∏ i : Fin n, (boxTail h i).card ≤
              (∑ h ∈ badSign true, ∏ i : Fin n, (boxTail h i).card) +
              (∑ h ∈ badSign false, ∏ i : Fin n, (boxTail h i).card) +
              (∑ h ∈ badCross, ∏ i : Fin n, (boxTail h i).card) := by
            have h1 := Finset.sum_le_sum_of_subset (f := fun h ↦ ∏ i : Fin n, (boxTail h i).card)
              hbad_sub
            have h2 := sum_union_le_nat (badSign true ∪ badSign false) badCross
              (fun h ↦ ∏ i : Fin n, (boxTail h i).card)
            have h3 := sum_union_le_nat (badSign true) (badSign false)
              (fun h ↦ ∏ i : Fin n, (boxTail h i).card)
            omega
          have hPos := hSign_le true; have hNeg := hSign_le false
          have h4 : 4 * (m * ∑ h ∈ badTail q, ∏ i : Fin n, (boxTail h i).card) ≤ 4 * WBox.card :=
            by nlinarith
          omega
      let part : ∀ i : Fin (n + 1), (Fin (d i) → M) → Fin K :=
        Fin.cases (fun x ↦ Fin.castLE (le_max_left M₀ KRef) (eSlot (part0 x)))
          (fun i x ↦ Fin.castLE (le_max_right M₀ KRef) (partTail i x))
      let good : Finset (Fin (n + 1) → Fin K) :=
        Finset.univ.filter fun f ↦
          Set.IsRelHomogeneous Rφ
            (fun i ↦ ((W i).filter (fun x ↦ part i x = f i) : Set (Fin (d i) → M)))
      refine ⟨part, good, fun f hf ↦ (Finset.mem_filter.mp hf).2, ?_⟩
      have hbad_total :
          m * ∑ f ∈ Finset.univ \ good,
              ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = f i)).card ≤
            ∏ i : Fin (n + 1), (W i).card := by
        let liftPair : Slot × (Fin n → Fin KRef) → (Fin (n + 1) → Fin K) :=
          fun p ↦ Fin.cons (Fin.castLE (le_max_left M₀ KRef) (eSlot p.1))
            (fun i ↦ Fin.castLE (le_max_right M₀ KRef) (p.2 i))
        have hlift_inj : Function.Injective liftPair := by
          rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
          have hq : q₁ = q₂ :=
            eSlot.injective (Fin.castLE_injective (le_max_left M₀ KRef) (congrFun heq 0))
          have hh : h₁ = h₂ := funext fun i ↦
            Fin.castLE_injective (le_max_right M₀ KRef) (congrFun heq i.succ)
          exact Prod.ext hq hh
        let badPairs : Finset (Slot × (Fin n → Fin KRef)) :=
          Finset.univ.sigma badTail |>.map
            ⟨fun p ↦ (p.1, p.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
        have hbad_sub_img : Finset.univ \ good ⊆ badPairs.image liftPair := by
          intro f hf
          have hnotHom : ¬ Set.IsRelHomogeneous Rφ
              (fun i ↦ ((W i).filter (fun x ↦ part i x = f i) : Set (Fin (d i) → M))) := by
            simpa only [good, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
              using hf
          have hne : ∀ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = f i)).Nonempty := by
            intro i; by_contra hemp_i; rw [Finset.not_nonempty_iff_eq_empty] at hemp_i
            exact hnotHom (Set.isRelHomogeneous_of_exists_eq_empty Rφ
              ⟨i, Finset.coe_eq_empty.mpr hemp_i⟩)
          let q : Slot := part0 (hne 0).choose
          have hq_eq : Fin.castLE (le_max_left M₀ KRef) (eSlot q) = f 0 :=
            (Finset.mem_filter.mp (hne 0).choose_spec).2
          let h : Fin n → Fin KRef := fun i ↦ partTail i (hne i.succ).choose
          have hh_eq : ∀ i : Fin n, Fin.castLE (le_max_right M₀ KRef) (h i) = f i.succ :=
            fun i ↦ (Finset.mem_filter.mp (hne i.succ).choose_spec).2
          have hf_eq : liftPair (q, h) = f := by
            funext i; refine Fin.cases hq_eq (fun i' ↦ hh_eq i') i
          have hbox_eq : (fun i : Fin (n + 1) ↦
              ((W i).filter (fun x ↦ part i x = f i) : Set (Fin (d i) → M))) =
              Fin.cases (W0q q : Set (Fin (d 0) → M))
                (fun i ↦ (boxTail h i : Set (Fin (dTail i) → M))) := by
            funext i; refine Fin.cases ?_ ?_ i
            · simp only [Fin.cases_zero, ← hq_eq, W0q, part,
                (Fin.castLE_injective (le_max_left M₀ KRef)).eq_iff, eSlot.injective.eq_iff]
            · intro i'
              simp only [Fin.cases_succ, ← hh_eq i', boxTail, WTail, part,
                (Fin.castLE_injective (le_max_right M₀ KRef)).eq_iff]
              rfl
          refine Finset.mem_image.mpr ⟨(q, h), Finset.mem_map.mpr
            ⟨⟨q, h⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ q,
              Finset.mem_filter.mpr ⟨Finset.mem_univ h, by rwa [← hbox_eq]⟩⟩, rfl⟩, hf_eq⟩
        have hterm_eq : ∀ p : Slot × (Fin n → Fin KRef),
            ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = liftPair p i)).card =
              (W0q p.1).card * ∏ i : Fin n, (boxTail p.2 i).card := by
          rintro ⟨q, h⟩; rw [Fin.prod_univ_succ]
          refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ ↦ ?_)
          · refine congrArg Finset.card ?_; ext x
            simp only [Finset.mem_filter, part, Fin.cases_zero, liftPair, Fin.cons_zero, W0q,
              (Fin.castLE_injective (le_max_left M₀ KRef)).eq_iff, eSlot.injective.eq_iff]
          · refine congrArg Finset.card ?_; ext x
            simp only [Finset.mem_filter, part, Fin.cases_succ, liftPair, Fin.cons_succ, boxTail,
              WTail, (Fin.castLE_injective (le_max_right M₀ KRef)).eq_iff]
        have hsum_bad : ∑ f ∈ Finset.univ \ good,
              ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = f i)).card ≤
            ∑ q : Slot, ∑ h ∈ badTail q,
              (W0q q).card * ∏ i : Fin n, (boxTail h i).card := by
          calc ∑ f ∈ Finset.univ \ good,
                ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = f i)).card
              ≤ ∑ f ∈ badPairs.image liftPair,
                  ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = f i)).card :=
                Finset.sum_le_sum_of_subset hbad_sub_img
            _ = ∑ p ∈ badPairs,
                  ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = liftPair p i)).card :=
                Finset.sum_image fun _ _ _ _ h ↦ hlift_inj h
            _ = ∑ p ∈ Finset.univ.sigma badTail,
                  (W0q p.1).card * ∏ i : Fin n, (boxTail p.2 i).card := by
                rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ ↦ hterm_eq (p.1, p.2)
            _ = ∑ q : Slot, ∑ h ∈ badTail q,
                  (W0q q).card * ∏ i : Fin n, (boxTail h i).card := Finset.sum_sigma _ _ _
        calc m * ∑ f ∈ Finset.univ \ good,
              ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = f i)).card
            ≤ m * ∑ q : Slot, ∑ h ∈ badTail q,
                (W0q q).card * ∏ i : Fin n, (boxTail h i).card := Nat.mul_le_mul_left m hsum_bad
          _ = ∑ q : Slot, (W0q q).card *
                (m * ∑ h ∈ badTail q, ∏ i : Fin n, (boxTail h i).card) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [← Finset.mul_sum, ← mul_assoc, mul_comm m, mul_assoc]
          _ ≤ ∑ q : Slot, (W0q q).card * WBox.card := Finset.sum_le_sum fun q _ ↦ hbad_q q
          _ = (∑ q : Slot, (W0q q).card) * WBox.card := (Finset.sum_mul _ _ _).symm
          _ = (W 0).card * WBox.card := by
              rw [← Finset.card_eq_sum_card_fiberwise (f := part0) (t := Finset.univ)
                (fun _ _ ↦ Finset.mem_univ _)]
          _ = ∏ i : Fin (n + 1), (W i).card := by rw [Fin.prod_univ_succ, hWBox_card]
      set P := ∏ i : Fin (n + 1), (W i).card
      set G := ∑ f ∈ good, ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = f i)).card
      set Bsum := ∑ f ∈ Finset.univ \ good,
        ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = f i)).card
      have htot : G + Bsum = P := by
        have h1 := Finset.sum_sdiff (s₁ := good) (s₂ := Finset.univ)
          (f := fun f : Fin (n + 1) → Fin K ↦
            ∏ i : Fin (n + 1), ((W i).filter (fun x ↦ part i x = f i)).card)
          (Finset.subset_univ good)
        rw [add_comm] at h1; simpa only [G, Bsum, P, sum_prod_filter_part] using h1
      zify [hm] at hbad_total ⊢
      have htot_z : (G : ℤ) + (Bsum : ℤ) = (P : ℤ) := by exact_mod_cast htot
      nlinarith

end MultipartiteRegularity

/-! ### 3. Multipartite Strong Erdős–Hajnal for Parameter-Definable Relations -/

section StrongErdosHajnal

private lemma hasStrongErdosHajnal_of_regular_partition
    {n K : ℕ} (hK : 1 ≤ K) {X : Fin n → Type*} {R : Set (∀ i : Fin n, X i)}
    (hreg : ∀ W : ∀ i : Fin n, Finset (X i),
      ∃ (part : ∀ i : Fin n, X i → Fin K) (good : Finset (Fin n → Fin K)),
        (∀ f ∈ good, Set.IsRelHomogeneous R
          (fun i ↦ ((W i).filter (fun x ↦ part i x = f i) : Set (X i)))) ∧
        ∏ i : Fin n, (W i).card ≤
          2 * ∑ f ∈ good, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card) :
    Set.HasStrongErdosHajnal R := by
  classical
  let D : ℕ := 2 * K ^ n
  have hD_ge : 2 ≤ D := by have : 1 ≤ K ^ n := Nat.pow_pos hK; omega
  let δ : ℝ := 1 / (D : ℝ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; rw [div_lt_one hD_pos]; exact_mod_cast (show 1 < D by omega)
  rw [Set.hasStrongErdosHajnal_iff_isRelHomogeneous]
  refine ⟨δ, hδ0, hδ1, fun W ↦ ?_⟩
  by_cases hemp : ∃ i : Fin n, W i = ∅
  · rcases hemp with ⟨i₀, hi₀⟩
    refine ⟨W, fun _ ↦ Finset.Subset.rfl, fun i ↦ ?_,
      Set.isRelHomogeneous_of_exists_eq_empty R ⟨i₀, Finset.coe_eq_empty.mpr hi₀⟩⟩
    have h0 : (0 : ℝ) ≤ ((W i).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push Not at hemp
    have hW_pos : ∀ i : Fin n, 0 < (W i).card := fun i ↦ Finset.card_pos.mpr (hemp i)
    have hP_pos : 0 < ∏ i : Fin n, (W i).card :=
      Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hW_pos i).ne')
    obtain ⟨part, good, hhom, hcard⟩ := hreg W
    have hgood_ne : good.Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ ?_; simp [h0] at hcard; omega
    have hgood_card : good.card ≤ K ^ n :=
      (Finset.card_le_univ good).trans_eq (by simp)
    have hex_f : ∃ f ∈ good,
        ∏ i : Fin n, (W i).card ≤
          D * ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card := by
      by_contra! hlt
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hgood_ne hlt
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_lt
      have hle1 : good.card * ∏ i : Fin n, (W i).card ≤
          K ^ n * (2 * ∑ f ∈ good, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card) :=
        Nat.mul_le_mul hgood_card hcard
      have hEq : K ^ n * (2 * ∑ f ∈ good,
            ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card) =
          D * ∑ f ∈ good, ∏ i : Fin n, ((W i).filter (fun x ↦ part i x = f i)).card := by
        dsimp [D]; ring
      omega
    obtain ⟨f, hf, hf_bound⟩ := hex_f
    let U : ∀ i : Fin n, Finset (X i) := fun i ↦ (W i).filter (fun x ↦ part i x = f i)
    refine ⟨U, fun i ↦ Finset.filter_subset _ _, fun i₀ ↦ ?_, hhom f hf⟩
    have hprod_rest_le : ∏ i ∈ Finset.univ.erase i₀, (U i).card ≤
        ∏ i ∈ Finset.univ.erase i₀, (W i).card :=
      Finset.prod_le_prod fun i _ ↦ Finset.card_le_card (Finset.filter_subset _ _)
    have hprod_rest_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, (W i).card :=
      Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hW_pos i).ne')
    have hsplitW := (Finset.mul_prod_erase Finset.univ (fun i ↦ (W i).card) (Finset.mem_univ i₀))
    have hsplitU := (Finset.mul_prod_erase Finset.univ (fun i ↦ (U i).card) (Finset.mem_univ i₀))
    have hnat : (W i₀).card ≤ D * (U i₀).card := by
      refine Nat.le_of_mul_le_mul_right ?_ hprod_rest_pos
      calc (W i₀).card * ∏ i ∈ Finset.univ.erase i₀, (W i).card
          = ∏ i : Fin n, (W i).card := hsplitW
        _ ≤ D * ∏ i : Fin n, (U i).card := hf_bound
        _ = D * ((U i₀).card * ∏ i ∈ Finset.univ.erase i₀, (U i).card) := by rw [← hsplitU]
        _ = (D * (U i₀).card) * ∏ i ∈ Finset.univ.erase i₀, (U i).card := by ring
        _ ≤ (D * (U i₀).card) * ∏ i ∈ Finset.univ.erase i₀, (W i).card :=
            Nat.mul_le_mul_left _ hprod_rest_le
    have hcast : ((W i₀).card : ℝ) ≤ (D : ℝ) * ((U i₀).card : ℝ) := by exact_mod_cast hnat
    dsimp [δ]; rw [one_div_mul_eq_div, div_le_iff₀ hD_pos]; linarith

/-- **Chernikov–Starchenko Multipartite Strong Erdős–Hajnal Theorem (via Weak Distal Cell
Decompositions)**: if every partitioned formula `φ : L.Formula (Fin p ⊕ Fin q)` admits a weak
distal cell decomposition in `M`, then every finitary `n`-partite parameter-definable relation
`R : Set (∀ i : Fin n, α i → M)` in `M` satisfies `Set.HasStrongErdosHajnal`. -/
theorem hasStrongErdosHajnal_of_forall_admitsWeakDistalDecompIn
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hcell : ∀ (p q : ℕ) (φ : L.Formula (Fin p ⊕ Fin q)), φ.AdmitsWeakDistalDecompIn M)
    {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    {R : Set (∀ i : Fin n, α i → M)}
    (hR : (Set.univ : Set M).Definable L
      {v : (Σ i : Fin n, α i) → M | (fun i a ↦ v ⟨i, a⟩) ∈ R}) :
    Set.HasStrongErdosHajnal R := by
  classical
  obtain ⟨A₀, _, hA₀⟩ := Set.definable_iff_finitely_definable.mp hR
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hA₀
  let instFin : ∀ i : Fin n, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  let d : Fin n → ℕ := fun i ↦ @Fintype.card (α i) (instFin i)
  let eCoord : ∀ i : Fin n, α i ≃ Fin (d i) := fun i ↦ @Fintype.equivFin (α i) (instFin i)
  let k : ℕ := A₀.card
  let eA : (A₀ : Set M) ≃ Fin k :=
    (Fintype.equivFin (A₀ : Set M)).trans
      (Fin.castOrderIso (Fintype.card_coe A₀)).toEquiv
  let g : ((A₀ : Set M) ⊕ (Σ i : Fin n, α i)) → ((Σ i : Fin n, Fin (d i)) ⊕ Fin k) :=
    Sum.elim (fun a ↦ Sum.inr (eA a)) (fun p ↦ Sum.inl ⟨p.1, eCoord p.1 p.2⟩)
  let φ : L.Formula ((Σ i : Fin n, Fin (d i)) ⊕ Fin k) := ψ.relabel g
  let c : Fin k → M := fun t ↦ (eA.symm t).1
  obtain ⟨K, hK, hreg⟩ :=
    Formula.exists_multipartite_regular_partition_of_forall_admitsWeakDistalDecompIn
      hcell d k φ (m := 2) (by omega)
  have hSEH_fin : Set.HasStrongErdosHajnal
      {x : ∀ i : Fin n, Fin (d i) → M | φ.Realize (Sum.elim (fun p ↦ x p.1 p.2) c)} :=
    hasStrongErdosHajnal_of_regular_partition hK fun W ↦ by simpa using hreg c W
  let f : ∀ i : Fin n, (α i → M) → (Fin (d i) → M) := fun i u j ↦ u ((eCoord i).symm j)
  have hf : ∀ i : Fin n, Function.Injective (f i) := fun i u₁ u₂ h ↦ by
    funext a; simpa [f] using congrFun h (eCoord i a)
  have hpull := hSEH_fin.preimage_pi f hf
  have heq : ((fun (y : ∀ i : Fin n, α i → M) i ↦ f i (y i)) ⁻¹'
      {x : ∀ i : Fin n, Fin (d i) → M | φ.Realize (Sum.elim (fun p ↦ x p.1 p.2) c)}) = R := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Formula.realize_relabel]
    have hmem := Set.ext_iff.mp hψ (fun p : Σ i : Fin n, α i ↦ y p.1 p.2)
    simp only [Set.mem_ofPred_eq] at hmem
    rw [hmem]
    refine Eq.to_iff (congrArg ψ.Realize ?_)
    ext (a | ⟨i, x⟩) <;> simp [g, c, f]
  rwa [heq] at hpull

end StrongErdosHajnal

end PaperLib.FirstOrder.Language
