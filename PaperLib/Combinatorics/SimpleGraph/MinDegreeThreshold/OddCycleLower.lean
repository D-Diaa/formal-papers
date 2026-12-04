module

public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.ZMod.Basic

/-!
# Behrend–Even-Cycle Lower Bound for Odd-Cycle Polynomial Removal

This module proves unconditionally under standard Lean axioms the lower bound half of the
Gishboliner–Jin–Sudakov polynomial removal threshold theorem for odd cycles: for every integer
`k ≥ 1`,
$$\frac{1}{2k + 1} \le \delta_{\mathrm{poly\text{-}rem}}(C_{2k + 1}).$$

## Proof outline

Attach a balanced blow-up of the even cycle `C_{4k + 2}` to a `(2k + 1)`-partite Behrend-sphere
odd-cycle core, joining core layer `i` to booster parts `i` and `i + (2k + 1)`. Every vertex has
degree at least `2K`, matching any `γ < 1 / (2k + 1)`. A `ZMod (2k + 1)` step-sum and `ZMod 2`
side-crossing parity argument confines every `(2k + 1)`-cycle to the core, where discrete-sphere
strict convexity bounds the labelled copy count by `2(2k + 1) M^{2k}`.

## Main declarations

* `PaperLib.SimpleGraph.not_isPolyRemovalAdmissible_cycleGraph_of_lt`:
  for `k ≥ 1` and `γ < 1 / (2k + 1)`, `γ` is not polynomial-removal admissible for `C_{2k + 1}`.
* `PaperLib.SimpleGraph.le_polyRemovalThreshold_cycleGraph`:
  for `k ≥ 1`, `1 / (2k + 1) ≤ (cycleGraph (2 * k + 1)).polyRemovalThreshold`.

## References

* L. Gishboliner, Z. Jin, B. Sudakov, *The minimum degree removal lemma thresholds*,
  J. Combin. Theory Ser. B **166** (2024), 203–221, Theorem 1.2.
* J. Fox, Y. Wigderson, *Minimum degree and the graph removal lemma*,
  J. Graph Theory **102** (2023), no. 4, 648–665.
* F. A. Behrend, *On sets of integers which contain no three terms in arithmetical progression*,
  Proc. Natl. Acad. Sci. USA **32** (1946), no. 12, 331–332.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib
namespace SimpleGraph

/-! ### 1. Lower Bound: Behrend Core with Even-Cycle Booster -/

section LowerBound

private lemma behrend_map_lt_pow {D B : ℕ} {v : Fin D → ℕ} (hv : ∀ j, v j < B) :
    Behrend.map B v < B ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Behrend.map_succ', pow_succ']
    have hv0 : v 0 < B := hv 0
    have hrec : Behrend.map B (v ∘ Fin.succ) + 1 ≤ B ^ D := ih fun j ↦ hv j.succ
    calc
      v 0 + Behrend.map B (v ∘ Fin.succ) * B < B + Behrend.map B (v ∘ Fin.succ) * B :=
        Nat.add_lt_add_right hv0 _
      _ = (Behrend.map B (v ∘ Fin.succ) + 1) * B := by ring
      _ ≤ B ^ D * B := Nat.mul_le_mul_right B hrec
      _ = B * B ^ D := mul_comm _ _

private lemma behrend_sphere_sum_eq_const {D d R_sq ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d)
    {a : Fin (ℓ - 1) → ℕ} {b : ℕ}
    (ha : ∀ t, a t ∈ (Behrend.sphere D d R_sq).image (Behrend.map (ℓ * d)))
    (hb : b ∈ (Behrend.sphere D d R_sq).image (Behrend.map (ℓ * d)))
    (hsum : (∑ t : Fin (ℓ - 1), a t) = (ℓ - 1) * b) :
    ∀ t : Fin (ℓ - 1), a t = b := by
  let B := ℓ * d
  let m := ℓ - 1
  have hmd : m * (d - 1) < ℓ * d :=
    Nat.mul_lt_mul_of_le_of_lt (by omega : m ≤ ℓ) (by omega : d - 1 < d) (by omega : 0 < ℓ)
  choose vx hvx_mem hvx_eq using fun t ↦ Finset.mem_image.mp (ha t)
  obtain ⟨vy, hvy_mem, hvy_eq⟩ := Finset.mem_image.mp hb
  have hmap_lhs : Behrend.map B (∑ t : Fin m, vx t) = ∑ t : Fin m, a t := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ hvx_eq t
  have hmap_rhs : Behrend.map B (m • vy) = m * b := by
    rw [map_nsmul, smul_eq_mul, hvy_eq]
  have hbound_lhs : ∀ j : Fin D, (∑ t : Fin m, vx t) j < B := fun j ↦ by
    rw [Finset.sum_apply]
    have hle : ∑ t : Fin m, vx t j ≤ ∑ _t : Fin m, (d - 1) :=
      Finset.sum_le_sum fun t _ ↦
        Nat.le_sub_one_of_lt (Behrend.mem_box.mp (Behrend.sphere_subset_box (hvx_mem t)) j)
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
    exact hle.trans_lt hmd
  have hbound_rhs : ∀ j : Fin D, (m • vy) j < B := fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    have hyj : vy j ≤ d - 1 :=
      Nat.le_sub_one_of_lt (Behrend.mem_box.mp (Behrend.sphere_subset_box hvy_mem) j)
    exact (Nat.mul_le_mul_left m hyj).trans_lt hmd
  have hvec_eq : (∑ t : Fin m, vx t) = m • vy :=
    Behrend.map_injOn hbound_lhs hbound_rhs (hmap_lhs.trans (hsum.trans hmap_rhs.symm))
  have hsq_x : ∀ t : Fin m, (∑ j : Fin D, ((vx t j : ℤ) ^ 2)) = (R_sq : ℤ) := fun t ↦ by
    exact_mod_cast (Finset.mem_filter.mp (hvx_mem t)).2
  have hsq_y : (∑ j : Fin D, ((vy j : ℤ) ^ 2)) = (R_sq : ℤ) := by
    exact_mod_cast (Finset.mem_filter.mp hvy_mem).2
  have hsum_coord : ∀ j : Fin D, (∑ t : Fin m, (vx t j : ℤ)) = (m : ℤ) * (vy j : ℤ) := fun j ↦ by
    have hj := congrFun hvec_eq j
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    exact_mod_cast hj
  have hzero_sq : ∑ t : Fin m, ∑ j : Fin D, ((vx t j : ℤ) - (vy j : ℤ)) ^ 2 = 0 := by
    have hexp : ∀ t : Fin m, ∀ j : Fin D,
        ((vx t j : ℤ) - (vy j : ℤ)) ^ 2 =
          (vx t j : ℤ) ^ 2 - 2 * (vy j : ℤ) * (vx t j : ℤ) + (vy j : ℤ) ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsq_x]
    have hmid : (∑ t : Fin m, ∑ j : Fin D, 2 * (vy j : ℤ) * (vx t j : ℤ)) =
        2 * (m : ℤ) * (R_sq : ℤ) := by
      rw [Finset.sum_comm]
      calc
        (∑ j : Fin D, ∑ t : Fin m, 2 * (vy j : ℤ) * (vx t j : ℤ))
          = ∑ j : Fin D, 2 * (vy j : ℤ) * ∑ t : Fin m, (vx t j : ℤ) :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin D, 2 * (m : ℤ) * ((vy j : ℤ) ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hsum_coord j]; ring
        _ = 2 * (m : ℤ) * ∑ j : Fin D, ((vy j : ℤ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ = 2 * (m : ℤ) * (R_sq : ℤ) := by rw [hsq_y]
    rw [hmid]
    simp only [hsq_y, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  intro t
  have ht_zero : ∑ j : Fin D, ((vx t j : ℤ) - (vy j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hzero_sq t (Finset.mem_univ t)
  have hvx_eq_vy : vx t = vy := by
    ext j
    have hj_zero : ((vx t j : ℤ) - (vy j : ℤ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ht_zero j (Finset.mem_univ j)
    have hsub : (vx t j : ℤ) - (vy j : ℤ) = 0 := sq_eq_zero_iff.mp hj_zero
    omega
  rw [← hvx_eq t, ← hvy_eq, hvx_eq_vy]

private abbrev OddHostVert (ℓ M K : ℕ) : Type :=
  (Fin ℓ × Fin (ℓ * M)) ⊕ (Fin (2 * ℓ) × Fin K)

private def oddHostAdj (ℓ M K : ℕ) (A : Finset ℕ) :
    OddHostVert ℓ M K → OddHostVert ℓ M K → Prop
  | Sum.inl (i, u), Sum.inl (j, v) =>
      (cycleGraph ℓ).Adj i j ∧
        ∃ (x : Fin M) (a : A), u.1 = x.1 + i.1 * a.1 ∧ v.1 = x.1 + j.1 * a.1
  | Sum.inr (p, _), Sum.inr (p', _) => (cycleGraph (2 * ℓ)).Adj p p'
  | Sum.inl (i, _), Sum.inr (p, _) => p.1 % ℓ = i.1
  | Sum.inr (p, _), Sum.inl (i, _) => p.1 % ℓ = i.1

private def oddHostGraph (ℓ M K : ℕ) (A : Finset ℕ) :
    SimpleGraph (OddHostVert ℓ M K) where
  Adj := oddHostAdj ℓ M K A
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨i, u⟩ | ⟨p, c⟩ <;> rcases v with ⟨j, v⟩ | ⟨p', c'⟩
    · rcases h with ⟨hadj, x, a, hu, hv⟩
      exact ⟨hadj.symm, x, a, hv, hu⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨i, u⟩ | ⟨p, c⟩
    · exact (cycleGraph ℓ).loopless.irrefl i h.1
    · exact (cycleGraph (2 * ℓ)).loopless.irrefl p h⟩

private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).1 = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (t : Fin n) :
    (cycleGraph n).Adj t (t + 1) := by
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left]
  exact fin_val_one (by omega)

private lemma cycleGraph_adj_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (t : Fin n) :
    (cycleGraph n).Adj t (t - 1) := by
  rw [cycleGraph_adj']
  left
  rw [sub_sub_cancel]
  exact fin_val_one (by omega)

private lemma oddHostGraph_minDegree_ge {ℓ M K : ℕ} (hℓ : 3 ≤ ℓ) (hM : 0 < M) (A : Finset ℕ)
    [DecidableRel (oddHostGraph ℓ M K A).Adj] :
    2 * K ≤ (oddHostGraph ℓ M K A).minDegree := by
  classical
  have : Nonempty (OddHostVert ℓ M K) :=
    ⟨Sum.inl (⟨0, by omega⟩, ⟨0, Nat.mul_pos (by omega) hM⟩)⟩
  refine (oddHostGraph ℓ M K A).le_minDegree_of_forall_le_degree (2 * K) fun v ↦ ?_
  rcases v with ⟨i, u⟩ | ⟨p, c⟩
  · let f : Bool × Fin K → OddHostVert ℓ M K := fun b ↦
      if b.1 then Sum.inr (⟨i.1, by omega⟩, b.2)
      else Sum.inr (⟨i.1 + ℓ, by omega⟩, b.2)
    have hf_inj : Function.Injective f := fun b₁ b₂ heq ↦ by
      cases h1 : b₁.1 <;> cases h2 : b₂.1 <;>
        simp only [f, h1, h2, ↓reduceIte, Bool.false_eq_true, Sum.inr.injEq,
          Prod.mk.injEq, Fin.mk.injEq] at heq
      · exact Prod.ext (h1.trans h2.symm) heq.2
      · omega
      · omega
      · exact Prod.ext (h1.trans h2.symm) heq.2
    have hf_sub : Finset.univ.image f ⊆
        (oddHostGraph ℓ M K A).neighborFinset (Sum.inl (i, u)) := by
      intro w hw
      obtain ⟨⟨b, c'⟩, _, rfl⟩ := Finset.mem_image.mp hw
      rw [mem_neighborFinset]
      cases b <;> simp only [f, ↓reduceIte, Bool.false_eq_true, oddHostGraph, oddHostAdj]
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      · exact Nat.mod_eq_of_lt i.2
    calc
      2 * K = Fintype.card (Bool × Fin K) := by simp
      _ = #(Finset.univ.image f) :=
        (Finset.card_image_of_injective Finset.univ hf_inj).symm
      _ ≤ #((oddHostGraph ℓ M K A).neighborFinset (Sum.inl (i, u))) :=
        Finset.card_le_card hf_sub
      _ = (oddHostGraph ℓ M K A).degree (Sum.inl (i, u)) := by rw [card_neighborFinset_eq_degree]
  · have : NeZero (2 * ℓ) := ⟨by omega⟩
    have hne_pm : p + 1 ≠ p - 1 := by
      intro heq
      have h2 : (1 : Fin (2 * ℓ)) + 1 = 0 := by
        calc
          (1 : Fin (2 * ℓ)) + 1 = (p + 1) - (p - 1) := by abel
          _ = 0 := sub_eq_zero.mpr heq
      have hval := congrArg Fin.val h2
      rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega : 1 + 1 < 2 * ℓ)] at hval
      simp at hval
    let f : Bool × Fin K → OddHostVert ℓ M K := fun b ↦
      if b.1 then Sum.inr (p + 1, b.2) else Sum.inr (p - 1, b.2)
    have hf_inj : Function.Injective f := fun b₁ b₂ heq ↦ by
      cases h1 : b₁.1 <;> cases h2 : b₂.1 <;>
        simp only [f, h1, h2, ↓reduceIte, Bool.false_eq_true, Sum.inr.injEq,
          Prod.mk.injEq] at heq
      · exact Prod.ext (h1.trans h2.symm) heq.2
      · exact (hne_pm heq.1.symm).elim
      · exact (hne_pm heq.1).elim
      · exact Prod.ext (h1.trans h2.symm) heq.2
    have hf_sub : Finset.univ.image f ⊆
        (oddHostGraph ℓ M K A).neighborFinset (Sum.inr (p, c)) := by
      intro w hw
      obtain ⟨⟨b, c'⟩, _, rfl⟩ := Finset.mem_image.mp hw
      rw [mem_neighborFinset]
      cases b <;> simp only [f, ↓reduceIte, Bool.false_eq_true, oddHostGraph, oddHostAdj]
      · exact cycleGraph_adj_sub_one (by omega) p
      · exact cycleGraph_adj_add_one (by omega) p
    calc
      2 * K = Fintype.card (Bool × Fin K) := by simp
      _ = #(Finset.univ.image f) :=
        (Finset.card_image_of_injective Finset.univ hf_inj).symm
      _ ≤ #((oddHostGraph ℓ M K A).neighborFinset (Sum.inr (p, c))) :=
        Finset.card_le_card hf_sub
      _ = (oddHostGraph ℓ M K A).degree (Sum.inr (p, c)) := by rw [card_neighborFinset_eq_degree]

private lemma oddHostGraph_hasEdgeDisjointCopies {ℓ M K : ℕ} (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < M) :
    (cycleGraph ℓ).HasEdgeDisjointCopies (oddHostGraph ℓ M K A) (M * #A) := by
  classical
  have hcard : Fintype.card (Fin M × A) = M * #A := by simp
  let eqIdx : Fin (M * #A) ≃ Fin M × A := (Fintype.equivFinOfCardEq hcard).symm
  let copyOf : Fin M × A → (cycleGraph ℓ).Copy (oddHostGraph ℓ M K A) := fun xa ↦
    { toHom :=
        { toFun := fun i ↦ Sum.inl (i, ⟨xa.1.1 + i.1 * xa.2.1, by
            have ha : xa.2.1 < M := hA xa.2.1 xa.2.2
            calc
              xa.1.1 + i.1 * xa.2.1 < M + i.1 * M :=
                Nat.add_lt_add_of_lt_of_le xa.1.2 (Nat.mul_le_mul_left i.1 ha.le)
              _ = (i.1 + 1) * M := by ring
              _ ≤ ℓ * M := Nat.mul_le_mul_right M i.2⟩)
          map_rel' := fun {i j} hij ↦ ⟨hij, xa.1, xa.2, rfl, rfl⟩ }
      injective' := fun i j heq ↦ (Prod.mk.inj (Sum.inl.inj heq)).1 }
  refine ⟨fun idx ↦ copyOf (eqIdx idx), fun idx₁ idx₂ hne ↦ Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
  induction e₁ using Sym2.ind with | _ i₁ j₁ =>
  induction e₂ using Sym2.ind with | _ i₂ j₂ =>
  change (cycleGraph ℓ).Adj i₁ j₁ at he₁
  change s(copyOf (eqIdx idx₂) i₂, copyOf (eqIdx idx₂) j₂) =
    s(copyOf (eqIdx idx₁) i₁, copyOf (eqIdx idx₁) j₁) at heq
  rw [Sym2.eq_iff] at heq
  have hsolve : ∀ (a₁ b₁ a₂ b₂ : Fin ℓ), (cycleGraph ℓ).Adj a₁ b₁ →
      copyOf (eqIdx idx₁) a₁ = copyOf (eqIdx idx₂) a₂ →
      copyOf (eqIdx idx₁) b₁ = copyOf (eqIdx idx₂) b₂ → idx₁ = idx₂ := by
    intro a₁ b₁ a₂ b₂ hab h1 h2
    have h1p := Prod.mk.inj (Sum.inl.inj h1)
    have h2p := Prod.mk.inj (Sum.inl.inj h2)
    have hne_ab : a₁.1 ≠ b₁.1 := Fin.val_ne_of_ne ((cycleGraph ℓ).ne_of_adj hab)
    have h1' : (eqIdx idx₁).1.1 + a₁.1 * (eqIdx idx₁).2.1 =
        (eqIdx idx₂).1.1 + a₁.1 * (eqIdx idx₂).2.1 := by
      have hv := congrArg Fin.val h1p.2
      dsimp at hv
      rwa [← h1p.1] at hv
    have h2' : (eqIdx idx₁).1.1 + b₁.1 * (eqIdx idx₁).2.1 =
        (eqIdx idx₂).1.1 + b₁.1 * (eqIdx idx₂).2.1 := by
      have hv := congrArg Fin.val h2p.2
      dsimp at hv
      rwa [← h2p.1] at hv
    have h1Z : ((eqIdx idx₁).1.1 : ℤ) + (a₁.1 : ℤ) * ((eqIdx idx₁).2.1 : ℤ) =
        ((eqIdx idx₂).1.1 : ℤ) + (a₁.1 : ℤ) * ((eqIdx idx₂).2.1 : ℤ) := by exact_mod_cast h1'
    have h2Z : ((eqIdx idx₁).1.1 : ℤ) + (b₁.1 : ℤ) * ((eqIdx idx₁).2.1 : ℤ) =
        ((eqIdx idx₂).1.1 : ℤ) + (b₁.1 : ℤ) * ((eqIdx idx₂).2.1 : ℤ) := by exact_mod_cast h2'
    have hdiff : ((a₁.1 : ℤ) - (b₁.1 : ℤ)) *
        (((eqIdx idx₁).2.1 : ℤ) - ((eqIdx idx₂).2.1 : ℤ)) = 0 := by linarith
    have haZ : ((eqIdx idx₁).2.1 : ℤ) - ((eqIdx idx₂).2.1 : ℤ) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (by omega)
    have ha_eq : (eqIdx idx₁).2.1 = (eqIdx idx₂).2.1 := by omega
    have hx_eq : (eqIdx idx₁).1.1 = (eqIdx idx₂).1.1 := by rw [ha_eq] at h1'; omega
    exact eqIdx.injective (Prod.ext (Fin.ext hx_eq) (Subtype.ext ha_eq))
  apply hne
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hsolve i₁ j₁ i₂ j₂ he₁ h1.symm h2.symm
  · exact hsolve i₁ j₁ j₂ i₂ he₁ h2.symm h1.symm

private def hostLabel {ℓ M K : ℕ} : OddHostVert ℓ M K → ZMod ℓ
  | Sum.inl (i, _) => (i.1 : ZMod ℓ)
  | Sum.inr (p, _) => (p.1 : ZMod ℓ)

private lemma natCast_fin_sub_eq_one_zmod {n m : ℕ} (hdvd : m ∣ n) (hn : 3 ≤ n)
    {a b : Fin n} (hadj : (cycleGraph n).Adj a b) :
    (b.1 : ZMod m) - (a.1 : ZMod m) = 1 ∨ (b.1 : ZMod m) - (a.1 : ZMod m) = -1 := by
  have : NeZero n := ⟨by omega⟩
  have hmod : ∀ x : ℕ, ((x % n : ℕ) : ZMod m) = (x : ZMod m) := fun x ↦ by
    have h := Nat.div_add_mod x n
    have hZ : ((n * (x / n) + x % n : ℕ) : ZMod m) = (x : ZMod m) := by rw [h]
    push_cast at hZ
    have hn0 : (n : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff n m).mpr hdvd
    rw [hn0, zero_mul, zero_add] at hZ
    exact hZ
  have hadd1 : ∀ u v : Fin n, (u - v).1 = 1 → (u.1 : ZMod m) - (v.1 : ZMod m) = 1 :=
    fun u v h ↦ by
      have hsub : u - v = 1 := Fin.ext (h.trans (fin_val_one (by omega)).symm)
      have hu : u = v + 1 := eq_add_of_sub_eq' hsub
      have hval : u.1 = (v.1 + 1) % n := by
        rw [hu, Fin.val_add, fin_val_one (by omega)]
      rw [hval, hmod]
      push_cast
      ring
  rw [cycleGraph_adj'] at hadj
  rcases hadj with h | h
  · right
    have h1 := hadd1 a b h
    linear_combination -h1
  · left
    exact hadd1 b a h

private lemma oddHostAdj_label_step {ℓ M K : ℕ} (hℓ : 3 ≤ ℓ) {A : Finset ℕ}
    {u v : OddHostVert ℓ M K} (hadj : (oddHostGraph ℓ M K A).Adj u v) :
    (u.isLeft = v.isLeft ∧
      (hostLabel v - hostLabel u = 1 ∨ hostLabel v - hostLabel u = -1)) ∨
    (u.isLeft ≠ v.isLeft ∧ hostLabel v - hostLabel u = 0) := by
  rcases u with ⟨i, u⟩ | ⟨p, c⟩ <;> rcases v with ⟨j, v⟩ | ⟨p', c'⟩
  · left
    exact ⟨rfl, natCast_fin_sub_eq_one_zmod dvd_rfl hℓ hadj.1⟩
  · right
    refine ⟨by simp, ?_⟩
    simp only [hostLabel, sub_eq_zero]
    have hp : p'.1 % ℓ = i.1 := hadj
    rw [← hp]
    have hdiv := Nat.div_add_mod p'.1 ℓ
    have hZ : ((ℓ * (p'.1 / ℓ) + p'.1 % ℓ : ℕ) : ZMod ℓ) = (p'.1 : ZMod ℓ) := by rw [hdiv]
    push_cast at hZ
    rw [ZMod.natCast_self, zero_mul, zero_add] at hZ
    exact hZ.symm
  · right
    refine ⟨by simp, ?_⟩
    simp only [hostLabel, sub_eq_zero]
    have hp : p.1 % ℓ = j.1 := hadj
    rw [← hp]
    have hdiv := Nat.div_add_mod p.1 ℓ
    have hZ : ((ℓ * (p.1 / ℓ) + p.1 % ℓ : ℕ) : ZMod ℓ) = (p.1 : ZMod ℓ) := by rw [hdiv]
    push_cast at hZ
    rw [ZMod.natCast_self, zero_mul, zero_add] at hZ
    exact hZ
  · left
    exact ⟨rfl, natCast_fin_sub_eq_one_zmod ⟨2, mul_comm 2 ℓ⟩ (by omega) hadj⟩

private lemma cycleGraph_odd_copy_in_core {k M K : ℕ} (hk : 1 ≤ k) {A : Finset ℕ}
    (ψ : (cycleGraph (2 * k + 1)).Copy (oddHostGraph (2 * k + 1) M K A)) :
    (∀ t : Fin (2 * k + 1), (ψ t).isLeft = true) ∧
      ((∀ t : Fin (2 * k + 1), hostLabel (ψ (t + 1)) - hostLabel (ψ t) = 1) ∨
        (∀ t : Fin (2 * k + 1), hostLabel (ψ (t + 1)) - hostLabel (ψ t) = -1)) := by
  classical
  let ℓ := 2 * k + 1
  have hℓ3 : 3 ≤ ℓ := by omega
  have : NeZero ℓ := ⟨by omega⟩
  let step : Fin ℓ → ℤ := fun t ↦
    if (ψ t).isLeft ≠ (ψ (t + 1)).isLeft then 0
    else if hostLabel (ψ (t + 1)) - hostLabel (ψ t) = 1 then 1 else -1
  have hstep_zmod : ∀ t : Fin ℓ, (step t : ZMod ℓ) = hostLabel (ψ (t + 1)) - hostLabel (ψ t) := by
    intro t
    have hadj : (oddHostGraph ℓ M K A).Adj (ψ t) (ψ (t + 1)) :=
      ψ.toHom.map_adj (cycleGraph_adj_add_one hℓ3 t)
    rcases oddHostAdj_label_step hℓ3 hadj with ⟨hsame, h1 | hm1⟩ | ⟨hdiff, h0⟩
    · simp [step, hsame, h1]
    · by_cases h1 : hostLabel (ψ (t + 1)) - hostLabel (ψ t) = 1
      · simp [step, hsame, h1]
      · dsimp [step]
        simp only [hsame, not_true_eq_false, ↓reduceIte, h1, Int.cast_neg, Int.cast_one]
        exact hm1.symm
    · simp [step, hdiff, h0]
  have hstep_abs : ∀ t : Fin ℓ, |step t| ≤ 1 := fun t ↦ by
    dsimp [step]
    split_ifs <;> norm_num
  have hsum_zmod : ((∑ t : Fin ℓ, step t : ℤ) : ZMod ℓ) = 0 := by
    rw [Int.cast_sum]
    simp_rw [hstep_zmod]
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ t : Fin ℓ, hostLabel (ψ (t + 1)) = ∑ t : Fin ℓ, hostLabel (ψ t) :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin ℓ)) _ _ fun _ ↦ rfl
    rw [hshift, sub_self]
  have hdvd : (ℓ : ℤ) ∣ ∑ t : Fin ℓ, step t :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsum_zmod
  let sideBit : OddHostVert ℓ M K → ZMod 2 := fun v ↦ if v.isLeft then 0 else 1
  have hstep_mod2 : ∀ t : Fin ℓ,
      ((step t : ℤ) : ZMod 2) = 1 + (sideBit (ψ (t + 1)) - sideBit (ψ t)) := fun t ↦ by
    dsimp [step, sideBit]
    cases h1 : (ψ t).isLeft <;> cases h2 : (ψ (t + 1)).isLeft <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false,
        ↓reduceIte, Int.cast_zero, sub_self, add_zero, sub_zero, zero_sub]
    · split_ifs <;> decide
    · decide
    · decide
    · split_ifs <;> decide
  have hsum_mod2 : ((∑ t : Fin ℓ, step t : ℤ) : ZMod 2) = 1 := by
    rw [Int.cast_sum]
    simp_rw [hstep_mod2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hshift : ∑ t : Fin ℓ, sideBit (ψ (t + 1)) = ∑ t : Fin ℓ, sideBit (ψ t) :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin ℓ)) _ _ fun _ ↦ rfl
    rw [hshift, sub_self, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    change ((2 * k + 1 : ℕ) : ZMod 2) = 1
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
  have hsum_ne : ∑ t : Fin ℓ, step t ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hsum_mod2
    exact zero_ne_one hsum_mod2
  have hℓ_le_abs : (ℓ : ℤ) ≤ |∑ t : Fin ℓ, step t| := by
    obtain ⟨m, hm⟩ := hdvd
    have hm_ne : m ≠ 0 := fun h0 ↦ hsum_ne (by rw [hm, h0, mul_zero])
    have hm_abs : 1 ≤ |m| := Int.one_le_abs hm_ne
    rw [hm, abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg ℓ) hm_abs
  have habs_le_sum : |∑ t : Fin ℓ, step t| ≤ ∑ t : Fin ℓ, |step t| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsum_abs_le : ∑ t : Fin ℓ, |step t| ≤ (ℓ : ℤ) := by
    calc
      ∑ t : Fin ℓ, |step t| ≤ ∑ _t : Fin ℓ, (1 : ℤ) :=
        Finset.sum_le_sum fun t _ ↦ hstep_abs t
      _ = (ℓ : ℤ) := by simp
  have habs_eq : |∑ t : Fin ℓ, step t| = (ℓ : ℤ) :=
    le_antisymm (habs_le_sum.trans hsum_abs_le) hℓ_le_abs
  have hsum_abs_eq : ∑ t : Fin ℓ, |step t| = (ℓ : ℤ) :=
    le_antisymm hsum_abs_le (hℓ_le_abs.trans habs_le_sum)
  have hall_abs_one : ∀ t : Fin ℓ, |step t| = 1 := by
    intro t
    by_contra hne
    have hlt : |step t| < 1 := lt_of_le_of_ne (hstep_abs t) hne
    have hstrict : ∑ s : Fin ℓ, |step s| < ∑ _s : Fin ℓ, (1 : ℤ) :=
      Finset.sum_lt_sum (fun s _ ↦ hstep_abs s) ⟨t, Finset.mem_univ t, hlt⟩
    simp at hstrict
    omega
  have hsame_step : ∀ t : Fin ℓ, (ψ t).isLeft = (ψ (t + 1)).isLeft := by
    intro t
    by_contra hdiff
    have h0 : step t = 0 := by simp [step, hdiff]
    have h1 := hall_abs_one t
    rw [h0, abs_zero] at h1
    omega
  have hall_same : ∀ t : Fin ℓ, (ψ t).isLeft = (ψ 0).isLeft := by
    intro t
    rcases t with ⟨m, hm⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_lt : m < ℓ := by omega
      have hsucc : (⟨m + 1, hm⟩ : Fin ℓ) = ⟨m, hm_lt⟩ + 1 := by
        ext
        rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt hm]
      rw [hsucc, ← hsame_step ⟨m, hm_lt⟩, ih hm_lt]
  have hall_left : ∀ t : Fin ℓ, (ψ t).isLeft = true := by
    cases h0 : (ψ 0).isLeft
    · exfalso
      let par : Fin ℓ → ZMod 2 := fun t ↦
        match ψ t with
        | Sum.inl _ => 0
        | Sum.inr (p, _) => (p.1 : ZMod 2)
      have hpar_step : ∀ t : Fin ℓ, par (t + 1) - par t = 1 := fun t ↦ by
        have h1 : (ψ t).isLeft = false := (hall_same t).trans h0
        have h2 : (ψ (t + 1)).isLeft = false := (hall_same (t + 1)).trans h0
        have hadj : (oddHostGraph ℓ M K A).Adj (ψ t) (ψ (t + 1)) :=
          ψ.toHom.map_adj (cycleGraph_adj_add_one hℓ3 t)
        rcases ht : ψ t with ⟨i, u⟩ | ⟨p, c⟩
        · simp [ht] at h1
        · rcases ht' : ψ (t + 1) with ⟨j, v⟩ | ⟨p', c'⟩
          · simp [ht'] at h2
          · rw [ht, ht'] at hadj
            simp only [par, ht, ht']
            rcases natCast_fin_sub_eq_one_zmod (m := 2) ⟨ℓ, rfl⟩ (by omega) hadj with hp | hp
            · exact hp
            · rw [hp]; decide
      have hsum_par : (∑ t : Fin ℓ, (par (t + 1) - par t)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hshift : ∑ t : Fin ℓ, par (t + 1) = ∑ t : Fin ℓ, par t :=
          Fintype.sum_equiv (Equiv.addRight (1 : Fin ℓ)) _ _ fun _ ↦ rfl
        rw [hshift, sub_self]
      simp_rw [hpar_step] at hsum_par
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hsum_par
      have hodd2 : ((ℓ : ℕ) : ZMod 2) = 1 := by
        change ((2 * k + 1 : ℕ) : ZMod 2) = 1
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul, zero_add]
      rw [hodd2] at hsum_par
      exact one_ne_zero hsum_par
    · exact fun t ↦ (hall_same t).trans h0
  refine ⟨hall_left, ?_⟩
  rcases (abs_eq (Nat.cast_nonneg ℓ)).mp habs_eq with hpos | hneg
  · left
    intro t
    have hle : ∀ s : Fin ℓ, step s ≤ 1 := fun s ↦ (le_abs_self _).trans (hstep_abs s)
    have hstep1 : step t = 1 := by
      by_contra hne
      have hlt : step t < 1 := lt_of_le_of_ne (hle t) hne
      have hstrict : ∑ s : Fin ℓ, step s < ∑ _s : Fin ℓ, (1 : ℤ) :=
        Finset.sum_lt_sum (fun s _ ↦ hle s) ⟨t, Finset.mem_univ t, hlt⟩
      simp at hstrict
      omega
    rw [← hstep_zmod t, hstep1, Int.cast_one]
  · right
    intro t
    have hge : ∀ s : Fin ℓ, -1 ≤ step s := fun s ↦ neg_le_of_abs_le (hstep_abs s)
    have hstepm1 : step t = -1 := by
      by_contra hne
      have hgt : -1 < step t := lt_of_le_of_ne (hge t) (Ne.symm hne)
      have hstrict : ∑ _s : Fin ℓ, (-1 : ℤ) < ∑ s : Fin ℓ, step s :=
        Finset.sum_lt_sum (fun s _ ↦ hge s) ⟨t, Finset.mem_univ t, hgt⟩
      simp at hstrict
      omega
    rw [← hstep_zmod t, hstepm1, Int.cast_neg, Int.cast_one]

private lemma labelledCopyCount_oddHostGraph_le {k D d R_sq K : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (oddHostGraph (2 * k + 1) (((2 * k + 1) * d) ^ D) K
      ((Behrend.sphere D d R_sq).image (Behrend.map ((2 * k + 1) * d)))).labelledCopyCount
        (cycleGraph (2 * k + 1)) ≤
      2 * (2 * k + 1) * (((2 * k + 1) * d) ^ D) ^ (2 * k) := by
  classical
  set ℓ := 2 * k + 1
  set M := (ℓ * d) ^ D
  set A := (Behrend.sphere D d R_sq).image (Behrend.map (ℓ * d))
  have hℓ3 : 3 ≤ ℓ := by omega
  have : NeZero ℓ := ⟨by omega⟩
  have hM_pos : 1 ≤ M := Nat.one_le_pow D (ℓ * d) (Nat.mul_pos (by omega) (by omega))
  have hA_le_M : #A ≤ M :=
    Finset.card_image_le.trans ((Finset.card_le_card Behrend.sphere_subset_box).trans
      (Behrend.card_box.trans_le (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left d (by omega)) D)))
  let G := oddHostGraph ℓ M K A
  have hex_code : ∀ ψ : (cycleGraph ℓ).Copy G,
      ∃ c : Fin ℓ × Bool × Fin M × A,
        ∀ j : Fin ℓ, ∃ u : Fin (ℓ * M),
          u.1 = c.2.2.1.1 + j.1 * c.2.2.2.1 ∧
          ψ (if c.2.1 then c.1 + j else c.1 - j) = Sum.inl (j, u) := by
    intro ψ
    obtain ⟨hall_left, hdir⟩ := cycleGraph_odd_copy_in_core hk ψ
    have hcore : ∀ t : Fin ℓ, ∃ iu : Fin ℓ × Fin (ℓ * M), ψ t = Sum.inl iu := fun t ↦ by
      rcases ht : ψ t with iu | pc
      · exact ⟨iu, rfl⟩
      · have h := hall_left t; simp [ht] at h
    choose iu hiu using hcore
    have hzmod_fin : ∀ a b : Fin ℓ, (a.1 : ZMod ℓ) = (b.1 : ZMod ℓ) → a = b := fun a b h ↦ by
      have h' : (ZMod.val (a.1 : ZMod ℓ)) = ZMod.val (b.1 : ZMod ℓ) := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h'
      exact Fin.ext h'
    have hfin_zmod : ∀ a b : Fin ℓ, (a.1 : ZMod ℓ) + (b.1 : ZMod ℓ) = ((a + b).1 : ZMod ℓ) :=
      fun a b ↦ by
        rw [Fin.val_add]
        have hdiv := Nat.div_add_mod (a.1 + b.1) ℓ
        have hZ : ((ℓ * ((a.1 + b.1) / ℓ) + (a.1 + b.1) % ℓ : ℕ) : ZMod ℓ) =
            ((a.1 + b.1 : ℕ) : ZMod ℓ) := by rw [hdiv]
        push_cast at hZ
        rw [ZMod.natCast_self, zero_mul, zero_add] at hZ
        exact hZ.symm
    have hrot : ∃ (t₀ : Fin ℓ) (dir : Bool), ∀ j : Fin ℓ,
        (iu (if dir then t₀ + j else t₀ - j)).1 = j := by
      rcases hdir with hplus | hminus
      · have hlin : ∀ t : Fin ℓ, (iu t).1 = (iu 0).1 + t := by
          intro t
          rcases t with ⟨m, hm⟩
          induction m with
          | zero => simp
          | succ m ih =>
            have hm_lt : m < ℓ := by omega
            have hsucc : (⟨m + 1, hm⟩ : Fin ℓ) = ⟨m, hm_lt⟩ + 1 := by
              ext; rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt hm]
            have hstep := hplus ⟨m, hm_lt⟩
            rw [hiu, hiu] at hstep
            simp only [hostLabel] at hstep
            have heqZ : ((iu (⟨m, hm_lt⟩ + 1)).1.1 : ZMod ℓ) =
                ((iu ⟨m, hm_lt⟩).1.1 : ZMod ℓ) + 1 := eq_add_of_sub_eq' hstep
            have h1Z : (1 : ZMod ℓ) = ((1 : Fin ℓ).1 : ZMod ℓ) := by
              rw [fin_val_one (by omega), Nat.cast_one]
            rw [h1Z, hfin_zmod] at heqZ
            have hstepF : (iu (⟨m, hm_lt⟩ + 1)).1 = (iu ⟨m, hm_lt⟩).1 + 1 := hzmod_fin _ _ heqZ
            rw [hsucc, hstepF, ih hm_lt, add_assoc]
        refine ⟨-(iu 0).1, true, fun j ↦ ?_⟩
        simp only [↓reduceIte]
        rw [hlin]
        abel
      · have hlin : ∀ t : Fin ℓ, (iu t).1 = (iu 0).1 - t := by
          intro t
          rcases t with ⟨m, hm⟩
          induction m with
          | zero => simp
          | succ m ih =>
            have hm_lt : m < ℓ := by omega
            have hsucc : (⟨m + 1, hm⟩ : Fin ℓ) = ⟨m, hm_lt⟩ + 1 := by
              ext; rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt hm]
            have hstep := hminus ⟨m, hm_lt⟩
            rw [hiu, hiu] at hstep
            simp only [hostLabel] at hstep
            have heqZ : ((iu (⟨m, hm_lt⟩ + 1)).1.1 : ZMod ℓ) + 1 =
                ((iu ⟨m, hm_lt⟩).1.1 : ZMod ℓ) := by linear_combination hstep
            have h1Z : (1 : ZMod ℓ) = ((1 : Fin ℓ).1 : ZMod ℓ) := by
              rw [fin_val_one (by omega), Nat.cast_one]
            rw [h1Z, hfin_zmod] at heqZ
            have hstepF : (iu (⟨m, hm_lt⟩ + 1)).1 + 1 = (iu ⟨m, hm_lt⟩).1 := hzmod_fin _ _ heqZ
            have hstepF' : (iu (⟨m, hm_lt⟩ + 1)).1 = (iu ⟨m, hm_lt⟩).1 - 1 :=
              eq_sub_of_add_eq hstepF
            rw [hsucc, hstepF', ih hm_lt, sub_sub]
        refine ⟨(iu 0).1, false, fun j ↦ ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hlin]
        abel
    obtain ⟨t₀, dir, hτ_layer⟩ := hrot
    let τ : Fin ℓ → Fin ℓ := fun j ↦ if dir then t₀ + j else t₀ - j
    have hτ_adj : ∀ j₁ j₂ : Fin ℓ, (cycleGraph ℓ).Adj j₁ j₂ →
        (cycleGraph ℓ).Adj (τ j₁) (τ j₂) := fun j₁ j₂ h ↦ by
      rw [cycleGraph_adj'] at h ⊢
      cases dir
      · simp only [τ, Bool.false_eq_true, ↓reduceIte]
        rcases h with h | h
        · right; rw [show (t₀ - j₂) - (t₀ - j₁) = j₁ - j₂ by abel]; exact h
        · left; rw [show (t₀ - j₁) - (t₀ - j₂) = j₂ - j₁ by abel]; exact h
      · simp only [τ, ↓reduceIte]
        rcases h with h | h
        · left; rw [show (t₀ + j₁) - (t₀ + j₂) = j₁ - j₂ by abel]; exact h
        · right; rw [show (t₀ + j₂) - (t₀ + j₁) = j₂ - j₁ by abel]; exact h
    let uVal : Fin ℓ → ℕ := fun j ↦ (iu (τ j)).2.1
    have hstep_u : ∀ j : Fin (ℓ - 1), ∃ a : A,
        uVal ⟨j.1 + 1, by omega⟩ = uVal ⟨j.1, by omega⟩ + a.1 := fun j ↦ by
      have hadjC : (cycleGraph ℓ).Adj ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
        have h1 : (⟨j.1 + 1, by omega⟩ : Fin ℓ) = ⟨j.1, by omega⟩ + 1 := by
          ext; rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega : j.1 + 1 < ℓ)]
        rw [h1]
        exact cycleGraph_adj_add_one hℓ3 ⟨j.1, by omega⟩
      have hadjG := ψ.toHom.map_adj (hτ_adj _ _ hadjC)
      change G.Adj (ψ (τ ⟨j.1, by omega⟩)) (ψ (τ ⟨j.1 + 1, by omega⟩)) at hadjG
      rw [hiu, hiu] at hadjG
      obtain ⟨_, x_j, a_j, hu1, hu2⟩ := hadjG
      rw [hτ_layer ⟨j.1, by omega⟩] at hu1
      rw [hτ_layer ⟨j.1 + 1, by omega⟩] at hu2
      refine ⟨a_j, ?_⟩
      change (iu (τ ⟨j.1 + 1, by omega⟩)).2.1 = (iu (τ ⟨j.1, by omega⟩)).2.1 + a_j.1
      rw [hu1, hu2]; ring
    choose aStep haStep using hstep_u
    have hclose : ∃ (xStar : Fin M) (b : A),
        uVal ⟨0, by omega⟩ = xStar.1 ∧ uVal ⟨ℓ - 1, by omega⟩ = xStar.1 + (ℓ - 1) * b.1 := by
      have hadjC : (cycleGraph ℓ).Adj ⟨0, by omega⟩ ⟨ℓ - 1, by omega⟩ := by
        have hsub : (⟨ℓ - 1, by omega⟩ : Fin ℓ) = (0 : Fin ℓ) - 1 := by
          ext
          change ℓ - 1 = (0 - 1 : Fin ℓ).1
          rw [Fin.coe_sub_iff_lt.mpr (by
            have h1 : (1 : Fin ℓ).1 = 1 := fin_val_one (by omega)
            change (0 : Fin ℓ).1 < (1 : Fin ℓ).1
            rw [h1]; exact Nat.zero_lt_one)]
          rw [fin_val_one (by omega)]
          simp
        rw [show (⟨0, by omega⟩ : Fin ℓ) = 0 from rfl, hsub]
        exact cycleGraph_adj_sub_one hℓ3 0
      have hadjG := ψ.toHom.map_adj (hτ_adj _ _ hadjC)
      change G.Adj (ψ (τ ⟨0, by omega⟩)) (ψ (τ ⟨ℓ - 1, by omega⟩)) at hadjG
      rw [hiu, hiu] at hadjG
      obtain ⟨_, xStar, b, hu0, huL⟩ := hadjG
      rw [hτ_layer ⟨0, by omega⟩] at hu0
      rw [hτ_layer ⟨ℓ - 1, by omega⟩] at huL
      exact ⟨xStar, b, by simpa [uVal] using hu0, huL⟩
    obtain ⟨xStar, b, hu0, huL⟩ := hclose
    have htele : ∀ m : ℕ, (hm : m ≤ ℓ - 1) →
        uVal ⟨m, by omega⟩ =
          uVal ⟨0, by omega⟩ +
            ∑ s ∈ Finset.univ.filter (fun s : Fin (ℓ - 1) ↦ s.1 < m), (aStep s).1 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < ℓ - 1 := by omega
        rw [haStep ⟨m, hm_lt⟩, ih (by omega), add_assoc]
        congr 1
        have hfilt : (Finset.univ.filter fun s : Fin (ℓ - 1) ↦ s.1 < m + 1) =
            insert ⟨m, hm_lt⟩ (Finset.univ.filter fun s : Fin (ℓ - 1) ↦ s.1 < m) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
    have htele_top := htele (ℓ - 1) le_rfl
    have huniv_filt : (Finset.univ.filter fun s : Fin (ℓ - 1) ↦ s.1 < ℓ - 1) = Finset.univ :=
      Finset.filter_eq_self.mpr fun s _ ↦ s.2
    rw [huniv_filt, hu0, huL] at htele_top
    have ha_const : ∀ s : Fin (ℓ - 1), (aStep s).1 = b.1 :=
      behrend_sphere_sum_eq_const hℓ3 hd (fun s ↦ (aStep s).2) b.2
        (Nat.add_left_cancel htele_top.symm)
    have hu_formula : ∀ j : Fin ℓ, uVal j = xStar.1 + j.1 * b.1 := fun j ↦ by
      have h := htele j.1 (by omega)
      have hcard_filt :
          #(Finset.univ.filter (fun s : Fin (ℓ - 1) ↦ s.1 < j.1)) = j.1 := by
        conv_rhs => rw [← Finset.card_range j.1]
        refine Finset.card_bij (fun (s : Fin (ℓ - 1)) _ ↦ s.1)
          (fun _ hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
          (fun _ _ _ _ heq ↦ Fin.ext heq) fun m hm ↦ ?_
        have hm_lt : m < j.1 := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
      have hconst_sum :
          (∑ s ∈ Finset.univ.filter (fun s : Fin (ℓ - 1) ↦ s.1 < j.1), (aStep s).1) =
            j.1 * b.1 := by
        calc
          (∑ s ∈ Finset.univ.filter (fun s : Fin (ℓ - 1) ↦ s.1 < j.1), (aStep s).1)
            = ∑ _s ∈ Finset.univ.filter (fun s : Fin (ℓ - 1) ↦ s.1 < j.1), b.1 :=
              Finset.sum_congr rfl fun s _ ↦ ha_const s
          _ = j.1 * b.1 := by rw [Finset.sum_const, smul_eq_mul, hcard_filt]
      rwa [hu0, hconst_sum] at h
    refine ⟨(t₀, dir, xStar, b), fun j ↦ ⟨(iu (τ j)).2, hu_formula j, ?_⟩⟩
    rw [hiu (τ j)]
    congr 1
    exact Prod.ext (hτ_layer j) rfl
  choose codeOf hcodeOf using hex_code
  have hinj : Function.Injective codeOf := fun ψ₁ ψ₂ heq ↦ by
    refine Copy.ext fun t ↦ ?_
    let c := codeOf ψ₁
    let j : Fin ℓ := if c.2.1 then t - c.1 else c.1 - t
    have ht_eq : (if c.2.1 then c.1 + j else c.1 - j) = t := by
      dsimp [j]; cases c.2.1 <;> simp
    obtain ⟨u₁, hu₁, hv1⟩ := hcodeOf ψ₁ j
    obtain ⟨u₂, hu₂, hv2⟩ := hcodeOf ψ₂ j
    rw [← heq] at hu₂ hv2
    change ψ₁ (if c.2.1 then c.1 + j else c.1 - j) = _ at hv1
    change ψ₂ (if c.2.1 then c.1 + j else c.1 - j) = _ at hv2
    rw [ht_eq] at hv1 hv2
    rw [hv1, hv2, Fin.ext (hu₁.trans hu₂.symm)]
  have hcard_copy : G.labelledCopyCount (cycleGraph ℓ) ≤
      Fintype.card (Fin ℓ × Bool × Fin M × A) := by
    rw [labelledCopyCount]
    convert Fintype.card_le_of_injective codeOf hinj
  have hcard_eq : Fintype.card (Fin ℓ × Bool × Fin M × A) = 2 * ℓ * (M * #A) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe]
    ring
  have hpow : M * #A ≤ M ^ (2 * k) := by
    calc
      M * #A ≤ M * M := Nat.mul_le_mul_left M hA_le_M
      _ = M ^ 2 := (sq M).symm
      _ ≤ M ^ (2 * k) := Nat.pow_le_pow_right hM_pos (by omega)
  exact hcard_copy.trans (hcard_eq ▸ Nat.mul_le_mul_left (2 * ℓ) hpow)

private lemma labelledCopyCount_eq_natCard {U W : Type*} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (H : SimpleGraph W) :
    F.labelledCopyCount H = Nat.card (H.Copy F) := by
  classical
  rw [labelledCopyCount]
  convert (Nat.card_eq_fintype_card (α := H.Copy F)).symm

/-- **Behrend–even-cycle lower bound for odd-cycle polynomial removal**: for every integer `k ≥ 1`
and every real `γ < 1 / (2k + 1)`, the minimum-degree proportion `γ` is not polynomial-removal
admissible for `cycleGraph (2 * k + 1)`. -/
theorem not_isPolyRemovalAdmissible_cycleGraph_of_lt {k : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    (hγ : γ < 1 / (2 * (k : ℝ) + 1)) :
    ¬ (cycleGraph (2 * k + 1)).IsPolyRemovalAdmissible γ := by
  classical
  set ℓ := 2 * k + 1
  have hℓ3 : 3 ≤ ℓ := by omega
  have hℓ_cast : (ℓ : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [ℓ]; push_cast; ring
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  rw [← hℓ_cast] at hγ
  rw [isPolyRemovalAdmissible_iff]
  rintro ⟨hγ0, μ, hμ_pos, hpoly⟩
  have hgap_pos : 0 < 1 / (ℓ : ℝ) - γ := sub_pos.mpr hγ
  let q : ℕ := ⌈1 / ((ℓ : ℝ) * (1 / (ℓ : ℝ) - γ))⌉₊ + 1
  have hq1 : 1 ≤ q := Nat.le_add_left 1 _
  have hq_prop : γ ≤ (2 * (q : ℝ)) / ((ℓ : ℝ) * (2 * (q : ℝ) + 1)) := by
    have hq_gt : 1 / ((ℓ : ℝ) * (1 / (ℓ : ℝ) - γ)) < (2 * (q : ℝ) + 1) := by
      have hceil : 1 / ((ℓ : ℝ) * (1 / (ℓ : ℝ) - γ)) ≤ (⌈1 / ((ℓ : ℝ) * (1 / (ℓ : ℝ) - γ))⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hqR : (q : ℝ) = (⌈1 / ((ℓ : ℝ) * (1 / (ℓ : ℝ) - γ))⌉₊ : ℝ) + 1 := by
        dsimp [q]; push_cast; rfl
      linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / ((ℓ : ℝ) * (1 / (ℓ : ℝ) - γ))⌉₊]
    have hden_pos : 0 < (ℓ : ℝ) * (2 * (q : ℝ) + 1) := by positivity
    have hinv : 1 / ((ℓ : ℝ) * (2 * (q : ℝ) + 1)) ≤ 1 / (ℓ : ℝ) - γ := by
      rw [div_le_iff₀ hden_pos]
      have h1 := (div_lt_iff₀ (mul_pos hℓ_pos hgap_pos)).mp hq_gt
      linarith
    have hrew : (2 * (q : ℝ)) / ((ℓ : ℝ) * (2 * (q : ℝ) + 1)) =
        1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) * (2 * (q : ℝ) + 1)) := by
      field_simp [hℓ_pos.ne']
      ring
    linarith
  let D : ℕ := ⌈2 / μ⌉₊ + 3
  have hD_sub_ge1 : (1 : ℝ) ≤ (D : ℝ) - 2 / μ := by
    have hceil : 2 / μ ≤ (⌈2 / μ⌉₊ : ℝ) := Nat.le_ceil _
    have hD_cast : (D : ℝ) = (⌈2 / μ⌉₊ : ℝ) + 3 := by dsimp [D]; push_cast; rfl
    linarith
  let L : ℕ := ℓ ^ 2 * (2 * q + 1)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by positivity : 0 < L)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  let c₁ : ℝ := 1 / ((D : ℝ) * (L : ℝ) ^ 2 * (ℓ : ℝ) ^ D)
  have hc₁_pos : 0 < c₁ := by positivity
  let c₂ : ℝ := μ * c₁ ^ (1 / μ) * (L : ℝ) ^ ℓ * (ℓ : ℝ) ^ D
  have hc₂_pos : 0 < c₂ := by positivity
  let C_H : ℝ := 2 * (ℓ : ℝ)
  let d : ℕ := max 2 (⌈C_H / c₂⌉₊ + 1)
  have hd2 : 2 ≤ d := le_max_left _ _
  have hd_gt : C_H < c₂ * (d : ℝ) := by
    have hd_nat : ⌈C_H / c₂⌉₊ < d := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    linarith [(div_lt_iff₀ hc₂_pos).mp ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hd_nat))]
  obtain ⟨R_sq, hR_sq⟩ := Behrend.exists_large_sphere D d
  let B := ℓ * d
  let M := B ^ D
  let A := (Behrend.sphere D d R_sq).image (Behrend.map B)
  have hA_card_eq : #A = #(Behrend.sphere D d R_sq) := by
    refine Finset.card_image_of_injOn (Behrend.map_injOn.mono fun v hv ↦ ?_)
    intro j
    exact (Behrend.mem_box.mp (Behrend.sphere_subset_box (Finset.mem_coe.mp hv)) j).trans_le
      (Nat.le_mul_of_pos_left d (by omega))
  have hA_lb : (d : ℝ) ^ (D - 2) / (D : ℝ) ≤ (#A : ℝ) := by
    rw [hA_card_eq]
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hrew : ((d ^ D : ℕ) : ℝ) / ((D * d ^ 2 : ℕ) : ℝ) = (d : ℝ) ^ (D - 2) / (D : ℝ) := by
      push_cast
      rw [mul_comm (D : ℝ), ← div_div, div_eq_mul_inv ((d : ℝ) ^ D),
        ← pow_sub₀ (d : ℝ) hd_ne (by omega : 2 ≤ D)]
    exact hrew ▸ hR_sq
  have hA_pos : 0 < #A := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hA_lb)
  have hA_lt_M : ∀ a ∈ A, a < M := fun a ha ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    exact behrend_map_lt_pow fun j ↦
      (Behrend.mem_box.mp (Behrend.sphere_subset_box hv) j).trans_le
        (Nat.le_mul_of_pos_left d (by omega))
  let K := q * ℓ * M
  let G₀ := oddHostGraph ℓ M K A
  let N := L * M
  have hM_pos : 0 < M := Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  have hN_pos : 0 < N := Nat.mul_pos (by positivity : 0 < L) hM_pos
  have hcard_V : Fintype.card (OddHostVert ℓ M K) = N := by
    simp only [OddHostVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, K, N, L]
    ring
  let eqV : OddHostVert ℓ M K ≃ Fin N := Fintype.equivFinOfCardEq hcard_V
  let G : SimpleGraph (Fin N) := G₀.comap eqV.symm
  let hisoG : G₀ ≃g G :=
    { toEquiv := eqV
      map_rel_iff' := fun {a b} ↦ by
        change G₀.Adj (eqV.symm (eqV a)) (eqV.symm (eqV b)) ↔ _; simp }
  have hminDeg_G : γ * (N : ℝ) ≤ (G.minDegree : ℝ) := by
    have hdeg_eq : G.minDegree = G₀.minDegree := hisoG.symm.minDegree_eq
    rw [hdeg_eq]
    have h2K : (2 * K : ℝ) ≤ (G₀.minDegree : ℝ) := by
      exact_mod_cast oddHostGraph_minDegree_ge hℓ3 hM_pos A
    have h2K_eq : (2 * K : ℝ) = ((2 * (q : ℝ)) / ((ℓ : ℝ) * (2 * (q : ℝ) + 1))) * (N : ℝ) := by
      dsimp [K, N, L]
      push_cast
      field_simp [hℓ_pos.ne']
    exact (mul_le_mul_of_nonneg_right hq_prop (Nat.cast_nonneg N)).trans (h2K_eq ▸ h2K)
  let k_pack := M * #A
  have hpack_G : (cycleGraph ℓ).HasEdgeDisjointCopies G k_pack := by
    obtain ⟨f₀, hf₀⟩ := oddHostGraph_hasEdgeDisjointCopies (K := K) A hA_lt_M
    refine ⟨fun i ↦ hisoG.toCopy.comp (f₀ i), fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
    have heq₀ : Sym2.map (f₀ j) e₂ = Sym2.map (f₀ i) e₁ := by
      apply Sym2.map.injective hisoG.injective
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ => exact heq
    exact Set.disjoint_left.mp (hf₀ hij) ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq₀⟩
  let ε : ℝ := (k_pack : ℝ) / (N : ℝ) ^ 2
  have hε_pos : 0 < ε := div_pos (Nat.cast_pos.mpr (Nat.mul_pos hM_pos hA_pos))
    (pow_pos (Nat.cast_pos.mpr hN_pos) 2)
  have hε_le_one : ε ≤ 1 := by
    have : NeZero ℓ := ⟨by omega⟩
    have hH_edge : 1 ≤ #(cycleGraph ℓ).edgeFinset := by
      refine Finset.card_pos.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      rw [mem_edgeFinset]
      have h1 : (⟨1, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ + 1 := by
        ext; rw [Fin.val_add, fin_val_one (by omega), zero_add, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      rw [h1]
      exact cycleGraph_adj_add_one hℓ3 ⟨0, by omega⟩
    have hk_le : k_pack ≤ #G.edgeFinset :=
      (le_mul_of_one_le_right (Nat.zero_le _) hH_edge).trans hpack_G.mul_card_edgeFinset_le
    have hG_le : #G.edgeFinset ≤ N ^ 2 := by
      have h1 := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin, Nat.choose_two_right] at h1; rw [sq]
      exact h1.trans ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1)))
    rw [div_le_one (pow_pos (Nat.cast_pos.mpr hN_pos) 2)]
    exact_mod_cast hk_le.trans hG_le
  have hlow_copy : (μ * ε ^ (1 / μ)) * (N : ℝ) ^ ℓ ≤ (G.copyCount (cycleGraph ℓ) : ℝ) := by
    have hrem := ((cycleGraph ℓ).isGreatest_isRemovalDelta ε γ).1.2.2 N G hminDeg_G
      ⟨k_pack, by
        dsimp [ε]
        rw [div_mul_cancel₀ _ (pow_pos (Nat.cast_pos.mpr hN_pos) 2).ne'], hpack_G⟩
    rw [Fintype.card_fin] at hrem
    exact (mul_le_mul_of_nonneg_right (hpoly ε hε_pos hε_le_one) (by positivity)).trans hrem
  have hupp_copy : (G.copyCount (cycleGraph ℓ) : ℝ) ≤ C_H * (M : ℝ) ^ (ℓ - 1) := by
    have h1 : G.copyCount (cycleGraph ℓ) ≤ G.labelledCopyCount (cycleGraph ℓ) :=
      copyCount_le_labelledCopyCount
    have h2 : G.labelledCopyCount (cycleGraph ℓ) = G₀.labelledCopyCount (cycleGraph ℓ) := by
      rw [labelledCopyCount_eq_natCard, labelledCopyCount_eq_natCard]
      exact Nat.card_congr
        { toFun := fun φ ↦ hisoG.symm.toCopy.comp φ
          invFun := fun φ ↦ hisoG.toCopy.comp φ
          left_inv := fun φ ↦ Copy.ext fun w ↦ by simp [Iso.toCopy]
          right_inv := fun φ ↦ Copy.ext fun w ↦ by simp [Iso.toCopy] }
    have h3 : G₀.labelledCopyCount (cycleGraph ℓ) ≤ 2 * ℓ * M ^ (ℓ - 1) := by
      simpa only [show ℓ - 1 = 2 * k by omega] using
        labelledCopyCount_oddHostGraph_le (D := D) (R_sq := R_sq) (K := K) hk (by omega)
    have hnat : G.copyCount (cycleGraph ℓ) ≤ 2 * ℓ * M ^ (ℓ - 1) := h1.trans (h2.trans_le h3)
    have hR : (G.copyCount (cycleGraph ℓ) : ℝ) ≤ ((2 * ℓ * M ^ (ℓ - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hR
    simpa only [C_H] using hR
  have hε_ge : c₁ * (d : ℝ) ^ (-2 : ℝ) ≤ ε := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hM_eq : (M : ℝ) = (ℓ : ℝ) ^ D * (d : ℝ) ^ D := by
      dsimp [M, B]; push_cast; rw [mul_pow]
    have hN2_eq : (N : ℝ) ^ 2 = (L : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
      dsimp [N]; push_cast; ring
    have hd_pow : (d : ℝ) ^ (D - 2) / (d : ℝ) ^ D = (d : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hd_pos,
        Nat.cast_sub (by omega : 2 ≤ D)]
      congr 1; push_cast; ring
    rw [show ε = ((M : ℝ) * (#A : ℝ)) / (N : ℝ) ^ 2 by dsimp [ε, k_pack]; push_cast; rfl, hN2_eq]
    have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
    calc
      c₁ * (d : ℝ) ^ (-2 : ℝ)
        = ((d : ℝ) ^ (D - 2) / (D : ℝ)) / ((L : ℝ) ^ 2 * ((ℓ : ℝ) ^ D * (d : ℝ) ^ D)) := by
          rw [← hd_pow]; dsimp [c₁]; field_simp [hd_pos.ne']
      _ = ((M : ℝ) * ((d : ℝ) ^ (D - 2) / (D : ℝ))) / ((L : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
          rw [← hM_eq]; field_simp [hM_ne]
      _ ≤ ((M : ℝ) * (#A : ℝ)) / ((L : ℝ) ^ 2 * (M : ℝ) ^ 2) := by gcongr
  have hlow_alg : c₂ * (d : ℝ) * (M : ℝ) ^ (ℓ - 1) ≤ (μ * ε ^ (1 / μ)) * (N : ℝ) ^ ℓ := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hrpow_ge : c₁ ^ (1 / μ) * (d : ℝ) ^ (-(2 / μ)) ≤ ε ^ (1 / μ) := by
      have h := Real.rpow_le_rpow (by positivity) hε_ge (by positivity : 0 ≤ 1 / μ)
      rwa [Real.mul_rpow hc₁_pos.le (by positivity), ← Real.rpow_mul hd_pos.le,
        show (-2 : ℝ) * (1 / μ) = -(2 / μ) by ring] at h
    have hNℓ_eq : (N : ℝ) ^ ℓ =
        (L : ℝ) ^ ℓ * (ℓ : ℝ) ^ D * (d : ℝ) ^ D * (M : ℝ) ^ (ℓ - 1) := by
      have hMℓ : (M : ℝ) ^ ℓ = (M : ℝ) * (M : ℝ) ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega, pow_add, pow_one]
      have hM_eq : (M : ℝ) = (ℓ : ℝ) ^ D * (d : ℝ) ^ D := by
        dsimp [M, B]; push_cast; rw [mul_pow]
      dsimp [N]; push_cast
      rw [mul_pow, hMℓ, hM_eq]; ring
    have hd_comb : (d : ℝ) ^ (-(2 / μ)) * (d : ℝ) ^ D = (d : ℝ) ^ ((D : ℝ) - 2 / μ) := by
      rw [← Real.rpow_natCast (d : ℝ) D, ← Real.rpow_add hd_pos]; congr 1; ring
    have hd_lin : (d : ℝ) ≤ (d : ℝ) ^ ((D : ℝ) - 2 / μ) := by
      conv_lhs => rw [← Real.rpow_one (d : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hd_ge1 hD_sub_ge1
    calc
      c₂ * (d : ℝ) * (M : ℝ) ^ (ℓ - 1)
        ≤ c₂ * (d : ℝ) ^ ((D : ℝ) - 2 / μ) * (M : ℝ) ^ (ℓ - 1) := by gcongr
      _ = (μ * (c₁ ^ (1 / μ) * (d : ℝ) ^ (-(2 / μ)))) * (N : ℝ) ^ ℓ := by
        rw [← hd_comb, hNℓ_eq]; dsimp [c₂]; ring
      _ ≤ (μ * ε ^ (1 / μ)) * (N : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_ge hμ_pos.le)
          (pow_nonneg (Nat.cast_nonneg N) ℓ)
  exact lt_irrefl _ ((mul_lt_mul_of_pos_right hd_gt (by positivity)).trans_le
    (hlow_alg.trans (hlow_copy.trans hupp_copy)))

/-- **Odd-cycle polynomial removal threshold lower bound**: for every integer `k ≥ 1`,
`1 / (2k + 1) ≤ (cycleGraph (2 * k + 1)).polyRemovalThreshold`. -/
theorem le_polyRemovalThreshold_cycleGraph {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * (k : ℝ) + 1) ≤ (cycleGraph (2 * k + 1)).polyRemovalThreshold := by
  have : Nonempty (Fin (2 * k + 1)) := ⟨⟨0, by omega⟩⟩
  refine le_csInf ⟨1, (cycleGraph (2 * k + 1)).isPolyRemovalAdmissible_one⟩ fun γ hγ ↦ ?_
  by_contra hlt
  exact not_isPolyRemovalAdmissible_cycleGraph_of_lt hk (lt_of_not_ge hlt) hγ

end LowerBound

end SimpleGraph
end PaperLib
