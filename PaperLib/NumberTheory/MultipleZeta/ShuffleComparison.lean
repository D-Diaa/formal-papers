module

public import PaperLib.NumberTheory.MultipleZeta.ShuffleRegularization

import Mathlib.Analysis.SumIntegralComparisons

/-!
# Ihara--Kaneko--Zagier Regularization Comparison

This module establishes the Ihara--Kaneko--Zagier comparison formulas relating the harmonic
regularization homomorphism $\zeta^* : \mathfrak{H} \to \mathcal{Z}$ and the shuffle regularization
homomorphism $\zeta^{\mathrm{sh}} : \mathfrak{H} \to \mathcal{Z}$ on trailing-$y$ extensions of
convergent elements:

1. **Asymptotic shuffle factorization**
   (`MultipleZeta.tendsto_intervalMultipleHarmonicSum_shuffle_y_pow`):
   for every $w_0 \in \mathfrak{H}^0$ and $b \in \mathbb{N}$,
   $$\lim_{N \to \infty} \Bigl(
     \zeta_{0, N}^{(\mathbb{R})}(w_0 \mathbin{\mathrm{sh}} y^b)
     - \zeta_{0, N}^{(\mathbb{R})}(w_0)\,\zeta_{0, N}^{(\mathbb{R})}(y^b)
   \Bigr) = 0.$$
2. **Polynomial and constant-term comparison identities**
   (`MultipleZeta.harmonicRegPoly_mul_hoffmanY_pow`,
   `MultipleZeta.harmonicReg_mul_hoffmanY_pow`,
   `MultipleZeta.harmonicReg_eq_sum_shuffleReg_mul_replicate_one`):
   for every $u \in \mathfrak{H}^0$ and $m \in \mathbb{N}$,
   $$\zeta^*(u \cdot y^m; T)
     = \sum_{a = 0}^{m} \zeta^{\mathrm{sh}}(u \cdot y^a)\,\zeta^*(y^{m - a}; T)
     \quad \text{in } \mathcal{Z}[T],$$
   and at $T = 0$,
   $$\zeta^*(u \cdot y^m)
     = \sum_{a + b = m} \zeta^{\mathrm{sh}}(u \cdot y^a)\,\zeta^*\bigl(\{1\}^b\bigr)
     \quad \text{in } \mathcal{Z}.$$

## Main declarations

- `MultipleZeta.harmonicReg_hoffmanY_pow`, `MultipleZeta.shuffleReg_hoffmanY_pow`
- `MultipleZeta.tendsto_intervalMultipleHarmonicSum_shuffle_y_pow`
- `MultipleZeta.harmonicRegPoly_mul_hoffmanY_pow`
- `MultipleZeta.harmonicReg_mul_hoffmanY_pow`,
  `MultipleZeta.harmonicReg_eq_sum_shuffleReg_mul_replicate_one`
-/

@[expose] public section

namespace MultipleZeta

open Filter Finset MeasureTheory
open scoped Topology

section ShuffleComparison

private noncomputable def partialCoeffList : List HoffmanLetter → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | .x :: rest, n => if n = 0 then 0 else ((n : ℝ)⁻¹) * partialCoeffList rest n
  | .y :: rest, n => ∑ m ∈ Finset.range n, ((n : ℝ)⁻¹) * partialCoeffList rest m

private noncomputable def partialCoeff (w : HoffmanWord) (n : ℕ) : ℝ :=
  partialCoeffList w.toList n

private lemma partialCoeff_one (n : ℕ) :
    partialCoeff 1 n = if n = 0 then 1 else 0 := rfl

private lemma partialCoeff_x_mul (u : HoffmanWord) (n : ℕ) :
    partialCoeff (FreeMonoid.of .x * u) n =
      if n = 0 then 0 else ((n : ℝ)⁻¹) * partialCoeff u n := rfl

private lemma partialCoeff_y_mul (u : HoffmanWord) (n : ℕ) :
    partialCoeff (FreeMonoid.of .y * u) n =
      ∑ m ∈ Finset.range n, ((n : ℝ)⁻¹) * partialCoeff u m := rfl

private lemma partialCoeff_nonneg (w : HoffmanWord) (n : ℕ) :
    0 ≤ partialCoeff w n := by
  induction w using FreeMonoid.inductionOn' generalizing n with
  | one => rw [partialCoeff_one]; split_ifs <;> positivity
  | of_mul a u ih =>
    cases a with
    | x =>
      rw [partialCoeff_x_mul]
      split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (ih n)]
    | y =>
      rw [partialCoeff_y_mul]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (ih m)

private lemma partialCoeff_zero_of_ne_one {w : HoffmanWord} (hw : w ≠ 1) :
    partialCoeff w 0 = 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact absurd rfl hw
  | of_mul a u _ => cases a <;> simp [partialCoeff_x_mul, partialCoeff_y_mul]

private lemma partialCoeff_x_pow_mul (k : ℕ) (u : HoffmanWord) {n : ℕ} (hn : n ≠ 0) :
    partialCoeff (FreeMonoid.of .x ^ k * u) n = (((n : ℝ) ^ k)⁻¹) * partialCoeff u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, partialCoeff_x_mul, ite_eq_right hn, ih, ← mul_assoc,
      pow_succ', mul_inv]

private def EndsWithYOrOne (w : HoffmanWord) : Prop :=
  w = 1 ∨ w.toList.getLast? = some .y

private lemma endsWithYOrOne_of_isHoffmanOneWord_rev {w : HoffmanWord} (hw : IsHoffmanOneWord w) :
    EndsWithYOrOne (FreeMonoid.ofList w.toList.reverse) := by
  rcases hw with rfl | hy
  · exact Or.inl rfl
  · right; rw [FreeMonoid.toList_ofList, List.getLast?_reverse]; exact hy

private lemma endsWithYOrOne_of_mul_tail {a : HoffmanLetter} {u : HoffmanWord}
    (h : EndsWithYOrOne (FreeMonoid.of a * u)) :
    (a = .y ∧ u = 1) ∨ (u ≠ 1 ∧ EndsWithYOrOne u) := by
  rcases h with h1 | hlast
  · exfalso; have := congrArg FreeMonoid.toList h1; simp at this
  · rw [FreeMonoid.toList_of_mul] at hlast
    cases hu : u.toList with
    | nil =>
      rw [hu, List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨hlast, FreeMonoid.toListEquiv.injective hu⟩
    | cons b bs =>
      rw [hu, List.getLast?_cons_cons] at hlast
      refine Or.inr ⟨fun h1 ↦ List.cons_ne_nil b bs (by rw [← hu, h1]; rfl), Or.inr ?_⟩
      rwa [hu]

private lemma mul_partialCoeff_x {w : HoffmanWord}
    (hcw : EndsWithYOrOne (FreeMonoid.of .x * w)) (k : ℕ) :
    (k : ℝ) * partialCoeff (FreeMonoid.of .x * w) k = partialCoeff w k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hw_ne : w ≠ 1 := by
      rcases endsWithYOrOne_of_mul_tail hcw with ⟨hx, _⟩ | ⟨hne, _⟩
      · exact HoffmanLetter.noConfusion hx
      · exact hne
    rw [Nat.cast_zero, zero_mul, partialCoeff_zero_of_ne_one hw_ne]
  · have hk_nz : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    rw [partialCoeff_x_mul, ite_eq_right hk0, ← mul_assoc, mul_inv_cancel₀ hk_nz, one_mul]

private lemma mul_partialCoeff_y (w : HoffmanWord) (k : ℕ) :
    (k : ℝ) * partialCoeff (FreeMonoid.of .y * w) k = ∑ m ∈ Finset.range k, partialCoeff w m := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk_nz : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    rw [partialCoeff_y_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ hk_nz, one_mul]

private lemma sum_antidiag_range_left (n : ℕ) (f g : ℕ → ℝ) :
    (∑ x ∈ Finset.antidiagonal n, (∑ m ∈ Finset.range x.1, f m) * g x.2) =
      ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r, f y.1 * g y.2 := by
  have h1 : (∑ x ∈ Finset.antidiagonal n, (∑ m ∈ Finset.range x.1, f m) * g x.2) =
      ∑ x ∈ Finset.antidiagonal n, ∑ m ∈ Finset.range x.1, f m * g x.2 :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul (Finset.range x.1) f (g x.2)
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ ↦ ⟨a.2 + a.1.2, (a.2, a.1.2)⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨i, j⟩, m⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at ha ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨i₁, j₁⟩, m₁⟩ ha₁ ⟨⟨i₂, j₂⟩, m₂⟩ ha₂ heq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at ha₁ ha₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, rfl⟩
    have hi : i₁ = i₂ := by omega
    subst hi; rfl
  · rintro ⟨r, ⟨m, j⟩⟩ hb
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hb
    refine ⟨⟨(n - j, j), m⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range]; omega
    · refine Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)

private lemma sum_antidiag_range_right (n : ℕ) (f g : ℕ → ℝ) :
    (∑ x ∈ Finset.antidiagonal n, f x.1 * ∑ m ∈ Finset.range x.2, g m) =
      ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r, f y.1 * g y.2 := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.snd_swap, Prod.fst_swap]
  simp_rw [mul_comm (f _), sum_antidiag_range_left]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma sum_antidiagonal_partialCoeff_eq_shuffle
    {u v : HoffmanWord} (hu : EndsWithYOrOne u) (hv : EndsWithYOrOne v) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, partialCoeff u ij.1 * partialCoeff v ij.2 =
      ((wordShuffle u v).map fun w ↦ partialCoeff w n).sum := by
  induction u using FreeMonoid.inductionOn' generalizing v n with
  | one =>
    rw [wordShuffle_one_left, List.map_singleton, List.sum_singleton, Finset.sum_eq_single (0, n)]
    · simp [partialCoeff_one]
    · rintro ⟨i, j⟩ hij hne
      have hi : i ≠ 0 := fun h0 ↦ hne <| by
        subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
      simp [partialCoeff_one, hi]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' generalizing n with
    | one =>
      rw [wordShuffle_one_right, List.map_singleton, List.sum_singleton,
        Finset.sum_eq_single (n, 0)]
      · simp [partialCoeff_one]
      · rintro ⟨i, j⟩ hij hne
        have hj : j ≠ 0 := fun h0 ↦ hne <| by
          subst h0; rw [Finset.mem_antidiagonal, add_zero] at hij; exact Prod.ext hij rfl
        simp [partialCoeff_one, hj]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h
    | of_mul b v ihv =>
      rw [wordShuffle_of_mul, List.map_append, List.sum_append, List.map_map, List.map_map]
      by_cases hn0 : n = 0
      · subst hn0
        have hne_au : FreeMonoid.of a * u ≠ 1 := fun h ↦ by
          have := congrArg FreeMonoid.toList h; simp at this
        have hz (c : HoffmanLetter) (L : List HoffmanWord) :
            (L.map ((fun w ↦ partialCoeff w 0) ∘ (FreeMonoid.of c * ·))).sum = 0 :=
          List.sum_eq_zero fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
            exact partialCoeff_zero_of_ne_one fun h ↦ by
              have := congrArg FreeMonoid.toList h; simp at this
        rw [hz, hz, add_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          partialCoeff_zero_of_ne_one hne_au, zero_mul]
      · have hn_nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        apply mul_left_cancel₀ hn_nz
        rw [Finset.mul_sum, mul_add]
        have hstep_x (L : List HoffmanWord) :
            (n : ℝ) * (L.map ((fun w ↦ partialCoeff w n) ∘ (FreeMonoid.of .x * ·))).sum =
              (L.map fun w ↦ partialCoeff w n).sum := by
          induction L with
          | nil => simp
          | cons w ws ihL =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihL,
              partialCoeff_x_mul, ite_eq_right hn0, ← mul_assoc, mul_inv_cancel₀ hn_nz, one_mul]
        have hstep_y (L : List HoffmanWord) :
            (n : ℝ) * (L.map ((fun w ↦ partialCoeff w n) ∘ (FreeMonoid.of .y * ·))).sum =
              ∑ m ∈ Finset.range n, (L.map fun w ↦ partialCoeff w m).sum := by
          induction L with
          | nil => simp
          | cons w ws ihL =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihL,
              partialCoeff_y_mul, Finset.mul_sum, Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← mul_assoc, mul_inv_cancel₀ hn_nz, one_mul]
        have hlhs :
            (∑ x ∈ Finset.antidiagonal n,
              (n : ℝ) * (partialCoeff (FreeMonoid.of a * u) x.1 *
                partialCoeff (FreeMonoid.of b * v) x.2)) =
            (∑ x ∈ Finset.antidiagonal n,
              ((x.1 : ℝ) * partialCoeff (FreeMonoid.of a * u) x.1) *
                partialCoeff (FreeMonoid.of b * v) x.2) +
            (∑ x ∈ Finset.antidiagonal n,
              partialCoeff (FreeMonoid.of a * u) x.1 *
                ((x.2 : ℝ) * partialCoeff (FreeMonoid.of b * v) x.2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hadd : (x.1 : ℝ) + (x.2 : ℝ) = (n : ℝ) := by
            exact_mod_cast Finset.mem_antidiagonal.mp hx
          rw [← hadd]; ring
        rw [hlhs]
        have hu' : EndsWithYOrOne u :=
          (endsWithYOrOne_of_mul_tail hu).elim (fun h ↦ h.2 ▸ Or.inl rfl) (fun h ↦ h.2)
        have hv' : EndsWithYOrOne v :=
          (endsWithYOrOne_of_mul_tail hv).elim (fun h ↦ h.2 ▸ Or.inl rfl) (fun h ↦ h.2)
        congr 1
        · cases a with
          | x =>
            rw [hstep_x, ← ihu hu' hv n]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_partialCoeff_x hu]
          | y =>
            rw [hstep_y]
            calc
              (∑ x ∈ Finset.antidiagonal n,
                ((x.1 : ℝ) * partialCoeff (FreeMonoid.of .y * u) x.1) *
                  partialCoeff (FreeMonoid.of b * v) x.2)
                = ∑ x ∈ Finset.antidiagonal n,
                    (∑ m ∈ Finset.range x.1, partialCoeff u m) *
                      partialCoeff (FreeMonoid.of b * v) x.2 :=
                  Finset.sum_congr rfl fun x _ ↦ by rw [mul_partialCoeff_y u]
              _ = ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r,
                    partialCoeff u y.1 * partialCoeff (FreeMonoid.of b * v) y.2 :=
                  sum_antidiag_range_left n _ _
              _ = _ := Finset.sum_congr rfl fun r _ ↦ ihu hu' hv r
        · cases b with
          | x =>
            rw [hstep_x, ← ihv hv' n]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_partialCoeff_x hv]
          | y =>
            rw [hstep_y]
            calc
              (∑ x ∈ Finset.antidiagonal n,
                partialCoeff (FreeMonoid.of a * u) x.1 *
                  ((x.2 : ℝ) * partialCoeff (FreeMonoid.of .y * v) x.2))
                = ∑ x ∈ Finset.antidiagonal n,
                    partialCoeff (FreeMonoid.of a * u) x.1 *
                      ∑ m ∈ Finset.range x.2, partialCoeff v m :=
                  Finset.sum_congr rfl fun x _ ↦ by rw [mul_partialCoeff_y v]
              _ = ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r,
                    partialCoeff (FreeMonoid.of a * u) y.1 * partialCoeff v y.2 :=
                  sum_antidiag_range_right n _ _
              _ = _ := Finset.sum_congr rfl fun r _ ↦ ihv hv' r

private lemma listShuffle_reverse_perm (u v : List HoffmanLetter) :
    List.Perm ((listShuffle u v).map List.reverse) (listShuffle u.reverse v.reverse) := by
  have hconcat (x y : List HoffmanLetter) (c d : HoffmanLetter) :
      List.Perm (listShuffle (x ++ [c]) (y ++ [d]))
        ((listShuffle x (y ++ [d])).map (· ++ [c]) ++
          (listShuffle (x ++ [c]) y).map (· ++ [d])) := by
    induction x generalizing y with
    | nil =>
      induction y with
      | nil =>
        simp only [List.nil_append, listShuffle_cons_cons, listShuffle_nil_left,
          listShuffle_nil_right, List.map_singleton, List.cons_append]
        exact List.Perm.swap [d, c] [c, d] []
      | cons e y ihy =>
        have h1 := (List.Perm.refl [c :: e :: (y ++ [d])]).append (ihy.map (e :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
          listShuffle_nil_left, List.map_singleton] at h1 ⊢
        rw [h1]
        simp only [List.map_cons, List.map_map, Function.comp_def, List.cons_append,
          ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
    | cons e x ihx =>
      induction y with
      | nil =>
        have h1 := ((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
          listShuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
      | cons f y ihy =>
        have h1 := ((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.cons_append, listShuffle_cons_cons, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add]
        abel
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (hconcat u v a b).map List.reverse
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 ⊢
      rw [listShuffle_cons_cons]
      have hA : List.Perm ((listShuffle u (v ++ [b])).map fun x ↦ a :: x.reverse)
          ((listShuffle u.reverse (b :: v.reverse)).map (a :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using (ihu (v ++ [b])).map (a :: ·)
      have hB : List.Perm ((listShuffle (u ++ [a]) v).map fun x ↦ b :: x.reverse)
          ((listShuffle (a :: u.reverse) v.reverse).map (b :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using ihv.map (b :: ·)
      exact h1.trans (hA.append hB)

private lemma rev_wordOfIndex_concat (ks : List ℕ+) (a : ℕ+) :
    FreeMonoid.ofList (hoffmanWordOfIndex ((ks ++ [a]).map PNat.val)).toList.reverse =
      FreeMonoid.of .x ^ (a.val - 1) * (FreeMonoid.of .y *
        FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) := by
  have hrep : (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList =
      List.replicate (a.val - 1) .x := by
    induction (a.val - 1) with
    | zero => rfl
    | succ m ihm =>
      rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ihm, List.replicate_succ]; rfl
  apply FreeMonoid.ext
  simp only [List.map_append, List.map_singleton, hoffmanWordOfIndex_append,
    hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one, FreeMonoid.toList_mul,
    List.reverse_append, FreeMonoid.toList_of, hrep, List.singleton_append,
    List.reverse_cons, List.reverse_replicate, List.append_assoc]

private lemma sum_partialCoeff_rev_wordOfIndex (ks : List ℕ+) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      partialCoeff
        (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m =
      intervalMultipleHarmonicSum ℝ 0 (n + 1) (ks.map PNat.val) := by
  rw [← truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum ℝ n (ks.map PNat.val)]
  induction ks using List.reverseRecOn generalizing n with
  | nil =>
    simp only [List.map_nil, hoffmanWordOfIndex_nil, FreeMonoid.toList_one, List.reverse_nil,
      FreeMonoid.ofList_nil, truncatedMultipleHarmonicList_nil]
    rw [Finset.sum_eq_single 0]
    · simp [partialCoeff_one]
    · intro m _ hm; simp [partialCoeff_one, hm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
  | append_singleton ks a ih =>
    rw [rev_wordOfIndex_concat]
    induction n with
    | zero =>
      rw [zero_add, Finset.range_one, Finset.sum_singleton]
      have hne : FreeMonoid.of HoffmanLetter.x ^ (a.val - 1) * (FreeMonoid.of .y *
          FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) ≠ 1 :=
        fun h1 ↦ by have := congrArg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
      rw [partialCoeff_zero_of_ne_one hne]
      have hnil : List.map PNat.val (ks ++ [a]) ≠ [] := by simp
      cases hklist : List.map PNat.val (ks ++ [a]) with
      | nil => exact absurd hklist hnil
      | cons b bs =>
        rw [truncatedMultipleHarmonicList_def]
        exact (truncatedMultipleHarmonicSum_zero_of_pos ℝ (Nat.succ_pos _) _).symm
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn, List.map_append, List.map_singleton,
        truncatedMultipleHarmonicList_succ_append_singleton]
      congr 1
      rw [partialCoeff_x_pow_mul (a.val - 1) _ (Nat.succ_ne_zero n),
        partialCoeff_y_mul, ← Finset.mul_sum, ← mul_assoc, ih n]
      have ha : a.val - 1 + 1 = a.val := Nat.sub_add_cancel a.pos
      rw [← mul_inv, ← pow_succ, ha, mul_comm]
      push_cast; rfl

private lemma sum_partialCoeff_rev_single {w : HoffmanWord} (hw : IsHoffmanOneWord w) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), partialCoeff (FreeMonoid.ofList w.toList.reverse) n =
      hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1)) (MonoidAlgebra.single w 1) := by
  let ks := hoffmanPosIndexEquiv.symm ⟨w, hw⟩
  have hks : hoffmanWordOfIndex (ks.map PNat.val) = w :=
    congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw⟩)
  have hpos : ∀ c ∈ ks.map PNat.val, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
  rw [← hks, sum_partialCoeff_rev_wordOfIndex, hoffmanEval_wordOfIndex _ hpos]

private lemma partialCoeff_le_boundedAntitoneSum (ks : List ℕ+) (n : ℕ) :
    partialCoeff (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse)
      (n + 1) ≤ boundedAntitoneSum n (ks.length - 1) := by
  induction ks using List.reverseRecOn generalizing n with
  | nil =>
    simp only [List.map_nil, hoffmanWordOfIndex_nil, FreeMonoid.toList_one, List.reverse_nil,
      FreeMonoid.ofList_nil, List.length_nil, Nat.zero_sub, partialCoeff_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, boundedAntitoneSum_zero]
    positivity
  | append_singleton ks a ih =>
    rw [rev_wordOfIndex_concat, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      partialCoeff_x_pow_mul (a.val - 1) _ (Nat.succ_ne_zero n), partialCoeff_y_mul]
    have hpow_le : (((n + 1 : ℕ) : ℝ) ^ (a.val - 1))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact one_le_pow₀ h1
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (n + 1),
        (((n + 1 : ℕ) : ℝ)⁻¹) *
          partialCoeff
            (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (partialCoeff_nonneg _ _)
    have hstep1 :
        (((n + 1 : ℕ) : ℝ) ^ (a.val - 1))⁻¹ *
            ∑ m ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ)⁻¹) *
              partialCoeff
                (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m ≤
          (1 / (n + 1 : ℝ)) *
            ∑ m ∈ Finset.range (n + 1),
              partialCoeff
                (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m := by
      calc
        (((n + 1 : ℕ) : ℝ) ^ (a.val - 1))⁻¹ *
            ∑ m ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ)⁻¹) *
              partialCoeff
                (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m
          ≤ 1 * ∑ m ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ)⁻¹) *
              partialCoeff
                (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m :=
            mul_le_mul_of_nonneg_right hpow_le hsum_nn
        _ = (1 / (n + 1 : ℝ)) *
              ∑ m ∈ Finset.range (n + 1),
                partialCoeff
                  (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m := by
            rw [one_mul, ← Finset.mul_sum, one_div]; push_cast; rfl
    refine hstep1.trans ?_
    cases ks using List.reverseRecOn with
    | nil =>
      simp only [List.map_nil, hoffmanWordOfIndex_nil, FreeMonoid.toList_one, List.reverse_nil,
        FreeMonoid.ofList_nil, List.length_nil, boundedAntitoneSum_zero]
      rw [Finset.sum_eq_single 0]
      · simp [partialCoeff_one]
      · intro m _ hm; simp [partialCoeff_one, hm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    | append_singleton ks' b =>
      rw [List.length_append, List.length_singleton, boundedAntitoneSum_succ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_range_succ']
      have h0 : partialCoeff
          (FreeMonoid.ofList
            (hoffmanWordOfIndex ((ks' ++ [b]).map PNat.val)).toList.reverse) 0 = 0 := by
        rw [rev_wordOfIndex_concat]
        exact partialCoeff_zero_of_ne_one fun h1 ↦ by
          have := congrArg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
      rw [h0, add_zero]
      have hsub : (ks' ++ [b]).length - 1 = ks'.length := by simp
      have hsum_le : ∑ k ∈ Finset.range n,
          partialCoeff
            (FreeMonoid.ofList
              (hoffmanWordOfIndex ((ks' ++ [b]).map PNat.val)).toList.reverse) (k + 1) ≤
          ∑ k ∈ Finset.range n, boundedAntitoneSum k ks'.length :=
        Finset.sum_le_sum fun k _ ↦ hsub ▸ ih k
      rw [Finset.sum_range_succ]
      exact le_add_of_le_of_nonneg hsum_le (boundedAntitoneSum_nonneg n ks'.length)

private lemma partialCoeff_rev_admissible_le {w : HoffmanWord} (hw : IsHoffmanZeroWord w)
    (hw_ne : w ≠ 1) (n : ℕ) :
    partialCoeff (FreeMonoid.ofList w.toList.reverse) (n + 1) ≤
      (2 ^ (hoffmanPosIndexEquiv.symm ⟨w, isHoffmanZeroWord_imp_one hw⟩).length : ℝ) /
        ((n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ)) := by
  have hw1 : IsHoffmanOneWord w := isHoffmanZeroWord_imp_one hw
  let ks := hoffmanPosIndexEquiv.symm ⟨w, hw1⟩
  have hks_eq : hoffmanWordOfIndex (ks.map PNat.val) = w :=
    congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw1⟩)
  have hks_ne : ks ≠ [] := fun h0 ↦ hw_ne (by rw [← hks_eq, h0]; rfl)
  have hsplit : ks = ks.dropLast ++ [ks.getLast hks_ne] :=
    (List.dropLast_append_getLast hks_ne).symm
  have ha2 : 2 ≤ (ks.getLast hks_ne).val := by
    rcases hw with rfl | ⟨_, hx⟩
    · exact absurd rfl hw_ne
    · rw [← hks_eq, hsplit, List.map_append, List.map_singleton, hoffmanWordOfIndex_append,
        hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one] at hx
      by_contra hlt
      have hk1 : (ks.getLast hks_ne).val = 1 := by have := (ks.getLast hks_ne).pos; omega
      rw [hk1, Nat.sub_self, pow_zero, mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
      simp at hx
  change partialCoeff (FreeMonoid.ofList w.toList.reverse) (n + 1) ≤
    (2 ^ ks.length : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ))
  rw [← hks_eq]
  conv_lhs => rw [hsplit, rev_wordOfIndex_concat]
  rw [partialCoeff_x_pow_mul ((ks.getLast hks_ne).val - 1) _ (Nat.succ_ne_zero n)]
  have hpow_le : (((n + 1 : ℕ) : ℝ) ^ ((ks.getLast hks_ne).val - 1))⁻¹ ≤
      (((n + 1 : ℕ) : ℝ))⁻¹ := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hexp : 1 ≤ (ks.getLast hks_ne).val - 1 := by omega
    simpa only [pow_one] using inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hexp)
  have hy_le :
      partialCoeff (FreeMonoid.of .y *
        FreeMonoid.ofList (hoffmanWordOfIndex (ks.dropLast.map PNat.val)).toList.reverse)
        (n + 1) ≤ boundedAntitoneSum n ks.dropLast.length := by
    have hp := partialCoeff_le_boundedAntitoneSum (ks.dropLast ++ [1]) n
    rwa [rev_wordOfIndex_concat, PNat.one_coe, Nat.sub_self, pow_zero, one_mul,
      List.length_append, List.length_singleton, Nat.add_sub_cancel] at hp
  have hdl_le : (2 ^ ks.dropLast.length : ℝ) ≤ (2 ^ ks.length : ℝ) := by
    have hlen : ks.length = ks.dropLast.length + 1 := by
      have h := congrArg List.length hsplit
      rwa [List.length_append, List.length_singleton] at h
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    (((n + 1 : ℕ) : ℝ) ^ ((ks.getLast hks_ne).val - 1))⁻¹ *
        partialCoeff (FreeMonoid.of .y *
          FreeMonoid.ofList (hoffmanWordOfIndex (ks.dropLast.map PNat.val)).toList.reverse) (n + 1)
      ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * boundedAntitoneSum n ks.dropLast.length :=
        mul_le_mul hpow_le hy_le (partialCoeff_nonneg _ _) (by positivity)
    _ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * ((2 ^ ks.dropLast.length : ℝ) / Real.sqrt (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (boundedAntitoneSum_le ks.dropLast.length n) (by positivity)
    _ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * ((2 ^ ks.length : ℝ) / Real.sqrt (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdl_le (Real.sqrt_nonneg _))
          (by positivity)
    _ = (2 ^ ks.length : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ)) := by
        push_cast; rw [inv_mul_eq_div, div_div, mul_comm (Real.sqrt _)]

private lemma toList_of_y_pow (b : ℕ) :
    (FreeMonoid.of HoffmanLetter.y ^ b).toList = List.replicate b .y := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl

private lemma hoffmanWordOfIndex_replicate_one (b : ℕ) :
    hoffmanWordOfIndex (List.replicate b 1) = FreeMonoid.of .y ^ b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.replicate_succ, hoffmanWordOfIndex_cons, Nat.sub_self, pow_zero, mul_one, ih,
      pow_succ']

private lemma hoffmanY_pow_eq_single_replicate_one (b : ℕ) :
    hoffmanY ^ b = MonoidAlgebra.single (hoffmanWordOfIndex (List.replicate b 1)) 1 := by
  rw [hoffmanY_def, MonoidAlgebra.single_pow, one_pow, hoffmanWordOfIndex_replicate_one]

private lemma hoffmanY_pow_mem_hoffmanOne (b : ℕ) : hoffmanY ^ b ∈ HoffmanOne := by
  rw [hoffmanY_pow_eq_single_replicate_one]
  exact single_mem_hoffmanOne (isHoffmanOneWord_wordOfIndex _) 1

private lemma harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  rw [harmonic, Rat.cast_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma harmonic_mono {a b : ℕ} (h : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  rw [harmonic, harmonic, Rat.cast_sum, Rat.cast_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦ by positivity

private lemma sum_partialCoeff_y_pow_le (k N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), partialCoeff (FreeMonoid.of .y ^ k) m ≤ (harmonic N : ℝ) ^ k := by
  induction k generalizing N with
  | zero =>
    rw [pow_zero, pow_zero, Finset.sum_eq_single 0]
    · simp [partialCoeff_one]
    · intro m _ hm; simp [partialCoeff_one, hm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  | succ k ih =>
    rw [pow_succ', Finset.sum_range_succ']
    have h0 : partialCoeff (FreeMonoid.of .y * FreeMonoid.of .y ^ k) 0 = 0 :=
      partialCoeff_zero_of_ne_one fun h1 ↦ by
        have := congrArg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
    rw [h0, add_zero]
    have hstep : ∀ j ∈ Finset.range N,
        partialCoeff (FreeMonoid.of .y * FreeMonoid.of .y ^ k) (j + 1) ≤
          (((j + 1 : ℕ) : ℝ)⁻¹) * (harmonic N : ℝ) ^ k := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [partialCoeff_y_mul, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (ih j).trans (pow_le_pow_left₀ (harmonic_nonneg j) (harmonic_mono (by omega)) k)
    calc
      ∑ j ∈ Finset.range N, partialCoeff (FreeMonoid.of .y * FreeMonoid.of .y ^ k) (j + 1)
        ≤ ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ)⁻¹) * (harmonic N : ℝ) ^ k :=
          Finset.sum_le_sum hstep
      _ = (∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ)⁻¹)) * (harmonic N : ℝ) ^ k :=
          (Finset.sum_mul _ _ _).symm
      _ = (harmonic N : ℝ) ^ (k + 1) := by
          rw [pow_succ', harmonic, Rat.cast_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; rfl

private lemma partialCoeff_y_pow_le {b : ℕ} (hb : 1 ≤ b) {j N : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    partialCoeff (FreeMonoid.of .y ^ b) j ≤ ((j : ℝ)⁻¹) * (harmonic N : ℝ) ^ (b - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ', partialCoeff_y_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hj_sub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  rw [← hj_sub]
  exact (sum_partialCoeff_y_pow_le k (j - 1)).trans
    (pow_le_pow_left₀ (harmonic_nonneg _) (harmonic_mono (by omega)) k)

private lemma harmonic_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    (harmonic M : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  have h1 : Real.eulerMascheroniSeq' M ≤ Real.eulerMascheroniSeq' 1 :=
    Real.strictAnti_eulerMascheroniSeq'.antitone hM
  rw [Real.eulerMascheroniSeq'_one, Real.eulerMascheroniSeq', ite_eq_right (by omega : M ≠ 0)] at h1
  linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_harmonic_pow_div_sqrt (j : ℕ) :
    Tendsto (fun M : ℕ ↦ (harmonic M : ℝ) ^ j / Real.sqrt (M : ℝ)) atTop (𝓝 0) := by
  have hlog_div (k : ℕ) :
      Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) ^ k / Real.sqrt (M : ℝ)) atTop (𝓝 0) := by
    have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    have hmul := hbase.const_mul ((2 : ℝ) ^ k)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    dsimp only [Function.comp_apply]
    rw [one_mul, add_zero, Real.log_rpow hM_pos, ← Real.sqrt_eq_rpow, mul_pow, ← mul_div_assoc,
      ← mul_assoc]
    have htwo : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [htwo, one_mul]
  have hbound_lim :
      Tendsto (fun M : ℕ ↦ (1 + Real.log (M : ℝ)) ^ j / Real.sqrt (M : ℝ)) atTop (𝓝 0) := by
    have hexp : ∀ M : ℕ, (1 + Real.log (M : ℝ)) ^ j / Real.sqrt (M : ℝ) =
        ∑ k ∈ Finset.range (j + 1),
          (j.choose k : ℝ) * (Real.log (M : ℝ) ^ k / Real.sqrt (M : ℝ)) := fun M ↦ by
      rw [add_comm (1 : ℝ), add_pow, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow]; ring
    simp_rw [hexp]
    refine tendsto_finset_sum_zero (Finset.range (j + 1)) _ fun k _ ↦ ?_
    simpa only [mul_zero] using tendsto_const_nhds.mul (hlog_div k)
  refine squeeze_zero' ?_ ?_ hbound_lim
  · filter_upwards [eventually_ge_atTop 1] with M _
    exact div_nonneg (pow_nonneg (harmonic_nonneg M) j) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (harmonic_nonneg M) (harmonic_le_one_add_log hM) j) (Real.sqrt_nonneg _)

private lemma tsum_rpow_neg_three_halves_le {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, ((k + M + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) ≤ 2 / Real.sqrt (M : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ (x + (M : ℝ)) ^ (-(3 / 2 : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hf_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t := fun t ht ↦ by
    dsimp only [f]; exact Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only [f]
    rw [Real.rpow_neg (by linarith [Set.mem_Ici.mp hy]),
      Real.rpow_neg (by linarith [Set.mem_Ici.mp hx])]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [Set.mem_Ici.mp hx]) _)
      (Real.rpow_le_rpow (by linarith [Set.mem_Ici.mp hx]) (by linarith) (by norm_num))
  let F : ℝ → ℝ := fun x ↦ -2 * (x + (M : ℝ)) ^ (-(1 / 2 : ℝ))
  have hF_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (f x) x := fun x hx ↦ by
    have hxM : 0 < x + (M : ℝ) := by linarith [Set.mem_Ici.mp hx]
    have hd := ((hasDerivAt_id x).add_const (M : ℝ)).rpow_const (Or.inl hxM.ne') (p := -(1 / 2 : ℝ))
    refine (hd.const_mul (-2)).congr_deriv ?_
    dsimp only [f]; norm_num; ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x + (M : ℝ)) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_atTop_add_const_right atTop (M : ℝ) tendsto_id)
    have h2 : Tendsto (fun x : ℝ ↦ ((x + (M : ℝ)) ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    have h3 := h2.const_mul (-2 : ℝ)
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [F, Function.comp_apply]
    rw [Real.rpow_neg (by linarith)]
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hF_deriv 0 Set.self_mem_Ici).continuousAt.continuousWithinAt
      (fun x hx ↦ hF_deriv x (Set.Ioi_subset_Ici_self hx)) hf_nonneg hF_lim
  have hval : ∫ x in Set.Ioi (0 : ℝ), f x = 2 / Real.sqrt (M : ℝ) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg
      (hF_deriv 0 Set.self_mem_Ici).continuousAt.continuousWithinAt
      (fun x hx ↦ hF_deriv x (Set.Ioi_subset_Ici_self hx)) hf_nonneg hF_lim]
    dsimp only [F]
    rw [zero_add, Real.rpow_neg hM_pos.le, ← Real.sqrt_eq_rpow]
    ring
  have hle := hf_anti.tsum_add_one_le_integral hf_int hf_nonneg
  rw [hval] at hle
  refine (le_of_eq ?_).trans hle
  refine tsum_congr fun k ↦ ?_
  dsimp only [f]
  congr 1; push_cast; ring

private lemma sum_Ioc_div_mul_sqrt_le (M K : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ Finset.Ioc M K, (1 : ℝ) / ((i : ℝ) * Real.sqrt (i : ℝ)) ≤ 2 / Real.sqrt (M : ℝ) := by
  by_cases hMK : M ≤ K
  · have hbij : ∑ i ∈ Finset.Ioc M K, (1 : ℝ) / ((i : ℝ) * Real.sqrt (i : ℝ)) =
        ∑ k ∈ Finset.range (K - M), ((k + M + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
      refine Finset.sum_bij (fun i _ ↦ i - (M + 1)) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ioc] at hi; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ioc] at hi₁ hi₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + M + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [Finset.mem_Ioc] at hi
        have hpos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
        rw [Real.rpow_neg (by positivity), ← one_div]
        have hcast : ((i - (M + 1) : ℕ) : ℝ) + (M : ℝ) + 1 = (i : ℝ) := by
          have hiM : M + 1 ≤ i := by omega
          rw [Nat.cast_sub hiM]; push_cast; ring
        rw [hcast, Real.sqrt_eq_rpow, mul_comm (i : ℝ), ← Real.rpow_add_one hpos.ne']
        norm_num
    have hsum_rpow : Summable (fun k : ℕ ↦ ((k + M + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) := by
      have hs := ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).comp_injective
        (add_left_injective (M + 1))
      refine hs.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Real.rpow_neg (by positivity)]; push_cast; ring_nf
    rw [hbij]
    exact (hsum_rpow.sum_le_tsum (Finset.range (K - M)) fun k _ ↦ by positivity).trans
      (tsum_rpow_neg_three_halves_le hM)
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma sum_Icc_one_div_sqrt_le (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, (1 : ℝ) / Real.sqrt (i : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos K)]
    have hpos : 0 < Real.sqrt ((K + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsum_pos : 0 < Real.sqrt ((K + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ) := by
      linarith [Real.sqrt_nonneg (K : ℝ)]
    have hdiff : Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt (K : ℝ) =
        1 / (Real.sqrt ((K + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ)) := by
      rw [eq_div_iff hsum_pos.ne']
      have hsq : (Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt (K : ℝ)) *
          (Real.sqrt ((K + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ)) =
          Real.sqrt ((K + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (K : ℝ) ^ 2 := by ring
      rw [hsq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
    have hmono : Real.sqrt (K : ℝ) ≤ Real.sqrt ((K + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K)
    have hinv : 1 / (2 * Real.sqrt ((K + 1 : ℕ) : ℝ)) ≤
        1 / (Real.sqrt ((K + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ)) :=
      one_div_le_one_div_of_le hsum_pos (by linarith)
    rw [← hdiff] at hinv
    have h2 : 1 / Real.sqrt ((K + 1 : ℕ) : ℝ) =
        2 * (1 / (2 * Real.sqrt ((K + 1 : ℕ) : ℝ))) := by field_simp [hpos.ne']
    linarith

private lemma interval_mul_sub_shuffle_y_pow {w : HoffmanWord} (hw0 : IsHoffmanZeroWord w)
    (b N : ℕ) :
    hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1)) (MonoidAlgebra.single w 1) *
        hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1)) (hoffmanY ^ b) -
      hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1))
        (hoffmanShuffle (MonoidAlgebra.single w 1) (hoffmanY ^ b)) =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ N < p.1 + p.2),
        partialCoeff (FreeMonoid.ofList w.toList.reverse) p.1 *
          partialCoeff (FreeMonoid.of .y ^ b) p.2 := by
  let rw_word := FreeMonoid.ofList w.toList.reverse
  let ry_word : HoffmanWord := FreeMonoid.of .y ^ b
  have hw1 : IsHoffmanOneWord w := isHoffmanZeroWord_imp_one hw0
  have hy_single : hoffmanY ^ b = MonoidAlgebra.single ry_word 1 := by
    rw [hoffmanY_def, MonoidAlgebra.single_pow, one_pow]
  have hry_rev : FreeMonoid.ofList ry_word.toList.reverse = ry_word := by
    apply FreeMonoid.ext
    rw [FreeMonoid.toList_ofList, toList_of_y_pow, List.reverse_replicate]
  have hy1 : IsHoffmanOneWord ry_word := by
    dsimp only [ry_word]
    rw [← hoffmanWordOfIndex_replicate_one]
    exact isHoffmanOneWord_wordOfIndex _
  have hlhs1 : hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1)) (MonoidAlgebra.single w 1) =
      ∑ i ∈ Finset.range (N + 1), partialCoeff rw_word i :=
    (sum_partialCoeff_rev_single hw1 N).symm
  have hlhs2 : hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1)) (hoffmanY ^ b) =
      ∑ j ∈ Finset.range (N + 1), partialCoeff ry_word j := by
    rw [hy_single, ← sum_partialCoeff_rev_single hy1 N, hry_rev]
  have hrhs_sh :
      hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1))
          (hoffmanShuffle (MonoidAlgebra.single w 1) (hoffmanY ^ b)) =
        ∑ n ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal n,
          partialCoeff rw_word p.1 * partialCoeff ry_word p.2 := by
    rw [hy_single, hoffmanShuffle_single, mul_one, one_smul]
    have hlist_ev : ∀ L : List HoffmanWord, (∀ z ∈ L, IsHoffmanOneWord z) →
        hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1))
            ((L.map fun z ↦ MonoidAlgebra.single z (1 : ℚ)).sum) =
          ∑ n ∈ Finset.range (N + 1),
            (L.map fun z ↦ partialCoeff (FreeMonoid.ofList z.toList.reverse) n).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons z zs ih =>
        rw [List.map_cons, List.sum_cons, map_add,
          ih (fun q hq ↦ hL q (List.mem_cons_of_mem z hq)),
          ← sum_partialCoeff_rev_single (hL z List.mem_cons_self) N, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by simp
    rw [hlist_ev _ (fun z hz ↦ isHoffmanOneWord_of_mem_wordShuffle hw1 hy1 hz)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hperm : List.Perm ((wordShuffle w ry_word).map fun z ↦ FreeMonoid.ofList z.toList.reverse)
        (wordShuffle rw_word ry_word) := by
      rw [wordShuffle_def, wordShuffle_def]
      have hp := (listShuffle_reverse_perm w.toList ry_word.toList).map FreeMonoid.ofList
      have hry_list : ry_word.toList.reverse = ry_word.toList := by
        rw [toList_of_y_pow, List.reverse_replicate]
      rw [hry_list] at hp
      simpa only [rw_word, List.map_map, Function.comp_def, FreeMonoid.toList_ofList] using hp
    have hp_sum := (hperm.map (fun z ↦ partialCoeff z n)).sum_eq
    rw [List.map_map] at hp_sum
    have hfn : ((fun z ↦ partialCoeff z n) ∘ fun z : HoffmanWord ↦
        FreeMonoid.ofList z.toList.reverse) =
        fun z : HoffmanWord ↦ partialCoeff (FreeMonoid.ofList z.toList.reverse) n := rfl
    rw [hfn] at hp_sum
    rw [hp_sum, ← sum_antidiagonal_partialCoeff_eq_shuffle
      (endsWithYOrOne_of_isHoffmanOneWord_rev hw1)
      (hry_rev ▸ endsWithYOrOne_of_isHoffmanOneWord_rev hy1) n]
  rw [hlhs1, hlhs2, hrhs_sh, Finset.sum_mul_sum, ← Finset.sum_product']
  let P := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hpart :
      ∑ p ∈ P, partialCoeff rw_word p.1 * partialCoeff ry_word p.2 =
        ∑ p ∈ P.filter (fun p ↦ p.1 + p.2 ≤ N),
            partialCoeff rw_word p.1 * partialCoeff ry_word p.2 +
          ∑ p ∈ P.filter (fun p ↦ ¬ p.1 + p.2 ≤ N),
            partialCoeff rw_word p.1 * partialCoeff ry_word p.2 :=
    (Finset.sum_filter_add_sum_filter_not P (fun p ↦ p.1 + p.2 ≤ N) _).symm
  have hle_eq :
      ∑ p ∈ P.filter (fun p ↦ p.1 + p.2 ≤ N),
          partialCoeff rw_word p.1 * partialCoeff ry_word p.2 =
        ∑ n ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal n,
          partialCoeff rw_word p.1 * partialCoeff ry_word p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · intro p₁ _ p₂ _ h
      exact (Sigma.mk.inj_iff.mp h).2 |> eq_of_heq
    · rintro ⟨n, i, j⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h
      refine ⟨(i, j), ?_, Sigma.ext h.2 (heq_of_eq rfl)⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  have hgt_eq : P.filter (fun p ↦ ¬ p.1 + p.2 ≤ N) = P.filter (fun p ↦ N < p.1 + p.2) := by
    ext p; simp only [Finset.mem_filter, not_le]
  rw [hpart, hle_eq, hgt_eq]
  ring

private lemma tendsto_interval_shuffle_y_pow_single {w : HoffmanWord} (hw0 : IsHoffmanZeroWord w)
    (b : ℕ) :
    Tendsto (fun N : ℕ ↦
      hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N)
          (hoffmanShuffle (MonoidAlgebra.single w 1) (hoffmanY ^ b)) -
        hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (MonoidAlgebra.single w 1) *
          hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanY ^ b))
      atTop (𝓝 0) := by
  rcases eq_or_ne w 1 with rfl | hw_ne
  · have h1 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
    simp_rw [h1, hoffmanShuffle_one_left, hoffmanEval_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    cases N with
    | zero => omega
    | succ M =>
      simp [← truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum ℝ M []]
  · rcases eq_or_ne b 0 with rfl | hb_ne
    · simp_rw [pow_zero, hoffmanShuffle_one_right, hoffmanEval_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ M =>
        simp [← truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum ℝ M []]
    · suffices hsucc : Tendsto (fun N : ℕ ↦
          hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1)) (MonoidAlgebra.single w 1) *
              hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1)) (hoffmanY ^ b) -
            hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1))
              (hoffmanShuffle (MonoidAlgebra.single w 1) (hoffmanY ^ b))) atTop (𝓝 0) by
        have hneg := hsucc.neg
        rw [neg_zero] at hneg
        have h1 : Tendsto (fun N : ℕ ↦
            hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1))
                (hoffmanShuffle (MonoidAlgebra.single w 1) (hoffmanY ^ b)) -
              hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1)) (MonoidAlgebra.single w 1) *
                hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (N + 1)) (hoffmanY ^ b))
            atTop (𝓝 0) := hneg.congr fun N ↦ by ring
        exact (tendsto_add_atTop_iff_nat 1).mp h1
      have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb_ne
      let rw_word := FreeMonoid.ofList w.toList.reverse
      let ry_word : HoffmanWord := FreeMonoid.of .y ^ b
      let r := (hoffmanPosIndexEquiv.symm ⟨w, isHoffmanZeroWord_imp_one hw0⟩).length
      have hrw0 : partialCoeff rw_word 0 = 0 :=
        partialCoeff_zero_of_ne_one fun h1 ↦ hw_ne <| by
          apply FreeMonoid.ext
          have := congrArg FreeMonoid.toList h1
          simpa [rw_word] using this
      have hmaj : Tendsto (fun N : ℕ ↦
          (2 ^ r * 4 : ℝ) * ((harmonic N : ℝ) ^ b / Real.sqrt (N : ℝ)) +
            (2 ^ r * 4 : ℝ) * ((harmonic N : ℝ) ^ (b - 1) / Real.sqrt (N : ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds.mul (tendsto_harmonic_pow_div_sqrt b)).add
            (tendsto_const_nhds.mul (tendsto_harmonic_pow_div_sqrt (b - 1)))
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards [eventually_ge_atTop 4] with N _
        rw [interval_mul_sub_shuffle_y_pow hw0 b N]
        exact Finset.sum_nonneg fun p _ ↦
          mul_nonneg (partialCoeff_nonneg _ _) (partialCoeff_nonneg _ _)
      · filter_upwards [eventually_ge_atTop 4] with N hN
        rw [interval_mul_sub_shuffle_y_pow hw0 b N]
        let M := N / 2
        have hM1 : 1 ≤ M := by omega
        have hMN : (N : ℝ) ≤ 4 * (M : ℝ) := by
          have hle_nat : N ≤ 4 * M := by omega
          exact_mod_cast hle_nat
        have hsqrt_N : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
          calc
            Real.sqrt (N : ℝ) ≤ Real.sqrt (4 * (M : ℝ)) := Real.sqrt_le_sqrt hMN
            _ = 2 * Real.sqrt (M : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
        have hdiv_sqrtM : 2 / Real.sqrt (M : ℝ) ≤ 4 / Real.sqrt (N : ℝ) := by
          have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
          rw [div_le_div_iff₀ hsM hsN]
          linarith
        let S := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ N < p.1 + p.2)
        let S₁ := Finset.Ioc M N ×ˢ Finset.range (N + 1)
        have hsplit_sum :
            ∑ p ∈ S, partialCoeff rw_word p.1 * partialCoeff ry_word p.2 ≤
              (∑ i ∈ Finset.Ioc M N, partialCoeff rw_word i) *
                (∑ j ∈ Finset.range (N + 1), partialCoeff ry_word j) +
              ∑ i ∈ Finset.Icc 1 M, partialCoeff rw_word i *
                ∑ j ∈ Finset.Ioc (N - i) N, partialCoeff ry_word j := by
          let S₂' := (Finset.Icc 1 M ×ˢ Finset.range (N + 1)).filter (fun p ↦ N - p.1 < p.2)
          have hdisj : Disjoint S₁ S₂' := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [S₁, Finset.mem_product, Finset.mem_Ioc] at hp1
            simp only [S₂', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp2
            omega
          have hsub :
              ∑ p ∈ S, partialCoeff rw_word p.1 * partialCoeff ry_word p.2 ≤
                ∑ p ∈ S₁ ∪ S₂', partialCoeff rw_word p.1 * partialCoeff ry_word p.2 := by
            have hS_eq : ∑ p ∈ S, partialCoeff rw_word p.1 * partialCoeff ry_word p.2 =
                ∑ p ∈ S.filter (fun p ↦ p.1 ≠ 0),
                  partialCoeff rw_word p.1 * partialCoeff ry_word p.2 := by
              refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).symm
              have h0 : p.1 = 0 := by
                by_contra hne
                exact hp (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
              rw [h0, hrw0, zero_mul]
            rw [hS_eq]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
              (fun _ _ _ ↦ mul_nonneg (partialCoeff_nonneg _ _) (partialCoeff_nonneg _ _))
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            rw [Finset.mem_union]
            by_cases hMp : M < p.1
            · left
              simp only [S₁, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range]
              omega
            · right
              simp only [S₂', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
                Finset.mem_range]
              omega
          have hunion :
              ∑ p ∈ S₁ ∪ S₂', partialCoeff rw_word p.1 * partialCoeff ry_word p.2 =
                ∑ p ∈ S₁, partialCoeff rw_word p.1 * partialCoeff ry_word p.2 +
                  ∑ p ∈ S₂', partialCoeff rw_word p.1 * partialCoeff ry_word p.2 :=
            Finset.sum_union hdisj
          have hS1_eq :
              ∑ p ∈ S₁, partialCoeff rw_word p.1 * partialCoeff ry_word p.2 =
                (∑ i ∈ Finset.Ioc M N, partialCoeff rw_word i) *
                  ∑ j ∈ Finset.range (N + 1), partialCoeff ry_word j := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (Finset.mul_sum (Finset.range (N + 1)) (partialCoeff ry_word)
              (partialCoeff rw_word i)).symm
          have hS2_eq :
              ∑ p ∈ S₂', partialCoeff rw_word p.1 * partialCoeff ry_word p.2 =
                ∑ i ∈ Finset.Icc 1 M, partialCoeff rw_word i *
                  ∑ j ∈ Finset.Ioc (N - i) N, partialCoeff ry_word j := by
            have hrhs_sig :
                ∑ i ∈ Finset.Icc 1 M, partialCoeff rw_word i *
                    ∑ j ∈ Finset.Ioc (N - i) N, partialCoeff ry_word j =
                  ∑ s ∈ (Finset.Icc 1 M).sigma (fun i ↦ Finset.Ioc (N - i) N),
                    partialCoeff rw_word s.1 * partialCoeff ry_word s.2 := by
              rw [Finset.sum_sigma]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
            rw [hrhs_sig]
            refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro p hp
              simp only [S₂', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
                Finset.mem_range] at hp
              simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
              omega
            · intro p₁ _ p₂ _ h
              rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2⟩
              exact Prod.ext h1 (eq_of_heq h2)
            · rintro ⟨i, j⟩ h
              simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at h
              refine ⟨(i, j), ?_, rfl⟩
              simp only [S₂', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
                Finset.mem_range]
              omega
          linarith
        have hpart1 :
            (∑ i ∈ Finset.Ioc M N, partialCoeff rw_word i) *
                (∑ j ∈ Finset.range (N + 1), partialCoeff ry_word j) ≤
              (2 ^ r * 4 : ℝ) * ((harmonic N : ℝ) ^ b / Real.sqrt (N : ℝ)) := by
          have hi_sum : ∑ i ∈ Finset.Ioc M N, partialCoeff rw_word i ≤
              (2 ^ r : ℝ) * (4 / Real.sqrt (N : ℝ)) := by
            have hle1 : ∑ i ∈ Finset.Ioc M N, partialCoeff rw_word i ≤
                ∑ i ∈ Finset.Ioc M N, (2 ^ r : ℝ) * ((1 : ℝ) / ((i : ℝ) * Real.sqrt (i : ℝ))) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_Ioc] at hi
              have hi_pos : 1 ≤ i := by omega
              have hsub_i : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
              have hbd := partialCoeff_rev_admissible_le hw0 hw_ne (i - 1)
              rw [hsub_i] at hbd
              have hcast : ((i - 1 : ℕ) + 1 : ℝ) = (i : ℝ) := by exact_mod_cast hsub_i
              rw [hcast] at hbd
              simpa only [mul_one_div] using hbd
            rw [← Finset.mul_sum] at hle1
            exact hle1.trans (mul_le_mul_of_nonneg_left
              ((sum_Ioc_div_mul_sqrt_le M N hM1).trans hdiv_sqrtM) (by positivity))
          have hj_sum : ∑ j ∈ Finset.range (N + 1), partialCoeff ry_word j ≤
              (harmonic N : ℝ) ^ b := sum_partialCoeff_y_pow_le b N
          calc
            (∑ i ∈ Finset.Ioc M N, partialCoeff rw_word i) *
                (∑ j ∈ Finset.range (N + 1), partialCoeff ry_word j)
              ≤ ((2 ^ r : ℝ) * (4 / Real.sqrt (N : ℝ))) * (harmonic N : ℝ) ^ b :=
                mul_le_mul hi_sum hj_sum
                  (Finset.sum_nonneg fun _ _ ↦ partialCoeff_nonneg _ _) (by positivity)
            _ = (2 ^ r * 4 : ℝ) * ((harmonic N : ℝ) ^ b / Real.sqrt (N : ℝ)) := by ring
        have hpart2 :
            ∑ i ∈ Finset.Icc 1 M, partialCoeff rw_word i *
                ∑ j ∈ Finset.Ioc (N - i) N, partialCoeff ry_word j ≤
              (2 ^ r * 4 : ℝ) * ((harmonic N : ℝ) ^ (b - 1) / Real.sqrt (N : ℝ)) := by
          have hinner : ∀ i ∈ Finset.Icc 1 M,
              partialCoeff rw_word i * ∑ j ∈ Finset.Ioc (N - i) N, partialCoeff ry_word j ≤
                ((2 ^ r * 2 : ℝ) / (N : ℝ)) * (harmonic N : ℝ) ^ (b - 1) *
                  ((1 : ℝ) / Real.sqrt (i : ℝ)) := fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            have hj_le : ∑ j ∈ Finset.Ioc (N - i) N, partialCoeff ry_word j ≤
                ((2 * (i : ℝ)) / (N : ℝ)) * (harmonic N : ℝ) ^ (b - 1) := by
              have hj_each : ∀ j ∈ Finset.Ioc (N - i) N,
                  partialCoeff ry_word j ≤ (2 / (N : ℝ)) * (harmonic N : ℝ) ^ (b - 1) :=
                fun j hj ↦ by
                  rw [Finset.mem_Ioc] at hj
                  have hj1 : 1 ≤ j := by omega
                  have hj_gt : (N : ℝ) / 2 ≤ (j : ℝ) := by
                    have h2j : N ≤ 2 * j := by omega
                    have hcast : (N : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast h2j
                    linarith
                  have hinv_j : ((j : ℝ)⁻¹) ≤ 2 / (N : ℝ) := by
                    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
                    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
                    rw [inv_eq_one_div, div_le_div_iff₀ hj_pos hN_pos]
                    linarith
                  exact (partialCoeff_y_pow_le hb1 hj1 hj.2).trans
                    (mul_le_mul_of_nonneg_right hinv_j (pow_nonneg (harmonic_nonneg N) _))
              calc
                ∑ j ∈ Finset.Ioc (N - i) N, partialCoeff ry_word j
                  ≤ ∑ _j ∈ Finset.Ioc (N - i) N,
                      (2 / (N : ℝ)) * (harmonic N : ℝ) ^ (b - 1) :=
                    Finset.sum_le_sum hj_each
                _ = ((N - (N - i) : ℕ) : ℝ) * ((2 / (N : ℝ)) * (harmonic N : ℝ) ^ (b - 1)) := by
                    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
                _ = ((2 * (i : ℝ)) / (N : ℝ)) * (harmonic N : ℝ) ^ (b - 1) := by
                    have hsub_Ni : N - (N - i) = i := by omega
                    rw [hsub_Ni]; ring
            have hsub_i : i - 1 + 1 = i := Nat.sub_add_cancel hi.1
            have hi_bd := partialCoeff_rev_admissible_le hw0 hw_ne (i - 1)
            have hcast_i : ((i - 1 : ℕ) + 1 : ℝ) = (i : ℝ) := by exact_mod_cast hsub_i
            rw [hsub_i, hcast_i] at hi_bd
            have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi.1
            calc
              partialCoeff rw_word i * ∑ j ∈ Finset.Ioc (N - i) N, partialCoeff ry_word j
                ≤ ((2 ^ r : ℝ) / ((i : ℝ) * Real.sqrt (i : ℝ))) *
                    (((2 * (i : ℝ)) / (N : ℝ)) * (harmonic N : ℝ) ^ (b - 1)) :=
                  mul_le_mul hi_bd hj_le
                    (Finset.sum_nonneg fun _ _ ↦ partialCoeff_nonneg _ _) (by positivity)
              _ = ((2 ^ r * 2 : ℝ) / (N : ℝ)) * (harmonic N : ℝ) ^ (b - 1) *
                    ((1 : ℝ) / Real.sqrt (i : ℝ)) := by
                  field_simp [hi_pos.ne']
          have hsum2 := Finset.sum_le_sum hinner
          rw [← Finset.mul_sum] at hsum2
          have hsqrt_M_le_N : 2 * Real.sqrt (M : ℝ) ≤ 2 * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self N 2))
              (by norm_num)
          have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
          have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
          calc
            ∑ i ∈ Finset.Icc 1 M, partialCoeff rw_word i *
                ∑ j ∈ Finset.Ioc (N - i) N, partialCoeff ry_word j
              ≤ ((2 ^ r * 2 : ℝ) / (N : ℝ)) * (harmonic N : ℝ) ^ (b - 1) *
                  (2 * Real.sqrt (N : ℝ)) :=
                hsum2.trans (mul_le_mul_of_nonneg_left
                  ((sum_Icc_one_div_sqrt_le M).trans hsqrt_M_le_N)
                  (mul_nonneg (by positivity) (pow_nonneg (harmonic_nonneg N) _)))
            _ = (2 ^ r * 4 : ℝ) * ((harmonic N : ℝ) ^ (b - 1) *
                  (Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)))) := by
                rw [Real.mul_self_sqrt hN_pos.le]; ring
            _ = (2 ^ r * 4 : ℝ) * ((harmonic N : ℝ) ^ (b - 1) / Real.sqrt (N : ℝ)) := by
                rw [div_mul_cancel_left₀ hsqrtN_pos.ne', div_eq_mul_inv]
        linarith

/-- **Asymptotic shuffle factorization for trailing powers of $y$**: for every
$w_0 \in \mathfrak{H}^0$ and every $b \in \mathbb{N}$,
$$\lim_{N \to \infty} \Bigl(
  \zeta_{0, N}^{(\mathbb{R})}(w_0 \mathbin{\mathrm{sh}} y^b)
  - \zeta_{0, N}^{(\mathbb{R})}(w_0)\,\zeta_{0, N}^{(\mathbb{R})}(y^b)
\Bigr) = 0.$$ -/
theorem tendsto_intervalMultipleHarmonicSum_shuffle_y_pow {w₀ : HoffmanAlgebra}
    (hw₀ : w₀ ∈ HoffmanZero) (b : ℕ) :
    Tendsto (fun N : ℕ ↦
      hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanShuffle w₀ (hoffmanY ^ b)) -
        hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) w₀ *
          hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanY ^ b))
      atTop (𝓝 0) := by
  have hexp : ∀ N : ℕ,
      hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanShuffle w₀ (hoffmanY ^ b)) -
        hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) w₀ *
          hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanY ^ b) =
      ∑ w ∈ w₀.coeff.support, (w₀.coeff w : ℝ) *
        (hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N)
            (hoffmanShuffle (MonoidAlgebra.single w 1) (hoffmanY ^ b)) -
          hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (MonoidAlgebra.single w 1) *
            hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanY ^ b)) := fun N ↦ by
    conv_lhs =>
      rw [← MonoidAlgebra.sum_coeff_single w₀, Finsupp.sum, map_sum, LinearMap.sum_apply, map_sum,
        map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hsmul : MonoidAlgebra.single w (w₀.coeff w) =
        w₀.coeff w • MonoidAlgebra.single w 1 := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, LinearMap.map_smul₂, map_smul, map_smul, Rat.smul_def, Rat.smul_def]
    ring
  simp_rw [hexp]
  refine tendsto_finset_sum_zero w₀.coeff.support _ fun w hw ↦ ?_
  have hw_zero := mem_hoffmanZero_iff.mp hw₀ w (Finsupp.mem_support_iff.mp hw)
  simpa only [mul_zero] using
    tendsto_const_nhds.mul (tendsto_interval_shuffle_y_pow_single hw_zero b)

/-- At powers of $y$, `harmonicReg` agrees with `harmonicRegList` at repeated unit indices
`List.replicate b 1`. -/
@[simp, grind =]
theorem harmonicReg_hoffmanY_pow (b : ℕ) :
    harmonicReg (hoffmanY ^ b) = harmonicRegList (List.replicate b 1) := by
  rw [hoffmanY_pow_eq_single_replicate_one, harmonicRegList_def,
    ite_eq_left (fun c hc ↦ by rw [(List.mem_replicate.mp hc).2])]

/-- At powers of $y$, `shuffleReg (hoffmanY ^ b)` equals $1$ at $b = 0$ and $0$ for $b \ge 1$. -/
@[simp, grind =]
theorem shuffleReg_hoffmanY_pow (b : ℕ) :
    shuffleReg (hoffmanY ^ b) = if b = 0 then 1 else 0 := by
  cases b with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    have hsh := congrArg shuffleReg (hoffmanShuffle_y_pow 1 k).symm
    rw [pow_one, Nat.add_comm 1 k, Nat.choose_one_right, map_smul, shuffleReg_shuffle,
      shuffleReg_hoffmanY, zero_mul] at hsh
    have hval := congrArg Subtype.val hsh
    rw [SetLike.val_smul, ZeroMemClass.coe_zero, Rat.smul_def] at hval
    exact Subtype.ext ((mul_eq_zero.mp hval).resolve_left (by positivity))

private lemma poly_eq_zero_of_tendsto_log_add_gamma {Q : Polynomial ℝ}
    (hQ : Tendsto (fun N : ℕ ↦ Q.eval (Real.log (N : ℝ) + Real.eulerMascheroniConstant))
      atTop (𝓝 0)) :
    Q = 0 := by
  by_contra hne
  rcases lt_or_eq_of_le (Nat.zero_le Q.natDegree) with hdeg | hdeg
  · have hdeg' : 0 < Q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg
    have hz_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) + Real.eulerMascheroniConstant)
        atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have hnorm_z : Tendsto (fun N : ℕ ↦ ‖Real.log (N : ℝ) + Real.eulerMascheroniConstant‖)
        atTop atTop := tendsto_norm_atTop_atTop.comp hz_top
    have hdiv := Q.tendsto_norm_atTop hdeg' hnorm_z
    have hconv : Tendsto (fun N : ℕ ↦ ‖Q.eval (Real.log (N : ℝ) + Real.eulerMascheroniConstant)‖)
        atTop (𝓝 0) := by simpa using hQ.norm
    exact not_tendsto_nhds_of_tendsto_atTop hdiv 0 hconv
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg.symm] at hQ hne
    simp only [Polynomial.eval_C] at hQ
    have hc0 : Q.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hQ
    exact hne (by simp [hc0])

private lemma poly_eval_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (p : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- **Ihara--Kaneko--Zagier polynomial comparison identity**: for every
$u \in \mathfrak{H}^0$ and $m \in \mathbb{N}$,
$$\zeta^*(u \cdot y^m; T)
  = \sum_{a = 0}^{m} \zeta^{\mathrm{sh}}(u \cdot y^a)\,\zeta^*(y^{m - a}; T)
  \quad \text{in } \mathcal{Z}[T].$$ -/
theorem harmonicRegPoly_mul_hoffmanY_pow {u : HoffmanAlgebra} (hu : u ∈ HoffmanZero) (m : ℕ) :
    harmonicRegPoly (u * hoffmanY ^ m) =
      ∑ a ∈ Finset.range (m + 1),
        Polynomial.C (shuffleReg (u * hoffmanY ^ a)) * harmonicRegPoly (hoffmanY ^ (m - a)) := by
  have hu_one : u * hoffmanY ^ m ∈ HoffmanOne := by
    rw [← MonoidAlgebra.sum_coeff_single u, Finsupp.sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    have hw1 :=
      isHoffmanZeroWord_imp_one (mem_hoffmanZero_iff.mp hu w (Finsupp.mem_support_iff.mp hw))
    rcases hw1 with rfl | hy
    · have h1 : MonoidAlgebra.single (1 : HoffmanWord) (u.coeff 1) = u.coeff 1 • 1 := by
        rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ (hoffmanY_pow_mem_hoffmanOne m)
    · cases hwl : w.toList with
      | nil => simp [hwl] at hy
      | cons c cs =>
        simp only [hwl, List.head?_cons, Option.some.injEq] at hy; subst hy
        have hw_eq : MonoidAlgebra.single w (u.coeff w) =
            u.coeff w • (hoffmanY * MonoidAlgebra.single (FreeMonoid.ofList cs) 1) := by
          rw [hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul,
            MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          congr 1; apply FreeMonoid.ext; simp [hwl, FreeMonoid.toList_mul]
        rw [hw_eq, smul_mul_assoc, mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        rw [hoffmanY_pow_eq_single_replicate_one, MonoidAlgebra.single_mul_single, one_mul,
          hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]
        exact single_mem_hoffmanOne (isHoffmanOneWord_y_mul _) 1
  let P : Polynomial mzvSubalgebra :=
    harmonicRegPoly (u * hoffmanY ^ m) -
      ∑ a ∈ Finset.range (m + 1),
        Polynomial.C (shuffleReg (u * hoffmanY ^ a)) * harmonicRegPoly (hoffmanY ^ (m - a))
  suffices hP : P = 0 by exact sub_eq_zero.mp hP
  have hmap_zero : (P.map (Subalgebra.val mzvSubalgebra) : Polynomial ℝ) = 0 := by
    refine poly_eq_zero_of_tendsto_log_add_gamma ?_
    let t : ℕ → ℝ := fun N ↦ Real.log (N : ℝ) + Real.eulerMascheroniConstant
    have h1 := tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_log_add_gamma hu_one
    have hdecomp := mul_hoffmanY_pow_eq_sum_shuffleRegProj hu m
    have hsum_lim :
        Tendsto (fun N : ℕ ↦
          ∑ a ∈ Finset.range (m + 1),
            (hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N)
                (hoffmanShuffle (shuffleRegProj (u * hoffmanY ^ a)) (hoffmanY ^ (m - a))) -
              (shuffleReg (u * hoffmanY ^ a) : ℝ) *
                ((harmonicRegPoly (hoffmanY ^ (m - a))).map
                  (Subalgebra.val mzvSubalgebra)).eval (t N)))
          atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero (Finset.range (m + 1)) _ fun a _ ↦ ?_
      let w_a := shuffleRegProj (u * hoffmanY ^ a)
      have hw_a : w_a ∈ HoffmanZero := shuffleRegProj_mem_hoffmanZero _
      have hsh_lim := tendsto_intervalMultipleHarmonicSum_shuffle_y_pow hw_a (m - a)
      have htail_y : Tendsto (fun N : ℕ ↦
          (hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) w_a -
            (shuffleReg (u * hoffmanY ^ a) : ℝ)) *
            hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanY ^ (m - a)))
          atTop (𝓝 0) := by
        have hy_nonneg_le : ∀ N : ℕ, 1 ≤ N →
            0 ≤ hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanY ^ (m - a)) ∧
              hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanY ^ (m - a)) ≤
                (harmonic (N - 1) : ℝ) ^ (m - a) := fun N hN ↦ by
          have hN_sub : N - 1 + 1 = N := Nat.sub_add_cancel hN
          have hrev_y : FreeMonoid.ofList
              (hoffmanWordOfIndex (List.replicate (m - a) 1)).toList.reverse =
              FreeMonoid.of .y ^ (m - a) := by
            apply FreeMonoid.ext
            rw [FreeMonoid.toList_ofList, hoffmanWordOfIndex_replicate_one, toList_of_y_pow,
              List.reverse_replicate]
          have heq_y : hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanY ^ (m - a)) =
              ∑ n ∈ Finset.range N, partialCoeff (FreeMonoid.of .y ^ (m - a)) n := by
            rw [hoffmanY_pow_eq_single_replicate_one, ← hN_sub,
              ← sum_partialCoeff_rev_single (isHoffmanOneWord_wordOfIndex _) (N - 1), hrev_y]
          rw [heq_y]
          refine ⟨Finset.sum_nonneg fun _ _ ↦ partialCoeff_nonneg _ _, ?_⟩
          rw [← hN_sub]
          exact sum_partialCoeff_y_pow_le (m - a) (N - 1)
        let f_prod := hoffmanStuffle w_a (hoffmanStufflePowY (m - a))
        have hprod_lim := tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_harmonicRegPoly
          (hoffmanStuffle_mem_hoffmanOne w_a (hoffmanStufflePowY (m - a)))
        have hpowY_ev : ∀ N : ℕ, 1 ≤ N →
            hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanStufflePowY (m - a)) =
              (harmonic (N - 1) : ℝ) ^ (m - a) := fun N hN ↦ by
          induction (m - a) with
          | zero =>
            cases N with
            | zero => omega
            | succ M =>
              simp [← truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum ℝ M []]
          | succ k ih =>
            rw [hoffmanStufflePowY_succ,
              hoffmanEval_intervalMultipleHarmonicSum_stuffle N
                (hoffmanStufflePowY_mem_hoffmanOne k) hoffmanY_mem_hoffmanOne,
              ih, pow_succ]
            congr 1
            have hy_eq : hoffmanY = MonoidAlgebra.single (hoffmanWordOfIndex [1]) 1 := by
              simpa using hoffmanY_pow_eq_single_replicate_one 1
            cases N with
            | zero => omega
            | succ M =>
              rw [Nat.add_sub_cancel, hy_eq,
                ← sum_partialCoeff_rev_single (isHoffmanOneWord_wordOfIndex [1]) M]
              have hrev1 : FreeMonoid.ofList (hoffmanWordOfIndex [1]).toList.reverse =
                  FreeMonoid.of .y := by
                apply FreeMonoid.ext; simp [hoffmanWordOfIndex_cons]
              rw [hrev1, Finset.sum_range_succ',
                partialCoeff_zero_of_ne_one (FreeMonoid.of_ne_one _), add_zero,
                harmonic, Rat.cast_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              change partialCoeff (FreeMonoid.of .y * 1) (j + 1) = _
              rw [partialCoeff_y_mul, Finset.sum_eq_single 0]
              · simp [partialCoeff_one]
              · intro r _ hr; simp [partialCoeff_one, hr]
              · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h
        have hprod_eval : ∀ N : ℕ, 1 ≤ N →
            hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) f_prod -
              ((harmonicRegPoly f_prod).map (Subalgebra.val mzvSubalgebra)).eval
                (harmonic (N - 1) : ℝ) =
              (hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) w_a -
                (shuffleReg (u * hoffmanY ^ a) : ℝ)) * (harmonic (N - 1) : ℝ) ^ (m - a) :=
          fun N hN ↦ by
            dsimp only [f_prod]
            have hpow_poly :
                harmonicRegPoly (hoffmanStufflePowY (m - a)) = Polynomial.X ^ (m - a) := by
              induction (m - a) with
              | zero => simp
              | succ k ih =>
                rw [hoffmanStufflePowY_succ,
                  harmonicRegPoly_stuffle (hoffmanStufflePowY_mem_hoffmanOne k)
                    hoffmanY_mem_hoffmanOne,
                  ih, harmonicRegPoly_hoffmanY, pow_succ]
            rw [hoffmanEval_intervalMultipleHarmonicSum_stuffle N
                  (hoffmanZero_le_hoffmanOne hw_a) (hoffmanStufflePowY_mem_hoffmanOne (m - a)),
                hpowY_ev N hN,
                harmonicRegPoly_stuffle (hoffmanZero_le_hoffmanOne hw_a)
                  (hoffmanStufflePowY_mem_hoffmanOne (m - a)),
                harmonicRegPoly_of_mem_hoffmanZero hw_a, hpow_poly, Polynomial.map_mul,
                Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, AlgHom.coe_toRingHom,
                Subalgebra.coe_val, shuffleReg_def]
            ring
        have hmaj_tail : Tendsto (fun N : ℕ ↦
            ‖(hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) w_a -
                (shuffleReg (u * hoffmanY ^ a) : ℝ)) * (harmonic (N - 1) : ℝ) ^ (m - a)‖)
            atTop (𝓝 0) := by
          have hnorm_lim : Tendsto (fun N : ℕ ↦
              ‖hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) f_prod -
                ((harmonicRegPoly f_prod).map (Subalgebra.val mzvSubalgebra)).eval
                  (harmonic (N - 1) : ℝ)‖) atTop (𝓝 0) := by
            simpa using hprod_lim.norm
          refine hnorm_lim.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with N hN
          rw [hprod_eval N hN]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_tail
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (by
            rw [Real.norm_of_nonneg (hy_nonneg_le N hN).1,
              Real.norm_of_nonneg (pow_nonneg (harmonic_nonneg _) _)]
            exact (hy_nonneg_le N hN).2)
          (norm_nonneg _)
      have hy_const := (tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_log_add_gamma
        (hoffmanY_pow_mem_hoffmanOne (m - a))).const_mul (shuffleReg (u * hoffmanY ^ a) : ℝ)
      rw [mul_zero] at hy_const
      have hsum3 := (hsh_lim.add htail_y).add hy_const
      rw [add_zero, add_zero] at hsum3
      refine hsum3.congr fun N ↦ ?_
      dsimp only [w_a, t]
      ring
    have hdiff := hsum_lim.sub h1
    rw [sub_zero] at hdiff
    refine hdiff.congr fun N ↦ ?_
    have hlhs_ev : hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (u * hoffmanY ^ m) =
        ∑ a ∈ Finset.range (m + 1),
          hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N)
            (hoffmanShuffle (shuffleRegProj (u * hoffmanY ^ a)) (hoffmanY ^ (m - a))) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
    have hpoly_ev :
        (P.map (Subalgebra.val mzvSubalgebra)).eval (t N) =
          ((harmonicRegPoly (u * hoffmanY ^ m)).map (Subalgebra.val mzvSubalgebra)).eval (t N) -
            ∑ a ∈ Finset.range (m + 1),
              (shuffleReg (u * hoffmanY ^ a) : ℝ) *
                ((harmonicRegPoly (hoffmanY ^ (m - a))).map
                  (Subalgebra.val mzvSubalgebra)).eval (t N) := by
      dsimp only [P]
      rw [Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_sum, poly_eval_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        AlgHom.coe_toRingHom, Subalgebra.coe_val]
    rw [hlhs_ev, hpoly_ev, Finset.sum_sub_distrib]
    dsimp only [t]
    ring
  ext k
  have hk := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff k) hmap_zero
  rw [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.coe_toRingHom, Subalgebra.coe_val] at hk
  exact hk

/-- **Ihara--Kaneko--Zagier comparison identity (range form)**: for every
$u \in \mathfrak{H}^0$ and every $m \in \mathbb{N}$,
$$\zeta^*(u \cdot y^m)
  = \sum_{a = 0}^{m} \zeta^{\mathrm{sh}}(u \cdot y^a)\,\zeta^*\bigl(\{1\}^{m - a}\bigr)
  \quad \text{in } \mathcal{Z}.$$ -/
theorem harmonicReg_mul_hoffmanY_pow {u : HoffmanAlgebra} (hu : u ∈ HoffmanZero) (m : ℕ) :
    harmonicReg (u * hoffmanY ^ m) =
      ∑ a ∈ Finset.range (m + 1),
        shuffleReg (u * hoffmanY ^ a) * harmonicRegList (List.replicate (m - a) 1) := by
  rw [harmonicReg_def, harmonicRegPoly_mul_hoffmanY_pow hu m, poly_eval_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← harmonicReg_def, harmonicReg_hoffmanY_pow]

/-- **Ihara--Kaneko--Zagier comparison identity (antidiagonal form)**: for every
$u \in \mathfrak{H}^0$ and every $m \in \mathbb{N}$,
$$\zeta^*(u \cdot y^m)
  = \sum_{a + b = m} \zeta^{\mathrm{sh}}(u \cdot y^a)\,\zeta^*\bigl(\{1\}^b\bigr)
  \quad \text{in } \mathcal{Z}.$$ -/
theorem harmonicReg_eq_sum_shuffleReg_mul_replicate_one {u : HoffmanAlgebra}
    (hu : u ∈ HoffmanZero) (m : ℕ) :
    harmonicReg (u * hoffmanY ^ m) =
      ∑ p ∈ Finset.antidiagonal m,
        shuffleReg (u * hoffmanY ^ p.1) * harmonicRegList (List.replicate p.2 1) := by
  rw [harmonicReg_mul_hoffmanY_pow hu m, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ shuffleReg (u * hoffmanY ^ a) * harmonicRegList (List.replicate b 1))]

end ShuffleComparison

end MultipleZeta
