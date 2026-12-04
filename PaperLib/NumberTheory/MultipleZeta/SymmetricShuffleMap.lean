module

public import PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra

/-!
# Symmetric Shuffle Map and Hopf-Algebraic Absorption

This module constructs the word-deconcatenation symmetric shuffle map $\Psi : \mathfrak{H} \to
\mathfrak{H}$ defined on words by $\Psi(w) = \sum_{u v = w} u \mathbin{\mathrm{sh}} \rho(v)$, and
proves its Hopf-algebraic symmetry (`\label{thm:symmetric_mzv_double_shuffle}` part (d), step (ii)):

1. **Word deconcatenation and symmetric shuffle map**:
   - `MultipleZeta.hoffmanWordDeconcat`: the word-level deconcatenation coproduct
     $\Delta_{\mathrm{deconc}}(w) = [(w_{\le i}, w_{> i})]_{0 \le i \le |w|}$.
   - `MultipleZeta.hoffmanSymmetricShuffleMap`: the $\mathbb{Q}$-linear convolution
     $\Psi(w) = \sum_{u v = w} u \mathbin{\mathrm{sh}} \rho(v)$.
2. **Shuffle Hopf antipode, left $y$-derivation, and absorption**:
   - Antipode axiom $\sum_{h_1 h_2 = h} h_1 \mathbin{\mathrm{sh}} S(h_2) = 0$ ($h \ne 1$) and
     absorption identity
     $\sum_{h_1 h_2 = h} h_1 \mathbin{\mathrm{sh}} (y \cdot (w_0 \mathbin{\mathrm{sh}} S(h_2)))
       = h \cdot (y \cdot w_0)$.
   - `MultipleZeta.hoffmanSymmetricShuffleMap_shuffle`:
     $\Psi(f \mathbin{\mathrm{sh}} g) = \Psi(f\,\rho(g))$ in $\mathfrak{H}$ for all
     $f \in \mathfrak{H}$ and $g \in \mathfrak{H}^1$.

## Main declarations

- `MultipleZeta.hoffmanWordDeconcat`, `MultipleZeta.hoffmanSymmetricShuffleMap`
- `MultipleZeta.hoffmanSymmetricShuffleMap_shuffle`
-/

@[expose] public section

namespace MultipleZeta

open Finset

section SymmetricShuffleMap

private def listDeconcat (l : List HoffmanLetter) :
    List (List HoffmanLetter × List HoffmanLetter) :=
  (List.range (l.length + 1)).map fun i ↦ (l.take i, l.drop i)

private lemma listDeconcat_nil : listDeconcat [] = [([], [])] := rfl

private lemma listDeconcat_cons (a : HoffmanLetter) (l : List HoffmanLetter) :
    listDeconcat (a :: l) = ([], a :: l) :: (listDeconcat l).map fun p ↦ (a :: p.1, p.2) := by
  simp only [listDeconcat, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.take_zero, List.drop_zero, List.map_map, Function.comp_def, List.take_succ_cons,
    List.drop_succ_cons]

private lemma listDeconcat_append (l₁ l₂ : List HoffmanLetter) :
    listDeconcat (l₁ ++ l₂) =
      ((List.range l₁.length).map fun i ↦ (l₁.take i, l₁.drop i ++ l₂)) ++
        (listDeconcat l₂).map fun p ↦ (l₁ ++ p.1, p.2) := by
  induction l₁ with
  | nil => simp [listDeconcat]
  | cons a l₁ ih =>
    rw [List.cons_append, listDeconcat_cons, ih, List.map_append, List.length_cons,
      List.range_succ_eq_map, List.map_cons]
    simp [List.map_map, Function.comp_def]

/-- Word-level deconcatenation coproduct $\Delta_{\mathrm{deconc}}(w) =
[(w_{\le i}, w_{> i})]_{0 \le i \le |w|}$ on Hoffman words. -/
def hoffmanWordDeconcat (w : HoffmanWord) : List (HoffmanWord × HoffmanWord) :=
  (List.range (w.toList.length + 1)).map fun i ↦
    (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i))

private lemma hoffmanWordDeconcat_eq_listDeconcat (w : HoffmanWord) :
    hoffmanWordDeconcat w =
      (listDeconcat w.toList).map fun p ↦ (FreeMonoid.ofList p.1, FreeMonoid.ofList p.2) := by
  simp [hoffmanWordDeconcat, listDeconcat, List.map_map, Function.comp_def]

@[simp, grind =]
lemma hoffmanWordDeconcat_one : hoffmanWordDeconcat 1 = [(1, 1)] := rfl

private lemma hoffmanWordDeconcat_of_mul (a : HoffmanLetter) (w : HoffmanWord) :
    hoffmanWordDeconcat (FreeMonoid.of a * w) =
      (1, FreeMonoid.of a * w) ::
        (hoffmanWordDeconcat w).map fun p ↦ (FreeMonoid.of a * p.1, p.2) := by
  simp only [hoffmanWordDeconcat_eq_listDeconcat, FreeMonoid.toList_of_mul, listDeconcat_cons,
    List.map_cons, List.map_map, Function.comp_def, FreeMonoid.ofList_nil, FreeMonoid.ofList_cons,
    FreeMonoid.ofList_toList]

private lemma hoffmanWordDeconcat_mul (u v : HoffmanWord) :
    hoffmanWordDeconcat (u * v) =
      ((List.range u.toList.length).map fun i ↦
        (FreeMonoid.ofList (u.toList.take i), FreeMonoid.ofList (u.toList.drop i) * v)) ++
        (hoffmanWordDeconcat v).map fun p ↦ (u * p.1, p.2) := by
  simp only [hoffmanWordDeconcat_eq_listDeconcat, FreeMonoid.toList_mul, listDeconcat_append,
    List.map_append, List.map_map, Function.comp_def, FreeMonoid.ofList_append,
    FreeMonoid.ofList_toList]

private lemma hoffmanWordDeconcat_init_add_last (w : HoffmanWord) :
    hoffmanWordDeconcat w =
      ((List.range w.toList.length).map fun i ↦
        (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i))) ++
        [(w, 1)] := by
  simp only [hoffmanWordDeconcat, List.range_succ, List.map_append, List.map_singleton,
    List.take_length, List.drop_length, FreeMonoid.ofList_toList, FreeMonoid.ofList_nil]

private lemma hoffmanWordDeconcat_mul_of (w : HoffmanWord) (c : HoffmanLetter) :
    hoffmanWordDeconcat (w * FreeMonoid.of c) =
      ((hoffmanWordDeconcat w).map fun p ↦ (p.1, p.2 * FreeMonoid.of c)) ++
        [(w * FreeMonoid.of c, 1)] := by
  have hsingle : hoffmanWordDeconcat (FreeMonoid.of c) =
      [(1, FreeMonoid.of c), (FreeMonoid.of c, 1)] := rfl
  rw [hoffmanWordDeconcat_mul w (FreeMonoid.of c), hsingle, hoffmanWordDeconcat_init_add_last w]
  simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]

/-- The word-deconcatenation symmetric shuffle map $\Psi : \mathfrak{H} \to \mathfrak{H}$,
defined on words by $\Psi(w) = \sum_{u v = w} u \mathbin{\mathrm{sh}} \rho(v)$. -/
noncomputable def hoffmanSymmetricShuffleMap : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦
    ((hoffmanWordDeconcat w).map fun p ↦
      hoffmanShuffle (MonoidAlgebra.single p.1 1)
        (hoffmanSignedRev (MonoidAlgebra.single p.2 1))).sum

lemma hoffmanSymmetricShuffleMap_single (w : HoffmanWord) (c : ℚ) :
    hoffmanSymmetricShuffleMap (MonoidAlgebra.single w c) =
      c • ((hoffmanWordDeconcat w).map fun p ↦
        hoffmanShuffle (MonoidAlgebra.single p.1 1)
          (hoffmanSignedRev (MonoidAlgebra.single p.2 1))).sum :=
  hoffmanLinearLift_single _ w c

@[simp, grind =]
theorem hoffmanSymmetricShuffleMap_one : hoffmanSymmetricShuffleMap 1 = 1 := by
  change hoffmanSymmetricShuffleMap (MonoidAlgebra.single 1 1) = 1
  rw [hoffmanSymmetricShuffleMap_single, hoffmanWordDeconcat_one]
  simp [show MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 from rfl]

/-- Antipode $S : \mathfrak{H} \to \mathfrak{H}$ of the shuffle Hopf algebra, sending a word
$a_1 \cdots a_m$ to $(-1)^m a_m \cdots a_1$. -/
private noncomputable def shuffleAntipode : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦
    ((-1 : ℚ) ^ w.toList.length) • MonoidAlgebra.single (FreeMonoid.ofList w.toList.reverse) 1

private lemma shuffleAntipode_single (w : HoffmanWord) (c : ℚ) :
    shuffleAntipode (MonoidAlgebra.single w c) =
      (c * (-1 : ℚ) ^ w.toList.length) •
        MonoidAlgebra.single (FreeMonoid.ofList w.toList.reverse) 1 := by
  rw [shuffleAntipode, hoffmanLinearLift_single, smul_smul]

private lemma shuffleAntipode_one : shuffleAntipode 1 = 1 := by
  change shuffleAntipode (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  simp [shuffleAntipode_single]

private lemma shuffleAntipode_mul_of (w : HoffmanWord) (c : HoffmanLetter) :
    shuffleAntipode (MonoidAlgebra.single (w * FreeMonoid.of c) 1) =
      -(MonoidAlgebra.single (FreeMonoid.of c) 1 *
        shuffleAntipode (MonoidAlgebra.single w 1)) := by
  rw [shuffleAntipode_single, shuffleAntipode_single, one_mul, one_mul, mul_smul_comm,
    MonoidAlgebra.single_mul_single, one_mul, FreeMonoid.toList_mul,
    show (FreeMonoid.of c).toList = [c] from rfl, List.length_append, List.length_singleton,
    List.reverse_append, List.reverse_singleton, List.singleton_append, FreeMonoid.ofList_cons,
    pow_succ, mul_neg, mul_one, neg_smul]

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
          ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    | cons e x ihx =>
      induction y with
      | nil =>
        have h1 := ((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
          listShuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
      | cons f y ihy =>
        have h1 := ((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.cons_append, listShuffle_cons_cons, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]; simp only [← Multiset.coe_add]; abel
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

private lemma mem_listShuffle_length {u v w : List HoffmanLetter} (hw : w ∈ listShuffle u v) :
    w.length = u.length + v.length := by
  induction u generalizing v w with
  | nil => simp only [listShuffle_nil_left, List.mem_singleton] at hw; subst hw; simp
  | cons a u ihu =>
    induction v generalizing w with
    | nil => simp only [listShuffle_nil_right, List.mem_singleton] at hw; subst hw; simp
    | cons b v ihv =>
      simp only [listShuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · have := ihu hz; simp at this ⊢; omega
      · have := ihv hz; simp at this ⊢; omega

private lemma shuffleAntipode_shuffle (f g : HoffmanAlgebra) :
    shuffleAntipode (hoffmanShuffle f g) =
      hoffmanShuffle (shuffleAntipode f) (shuffleAntipode g) := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hword :
      shuffleAntipode (hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) =
        ((-1 : ℚ) ^ (u.toList.length + v.toList.length)) •
          hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.ofList u.toList.reverse) 1)
            (MonoidAlgebra.single (FreeMonoid.ofList v.toList.reverse) 1) := by
    rw [hoffmanShuffle_single, hoffmanShuffle_single, one_mul, one_smul, one_smul, map_list_sum,
      List.map_map]
    have haux : ∀ L : List HoffmanWord, (∀ w ∈ L, w ∈ wordShuffle u v) →
        (L.map (shuffleAntipode ∘ fun w ↦ MonoidAlgebra.single w (1 : ℚ))).sum =
          ((-1 : ℚ) ^ (u.toList.length + v.toList.length)) •
            ((L.map fun w ↦ FreeMonoid.ofList w.toList.reverse).map fun z ↦
              MonoidAlgebra.single z (1 : ℚ)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons w ws ih =>
        rcases List.mem_map.mp (hL w List.mem_cons_self) with ⟨l, hl, hfl⟩
        have hlen_w : w.toList.length = u.toList.length + v.toList.length := by
          rw [← hfl, FreeMonoid.toList_ofList, mem_listShuffle_length hl]
        rw [List.map_cons, List.sum_cons, Function.comp_apply, shuffleAntipode_single, one_mul,
          hlen_w, ih (fun z hz ↦ hL z (List.mem_cons_of_mem w hz)), List.map_cons, List.map_cons,
          List.sum_cons, smul_add]
    rw [haux _ fun _ h ↦ h]
    congr 1
    have hperm : List.Perm ((wordShuffle u v).map fun w ↦ FreeMonoid.ofList w.toList.reverse)
        (wordShuffle (FreeMonoid.ofList u.toList.reverse)
          (FreeMonoid.ofList v.toList.reverse)) := by
      rw [wordShuffle_def, wordShuffle_def, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList]
      simpa only [List.map_map, Function.comp_def, FreeMonoid.toList_ofList] using
        (listShuffle_reverse_perm u.toList v.toList).map FreeMonoid.ofList
    exact (hperm.map fun z ↦ MonoidAlgebra.single z (1 : ℚ)).sum_eq
  have hsu : MonoidAlgebra.single u (f.coeff u) = f.coeff u • MonoidAlgebra.single u 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hsv : MonoidAlgebra.single v (g.coeff v) = g.coeff v • MonoidAlgebra.single v 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsu, hsv]
  simp only [map_smul, LinearMap.smul_apply, hword, shuffleAntipode_single, one_mul, smul_smul,
    pow_add]
  congr 1; ring

private lemma antipode_deconcat_eq_zero {h : HoffmanWord} (hh : h ≠ 1) :
    ((hoffmanWordDeconcat h).map fun p ↦
      hoffmanShuffle (MonoidAlgebra.single p.1 1)
        (shuffleAntipode (MonoidAlgebra.single p.2 1))).sum = 0 := by
  have hstrong : ∀ n : ℕ, ∀ w : HoffmanWord, w.toList.length = n → w ≠ 1 →
      ((hoffmanWordDeconcat w).map fun p ↦
        hoffmanShuffle (MonoidAlgebra.single p.1 1)
          (shuffleAntipode (MonoidAlgebra.single p.2 1))).sum = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hlen hw_ne
      cases hwl : w.toList with
      | nil => exact absurd (FreeMonoid.toListEquiv.injective hwl) hw_ne
      | cons a rest =>
        cases hrest_rev : rest.reverse with
        | nil =>
          have hrest : rest = [] := by
            have := congrArg List.reverse hrest_rev; simpa using this
          subst hrest
          have hw_eq : w = FreeMonoid.of a * 1 := FreeMonoid.ext (by simp [hwl])
          rw [hw_eq, mul_one, ← one_mul (FreeMonoid.of a), hoffmanWordDeconcat_mul_of 1 a]
          simp only [hoffmanWordDeconcat_one, List.map_singleton, List.map_append, List.sum_append,
            List.sum_singleton, one_mul]
          have h1 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
          have hsa := shuffleAntipode_mul_of 1 a
          rw [one_mul, h1, shuffleAntipode_one, mul_one] at hsa
          rw [h1, hoffmanShuffle_one_left, shuffleAntipode_one, hoffmanShuffle_one_right, hsa,
            neg_add_cancel]
        | cons c mid_rev =>
          let m : HoffmanWord := FreeMonoid.ofList mid_rev.reverse
          have hrest : rest = m.toList ++ [c] := by
            have := congrArg List.reverse hrest_rev; simpa [m] using this
          have hw_eq : w = FreeMonoid.of a * m * FreeMonoid.of c :=
            FreeMonoid.ext (by simp [hwl, hrest, FreeMonoid.toList_mul])
          have hlen_n : n = m.toList.length + 2 := by
            rw [← hlen, hwl, hrest, List.length_cons, List.length_append, List.length_singleton]
          have ham_ne : FreeMonoid.of a * m ≠ 1 := fun h1 ↦ by
            have := congrArg FreeMonoid.toList h1; simp at this
          have hmc_ne : m * FreeMonoid.of c ≠ 1 := fun h1 ↦ by
            have := congrArg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
          have iham := ih (m.toList.length + 1) (by omega) (FreeMonoid.of a * m)
            (by simp) ham_ne
          have ihmc := ih (m.toList.length + 1) (by omega) (m * FreeMonoid.of c)
            (by simp [FreeMonoid.toList_mul]) hmc_ne
          rw [hw_eq, hoffmanWordDeconcat_mul_of (FreeMonoid.of a * m) c,
            hoffmanWordDeconcat_of_mul a m, List.map_cons, List.cons_append, List.map_cons,
            List.sum_cons, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, List.map_map, List.map_map]
          have h1 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
          simp only [Function.comp_def, h1, hoffmanShuffle_one_left, shuffleAntipode_one,
            hoffmanShuffle_one_right, shuffleAntipode_mul_of]
          have hrec_m : ∀ L : List (HoffmanWord × HoffmanWord),
              (L.map fun p : HoffmanWord × HoffmanWord ↦
                hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                  (-(MonoidAlgebra.single (FreeMonoid.of c) 1 *
                    shuffleAntipode (MonoidAlgebra.single p.2 1)))).sum =
              MonoidAlgebra.single (FreeMonoid.of a) 1 *
                  (L.map fun p : HoffmanWord × HoffmanWord ↦
                    hoffmanShuffle (MonoidAlgebra.single p.1 1)
                      (-(MonoidAlgebra.single (FreeMonoid.of c) 1 *
                        shuffleAntipode (MonoidAlgebra.single p.2 1)))).sum -
                MonoidAlgebra.single (FreeMonoid.of c) 1 *
                  (L.map fun p : HoffmanWord × HoffmanWord ↦
                    hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                      (shuffleAntipode (MonoidAlgebra.single p.2 1))).sum := by
            intro L
            induction L with
            | nil => simp
            | cons p ps ihp =>
              rw [List.map_cons, List.sum_cons, map_neg, hoffmanShuffle_of_mul_left a c p.1 _, ihp,
                List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_neg, mul_add,
                mul_neg, mul_add, neg_add, sub_eq_add_neg, sub_eq_add_neg, neg_add]
              abel
          rw [hrec_m]
          rw [hoffmanWordDeconcat_of_mul a m, List.map_cons, List.sum_cons, List.map_map, h1,
            hoffmanShuffle_one_left] at iham
          rw [hoffmanWordDeconcat_mul_of m c, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, List.map_map, h1, shuffleAntipode_one,
            hoffmanShuffle_one_right] at ihmc
          simp only [Function.comp_def, shuffleAntipode_mul_of] at iham ihmc
          have hlast_split :
              MonoidAlgebra.single (FreeMonoid.of a * m * FreeMonoid.of c) (1 : ℚ) =
                MonoidAlgebra.single (FreeMonoid.of a) 1 *
                  MonoidAlgebra.single (m * FreeMonoid.of c) 1 := by
            rw [MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
          rw [hlast_split]
          have hc_zero := congrArg (MonoidAlgebra.single (FreeMonoid.of c) (1 : ℚ) * ·) iham
          rw [mul_add, mul_zero] at hc_zero
          have ha_zero := congrArg (MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ) * ·) ihmc
          rw [mul_add, mul_zero] at ha_zero
          calc
            -(MonoidAlgebra.single (FreeMonoid.of c) 1 *
                shuffleAntipode (MonoidAlgebra.single (FreeMonoid.of a * m) 1)) +
              ((MonoidAlgebra.single (FreeMonoid.of a) 1 *
                  ((hoffmanWordDeconcat m).map fun p ↦
                    hoffmanShuffle (MonoidAlgebra.single p.1 1)
                      (-(MonoidAlgebra.single (FreeMonoid.of c) 1 *
                        shuffleAntipode (MonoidAlgebra.single p.2 1)))).sum -
                MonoidAlgebra.single (FreeMonoid.of c) 1 *
                  ((hoffmanWordDeconcat m).map fun p ↦
                    hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                      (shuffleAntipode (MonoidAlgebra.single p.2 1))).sum) +
                MonoidAlgebra.single (FreeMonoid.of a) 1 *
                  MonoidAlgebra.single (m * FreeMonoid.of c) 1)
              = (MonoidAlgebra.single (FreeMonoid.of a) 1 *
                  ((hoffmanWordDeconcat m).map fun p ↦
                    hoffmanShuffle (MonoidAlgebra.single p.1 1)
                      (-(MonoidAlgebra.single (FreeMonoid.of c) 1 *
                        shuffleAntipode (MonoidAlgebra.single p.2 1)))).sum +
                  MonoidAlgebra.single (FreeMonoid.of a) 1 *
                    MonoidAlgebra.single (m * FreeMonoid.of c) 1) -
                (MonoidAlgebra.single (FreeMonoid.of c) 1 *
                    shuffleAntipode (MonoidAlgebra.single (FreeMonoid.of a * m) 1) +
                  MonoidAlgebra.single (FreeMonoid.of c) 1 *
                    ((hoffmanWordDeconcat m).map fun p ↦
                      hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                        (shuffleAntipode (MonoidAlgebra.single p.2 1))).sum) := by abel
            _ = 0 - 0 := by rw [ha_zero, hc_zero]
            _ = 0 := sub_zero 0
  exact hstrong h.toList.length h rfl hh

private noncomputable def hoffmanDerivY : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦
    match w.toList with
    | .y :: rest => MonoidAlgebra.single (FreeMonoid.ofList rest) 1
    | _ => 0

private lemma hoffmanDerivY_one : hoffmanDerivY 1 = 0 := by
  change hoffmanDerivY (MonoidAlgebra.single 1 1) = 0; simp [hoffmanDerivY]

private lemma hoffmanDerivY_of_mul (a : HoffmanLetter) (w : HoffmanWord) :
    hoffmanDerivY (MonoidAlgebra.single (FreeMonoid.of a * w) 1) =
      if a = .y then MonoidAlgebra.single w 1 else 0 := by
  rw [hoffmanDerivY, hoffmanLinearLift_single, one_smul, FreeMonoid.toList_of_mul]
  cases a <;> simp

private lemma hoffmanDerivY_of_mul_alg (a : HoffmanLetter) (f : HoffmanAlgebra) :
    hoffmanDerivY (MonoidAlgebra.single (FreeMonoid.of a) 1 * f) =
      if a = .y then f else 0 := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, Finset.mul_sum, map_sum]
  cases a with
  | x =>
    rw [ite_eq_right HoffmanLetter.noConfusion]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, one_mul,
      show MonoidAlgebra.single (FreeMonoid.of .x * w) (f.coeff w) =
        f.coeff w • MonoidAlgebra.single (FreeMonoid.of .x * w) 1 by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      map_smul, hoffmanDerivY_of_mul, ite_eq_right HoffmanLetter.noConfusion, smul_zero]
  | y =>
    rw [ite_eq_left rfl]
    conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, one_mul,
      show MonoidAlgebra.single (FreeMonoid.of .y * w) (f.coeff w) =
        f.coeff w • MonoidAlgebra.single (FreeMonoid.of .y * w) 1 by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      map_smul, hoffmanDerivY_of_mul, ite_eq_left rfl, MonoidAlgebra.smul_single, smul_eq_mul,
      mul_one]

private lemma hoffmanDerivY_shuffle (f g : HoffmanAlgebra) :
    hoffmanDerivY (hoffmanShuffle f g) =
      hoffmanShuffle (hoffmanDerivY f) g + hoffmanShuffle f (hoffmanDerivY g) := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hsu : MonoidAlgebra.single u (f.coeff u) = f.coeff u • MonoidAlgebra.single u 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hsv : MonoidAlgebra.single v (g.coeff v) = g.coeff v • MonoidAlgebra.single v 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsu, hsv]
  simp only [map_smul, LinearMap.smul_apply, ← smul_add]
  congr 1; congr 1
  cases u using FreeMonoid.inductionOn' with
  | one =>
    have h1 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
    rw [h1, hoffmanShuffle_one_left, hoffmanDerivY_one, LinearMap.map_zero₂, zero_add,
      hoffmanShuffle_one_left]
  | of_mul a u' =>
    cases v using FreeMonoid.inductionOn' with
    | one =>
      have h1 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
      rw [h1, hoffmanShuffle_one_right, hoffmanDerivY_one, map_zero, add_zero,
        hoffmanShuffle_one_right]
    | of_mul b v' =>
      rw [hoffmanShuffle_of_mul_single, map_add, hoffmanDerivY_of_mul_alg,
        hoffmanDerivY_of_mul_alg, hoffmanDerivY_of_mul, hoffmanDerivY_of_mul]
      cases a <;> cases b <;> simp

private lemma hoffmanSignedRev_single_ne_one {w : HoffmanWord} (hw : w ≠ 1) :
    hoffmanSignedRev (MonoidAlgebra.single w 1) =
      -(hoffmanY * shuffleAntipode (hoffmanDerivY (MonoidAlgebra.single w 1))) := by
  cases w using FreeMonoid.inductionOn' with
  | one => exact absurd rfl hw
  | of_mul a w' =>
    rw [hoffmanDerivY_of_mul]
    cases a with
    | x =>
      rw [ite_eq_right HoffmanLetter.noConfusion, map_zero, mul_zero, neg_zero,
        hoffmanSignedRev_single, ite_eq_right (not_isHoffmanOneWord_x_mul w')]
    | y =>
      rw [ite_eq_left rfl, hoffmanSignedRev_single, ite_eq_left (isHoffmanOneWord_y_mul w'),
        hoffmanOneWordRev_y_mul, shuffleAntipode_single, one_mul, hoffmanY_def, mul_smul_comm,
        MonoidAlgebra.single_mul_single, one_mul, FreeMonoid.toList_of_mul, List.length_cons,
        pow_succ, mul_neg, mul_one, ← neg_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        mul_one]

private lemma hoffmanSignedRev_shuffle_ne_one {p q : HoffmanWord} (hp : p ≠ 1) :
    hoffmanSignedRev (hoffmanShuffle (MonoidAlgebra.single p 1) (MonoidAlgebra.single q 1)) =
      -(hoffmanY * hoffmanShuffle (shuffleAntipode (hoffmanDerivY (MonoidAlgebra.single p 1)))
          (shuffleAntipode (MonoidAlgebra.single q 1))) -
        hoffmanY * hoffmanShuffle (shuffleAntipode (MonoidAlgebra.single p 1))
          (shuffleAntipode (hoffmanDerivY (MonoidAlgebra.single q 1))) := by
  have hmem_ne : ∀ w ∈ wordShuffle p q, w ≠ 1 := fun w hw h1 ↦ by
    rcases List.mem_map.mp hw with ⟨l, hl, hfl⟩
    have hlen := mem_listShuffle_length hl
    have hp_pos : 0 < p.toList.length :=
      List.length_pos_iff.mpr fun h0 ↦ hp (FreeMonoid.toListEquiv.injective h0)
    have hwl : w.toList.length = l.length := by rw [← hfl, FreeMonoid.toList_ofList]
    rw [h1] at hwl; simp at hwl; omega
  have hsum_rev : ∀ L : List HoffmanWord, (∀ w ∈ L, w ≠ 1) →
      hoffmanSignedRev ((L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) =
        -(hoffmanY * shuffleAntipode
          (hoffmanDerivY ((L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum))) := by
    intro L hL
    induction L with
    | nil => simp
    | cons w ws ih =>
      rw [List.map_cons, List.sum_cons, map_add,
        hoffmanSignedRev_single_ne_one (hL w List.mem_cons_self),
        ih (fun z hz ↦ hL z (List.mem_cons_of_mem w hz)), map_add, map_add, mul_add, neg_add]
  have hsh_eq : ((wordShuffle p q).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum =
      hoffmanShuffle (MonoidAlgebra.single p 1) (MonoidAlgebra.single q 1) := by
    rw [hoffmanShuffle_single, mul_one, one_smul]
  rw [← hsh_eq, hsum_rev _ hmem_ne, hsh_eq, hoffmanDerivY_shuffle, map_add,
    shuffleAntipode_shuffle, shuffleAntipode_shuffle, mul_add, neg_add, sub_eq_add_neg]

private lemma deconcat_shuffle_mul_y_antipode {h : HoffmanWord} (hh : h ≠ 1)
    (w₀ : HoffmanAlgebra) :
    ((hoffmanWordDeconcat h).map fun p ↦
      hoffmanShuffle (MonoidAlgebra.single p.1 1)
        (hoffmanY * hoffmanShuffle w₀ (shuffleAntipode (MonoidAlgebra.single p.2 1)))).sum =
      MonoidAlgebra.single h 1 * (hoffmanY * w₀) := by
  induction h using FreeMonoid.inductionOn' with
  | one => exact absurd rfl hh
  | of_mul a h' ih =>
    have hant := antipode_deconcat_eq_zero hh
    rw [hoffmanWordDeconcat_of_mul, List.map_cons, List.sum_cons, List.map_map] at hant ⊢
    have h1 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
    simp only [Function.comp_def, h1, hoffmanShuffle_one_left] at hant ⊢
    have hy_single : hoffmanY = MonoidAlgebra.single (FreeMonoid.of .y) 1 := hoffmanY_def
    have hexp_tail : ∀ L : List (HoffmanWord × HoffmanWord),
        (L.map fun p : HoffmanWord × HoffmanWord ↦
          hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
            (hoffmanY * hoffmanShuffle w₀ (shuffleAntipode (MonoidAlgebra.single p.2 1)))).sum =
        MonoidAlgebra.single (FreeMonoid.of a) 1 *
            (L.map fun p : HoffmanWord × HoffmanWord ↦
              hoffmanShuffle (MonoidAlgebra.single p.1 1)
                (hoffmanY * hoffmanShuffle w₀
                  (shuffleAntipode (MonoidAlgebra.single p.2 1)))).sum +
          hoffmanY * hoffmanShuffle w₀
            ((L.map fun p : HoffmanWord × HoffmanWord ↦
              hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                (shuffleAntipode (MonoidAlgebra.single p.2 1))).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons p ps ihp =>
        have hcomm_p :
            hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                (hoffmanShuffle w₀ (shuffleAntipode (MonoidAlgebra.single p.2 1))) =
              hoffmanShuffle w₀
                (hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                  (shuffleAntipode (MonoidAlgebra.single p.2 1))) := by
          rw [← hoffmanShuffle_assoc, hoffmanShuffle_comm _ w₀, hoffmanShuffle_assoc]
        rw [List.map_cons, List.sum_cons, hy_single,
          hoffmanShuffle_of_mul_left a .y p.1 _, ← hy_single, hcomm_p, ihp, List.map_cons,
          List.sum_cons, List.map_cons, List.sum_cons, mul_add, map_add, mul_add]
        abel
    rw [hexp_tail]
    have hcomb_y :
        hoffmanY * hoffmanShuffle w₀
            (shuffleAntipode (MonoidAlgebra.single (FreeMonoid.of a * h') 1)) +
          hoffmanY * hoffmanShuffle w₀
            ((hoffmanWordDeconcat h').map fun p ↦
              hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                (shuffleAntipode (MonoidAlgebra.single p.2 1))).sum = 0 := by
      rw [← mul_add, ← map_add, hant, map_zero, mul_zero]
    rcases eq_or_ne h' 1 with rfl | hh'
    · rw [hoffmanWordDeconcat_one, List.map_singleton, List.sum_singleton, h1,
        hoffmanShuffle_one_left, shuffleAntipode_one, hoffmanShuffle_one_right, mul_one]
      have hcomb1 := hcomb_y
      rw [mul_one, hoffmanWordDeconcat_one] at hcomb1
      calc
        hoffmanY * hoffmanShuffle w₀
            (shuffleAntipode (MonoidAlgebra.single (FreeMonoid.of a) 1)) +
          (MonoidAlgebra.single (FreeMonoid.of a) 1 * (hoffmanY * w₀) +
            hoffmanY * hoffmanShuffle w₀
              (([(1, 1)].map fun p : HoffmanWord × HoffmanWord ↦
                hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                  (shuffleAntipode (MonoidAlgebra.single p.2 1)))).sum)
          = MonoidAlgebra.single (FreeMonoid.of a) 1 * (hoffmanY * w₀) +
            (hoffmanY * hoffmanShuffle w₀
                (shuffleAntipode (MonoidAlgebra.single (FreeMonoid.of a) 1)) +
              hoffmanY * hoffmanShuffle w₀
                (([(1, 1)].map fun p : HoffmanWord × HoffmanWord ↦
                  hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                    (shuffleAntipode (MonoidAlgebra.single p.2 1)))).sum) := by abel
        _ = MonoidAlgebra.single (FreeMonoid.of a) 1 * (hoffmanY * w₀) := by
              rw [hcomb1, add_zero]
    · rw [ih hh', ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
      calc
        hoffmanY * hoffmanShuffle w₀
            (shuffleAntipode (MonoidAlgebra.single (FreeMonoid.of a * h') 1)) +
          (MonoidAlgebra.single (FreeMonoid.of a * h') 1 * (hoffmanY * w₀) +
            hoffmanY * hoffmanShuffle w₀
              ((hoffmanWordDeconcat h').map fun p ↦
                hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                  (shuffleAntipode (MonoidAlgebra.single p.2 1))).sum)
          = MonoidAlgebra.single (FreeMonoid.of a * h') 1 * (hoffmanY * w₀) +
            (hoffmanY * hoffmanShuffle w₀
                (shuffleAntipode (MonoidAlgebra.single (FreeMonoid.of a * h') 1)) +
              hoffmanY * hoffmanShuffle w₀
                ((hoffmanWordDeconcat h').map fun p ↦
                  hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * p.1) 1)
                    (shuffleAntipode (MonoidAlgebra.single p.2 1))).sum) := by abel
        _ = MonoidAlgebra.single (FreeMonoid.of a * h') 1 * (hoffmanY * w₀) := by
              rw [hcomb_y, add_zero]

private def wordSplitPair (p q : List HoffmanLetter × List HoffmanLetter) :
    List (List HoffmanLetter × List HoffmanLetter) :=
  (listShuffle p.1 q.1).flatMap fun x ↦ (listShuffle p.2 q.2).map fun y ↦ (x, y)

private lemma wordSplitPair_cons_cons (a b : HoffmanLetter)
    (p₁ p₂ q₁ q₂ : List HoffmanLetter) :
    (wordSplitPair (a :: p₁, p₂) (b :: q₁, q₂) :
        Multiset (List HoffmanLetter × List HoffmanLetter)) =
      (((wordSplitPair (p₁, p₂) (b :: q₁, q₂)).map fun r ↦ (a :: r.1, r.2)) : Multiset _) +
      (((wordSplitPair (a :: p₁, p₂) (q₁, q₂)).map fun r ↦ (b :: r.1, r.2)) : Multiset _) := by
  simp only [wordSplitPair, listShuffle_cons_cons, List.flatMap_append, ← Multiset.coe_add]
  have hmap (c : HoffmanLetter) (L L₂ : List (List HoffmanLetter)) :
      ((L.map (c :: ·)).flatMap fun x ↦ L₂.map fun y ↦ (x, y)) =
        (L.flatMap fun x ↦ L₂.map fun y ↦ (x, y)).map fun r ↦ (c :: r.1, r.2) := by
    induction L with
    | nil => simp
    | cons x xs ih => simp [List.map_append, List.map_map, Function.comp_def, ih]
  rw [hmap a, hmap b]

private def listShuffleSplit (u v : List HoffmanLetter) :
    List (List HoffmanLetter × List HoffmanLetter) :=
  (listDeconcat u).flatMap fun p ↦ (listDeconcat v).flatMap (wordSplitPair p)

private lemma map_flatMap_comm {α β γ : Type*} (L : List α) (f : α → List β) (g : β → γ) :
    (L.flatMap f).map g = L.flatMap fun x ↦ (f x).map g := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, ih]

private lemma multiset_flatMap_add {α β : Type*} (L : List α) (f g : α → List β) :
    ((L.flatMap fun x ↦ f x ++ g x : List β) : Multiset β) =
      (L.flatMap f : Multiset β) + (L.flatMap g : Multiset β) := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, ← Multiset.coe_add]; rw [ih]; abel

private lemma listDeconcat_shuffle_perm (u v : List HoffmanLetter) :
    List.Perm ((listShuffle u v).flatMap listDeconcat) (listShuffleSplit u v) := by
  rw [← Multiset.coe_eq_coe]
  induction u generalizing v with
  | nil =>
    have hnil : listShuffleSplit [] v = listDeconcat v := by
      simp only [listShuffleSplit, listDeconcat_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      induction (listDeconcat v) with
      | nil => rfl
      | cons q qs ih =>
        have hsp : wordSplitPair ([], []) q = [q] := by
          simp only [wordSplitPair, listShuffle_nil_left, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.map_singleton, Prod.mk.eta]
        rw [List.flatMap_cons, hsp, List.singleton_append, ih]
    rw [listShuffle_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil]
  | cons a u ihu =>
    induction v with
    | nil =>
      have hnil : listShuffleSplit (a :: u) [] = listDeconcat (a :: u) := by
        dsimp only [listShuffleSplit]
        rw [listDeconcat_nil]
        induction (listDeconcat (a :: u)) with
        | nil => rfl
        | cons p ps ih =>
          have hsp : wordSplitPair p ([], []) = [p] := by
            simp only [wordSplitPair, listShuffle_nil_right, List.flatMap_singleton,
              List.map_singleton, Prod.mk.eta]
          rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hsp,
            List.singleton_append, ih]
      rw [listShuffle_nil_right, List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil]
    | cons b v ihv =>
      let L₁ := (listDeconcat u).map fun p ↦ (a :: p.1, p.2)
      let L₂ := (listDeconcat v).map fun q ↦ (b :: q.1, q.2)
      have hgrid :
          (listShuffleSplit (a :: u) (b :: v) :
              Multiset (List HoffmanLetter × List HoffmanLetter)) =
            (wordSplitPair ([], a :: u) ([], b :: v) : Multiset _) +
            (L₂.flatMap (wordSplitPair ([], a :: u)) : Multiset _) +
            (L₁.flatMap (fun p ↦ wordSplitPair p ([], b :: v)) : Multiset _) +
            (L₁.flatMap (fun p ↦ L₂.flatMap (wordSplitPair p)) : Multiset _) := by
        dsimp only [listShuffleSplit]
        rw [listDeconcat_cons a u, List.flatMap_cons, listDeconcat_cons b v, List.flatMap_cons,
          ← Multiset.coe_add, ← Multiset.coe_add]
        have hsp := multiset_flatMap_add L₁ (fun p ↦ wordSplitPair p ([], b :: v))
          (fun p ↦ L₂.flatMap (wordSplitPair p))
        simp only [List.flatMap_cons]; rw [hsp]; abel
      have h00 :
          (wordSplitPair ([], a :: u) ([], b :: v) :
              Multiset (List HoffmanLetter × List HoffmanLetter)) =
            (((listShuffle u (b :: v)).map fun w ↦ (([] : List HoffmanLetter), a :: w)) :
              Multiset _) +
            (((listShuffle (a :: u) v).map fun w ↦ (([] : List HoffmanLetter), b :: w)) :
              Multiset _) := by
        simp only [wordSplitPair, listShuffle_nil_left, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, listShuffle_cons_cons, List.map_append, List.map_map, Function.comp_def,
          ← Multiset.coe_add]
      have hrow0 :
          L₂.flatMap (wordSplitPair ([], a :: u)) =
            ((listDeconcat v).flatMap (wordSplitPair ([], a :: u))).map
              fun r ↦ (b :: r.1, r.2) := by
        dsimp only [L₂]; rw [List.flatMap_map, map_flatMap_comm]
        congr 1; funext q; simp [wordSplitPair, List.map_map, Function.comp_def]
      have hcol0 :
          L₁.flatMap (fun p ↦ wordSplitPair p ([], b :: v)) =
            ((listDeconcat u).flatMap fun p ↦ wordSplitPair p ([], b :: v)).map
              fun r ↦ (a :: r.1, r.2) := by
        dsimp only [L₁]; rw [List.flatMap_map, map_flatMap_comm]
        congr 1; funext p; simp [wordSplitPair, List.map_map, Function.comp_def]
      have hinner_v (p : List HoffmanLetter × List HoffmanLetter) :
          (L₂.flatMap (wordSplitPair (a :: p.1, p.2)) :
              Multiset (List HoffmanLetter × List HoffmanLetter)) =
            (((L₂.flatMap (wordSplitPair p)).map fun r ↦ (a :: r.1, r.2)) : Multiset _) +
            ((((listDeconcat v).flatMap (wordSplitPair (a :: p.1, p.2))).map
              fun r ↦ (b :: r.1, r.2)) : Multiset _) := by
        dsimp only [L₂]
        induction (listDeconcat v) with
        | nil => simp
        | cons q qs ihq =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append, ← Multiset.coe_add]
          rw [ihq, wordSplitPair_cons_cons]; abel
      have hinner :
          (L₁.flatMap (fun p ↦ L₂.flatMap (wordSplitPair p)) :
              Multiset (List HoffmanLetter × List HoffmanLetter)) =
            ((((listDeconcat u).flatMap fun p ↦ L₂.flatMap (wordSplitPair p)).map
              fun r ↦ (a :: r.1, r.2)) : Multiset _) +
            (((L₁.flatMap fun p ↦ (listDeconcat v).flatMap (wordSplitPair p)).map
              fun r ↦ (b :: r.1, r.2)) : Multiset _) := by
        dsimp only [L₁]
        induction (listDeconcat u) with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append, ← Multiset.coe_add]
          rw [ih, hinner_v p]; abel
      have hs1 :
          (((listShuffleSplit u (b :: v)).map fun r ↦ (a :: r.1, r.2)) :
              Multiset (List HoffmanLetter × List HoffmanLetter)) =
            ((((listDeconcat u).flatMap fun p ↦ wordSplitPair p ([], b :: v)).map
              fun r ↦ (a :: r.1, r.2)) : Multiset _) +
            ((((listDeconcat u).flatMap fun p ↦ L₂.flatMap (wordSplitPair p)).map
              fun r ↦ (a :: r.1, r.2)) : Multiset _) := by
        dsimp only [listShuffleSplit, L₂]
        rw [listDeconcat_cons b v, map_flatMap_comm, map_flatMap_comm, map_flatMap_comm,
          ← multiset_flatMap_add]
        congr 1; congr 1; funext p; simp [List.flatMap_cons, List.map_append]
      have hs2 :
          (((listShuffleSplit (a :: u) v).map fun r ↦ (b :: r.1, r.2)) :
              Multiset (List HoffmanLetter × List HoffmanLetter)) =
            ((((listDeconcat v).flatMap (wordSplitPair ([], a :: u))).map
              fun r ↦ (b :: r.1, r.2)) : Multiset _) +
            (((L₁.flatMap fun p ↦ (listDeconcat v).flatMap (wordSplitPair p)).map
              fun r ↦ (b :: r.1, r.2)) : Multiset _) := by
        dsimp only [listShuffleSplit, L₁]
        rw [listDeconcat_cons a u, List.flatMap_cons, List.map_append, ← Multiset.coe_add]
      have hmap_deconcat (c : HoffmanLetter) (L : List (List HoffmanLetter)) :
          (((L.map (c :: ·)).flatMap listDeconcat) :
              Multiset (List HoffmanLetter × List HoffmanLetter)) =
            ((L.map fun w ↦ (([] : List HoffmanLetter), c :: w)) : Multiset _) +
              (((L.flatMap listDeconcat).map fun p ↦ (c :: p.1, p.2)) : Multiset _) := by
        induction L with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.flatMap_cons, listDeconcat_cons, List.cons_append,
            List.map_append, ← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.singleton_add]
          rw [ih]; abel
      let fa : List HoffmanLetter × List HoffmanLetter → List HoffmanLetter × List HoffmanLetter :=
        fun p ↦ (a :: p.1, p.2)
      let fb : List HoffmanLetter × List HoffmanLetter → List HoffmanLetter × List HoffmanLetter :=
        fun p ↦ (b :: p.1, p.2)
      have hm1 : (((listShuffle u (b :: v)).flatMap listDeconcat).map fa :
          Multiset (List HoffmanLetter × List HoffmanLetter)) =
          ((listShuffleSplit u (b :: v)).map fa :
            Multiset (List HoffmanLetter × List HoffmanLetter)) :=
        Multiset.coe_eq_coe.mpr ((Multiset.coe_eq_coe.mp (ihu (b :: v))).map fa)
      have hm2 : (((listShuffle (a :: u) v).flatMap listDeconcat).map fb :
          Multiset (List HoffmanLetter × List HoffmanLetter)) =
          ((listShuffleSplit (a :: u) v).map fb :
            Multiset (List HoffmanLetter × List HoffmanLetter)) :=
        Multiset.coe_eq_coe.mpr ((Multiset.coe_eq_coe.mp ihv).map fb)
      rw [listShuffle_cons_cons, List.flatMap_append, ← Multiset.coe_add, hmap_deconcat a _,
        hmap_deconcat b _, hm1, hm2, hgrid, h00, hrow0, hcol0, hinner, hs1, hs2]
      abel

private lemma hoffmanSymmetricShuffleMap_wordShuffle_sum (u v : HoffmanWord) :
    hoffmanSymmetricShuffleMap (hoffmanShuffle (MonoidAlgebra.single u 1)
        (MonoidAlgebra.single v 1)) =
      ((hoffmanWordDeconcat u).map fun p ↦
        ((hoffmanWordDeconcat v).map fun q ↦
          hoffmanShuffle
            (hoffmanShuffle (MonoidAlgebra.single p.1 1) (MonoidAlgebra.single q.1 1))
            (hoffmanSignedRev
              (hoffmanShuffle (MonoidAlgebra.single p.2 1)
                (MonoidAlgebra.single q.2 1)))).sum).sum := by
  let evalPair : List HoffmanLetter × List HoffmanLetter → HoffmanAlgebra := fun r ↦
    hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.ofList r.1) 1)
      (hoffmanSignedRev (MonoidAlgebra.single (FreeMonoid.ofList r.2) 1))
  have hlhs :
      hoffmanSymmetricShuffleMap (hoffmanShuffle (MonoidAlgebra.single u 1)
          (MonoidAlgebra.single v 1)) =
        (((listShuffle u.toList v.toList).flatMap listDeconcat).map evalPair).sum := by
    rw [hoffmanShuffle_single, mul_one, one_smul, map_list_sum, wordShuffle_def, List.map_map,
      List.map_map]
    have haux : ∀ L : List (List HoffmanLetter),
        (L.map ((hoffmanSymmetricShuffleMap ∘ fun w ↦ MonoidAlgebra.single w (1 : ℚ)) ∘
            FreeMonoid.ofList)).sum =
          ((L.flatMap listDeconcat).map evalPair).sum := by
      intro L
      induction L with
      | nil => simp
      | cons l ls ih =>
        rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
        congr 1
        simp only [Function.comp_apply, hoffmanSymmetricShuffleMap_single, one_smul,
          hoffmanWordDeconcat_eq_listDeconcat, List.map_map]
        rfl
    exact haux (listShuffle u.toList v.toList)
  have hperm := ((listDeconcat_shuffle_perm u.toList v.toList).map evalPair).sum_eq
  rw [hlhs, hperm]
  have hpair_eq : ∀ p q : List HoffmanLetter × List HoffmanLetter,
      ((wordSplitPair p q).map evalPair).sum =
        hoffmanShuffle
          (hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.ofList p.1) 1)
            (MonoidAlgebra.single (FreeMonoid.ofList q.1) 1))
          (hoffmanSignedRev
            (hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.ofList p.2) 1)
              (MonoidAlgebra.single (FreeMonoid.ofList q.2) 1))) := fun p q ↦ by
    have hbilin : ∀ L₁ L₂ : List (List HoffmanLetter),
        ((L₁.flatMap fun x ↦ L₂.map fun y ↦ (x, y)).map evalPair).sum =
          hoffmanShuffle
            ((L₁.map fun x ↦ MonoidAlgebra.single (FreeMonoid.ofList x) (1 : ℚ)).sum)
            (hoffmanSignedRev
              ((L₂.map fun y ↦ MonoidAlgebra.single (FreeMonoid.ofList y) (1 : ℚ)).sum)) := by
      intro L₁ L₂
      induction L₁ with
      | nil => simp
      | cons x xs ihx =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ihx, List.map_cons,
          List.sum_cons, LinearMap.map_add₂]
        congr 1; rw [List.map_map]; clear ihx
        induction L₂ with
        | nil => simp
        | cons y ys ihy =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, map_add, ihy]
          rfl
    dsimp only [wordSplitPair]
    rw [hbilin, hoffmanShuffle_single, hoffmanShuffle_single, mul_one, one_smul, one_smul,
      wordShuffle_def, wordShuffle_def, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
      FreeMonoid.toList_ofList, FreeMonoid.toList_ofList, List.map_map, List.map_map]
    rfl
  dsimp only [listShuffleSplit]
  rw [hoffmanWordDeconcat_eq_listDeconcat u, hoffmanWordDeconcat_eq_listDeconcat v]
  have houter : ∀ Lu Lv : List (List HoffmanLetter × List HoffmanLetter),
      ((Lu.flatMap fun p ↦ Lv.flatMap (wordSplitPair p)).map evalPair).sum =
        ((Lu.map fun p ↦ (FreeMonoid.ofList p.1, FreeMonoid.ofList p.2)).map fun p ↦
          ((Lv.map fun q ↦ (FreeMonoid.ofList q.1, FreeMonoid.ofList q.2)).map fun q ↦
            hoffmanShuffle
              (hoffmanShuffle (MonoidAlgebra.single p.1 1) (MonoidAlgebra.single q.1 1))
              (hoffmanSignedRev
                (hoffmanShuffle (MonoidAlgebra.single p.2 1)
                  (MonoidAlgebra.single q.2 1)))).sum).sum := by
    intro Lu Lv
    induction Lu with
    | nil => simp
    | cons p ps ihp =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ihp, List.map_cons, List.map_cons,
        List.sum_cons]
      congr 1; clear ihp
      induction Lv with
      | nil => simp
      | cons q qs ihq =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ihq, List.map_cons,
          List.map_cons, List.sum_cons, hpair_eq]
  exact houter _ _

/-- On $\mathfrak{H}^1$-words, any binary sum over `hoffmanWordDeconcat` whose right factor
vanishes outside $\mathfrak{H}^1$-words reduces to the `ks.length + 1` positive-index splits. -/
lemma hoffmanWordDeconcat_sum_of_isHoffmanOneWord_right {M : Type*} [AddCommMonoid M]
    (ks : List ℕ+) (G : HoffmanWord → HoffmanWord → M)
    (hG : ∀ p₁ p₂, ¬ IsHoffmanOneWord p₂ → G p₁ p₂ = 0) :
    ((hoffmanWordDeconcat (hoffmanPosIndexEquiv ks).1).map fun p ↦ G p.1 p.2).sum =
      ∑ j ∈ Finset.range (ks.length + 1),
        G (hoffmanPosIndexEquiv (ks.take j)).1 (hoffmanPosIndexEquiv (ks.drop j)).1 := by
  induction ks generalizing G with
  | nil => simp [hoffmanWordDeconcat_one]
  | cons a ks ih =>
    have hword_cons : (hoffmanPosIndexEquiv (a :: ks)).1 =
        FreeMonoid.of HoffmanLetter.y *
          (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1) * (hoffmanPosIndexEquiv ks).1) := by
      simp [hoffmanPosIndexEquiv_apply, hoffmanWordOfIndex_cons, mul_assoc]
    have hx_rep : (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList =
        List.replicate (a.val - 1) .x := by
      induction (a.val - 1) with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ihm, List.replicate_succ]; rfl
    rw [hword_cons, hoffmanWordDeconcat_of_mul HoffmanLetter.y _, List.map_cons, List.sum_cons,
      List.map_map, hoffmanWordDeconcat_mul, List.map_append, List.sum_append, List.map_map,
      List.map_map]
    have hkill_x :
        (((List.range (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList.length).map fun i ↦
          G (FreeMonoid.of HoffmanLetter.y *
              FreeMonoid.ofList ((FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList.take i))
            (FreeMonoid.ofList ((FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList.drop i) *
              (hoffmanPosIndexEquiv ks).1)).sum) = 0 := by
      rw [hx_rep, List.length_replicate]
      refine List.sum_eq_zero fun z hz ↦ ?_
      rcases List.mem_map.mp hz with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      refine hG _ _ ?_
      rw [List.drop_replicate]
      obtain ⟨d, hd⟩ : ∃ d, a.val - 1 - i = d + 1 := ⟨a.val - 1 - i - 1, by omega⟩
      rw [hd, List.replicate_succ, FreeMonoid.ofList_cons, mul_assoc]
      exact not_isHoffmanOneWord_x_mul _
    simp only [Function.comp_def]
    rw [hkill_x, zero_add]
    let G' : HoffmanWord → HoffmanWord → M := fun p₁ p₂ ↦
      G (FreeMonoid.of HoffmanLetter.y * (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1) * p₁)) p₂
    change G 1
        (FreeMonoid.of HoffmanLetter.y *
          (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1) * (hoffmanPosIndexEquiv ks).1)) +
      ((hoffmanWordDeconcat (hoffmanPosIndexEquiv ks).1).map fun p ↦ G' p.1 p.2).sum = _
    rw [ih G' (fun p₁ p₂ h ↦ hG _ _ h), List.length_cons,
      Finset.sum_range_succ' (fun j ↦
        G (hoffmanPosIndexEquiv (List.take j (a :: ks))).1
          (hoffmanPosIndexEquiv (List.drop j (a :: ks))).1) (ks.length + 1),
      List.take_zero, List.drop_zero, ← hword_cons, add_comm]
    refine congrArg (· + G 1 (hoffmanPosIndexEquiv (a :: ks)).1) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [G', List.take_succ_cons, List.drop_succ_cons, hoffmanPosIndexEquiv_apply,
      List.map_cons, hoffmanWordOfIndex_cons, mul_assoc]

private lemma drop_ne_one_of_lt_length {w : HoffmanWord} {i : ℕ} (hi : i < w.toList.length) :
    FreeMonoid.ofList (w.toList.drop i) ≠ 1 := fun h1 ↦ by
  have := congrArg (fun z : HoffmanWord ↦ z.toList.length) h1
  simp only [List.length_drop, FreeMonoid.toList_one, List.length_nil] at this
  omega

private lemma isHoffmanOneWord_drop_mul_iff {u v : HoffmanWord}
    {i : ℕ} (hi : i < u.toList.length) :
    IsHoffmanOneWord (FreeMonoid.ofList (u.toList.drop i) * v) ↔
      IsHoffmanOneWord (FreeMonoid.ofList (u.toList.drop i)) := by
  have hne : u.toList.drop i ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  cases hdl : u.toList.drop i with
  | nil => exact absurd hdl hne
  | cons c cs =>
    cases c <;>
      simp only [FreeMonoid.ofList_cons, mul_assoc, not_isHoffmanOneWord_x_mul,
        isHoffmanOneWord_y_mul]

private lemma hoffmanSignedRev_posIndex_single_aux (ks : List ℕ+) :
    hoffmanSignedRev (MonoidAlgebra.single (hoffmanPosIndexEquiv ks).1 1) =
      ((-1 : ℚ) ^ (ks.map PNat.val).sum) •
        MonoidAlgebra.single (hoffmanPosIndexEquiv ks.reverse).1 1 := by
  have hlen_ks : (hoffmanWordOfIndex (ks.map PNat.val)).toList.length =
      (ks.map PNat.val).sum := by
    induction ks with
    | nil => rfl
    | cons a as iha =>
      have hx_l : (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList.length =
          a.val - 1 := by
        induction (a.val - 1) with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
            List.length_singleton, ihm]; omega
      rw [List.map_cons, hoffmanWordOfIndex_cons, FreeMonoid.toList_mul,
        FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_append,
        List.length_singleton, hx_l, iha, List.sum_cons]
      have := a.pos; omega
  rw [hoffmanSignedRev_single, ite_eq_left (hoffmanPosIndexEquiv ks).2, one_mul,
    hoffmanPosIndexEquiv_apply, hoffmanOneWordRev_wordOfIndex, ← List.map_reverse,
    ← hoffmanPosIndexEquiv_apply, hlen_ks, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **Main Hopf-algebraic symmetry of $\Psi$**: for all $f \in \mathfrak{H}$ and
$g \in \mathfrak{H}^1$,
$$\Psi(f \mathbin{\mathrm{sh}} g) = \Psi\bigl(f\,\rho(g)\bigr) \quad \text{in } \mathfrak{H}.$$ -/
theorem hoffmanSymmetricShuffleMap_shuffle (f : HoffmanAlgebra) {g : HoffmanAlgebra}
    (hg : g ∈ HoffmanOne) :
    hoffmanSymmetricShuffleMap (hoffmanShuffle f g) =
      hoffmanSymmetricShuffleMap (f * hoffmanSignedRev g) := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hv1 := mem_hoffmanOne_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  have hsu : MonoidAlgebra.single u (f.coeff u) = f.coeff u • MonoidAlgebra.single u 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hsv : MonoidAlgebra.single v (g.coeff v) = g.coeff v • MonoidAlgebra.single v 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hsingle_eq :
      hoffmanSymmetricShuffleMap
          (hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) =
        hoffmanSymmetricShuffleMap
          (MonoidAlgebra.single u 1 * hoffmanSignedRev (MonoidAlgebra.single v 1)) := by
    rcases eq_or_ne v 1 with rfl | hv_ne
    · have h1 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
      rw [h1, hoffmanShuffle_one_right, hoffmanSignedRev_one, mul_one]
    · rcases eq_or_ne u 1 with rfl | hu_ne
      · have h1 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
        rw [h1, hoffmanShuffle_one_left, one_mul]
        let kv := hoffmanPosIndexEquiv.symm ⟨v, hv1⟩
        have hkv : (hoffmanPosIndexEquiv kv).1 = v :=
          congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨v, hv1⟩)
        rw [← hkv, hoffmanSignedRev_posIndex_single_aux, map_smul,
          hoffmanSymmetricShuffleMap_single, hoffmanSymmetricShuffleMap_single, one_smul, one_smul,
          hoffmanWordDeconcat_sum_of_isHoffmanOneWord_right kv
            (fun p₁ p₂ ↦ hoffmanShuffle (MonoidAlgebra.single p₁ 1)
              (hoffmanSignedRev (MonoidAlgebra.single p₂ 1)))
            (fun p₁ p₂ hp₂ ↦ by rw [hoffmanSignedRev_single, ite_eq_right hp₂, map_zero]),
          hoffmanWordDeconcat_sum_of_isHoffmanOneWord_right kv.reverse
            (fun p₁ p₂ ↦ hoffmanShuffle (MonoidAlgebra.single p₁ 1)
              (hoffmanSignedRev (MonoidAlgebra.single p₂ 1)))
            (fun p₁ p₂ hp₂ ↦ by rw [hoffmanSignedRev_single, ite_eq_right hp₂, map_zero]),
          Finset.smul_sum, List.length_reverse, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ kv.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show kv.length + 1 - 1 - j = kv.length - j by omega, List.take_reverse,
          List.drop_reverse, hoffmanSignedRev_posIndex_single_aux,
          hoffmanSignedRev_posIndex_single_aux, List.reverse_reverse, map_smul, map_smul,
          smul_smul, hoffmanShuffle_comm]
        congr 1
        have hsum_split : (kv.map PNat.val).sum =
            ((kv.take (kv.length - j)).map PNat.val).sum +
              ((kv.drop (kv.length - j)).map PNat.val).sum := by
          conv_lhs =>
            rw [← List.take_append_drop (kv.length - j) kv, List.map_append, List.sum_append]
        rw [hsum_split, List.map_reverse, List.sum_reverse, pow_add]
        have hsq : ((-1 : ℚ) ^ ((kv.take (kv.length - j)).map PNat.val).sum) *
            ((-1 : ℚ) ^ ((kv.take (kv.length - j)).map PNat.val).sum) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          ((-1 : ℚ) ^ ((kv.drop (kv.length - j)).map PNat.val).sum)
            = ((-1 : ℚ) ^ ((kv.take (kv.length - j)).map PNat.val).sum *
                (-1 : ℚ) ^ ((kv.take (kv.length - j)).map PNat.val).sum) *
                (-1 : ℚ) ^ ((kv.drop (kv.length - j)).map PNat.val).sum := by rw [hsq, one_mul]
          _ = ((-1 : ℚ) ^ ((kv.take (kv.length - j)).map PNat.val).sum *
                (-1 : ℚ) ^ ((kv.drop (kv.length - j)).map PNat.val).sum) *
                (-1 : ℚ) ^ ((kv.take (kv.length - j)).map PNat.val).sum := by ring
      · let u1 (i : ℕ) : HoffmanAlgebra :=
          MonoidAlgebra.single (FreeMonoid.ofList (u.toList.take i)) 1
        let u2 (i : ℕ) : HoffmanAlgebra :=
          MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1
        let v1 (j : ℕ) : HoffmanAlgebra :=
          MonoidAlgebra.single (FreeMonoid.ofList (v.toList.take j)) 1
        let v2 (j : ℕ) : HoffmanAlgebra :=
          MonoidAlgebra.single (FreeMonoid.ofList (v.toList.drop j)) 1
        let su : HoffmanAlgebra := MonoidAlgebra.single u 1
        let sv : HoffmanAlgebra := MonoidAlgebra.single v 1
        let crossTerm (i j : ℕ) : HoffmanAlgebra :=
          hoffmanShuffle (u1 i)
            (hoffmanShuffle (v1 j)
              (hoffmanY *
                hoffmanShuffle (shuffleAntipode (hoffmanDerivY (v2 j))) (shuffleAntipode (u2 i))))
        have hlhs_calc :
            hoffmanSymmetricShuffleMap (hoffmanShuffle su sv) =
              hoffmanShuffle su sv +
                (((List.range u.toList.length).map fun i ↦
                  hoffmanShuffle (u1 i) (sv * hoffmanSignedRev (u2 i))).sum) +
                (((List.range v.toList.length).map fun j ↦
                  hoffmanShuffle (v1 j) (su * hoffmanSignedRev (v2 j))).sum) := by
          rw [hoffmanSymmetricShuffleMap_wordShuffle_sum, hoffmanWordDeconcat_init_add_last u,
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.map_map]
          have h1 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
          have hrow_last :
              (((hoffmanWordDeconcat v).map fun q ↦
                hoffmanShuffle (hoffmanShuffle su (MonoidAlgebra.single q.1 1))
                  (hoffmanSignedRev
                    (hoffmanShuffle (MonoidAlgebra.single 1 1)
                      (MonoidAlgebra.single q.2 1)))).sum) =
              hoffmanShuffle su sv +
                (((List.range v.toList.length).map fun j ↦
                  hoffmanShuffle su (hoffmanShuffle (v1 j) (hoffmanSignedRev (v2 j)))).sum) := by
            rw [hoffmanWordDeconcat_init_add_last v, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton, List.map_map]
            simp only [Function.comp_def, h1, hoffmanShuffle_one_left, hoffmanSignedRev_one,
              hoffmanShuffle_one_right, hoffmanShuffle_assoc, sv, v1, v2]
            abel
          have hrow_init : ∀ i ∈ List.range u.toList.length,
              (((hoffmanWordDeconcat v).map fun q ↦
                hoffmanShuffle (hoffmanShuffle (u1 i) (MonoidAlgebra.single q.1 1))
                  (hoffmanSignedRev
                    (hoffmanShuffle (u2 i) (MonoidAlgebra.single q.2 1)))).sum) =
              hoffmanShuffle (u1 i) (sv * hoffmanSignedRev (u2 i)) -
                (((List.range v.toList.length).map fun j ↦ crossTerm i j).sum) := by
            intro i hi
            have hp2_ne : FreeMonoid.ofList (u.toList.drop i) ≠ 1 :=
              drop_ne_one_of_lt_length (List.mem_range.mp hi)
            rw [hoffmanWordDeconcat_init_add_last v, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton, List.map_map]
            have hinit_q :
                (((List.range v.toList.length).map fun j ↦
                  hoffmanShuffle (hoffmanShuffle (u1 i) (v1 j))
                    (hoffmanSignedRev (hoffmanShuffle (u2 i) (v2 j)))).sum) =
                -(((List.range v.toList.length).map fun j ↦
                    hoffmanShuffle (u1 i)
                      (hoffmanShuffle (v1 j)
                        (hoffmanY *
                          hoffmanShuffle (shuffleAntipode (hoffmanDerivY (u2 i)))
                            (shuffleAntipode (v2 j))))).sum) -
                  (((List.range v.toList.length).map fun j ↦ crossTerm i j).sum) := by
              have hcongr :
                  ((List.range v.toList.length).map fun j ↦
                    hoffmanShuffle (hoffmanShuffle (u1 i) (v1 j))
                      (hoffmanSignedRev (hoffmanShuffle (u2 i) (v2 j)))) =
                  (List.range v.toList.length).map fun j ↦
                    -(hoffmanShuffle (u1 i)
                        (hoffmanShuffle (v1 j)
                          (hoffmanY *
                            hoffmanShuffle (shuffleAntipode (hoffmanDerivY (u2 i)))
                              (shuffleAntipode (v2 j))))) -
                      crossTerm i j := by
                refine List.map_congr_left fun j _ ↦ ?_
                dsimp only [u1, u2, v1, v2, crossTerm]
                rw [hoffmanSignedRev_shuffle_ne_one hp2_ne, map_sub, map_neg,
                  hoffmanShuffle_assoc, hoffmanShuffle_assoc,
                  hoffmanShuffle_comm
                    (shuffleAntipode
                      (MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1))]
              rw [hcongr]; clear hcongr
              induction (List.range v.toList.length) with
              | nil => simp
              | cons j js ihj =>
                rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
                  List.sum_cons, ihj]; abel
            simp only [Function.comp_def] at *
            rw [hinit_q]
            simp only [h1, hoffmanShuffle_one_right, u2, sv,
              hoffmanSignedRev_single_ne_one hp2_ne]
            have habsorb_v := congrArg (hoffmanShuffle (u1 i))
              (deconcat_shuffle_mul_y_antipode hv_ne
                (shuffleAntipode
                  (hoffmanDerivY (MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1))))
            rw [hoffmanWordDeconcat_init_add_last v, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton, List.map_map, map_add, map_list_sum,
              List.map_map] at habsorb_v
            simp only [Function.comp_def, h1, shuffleAntipode_one,
              hoffmanShuffle_one_right] at habsorb_v
            have hfirst_eq :
                -(((List.range v.toList.length).map fun j ↦
                    hoffmanShuffle (u1 i)
                      (hoffmanShuffle (v1 j)
                        (hoffmanY *
                          hoffmanShuffle
                            (shuffleAntipode
                              (hoffmanDerivY
                                (MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1)))
                            (shuffleAntipode (v2 j))))).sum) +
                  hoffmanShuffle (hoffmanShuffle (u1 i) (MonoidAlgebra.single v 1))
                    (-(hoffmanY *
                      shuffleAntipode
                        (hoffmanDerivY
                          (MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1)))) =
                hoffmanShuffle (u1 i)
                  (MonoidAlgebra.single v 1 *
                    -(hoffmanY *
                      shuffleAntipode
                        (hoffmanDerivY
                          (MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1)))) := by
              rw [hoffmanShuffle_assoc, map_neg, map_neg, mul_neg, map_neg, ← neg_add, habsorb_v]
            calc
              (-(((List.range v.toList.length).map fun j ↦
                  hoffmanShuffle (u1 i)
                    (hoffmanShuffle (v1 j)
                      (hoffmanY *
                        hoffmanShuffle
                          (shuffleAntipode
                            (hoffmanDerivY
                              (MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1)))
                          (shuffleAntipode (v2 j))))).sum) -
                (((List.range v.toList.length).map fun j ↦ crossTerm i j).sum)) +
                hoffmanShuffle (hoffmanShuffle (u1 i) (MonoidAlgebra.single v 1))
                  (-(hoffmanY *
                    shuffleAntipode
                      (hoffmanDerivY
                        (MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1))))
                = (-(((List.range v.toList.length).map fun j ↦
                    hoffmanShuffle (u1 i)
                      (hoffmanShuffle (v1 j)
                        (hoffmanY *
                          hoffmanShuffle
                            (shuffleAntipode
                              (hoffmanDerivY
                                (MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1)))
                            (shuffleAntipode (v2 j))))).sum) +
                    hoffmanShuffle (hoffmanShuffle (u1 i) (MonoidAlgebra.single v 1))
                      (-(hoffmanY *
                        shuffleAntipode
                          (hoffmanDerivY
                            (MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1))))) -
                  (((List.range v.toList.length).map fun j ↦ crossTerm i j).sum) := by abel
              _ = _ := by rw [hfirst_eq]
          simp only [Function.comp_def]
          rw [hrow_last, List.map_congr_left fun i hi ↦ hrow_init i hi]
          have hlist_sub : ∀ (L : List ℕ) (A B : ℕ → HoffmanAlgebra),
              (L.map fun x ↦ A x - B x).sum = (L.map A).sum - (L.map B).sum := by
            intro L A B
            induction L with
            | nil => simp
            | cons x xs ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
                List.sum_cons, ih]; abel
          have hswap_sum : ∀ (La Lb : List ℕ) (F : ℕ → ℕ → HoffmanAlgebra),
              (La.map fun a ↦ (Lb.map fun b ↦ F a b).sum).sum =
                (Lb.map fun b ↦ (La.map fun a ↦ F a b).sum).sum := by
            intro La Lb F
            induction La with
            | nil => simp
            | cons a as iha =>
              rw [List.map_cons, List.sum_cons, iha]; clear iha
              induction Lb with
              | nil => simp
              | cons b bs ihb =>
                simp only [List.map_cons, List.sum_cons] at ihb ⊢
                rw [← ihb]; abel
          rw [hlist_sub (List.range u.toList.length)
              (fun i ↦ hoffmanShuffle (u1 i) (sv * hoffmanSignedRev (u2 i)))
              (fun i ↦ ((List.range v.toList.length).map fun j ↦ crossTerm i j).sum),
            hswap_sum (List.range u.toList.length) (List.range v.toList.length) crossTerm]
          have habsorb_u_each : ∀ j ∈ List.range v.toList.length,
              hoffmanShuffle su (hoffmanShuffle (v1 j) (hoffmanSignedRev (v2 j))) -
                (((List.range u.toList.length).map fun i ↦ crossTerm i j).sum) =
              hoffmanShuffle (v1 j) (su * hoffmanSignedRev (v2 j)) := by
            intro j hj
            have hq2_ne := drop_ne_one_of_lt_length (List.mem_range.mp hj)
            have habs := congrArg (hoffmanShuffle (v1 j))
              (deconcat_shuffle_mul_y_antipode hu_ne
                (shuffleAntipode (hoffmanDerivY (v2 j))))
            rw [hoffmanWordDeconcat_init_add_last u, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton, List.map_map, map_add, map_list_sum,
              List.map_map] at habs
            simp only [Function.comp_def, h1, shuffleAntipode_one,
              hoffmanShuffle_one_right] at habs
            have hcomm_inner :
                ((List.range u.toList.length).map fun i ↦ crossTerm i j) =
                  (List.range u.toList.length).map fun i ↦
                    hoffmanShuffle (v1 j)
                      (hoffmanShuffle (u1 i)
                        (hoffmanY *
                          hoffmanShuffle (shuffleAntipode (hoffmanDerivY (v2 j)))
                            (shuffleAntipode (u2 i)))) := by
              refine List.map_congr_left fun i _ ↦ ?_
              dsimp only [crossTerm]
              rw [← hoffmanShuffle_assoc, hoffmanShuffle_comm _ (v1 j), hoffmanShuffle_assoc]
            rw [hcomm_inner,
              show v2 j = MonoidAlgebra.single (FreeMonoid.ofList (v.toList.drop j)) 1 from rfl,
              hoffmanSignedRev_single_ne_one hq2_ne, map_neg, map_neg, ← hoffmanShuffle_assoc,
              hoffmanShuffle_comm su, hoffmanShuffle_assoc, mul_neg, map_neg, sub_eq_neg_add,
              ← neg_add]
            exact congrArg (-·) habs
          have hcomb_lists :
              (((List.range v.toList.length).map fun j ↦
                  hoffmanShuffle su (hoffmanShuffle (v1 j) (hoffmanSignedRev (v2 j)))).sum) -
                (((List.range v.toList.length).map fun j ↦
                  ((List.range u.toList.length).map fun i ↦ crossTerm i j).sum).sum) =
              (((List.range v.toList.length).map fun j ↦
                hoffmanShuffle (v1 j) (su * hoffmanSignedRev (v2 j))).sum) := by
            rw [← hlist_sub]
            exact congrArg List.sum (List.map_congr_left habsorb_u_each)
          calc
            (((List.range u.toList.length).map fun i ↦
                hoffmanShuffle (u1 i) (sv * hoffmanSignedRev (u2 i))).sum -
              ((List.range v.toList.length).map fun j ↦
                ((List.range u.toList.length).map fun i ↦ crossTerm i j).sum).sum) +
              (hoffmanShuffle su sv +
                ((List.range v.toList.length).map fun j ↦
                  hoffmanShuffle su (hoffmanShuffle (v1 j) (hoffmanSignedRev (v2 j)))).sum)
              = hoffmanShuffle su sv +
                (((List.range u.toList.length).map fun i ↦
                  hoffmanShuffle (u1 i) (sv * hoffmanSignedRev (u2 i))).sum) +
                ((((List.range v.toList.length).map fun j ↦
                    hoffmanShuffle su (hoffmanShuffle (v1 j) (hoffmanSignedRev (v2 j)))).sum) -
                  (((List.range v.toList.length).map fun j ↦
                    ((List.range u.toList.length).map fun i ↦ crossTerm i j).sum).sum)) := by abel
            _ = _ := by rw [hcomb_lists]
        let kv := hoffmanPosIndexEquiv.symm ⟨v, hv1⟩
        have hkv : (hoffmanPosIndexEquiv kv).1 = v :=
          congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨v, hv1⟩)
        have hrhs_calc :
            hoffmanSymmetricShuffleMap (su * hoffmanSignedRev sv) =
              hoffmanShuffle su sv +
                (((List.range u.toList.length).map fun i ↦
                  hoffmanShuffle (u1 i) (sv * hoffmanSignedRev (u2 i))).sum) +
                (((List.range v.toList.length).map fun j ↦
                  hoffmanShuffle (v1 j) (su * hoffmanSignedRev (v2 j))).sum) := by
          dsimp only [su, sv]
          conv_lhs => rw [← hkv, hoffmanSignedRev_posIndex_single_aux]
          rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, map_smul,
            hoffmanSymmetricShuffleMap_single, one_smul, hoffmanWordDeconcat_mul, List.map_append,
            List.sum_append, List.map_map, List.map_map, smul_add]
          have hpart1 :
              ((-1 : ℚ) ^ (kv.map PNat.val).sum) •
                (((List.range u.toList.length).map
                  ((fun p : HoffmanWord × HoffmanWord ↦
                      hoffmanShuffle (MonoidAlgebra.single p.1 1)
                        (hoffmanSignedRev (MonoidAlgebra.single p.2 1))) ∘
                    fun i ↦
                      (FreeMonoid.ofList (u.toList.take i),
                        FreeMonoid.ofList (u.toList.drop i) *
                          (hoffmanPosIndexEquiv kv.reverse).1))).sum) =
              (((List.range u.toList.length).map fun i ↦
                hoffmanShuffle (u1 i)
                  (MonoidAlgebra.single v 1 * hoffmanSignedRev (u2 i))).sum) := by
            have hsmul_list : ∀ (c : ℚ) (L : List ℕ) (F : ℕ → HoffmanAlgebra),
                c • (L.map F).sum = (L.map fun x ↦ c • F x).sum := by
              intro c L F
              induction L with
              | nil => simp
              | cons x xs ih => simp [smul_add, ih]
            simp only [Function.comp_def]
            rw [hsmul_list _ (List.range u.toList.length)]
            refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
            dsimp only [u1, u2]
            rw [← LinearMap.map_smul]
            congr 1
            by_cases hdi : IsHoffmanOneWord (FreeMonoid.ofList (u.toList.drop i))
            · have hmul_eq :
                  MonoidAlgebra.single
                      (FreeMonoid.ofList (u.toList.drop i) *
                        (hoffmanPosIndexEquiv kv.reverse).1) (1 : ℚ) =
                    MonoidAlgebra.single (FreeMonoid.ofList (u.toList.drop i)) 1 *
                      MonoidAlgebra.single (hoffmanPosIndexEquiv kv.reverse).1 1 := by
                rw [MonoidAlgebra.single_mul_single, one_mul]
              rw [hmul_eq,
                hoffmanSignedRev_mul (single_mem_hoffmanOne hdi 1)
                  (single_mem_hoffmanOne (hoffmanPosIndexEquiv kv.reverse).2 1),
                ← smul_mul_assoc, ← map_smul, ← hoffmanSignedRev_posIndex_single_aux, hkv,
                hoffmanSignedRev_involutive (single_mem_hoffmanOne hv1 1)]
            · have hnot_mul : ¬ IsHoffmanOneWord
                  (FreeMonoid.ofList (u.toList.drop i) * (hoffmanPosIndexEquiv kv.reverse).1) :=
                fun hm ↦ hdi ((isHoffmanOneWord_drop_mul_iff (List.mem_range.mp hi)).mp hm)
              rw [hoffmanSignedRev_single, ite_eq_right hnot_mul, smul_zero,
                hoffmanSignedRev_single, ite_eq_right hdi, mul_zero]
          have hpart2 :
              ((-1 : ℚ) ^ (kv.map PNat.val).sum) •
                (((hoffmanWordDeconcat (hoffmanPosIndexEquiv kv.reverse).1).map
                  ((fun p : HoffmanWord × HoffmanWord ↦
                      hoffmanShuffle (MonoidAlgebra.single p.1 1)
                        (hoffmanSignedRev (MonoidAlgebra.single p.2 1))) ∘
                    fun p ↦ (u * p.1, p.2))).sum) =
              hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) +
                (((List.range v.toList.length).map fun j ↦
                  hoffmanShuffle (v1 j)
                    (MonoidAlgebra.single u 1 * hoffmanSignedRev (v2 j))).sum) := by
            simp only [Function.comp_def]
            rw [hoffmanWordDeconcat_sum_of_isHoffmanOneWord_right kv.reverse
                (fun p₁ p₂ ↦ hoffmanShuffle (MonoidAlgebra.single (u * p₁) 1)
                  (hoffmanSignedRev (MonoidAlgebra.single p₂ 1)))
                (fun p₁ p₂ hp₂ ↦ by rw [hoffmanSignedRev_single, ite_eq_right hp₂, map_zero]),
              Finset.smul_sum, List.length_reverse, ← Finset.sum_range_reflect]
            have hv_sum :
                (((List.range v.toList.length).map fun j ↦
                    hoffmanShuffle (v1 j)
                      (MonoidAlgebra.single u 1 * hoffmanSignedRev (v2 j))).sum) +
                  hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
                ((hoffmanWordDeconcat v).map fun q ↦
                  hoffmanShuffle (MonoidAlgebra.single q.1 1)
                    (MonoidAlgebra.single u 1 *
                      hoffmanSignedRev (MonoidAlgebra.single q.2 1))).sum := by
              rw [hoffmanWordDeconcat_init_add_last v, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, List.map_map]
              simp only [Function.comp_def,
                show MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 from rfl,
                hoffmanSignedRev_one, mul_one, hoffmanShuffle_comm (MonoidAlgebra.single v 1),
                v1, v2]
            rw [add_comm (hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)),
              hv_sum, ← hkv]
            conv_rhs =>
              rw [hoffmanWordDeconcat_sum_of_isHoffmanOneWord_right kv
                (fun q₁ q₂ ↦ hoffmanShuffle (MonoidAlgebra.single q₁ 1)
                  (MonoidAlgebra.single u 1 * hoffmanSignedRev (MonoidAlgebra.single q₂ 1)))
                (fun q₁ q₂ hq₂ ↦ by rw [hoffmanSignedRev_single, ite_eq_right hq₂, mul_zero,
                  map_zero])]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_le : k ≤ kv.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [show kv.length + 1 - 1 - k = kv.length - k by omega, List.take_reverse,
              List.drop_reverse, show kv.length - (kv.length - k) = k by omega,
              hoffmanSignedRev_posIndex_single_aux, hoffmanSignedRev_posIndex_single_aux,
              List.reverse_reverse, map_smul, smul_smul, hoffmanShuffle_comm, mul_smul_comm,
              MonoidAlgebra.single_mul_single, one_mul, map_smul]
            congr 1
            have hsum_split : (kv.map PNat.val).sum =
                ((kv.take k).map PNat.val).sum + ((kv.drop k).map PNat.val).sum := by
              conv_lhs => rw [← List.take_append_drop k kv, List.map_append, List.sum_append]
            rw [List.map_reverse, List.sum_reverse, hsum_split, pow_add]
            have hsq : ((-1 : ℚ) ^ ((kv.take k).map PNat.val).sum) *
                ((-1 : ℚ) ^ ((kv.take k).map PNat.val).sum) = 1 := by
              rw [← mul_pow]; norm_num
            calc
              ((-1 : ℚ) ^ ((kv.take k).map PNat.val).sum *
                  (-1 : ℚ) ^ ((kv.drop k).map PNat.val).sum) *
                  (-1 : ℚ) ^ ((kv.take k).map PNat.val).sum
                = ((-1 : ℚ) ^ ((kv.take k).map PNat.val).sum *
                    (-1 : ℚ) ^ ((kv.take k).map PNat.val).sum) *
                    (-1 : ℚ) ^ ((kv.drop k).map PNat.val).sum := by ring
              _ = (-1 : ℚ) ^ ((kv.drop k).map PNat.val).sum := by rw [hsq, one_mul]
          rw [hpart1, hpart2]; abel
        exact hlhs_calc.trans hrhs_calc.symm
  rw [hsu, hsv]
  calc
    hoffmanSymmetricShuffleMap
        (hoffmanShuffle (f.coeff u • MonoidAlgebra.single u 1)
          (g.coeff v • MonoidAlgebra.single v 1))
      = (f.coeff u * g.coeff v) •
          hoffmanSymmetricShuffleMap
            (hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) := by
          rw [LinearMap.map_smul, LinearMap.map_smul₂, map_smul, map_smul, smul_smul,
            mul_comm (g.coeff v) (f.coeff u)]
    _ = (f.coeff u * g.coeff v) •
          hoffmanSymmetricShuffleMap
            (MonoidAlgebra.single u 1 * hoffmanSignedRev (MonoidAlgebra.single v 1)) := by
          rw [hsingle_eq]
    _ = hoffmanSymmetricShuffleMap
          ((f.coeff u • MonoidAlgebra.single u 1) *
            hoffmanSignedRev (g.coeff v • MonoidAlgebra.single v 1)) := by
          rw [smul_mul_assoc, map_smul (hoffmanSignedRev : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra),
            mul_smul_comm, map_smul, map_smul, smul_smul]

end SymmetricShuffleMap

end MultipleZeta
