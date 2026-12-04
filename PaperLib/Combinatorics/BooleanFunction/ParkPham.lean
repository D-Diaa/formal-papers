module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

import Mathlib.Data.Nat.Log

/-!
# The Park–Pham Theorem via $p$-Biased Fragment Induction

Self-contained finite-combinatorial proof of the Park–Pham theorem resolving the Kahn–Kalai
expectation threshold conjecture, formulated directly in the $p$-biased product measure model:

1. **Product-measure union coupling** (`BooleanFunction.pBiasedMeasure_union_coupling`) and two-copy
   amplification (`BooleanFunction.one_sub_pBiasedMeasure_two_sub_sq_le`) for arbitrary finite
   ground types `X : Type u`.
2. **Multi-round $p$-biased fragment-halving cover bound**
   (`BooleanFunction.exists_cover_sum_pow_le_pBiasedMeasure`): for $0 < q$, $p_0 \in (0, 1]$ with
   $16 q \le p_0$, and any finite family $\mathcal{H}$ whose sets all have size at most $2^k - 1$,
   there exists a cover $\mathcal{G}$ of $\mathcal{H}$ satisfying
   $$\sum_{T \in \mathcal{G}} q^{|T|} \le \mu_{1 - (1 - p_0)^k}(\langle \mathcal{H} \rangle)
     + \frac{1}{6}\left(1 - 4^{-k}\right).$$
3. **Logarithmic threshold lower bound** (`BooleanFunction.park_pham_measure_ge_half`): if
   $\mathcal{H}$ has width at most $\ell \ge 2$ and admits no $q$-small cover, then
   $\mu_p(\langle \mathcal{H} \rangle) \ge 1/2$ at $p = (64 / \log 2)\, q \log \ell$ whenever
   $p \le 1$.

## Main declarations

- `BooleanFunction.pBiasedMeasure_union_coupling`
- `BooleanFunction.one_sub_pBiasedMeasure_two_sub_sq_le`
- `BooleanFunction.exists_cover_sum_pow_le_pBiasedMeasure`
- `BooleanFunction.park_pham_measure_ge_half`
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### $p$-Biased Union Coupling and Two-Copy Amplification -/

section UnionCoupling

private def prodCoordWeight {X : Type*} [DecidableEq X] (p : ℝ) (S A : Finset X) : ℝ :=
  ∏ x ∈ S, if x ∈ A then p else 1 - p

private lemma prodCoordWeight_insert_notMem {X : Type*} [DecidableEq X] (p : ℝ)
    {x : X} {S A : Finset X} (hx : x ∉ S) (hAS : A ⊆ S) :
    prodCoordWeight p (insert x S) A = (1 - p) * prodCoordWeight p S A := by
  have hxA : x ∉ A := fun h ↦ hx (hAS h)
  simp [prodCoordWeight, Finset.prod_insert hx, hxA]

private lemma prodCoordWeight_insert_mem {X : Type*} [DecidableEq X] (p : ℝ)
    {x : X} {S A : Finset X} (hx : x ∉ S) :
    prodCoordWeight p (insert x S) (insert x A) = p * prodCoordWeight p S A := by
  rw [prodCoordWeight, prodCoordWeight, Finset.prod_insert hx]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun y hy ↦ ?_
  have hyx : y ≠ x := fun hEq ↦ hx (hEq ▸ hy)
  simp [Finset.mem_insert, hyx]

private lemma prodCoordWeight_univ_eq_pBiasedWeight {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (A : Finset X) :
    prodCoordWeight p Finset.univ A = pBiasedWeight p A := by
  rw [prodCoordWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    show (Finset.univ : Finset X).filter (· ∈ A) = A by ext x; simp,
    show (Finset.univ : Finset X).filter (· ∉ A) = Aᶜ by ext x; simp,
    Finset.card_compl, pBiasedWeight_def]

private lemma sum_powerset_insert_eq {X : Type*} [DecidableEq X] {x : X} {S : Finset X}
    (hx : x ∉ S) (g : Finset X → ℝ) :
    ∑ C ∈ (insert x S).powerset, g C =
      (∑ C ∈ S.powerset, g C) + ∑ C ∈ S.powerset, g (insert x C) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    refine Finset.sum_image fun A hA B hB hEq ↦ ?_
    have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hA) h)
    have hxB : x ∉ B := fun h ↦ hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hB) h)
    simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using congrArg (Finset.erase · x) hEq
  · rw [Finset.disjoint_left]
    intro C hC hImg
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hImg
    exact hx (Finset.mem_powerset.mp hC (Finset.mem_insert_self x B))

private lemma sum_prodCoordWeight_union_coupling {X : Type*} [DecidableEq X]
    (p q : ℝ) (S : Finset X) :
    ∀ f : Finset X → ℝ,
      ∑ C ∈ S.powerset, prodCoordWeight (p + q - p * q) S C * f C =
        ∑ W ∈ S.powerset, ∑ A ∈ S.powerset,
          prodCoordWeight p S W * prodCoordWeight q S A * f (W ∪ A) := by
  induction S using Finset.induction_on with
  | empty =>
    intro f
    simp [prodCoordWeight]
  | @insert x S hx ih =>
    intro f
    set r : ℝ := p + q - p * q
    have hL1 : ∑ C ∈ S.powerset, prodCoordWeight r (insert x S) C * f C =
        (1 - r) * ∑ C ∈ S.powerset, prodCoordWeight r S C * f C := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      rw [prodCoordWeight_insert_notMem r hx (Finset.mem_powerset.mp hC), mul_assoc]
    have hL2 : ∑ C ∈ S.powerset, prodCoordWeight r (insert x S) (insert x C) * f (insert x C) =
        r * ∑ C ∈ S.powerset, prodCoordWeight r S C * f (insert x C) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [prodCoordWeight_insert_mem r hx, mul_assoc]
    rw [sum_powerset_insert_eq hx, hL1, hL2, ih f, ih (fun C ↦ f (insert x C)),
      sum_powerset_insert_eq hx]
    have hR1 : ∑ W ∈ S.powerset, ∑ A ∈ (insert x S).powerset,
          prodCoordWeight p (insert x S) W * prodCoordWeight q (insert x S) A * f (W ∪ A) =
        (1 - p) * (1 - q) * (∑ W ∈ S.powerset, ∑ A ∈ S.powerset,
            prodCoordWeight p S W * prodCoordWeight q S A * f (W ∪ A)) +
          (1 - p) * q * (∑ W ∈ S.powerset, ∑ A ∈ S.powerset,
            prodCoordWeight p S W * prodCoordWeight q S A * f (insert x (W ∪ A))) := by
      simp_rw [sum_powerset_insert_eq hx, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun W hW ↦ Finset.sum_congr rfl fun A hA ↦ ?_
        rw [prodCoordWeight_insert_notMem p hx (Finset.mem_powerset.mp hW),
          prodCoordWeight_insert_notMem q hx (Finset.mem_powerset.mp hA)]
        ring
      · refine Finset.sum_congr rfl fun W hW ↦ Finset.sum_congr rfl fun A _ ↦ ?_
        rw [prodCoordWeight_insert_notMem p hx (Finset.mem_powerset.mp hW),
          prodCoordWeight_insert_mem q hx, Finset.union_insert]
        ring
    have hR2 : ∑ W ∈ S.powerset, ∑ A ∈ (insert x S).powerset,
          prodCoordWeight p (insert x S) (insert x W) * prodCoordWeight q (insert x S) A *
            f (insert x W ∪ A) =
        p * (1 - q) * (∑ W ∈ S.powerset, ∑ A ∈ S.powerset,
            prodCoordWeight p S W * prodCoordWeight q S A * f (insert x (W ∪ A))) +
          p * q * (∑ W ∈ S.powerset, ∑ A ∈ S.powerset,
            prodCoordWeight p S W * prodCoordWeight q S A * f (insert x (W ∪ A))) := by
      simp_rw [sum_powerset_insert_eq hx, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun A hA ↦ ?_
        rw [prodCoordWeight_insert_mem p hx,
          prodCoordWeight_insert_notMem q hx (Finset.mem_powerset.mp hA), Finset.insert_union]
        ring
      · refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
        rw [prodCoordWeight_insert_mem p hx, prodCoordWeight_insert_mem q hx,
          Finset.insert_union, Finset.union_insert, Finset.insert_idem]
        ring
    rw [hR1, hR2]
    dsimp only [r]
    ring

/-- Independent union coupling for $p$-biased product measures: the union of independent
$\mu_p$- and $\mu_q$-random subsets has law $\mu_{p + q - pq}$. -/
theorem pBiasedMeasure_union_coupling {X : Type*} [Fintype X] [DecidableEq X]
    (p q : ℝ) (ℱ : Set (Finset X)) :
    pBiasedMeasure (p + q - p * q) ℱ =
      ∑ W : Finset X, pBiasedWeight p W * pBiasedMeasure q {A : Finset X | W ∪ A ∈ ℱ} := by
  classical
  have hCoupl := sum_prodCoordWeight_union_coupling p q (Finset.univ : Finset X)
    (fun C ↦ if C ∈ ℱ then (1 : ℝ) else 0)
  rw [Finset.powerset_univ] at hCoupl
  rw [pBiasedMeasure_def]
  have hLHS : ∑ C : Finset X, (if C ∈ ℱ then pBiasedWeight (p + q - p * q) C else 0) =
      ∑ C : Finset X, prodCoordWeight (p + q - p * q) Finset.univ C *
        (if C ∈ ℱ then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun C _ ↦ by
      rw [prodCoordWeight_univ_eq_pBiasedWeight]; split_ifs <;> simp
  rw [hLHS, hCoupl]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [pBiasedMeasure_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [prodCoordWeight_univ_eq_pBiasedWeight, prodCoordWeight_univ_eq_pBiasedWeight]
  by_cases hWA : W ∪ A ∈ ℱ <;> simp [hWA]

/-- Two-copy Bollobás–Thomason amplification for upper sets:
$1 - \mu_{2p - p^2}(\mathcal{F}) \le (1 - \mu_p(\mathcal{F}))^2$. -/
theorem one_sub_pBiasedMeasure_two_sub_sq_le {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 - pBiasedMeasure (2 * p - p * p) ℱ ≤ (1 - pBiasedMeasure p ℱ) ^ 2 := by
  classical
  rw [← pBiasedMeasure_compl, ← pBiasedMeasure_compl,
    show 2 * p - p * p = p + p - p * p by ring,
    pBiasedMeasure_union_coupling p p ℱᶜ, sq,
    show pBiasedMeasure p ℱᶜ * pBiasedMeasure p ℱᶜ =
      (∑ W : Finset X, if W ∈ ℱᶜ then pBiasedWeight p W else 0) * pBiasedMeasure p ℱᶜ by
      rw [pBiasedMeasure_def], Finset.sum_mul]
  refine Finset.sum_le_sum fun W _ ↦ ?_
  by_cases hW : W ∈ ℱᶜ
  · simp only [hW, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left (pBiasedMeasure_mono hp fun A hA ↦ ?_)
      (pBiasedWeight_nonneg hp W)
    exact fun hM ↦ hA (hℱ Finset.subset_union_right hM)
  · simp only [hW, ↓reduceIte, zero_mul]
    have hEmpty : {A : Finset X | W ∪ A ∈ ℱᶜ} = ∅ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact hℱ Finset.subset_union_left (by simpa using hW)
    rw [hEmpty, pBiasedMeasure_empty, mul_zero]

end UnionCoupling

/-! ### $p$-Biased Fragment-Halving Cover Induction -/

section FragmentInduction

private def canonMember {X : Type*} (ℋ : Finset (Finset X)) (Z : Finset X) : Finset X :=
  by classical exact if h : ∃ S ∈ ℋ, S ⊆ Z then h.choose else ∅

private lemma canonMember_mem {X : Type*} {ℋ : Finset (Finset X)} {Z : Finset X}
    (h : ∃ S ∈ ℋ, S ⊆ Z) : canonMember ℋ Z ∈ ℋ := by
  classical
  simp only [canonMember, h, ↓reduceDIte]
  exact h.choose_spec.1

private lemma canonMember_subset {X : Type*} {ℋ : Finset (Finset X)} {Z : Finset X}
    (h : ∃ S ∈ ℋ, S ⊆ Z) : canonMember ℋ Z ⊆ Z := by
  classical
  simp only [canonMember, h, ↓reduceDIte]
  exact h.choose_spec.2

private def smallFragments {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) : Finset (Finset X) :=
  (ℋ.image (· \ W)).filter fun T ↦ T.card ≤ 2 ^ k - 1

private def badFragments {X : Type*} [Fintype X] [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) : Finset (Finset X) :=
  by classical
  exact Finset.univ.filter fun T ↦
    Disjoint W T ∧ 2 ^ k ≤ T.card ∧ (∃ S ∈ ℋ, S ⊆ W ∪ T) ∧
      T = canonMember ℋ (W ∪ T) \ W

private lemma cover_of_small_union_bad {X : Type*} [Fintype X] [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) {𝒢₁ : Finset (Finset X)}
    (h𝒢₁ : ∀ T ∈ smallFragments ℋ k W, ∃ U ∈ 𝒢₁, U ⊆ T) :
    ∀ S ∈ ℋ, ∃ U ∈ 𝒢₁ ∪ badFragments ℋ k W, U ⊆ S := by
  intro S hS
  let ℱS : Finset (Finset X) := (ℋ.filter fun S' ↦ S' ⊆ W ∪ S).image (· \ W)
  have hNe : ℱS.Nonempty :=
    ⟨S \ W, Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.subset_union_right⟩, rfl⟩⟩
  obtain ⟨T, hTMem, hTMin⟩ := Finset.exists_min_image ℱS Finset.card hNe
  obtain ⟨S', hS'Filt, rfl⟩ := Finset.mem_image.mp hTMem
  obtain ⟨hS'ℋ, hS'Sub⟩ := Finset.mem_filter.mp hS'Filt
  have hTSubS : S' \ W ⊆ S := fun x hx ↦ by
    obtain ⟨hxS', hxW⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hS'Sub hxS')).resolve_left hxW
  by_cases hSmall : (S' \ W).card ≤ 2 ^ k - 1
  · have hInSmall : S' \ W ∈ smallFragments ℋ k W :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hS'ℋ, hSmall⟩
    obtain ⟨U, hU, hUT⟩ := h𝒢₁ (S' \ W) hInSmall
    exact ⟨U, Finset.mem_union_left _ hU, hUT.trans hTSubS⟩
  · have hCardGe : 2 ^ k ≤ (S' \ W).card := by
      have hOne : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hZ : ∃ R ∈ ℋ, R ⊆ W ∪ (S' \ W) := ⟨S', hS'ℋ, fun x hx ↦ by
      by_cases hxW : x ∈ W
      · exact Finset.mem_union_left _ hxW
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)⟩
    have hCanonEq : S' \ W = canonMember ℋ (W ∪ (S' \ W)) \ W := by
      set Sstar := canonMember ℋ (W ∪ (S' \ W))
      have hSstarℋ : Sstar ∈ ℋ := canonMember_mem hZ
      have hSstarSub : Sstar ⊆ W ∪ (S' \ W) := canonMember_subset hZ
      have hSubT : Sstar \ W ⊆ S' \ W := fun x hx ↦ by
        obtain ⟨hxSt, hxW⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (hSstarSub hxSt)).resolve_left hxW
      have hSstarInℱ : Sstar \ W ∈ ℱS :=
        Finset.mem_image.mpr ⟨Sstar, Finset.mem_filter.mpr ⟨hSstarℋ,
          hSstarSub.trans (Finset.union_subset_union_right hTSubS)⟩, rfl⟩
      exact (Finset.eq_of_subset_of_card_le hSubT (hTMin _ hSstarInℱ)).symm
    have hInBad : S' \ W ∈ badFragments ℋ k W := by
      classical
      unfold badFragments
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.disjoint_sdiff, hCardGe, hZ, hCanonEq⟩
    exact ⟨S' \ W, Finset.mem_union_right _ hInBad, hTSubS⟩

private lemma pBiasedWeight_mul_pow_le_union {X : Type*} [Fintype X] [DecidableEq X]
    {q p₀ : ℝ} (hq : 0 < q) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) {W T : Finset X} (hDisj : Disjoint W T) :
    pBiasedWeight p₀ W * q ^ T.card ≤ pBiasedWeight p₀ (W ∪ T) * (q / p₀) ^ T.card := by
  have hCardU : (W ∪ T).card = W.card + T.card := Finset.card_union_of_disjoint hDisj
  have hLeUniv : (W ∪ T).card ≤ Fintype.card X := Finset.card_le_univ _
  have hSub : Fintype.card X - W.card = (Fintype.card X - (W ∪ T).card) + T.card := by omega
  have hqEq : q ^ T.card = p₀ ^ T.card * (q / p₀) ^ T.card := by
    rw [← mul_pow, mul_div_cancel₀ q hp₀.1.ne']
  have hEq : pBiasedWeight p₀ W * q ^ T.card =
      pBiasedWeight p₀ (W ∪ T) * (1 - p₀) ^ T.card * (q / p₀) ^ T.card := by
    rw [pBiasedWeight_def, pBiasedWeight_def, hSub, hCardU, hqEq, pow_add, pow_add]
    ring
  rw [hEq]
  have hPowLe : (1 - p₀) ^ T.card ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hp₀.2) (by linarith [hp₀.1])
  have hWNonneg : 0 ≤ pBiasedWeight p₀ (W ∪ T) := pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ (W ∪ T)
  have hRatioNonneg : 0 ≤ (q / p₀) ^ T.card := pow_nonneg (div_nonneg hq.le hp₀.1.le) _
  calc pBiasedWeight p₀ (W ∪ T) * (1 - p₀) ^ T.card * (q / p₀) ^ T.card
        ≤ pBiasedWeight p₀ (W ∪ T) * 1 * (q / p₀) ^ T.card := by gcongr
    _ = pBiasedWeight p₀ (W ∪ T) * (q / p₀) ^ T.card := by ring

private lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma two_pow_pred_mul_inv_sixteen_pow_le (k : ℕ) :
    (2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 16 : ℝ) ^ (2 ^ k) ≤
      (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
  have hPowPos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hEq : (2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 16 : ℝ) ^ (2 ^ k) =
      (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ k) := by
    have hMul2 : (2 : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 16 : ℝ) ^ (2 ^ k)) =
        (1 / 4 : ℝ) ^ (2 ^ k) := by
      calc (2 : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 16 : ℝ) ^ (2 ^ k))
            = (2 : ℝ) ^ (2 ^ (k + 1) - 1 + 1) * (1 / 16 : ℝ) ^ (2 ^ k) := by
              rw [pow_succ']; ring
        _ = (2 : ℝ) ^ (2 * 2 ^ k) * (1 / 16 : ℝ) ^ (2 ^ k) := by
              rw [Nat.sub_add_cancel hPowPos, pow_succ']
        _ = ((2 : ℝ) ^ 2 * (1 / 16 : ℝ)) ^ (2 ^ k) := by rw [pow_mul, ← mul_pow]
        _ = (1 / 4 : ℝ) ^ (2 ^ k) := by norm_num
    linarith
  rw [hEq]
  have hPow : (1 / 4 : ℝ) ^ (2 ^ k) ≤ (1 / 4 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (succ_le_two_pow k)
  linarith

private lemma sum_pBiasedWeight_badFragments_le {X : Type*} [Fintype X] [DecidableEq X]
    {q p₀ : ℝ} (hq : 0 < q) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (h16 : 16 * q ≤ p₀)
    (k : ℕ) (ℋ : Finset (Finset X)) (hCard : ∀ S ∈ ℋ, S.card ≤ 2 ^ (k + 1) - 1) :
    ∑ W : Finset X, pBiasedWeight p₀ W * (∑ T ∈ badFragments ℋ k W, q ^ T.card) ≤
      (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
  classical
  let P : Finset (Finset X × Finset X) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 ∈ badFragments ℋ k p.1
  let Q : Finset (Finset X × Finset X) :=
    (Finset.univ ×ˢ Finset.univ).filter fun y ↦
      (∃ S ∈ ℋ, S ⊆ y.1) ∧ y.2 ⊆ canonMember ℋ y.1 ∧ 2 ^ k ≤ y.2.card
  let Φ : Finset X × Finset X → Finset X × Finset X := fun p ↦ (p.1 ∪ p.2, p.2)
  have hInj : Set.InjOn Φ (P : Set (Finset X × Finset X)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    unfold badFragments at h1 h2
    have hD1 : Disjoint p₁.1 p₁.2 := (Finset.mem_filter.mp h1).2.1
    have hD2 : Disjoint p₂.1 p₂.2 := (Finset.mem_filter.mp h2).2.1
    obtain ⟨hU, hT⟩ := Prod.mk.inj hEq
    refine Prod.ext ?_ hT
    calc p₁.1 = (p₁.1 ∪ p₁.2) \ p₁.2 := (Finset.union_sdiff_cancel_right hD1).symm
      _ = (p₂.1 ∪ p₂.2) \ p₂.2 := by rw [hU, hT]
      _ = p₂.1 := Finset.union_sdiff_cancel_right hD2
  have hImgSub : P.image Φ ⊆ Q := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hBad := (Finset.mem_filter.mp hp).2
    unfold badFragments at hBad
    obtain ⟨_, _, hGe, hZ, hEqT⟩ := Finset.mem_filter.mp hBad
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      hZ, ?_, hGe⟩
    rw [hEqT]
    exact Finset.sdiff_subset
  have hRatio : q / p₀ ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hp₀.1 (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hSum1 : ∑ W : Finset X, pBiasedWeight p₀ W * (∑ T ∈ badFragments ℋ k W, q ^ T.card) =
      ∑ p ∈ P, pBiasedWeight p₀ p.1 * q ^ p.2.card := by
    simp_rw [Finset.mul_sum]
    simp only [P, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hSum2 : ∑ p ∈ P, pBiasedWeight p₀ p.1 * q ^ p.2.card ≤
      ∑ p ∈ P, pBiasedWeight p₀ (Φ p).1 * (q / p₀) ^ (Φ p).2.card := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hBad := (Finset.mem_filter.mp hp).2
    unfold badFragments at hBad
    exact pBiasedWeight_mul_pow_le_union hq hp₀ (Finset.mem_filter.mp hBad).2.1
  have hSum3 : ∑ p ∈ P, pBiasedWeight p₀ (Φ p).1 * (q / p₀) ^ (Φ p).2.card ≤
      ∑ y ∈ Q, pBiasedWeight p₀ y.1 * (q / p₀) ^ y.2.card := by
    rw [← Finset.sum_image (f := fun y : Finset X × Finset X ↦
      pBiasedWeight p₀ y.1 * (q / p₀) ^ y.2.card) hInj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hImgSub fun y _ _ ↦
      mul_nonneg (pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ y.1)
        (pow_nonneg (div_nonneg hq.le hp₀.1.le) _)
  have hSum4 : ∑ y ∈ Q, pBiasedWeight p₀ y.1 * (q / p₀) ^ y.2.card ≤
      ∑ Z : Finset X, pBiasedWeight p₀ Z * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) := by
    simp only [Q, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun Z _ ↦ ?_
    have hWNonneg : 0 ≤ pBiasedWeight p₀ Z := pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ Z
    by_cases hZ : ∃ S ∈ ℋ, S ⊆ Z
    · have hSCard : (canonMember ℋ Z).card ≤ 2 ^ (k + 1) - 1 := hCard _ (canonMember_mem hZ)
      have hTerm : ∀ T : Finset X,
          (if (∃ S ∈ ℋ, S ⊆ Z) ∧ T ⊆ canonMember ℋ Z ∧ 2 ^ k ≤ T.card then
              pBiasedWeight p₀ Z * (q / p₀) ^ T.card else 0) ≤
            if T ∈ (canonMember ℋ Z).powerset then
              pBiasedWeight p₀ Z * (1 / 16 : ℝ) ^ (2 ^ k) else 0 := fun T ↦ by
        by_cases hT : T ⊆ canonMember ℋ Z
        · have hMemP : T ∈ (canonMember ℋ Z).powerset := Finset.mem_powerset.mpr hT
          simp only [hZ, hT, hMemP, true_and, ↓reduceIte]
          by_cases hGe : 2 ^ k ≤ T.card
          · simp only [hGe, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left ?_ hWNonneg
            calc (q / p₀) ^ T.card ≤ (1 / 16 : ℝ) ^ T.card :=
                  pow_le_pow_left₀ (div_nonneg hq.le hp₀.1.le) hRatio T.card
              _ ≤ (1 / 16 : ℝ) ^ (2 ^ k) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hGe
          · simp only [hGe, ↓reduceIte]; positivity
        · have hNotMemP : T ∉ (canonMember ℋ Z).powerset := by simpa [Finset.mem_powerset] using hT
          simp [hT, hNotMemP]
      calc ∑ T : Finset X, (if (∃ S ∈ ℋ, S ⊆ Z) ∧ T ⊆ canonMember ℋ Z ∧ 2 ^ k ≤ T.card then
              pBiasedWeight p₀ Z * (q / p₀) ^ T.card else 0)
            ≤ ∑ T : Finset X, (if T ∈ (canonMember ℋ Z).powerset then
                pBiasedWeight p₀ Z * (1 / 16 : ℝ) ^ (2 ^ k) else 0) :=
              Finset.sum_le_sum fun T _ ↦ hTerm T
        _ = ((canonMember ℋ Z).powerset.card : ℝ) *
              (pBiasedWeight p₀ Z * (1 / 16 : ℝ) ^ (2 ^ k)) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
        _ = pBiasedWeight p₀ Z *
              ((2 : ℝ) ^ (canonMember ℋ Z).card * (1 / 16 : ℝ) ^ (2 ^ k)) := by
              rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]; ring
        _ ≤ pBiasedWeight p₀ Z *
              ((2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 16 : ℝ) ^ (2 ^ k)) := by
              gcongr; exact one_le_two
        _ ≤ pBiasedWeight p₀ Z * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left (two_pow_pred_mul_inv_sixteen_pow_le k) hWNonneg
    · simp only [hZ, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity
  calc ∑ W : Finset X, pBiasedWeight p₀ W * (∑ T ∈ badFragments ℋ k W, q ^ T.card)
        ≤ ∑ Z : Finset X, pBiasedWeight p₀ Z * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) :=
          hSum1 ▸ (hSum2.trans (hSum3.trans hSum4))
    _ = (∑ Z : Finset X, pBiasedWeight p₀ Z) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) :=
          (Finset.sum_mul ..).symm
    _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by rw [sum_pBiasedWeight_eq_one, one_mul]

private lemma exists_le_of_weighted_sum_le {α : Type*} [Fintype α] [Nonempty α]
    {w c : α → ℝ} {B : ℝ} (hw : ∀ a, 0 ≤ w a) (hwSum : ∑ a, w a = 1)
    (hAvg : ∑ a, w a * c a ≤ B) : ∃ a, c a ≤ B := by
  obtain ⟨a₀, _, hMin⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  refine ⟨a₀, ?_⟩
  calc c a₀ = (∑ a, w a) * c a₀ := by rw [hwSum, one_mul]
    _ = ∑ a, w a * c a₀ := Finset.sum_mul ..
    _ ≤ ∑ a, w a * c a := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hMin a (Finset.mem_univ a)) (hw a)
    _ ≤ B := hAvg

private lemma one_sub_pow_mem_Icc_of_Ioc {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    1 - (1 - p₀) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp₀.2) (by linarith [hp₀.1])),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp₀.2) k)⟩

/-- **Park–Pham multi-round $p$-biased cover theorem**: if $0 < q$, $p_0 \in (0, 1]$ satisfies
$16 q \le p_0$, and every $S \in \mathcal{H}$ has $|S| \le 2^k - 1$, then $\mathcal{H}$ admits a
cover $\mathcal{G}$ with $q$-cost at most
$\mu_{1 - (1 - p_0)^k}(\langle \mathcal{H} \rangle) + \frac{1}{6}(1 - 4^{-k})$. -/
theorem exists_cover_sum_pow_le_pBiasedMeasure {X : Type*} [Fintype X]
    {q p₀ : ℝ} (hq : 0 < q) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (h16 : 16 * q ≤ p₀) :
    ∀ (k : ℕ) (ℋ : Finset (Finset X)), (∀ S ∈ ℋ, S.card ≤ 2 ^ k - 1) →
      ∃ 𝒢 : Finset (Finset X),
        (∀ S ∈ ℋ, ∃ T ∈ 𝒢, T ⊆ S) ∧
        (∑ T ∈ 𝒢, q ^ T.card) ≤
          pBiasedMeasure (1 - (1 - p₀) ^ k) {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} +
            (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ k)
  | 0, ℋ, hCard => by
    classical
    by_cases hE : (∅ : Finset X) ∈ ℋ
    · refine ⟨{∅}, fun S hS ↦ ⟨∅, Finset.mem_singleton_self ∅, Finset.empty_subset S⟩, ?_⟩
      have hMem : (∅ : Finset X) ∈ {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} := ⟨∅, hE, subset_rfl⟩
      simp [hMem]
    · refine ⟨∅, fun S hS ↦ ?_, by simp [hE]⟩
      have hEmpty : S = ∅ := Finset.card_eq_zero.mp (by simpa using hCard S hS)
      exact absurd (hEmpty ▸ hS) hE
  | k + 1, ℋ, hCard => by
    classical
    have hSmallCard : ∀ W : Finset X, ∀ T ∈ smallFragments ℋ k W, T.card ≤ 2 ^ k - 1 :=
      fun W T hT ↦ (Finset.mem_filter.mp hT).2
    choose 𝒢₁ h𝒢₁Cov h𝒢₁Cost using fun W : Finset X ↦
      exists_cover_sum_pow_le_pBiasedMeasure hq hp₀ h16 k (smallFragments ℋ k W) (hSmallCard W)
    let 𝒢 : Finset X → Finset (Finset X) := fun W ↦ 𝒢₁ W ∪ badFragments ℋ k W
    have hCov : ∀ W : Finset X, ∀ S ∈ ℋ, ∃ U ∈ 𝒢 W, U ⊆ S :=
      fun W ↦ cover_of_small_union_bad ℋ k W (h𝒢₁Cov W)
    set p_k : ℝ := 1 - (1 - p₀) ^ k
    have hp_kIcc : p_k ∈ Set.Icc (0 : ℝ) 1 := one_sub_pow_mem_Icc_of_Ioc hp₀ k
    have hp₀Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.1.le, hp₀.2⟩
    have hCostLe : ∀ W : Finset X,
        (∑ U ∈ 𝒢 W, q ^ U.card) ≤
          (pBiasedMeasure p_k {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}} +
            (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ k)) +
            ∑ T ∈ badFragments ℋ k W, q ^ T.card := fun W ↦ by
      have hULe : (∑ U ∈ 𝒢 W, q ^ U.card) ≤
          (∑ U ∈ 𝒢₁ W, q ^ U.card) + ∑ T ∈ badFragments ℋ k W, q ^ T.card := by
        have hInter : 0 ≤ ∑ U ∈ 𝒢₁ W ∩ badFragments ℋ k W, q ^ U.card :=
          Finset.sum_nonneg fun U _ ↦ pow_nonneg hq.le U.card
        have hUI := Finset.sum_union_inter (s₁ := 𝒢₁ W) (s₂ := badFragments ℋ k W)
          (f := fun U : Finset X ↦ q ^ U.card)
        linarith
      have hSub : {A : Finset X | ∃ T ∈ smallFragments ℋ k W, T ⊆ A} ⊆
          {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}} := fun A ⟨T, hT, hTA⟩ ↦ by
        obtain ⟨S, hSℋ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hT).1
        refine ⟨S, hSℋ, fun x hx ↦ ?_⟩
        by_cases hxW : x ∈ W
        · exact Finset.mem_union_left _ hxW
        · exact Finset.mem_union_right _ (hTA (Finset.mem_sdiff.mpr ⟨hx, hxW⟩))
      have hMeasLe := pBiasedMeasure_mono hp_kIcc hSub
      linarith [h𝒢₁Cost W]
    have hAvg : ∑ W : Finset X, pBiasedWeight p₀ W * (∑ U ∈ 𝒢 W, q ^ U.card) ≤
        pBiasedMeasure (1 - (1 - p₀) ^ (k + 1)) {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} +
          (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
      have hSum1 : ∑ W : Finset X, pBiasedWeight p₀ W * (∑ U ∈ 𝒢 W, q ^ U.card) ≤
          (∑ W : Finset X, pBiasedWeight p₀ W *
              pBiasedMeasure p_k {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}}) +
            (∑ W : Finset X, pBiasedWeight p₀ W * ((1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ k))) +
            ∑ W : Finset X, pBiasedWeight p₀ W * (∑ T ∈ badFragments ℋ k W, q ^ T.card) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun W _ ↦ ?_
        have hW := pBiasedWeight_nonneg hp₀Icc W
        nlinarith [hCostLe W]
      have hCoupl : ∑ W : Finset X, pBiasedWeight p₀ W *
            pBiasedMeasure p_k {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}} =
          pBiasedMeasure (1 - (1 - p₀) ^ (k + 1)) {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} := by
        rw [← pBiasedMeasure_union_coupling p₀ p_k {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}]
        congr 1
        dsimp only [p_k]
        rw [pow_succ]
        ring
      have hConst : ∑ W : Finset X, pBiasedWeight p₀ W * ((1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ k)) =
          (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) := by
        rw [← Finset.sum_mul, sum_pBiasedWeight_eq_one, one_mul]
      have hBad := sum_pBiasedWeight_badFragments_le hq hp₀ h16 k ℋ hCard
      have hErr : (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) =
          (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
        rw [pow_succ]; ring
      linarith
    obtain ⟨W₀, hW₀⟩ := exists_le_of_weighted_sum_le
      (fun W ↦ pBiasedWeight_nonneg hp₀Icc W) (sum_pBiasedWeight_eq_one p₀) hAvg
    exact ⟨𝒢 W₀, hCov W₀, hW₀⟩

end FragmentInduction

/-! ### Logarithmic Measure Lower Bound -/

section MeasureLowerBound

private lemma one_sub_pow_le_nat_mul {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - (1 - p) ^ k ≤ (k : ℝ) * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hPowLe : (1 - p) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
    push_cast
    rw [pow_succ]
    nlinarith [hp.1]

/-- **Park–Pham measure lower bound**: if every $S \in \mathcal{H}$ has $|S| \le \ell$
($\ell \ge 2$) and $\mathcal{H}$ has no cover $\mathcal{G}$ with
$\sum_{T \in \mathcal{G}} q^{|T|} \le 1/2$, then at $p = (64 / \log 2)\, q \log \ell$ (assuming
$p \le 1$), one has $\mu_p(\langle \mathcal{H} \rangle) \ge 1/2$. -/
theorem park_pham_measure_ge_half {X : Type*} [Fintype X]
    (ℋ : Finset (Finset X)) (ℓ : ℕ) (q : ℝ)
    (hℓ : 2 ≤ ℓ) (hq : 0 < q) (hCard : ∀ S ∈ ℋ, S.card ≤ ℓ)
    (hNotSmall : ∀ 𝒢 : Finset (Finset X),
      (∀ S ∈ ℋ, ∃ T ∈ 𝒢, T ⊆ S) → (1 / 2 : ℝ) < ∑ T ∈ 𝒢, q ^ T.card)
    (hpLe : (64 / Real.log 2) * q * Real.log (ℓ : ℝ) ≤ 1) :
    (1 / 2 : ℝ) ≤ pBiasedMeasure ((64 / Real.log 2) * q * Real.log (ℓ : ℝ))
      {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} := by
  set k : ℕ := Nat.log 2 ℓ + 1
  set p₀ : ℝ := 16 * q
  set p : ℝ := (64 / Real.log 2) * q * Real.log (ℓ : ℝ)
  set ℱ : Set (Finset X) := {A : Finset X | ∃ S ∈ ℋ, S ⊆ A}
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLogℓPos : 0 < Real.log (ℓ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < ℓ by omega))
  have hCard2 : ∀ S ∈ ℋ, S.card ≤ 2 ^ k - 1 := fun S hS ↦ by
    have hLt : ℓ < 2 ^ k := Nat.lt_pow_succ_log_self one_lt_two ℓ
    have hSLe := hCard S hS
    omega
  have hkLe : (k : ℝ) ≤ 2 * Real.log (ℓ : ℝ) / Real.log 2 := by
    have hPowLe : (2 : ℝ) ^ Nat.log 2 ℓ ≤ (ℓ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : ℓ ≠ 0)
    have hLogPow : (Nat.log 2 ℓ : ℝ) * Real.log 2 ≤ Real.log (ℓ : ℝ) := by
      have h := Real.log_le_log (pow_pos zero_lt_two _) hPowLe
      rwa [Real.log_pow] at h
    have hLog2Le : Real.log 2 ≤ Real.log (ℓ : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hℓ)
    rw [le_div_iff₀ hLog2]
    dsimp only [k]
    push_cast
    linarith
  have hTwoKp₀Le : 2 * (k : ℝ) * p₀ ≤ p := by
    calc 2 * (k : ℝ) * p₀ = 32 * q * (k : ℝ) := by dsimp only [p₀]; ring
      _ ≤ 32 * q * (2 * Real.log (ℓ : ℝ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left hkLe (by positivity)
      _ = p := by dsimp only [p]; ring
  have hp₀Ioc : p₀ ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨by dsimp only [p₀]; positivity, ?_⟩
    have hkGe1 : (1 : ℝ) ≤ (k : ℝ) := by dsimp only [k]; exact_mod_cast Nat.succ_pos _
    have hp₀Pos : 0 < p₀ := by dsimp only [p₀]; positivity
    nlinarith
  obtain ⟨𝒢, h𝒢Cov, h𝒢Cost⟩ :=
    exists_cover_sum_pow_le_pBiasedMeasure hq hp₀Ioc le_rfl k ℋ hCard2
  have hGtHalf := hNotSmall 𝒢 h𝒢Cov
  set p_k : ℝ := 1 - (1 - p₀) ^ k
  have hp_kIcc : p_k ∈ Set.Icc (0 : ℝ) 1 := one_sub_pow_mem_Icc_of_Ioc hp₀Ioc k
  have hMeasGtThird : (1 / 3 : ℝ) < pBiasedMeasure p_k ℱ := by
    have hErrLe : (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) ≤ 1 / 6 := by
      have hPowNonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      linarith
    linarith
  have hUp : IsUpperSet ℱ := fun _ _ hSub ⟨S, hS, hSA⟩ ↦ ⟨S, hS, hSA.trans hSub⟩
  have hAmp := one_sub_pBiasedMeasure_two_sub_sq_le hUp hp_kIcc
  have hHalfLeTwo : (1 / 2 : ℝ) ≤ pBiasedMeasure (2 * p_k - p_k * p_k) ℱ := by
    have hSub : 1 - pBiasedMeasure p_k ℱ ≤ 2 / 3 := by linarith
    have hNonneg : 0 ≤ 1 - pBiasedMeasure p_k ℱ :=
      sub_nonneg.mpr (pBiasedMeasure_le_one hp_kIcc ℱ)
    have hSq : (1 - pBiasedMeasure p_k ℱ) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by nlinarith
    linarith [show (2 / 3 : ℝ) ^ 2 = 4 / 9 by norm_num]
  have hTwoPkIcc : 2 * p_k - p_k * p_k ∈ Set.Icc (0 : ℝ) 1 := by
    have hEq : 2 * p_k - p_k * p_k = 1 - (1 - p_k) ^ 2 := by ring
    rw [hEq]
    have h1 : 0 ≤ 1 - p_k := sub_nonneg.mpr hp_kIcc.2
    have h2 : 1 - p_k ≤ 1 := by linarith [hp_kIcc.1]
    exact ⟨sub_nonneg.mpr (by nlinarith), sub_le_self 1 (sq_nonneg _)⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [p]; positivity, hpLe⟩
  have hTwoPkLe : 2 * p_k - p_k * p_k ≤ p := by
    have hPkLe : p_k ≤ (k : ℝ) * p₀ := one_sub_pow_le_nat_mul ⟨hp₀Ioc.1.le, hp₀Ioc.2⟩ k
    have hSqNonneg : 0 ≤ p_k * p_k := mul_self_nonneg p_k
    linarith
  exact hHalfLeTwo.trans (monotoneOn_pBiasedMeasure hUp hTwoPkIcc hpIcc hTwoPkLe)

end MeasureLowerBound

end BooleanFunction
