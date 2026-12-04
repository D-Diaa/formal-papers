module

public import PaperLib.InformationTheory.Coding.ShiftRegister.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.TotientSum

/-!
# Euler-Totient Enumeration of Binary Words with Prescribed Rational Complexity

This module studies the level-set counting function
$M_N(w) = |\{\mathcal{S}^N \in \{0, 1\}^N : \Lambda_{\mathcal{S}^N}(N) = w\}|$
for the $N$th rational complexity (equivalently, the $2$-adic complexity $\log_2 w$ for $w \ge 1$)
of finite binary words `Fin N → Fin 2`:

1. **Level-set and sublevel counting (`PaperLib.InformationTheory.rationalComplexityCount`)**:
   defines $M_N(w)$, proves equivalence with $2$-adic complexity level sets for $w \ge 1$, relates
   partial sums $\sum_{w=1}^W M_N(w)$ to sublevel cardinalities
   $\{\mathcal{S}^N : \Lambda \le W\}$, and establishes the partition identity
   $\sum_{w=1}^{2^{N-1}} M_N(w) = 2^N$ for $N \ge 1$.
2. **Reduced representations and universal Euler-totient bound
   (`PaperLib.InformationTheory.reducedRationalReps`,
   `PaperLib.InformationTheory.totientComplexityWeight`)**:
   enumerates coprime rational representations $(q, f) \in \mathbb{Z}^2$ with $q > 0$ odd,
   $\gcd(q, f) = 1$, and $\max(q, |f|) = w$, proves their exact cardinality is $2 \varphi(w)$ for
   even $w \ge 1$ and $3 \varphi(w)$ for odd $w \ge 1$, and deduces the universal upper bounds
   $M_N(w) \le (2 \text{ or } 3)\varphi(w)$ and $\sum_{w=1}^W M_N(w) \le 3 W^2$.
3. **Exact Tian--Qi enumeration and sharpness**: proves that when $N \ge 2$ and
   $1 \le w \le 2^{(N-1)/2}$ (equivalently $2 w^2 \le 2^N$), every coprime pair of cost $\le w$ is
   minimal for the unique length-$N$ word it represents, yielding $M_N(w) = 2 \varphi(w)$ for even
   $w$ and $3 \varphi(w)$ for odd $w$, together with sharpness witnesses $M_1(1) = 2 \ne 3$ and
   $M_3(3) = 2 \ne 6$.
4. **Dyadic totient identity and quadratic cumulative asymptotic**: establishes
   $\sum_{w=1}^W \text{weight}(w) + \sum_{w=1}^{\lfloor W/2 \rfloor} \varphi(2w) = 3 \Phi(W)$,
   unfolds $\sum_{w=1}^{\lfloor W/2 \rfloor} \varphi(2w) = \sum_{j=1}^{\lfloor \log_2 W \rfloor}
   \Phi(\lfloor W / 2^j \rfloor)$, and combines Mertens' totient asymptotic with geometric tail
   estimates to prove $\left|\sum_{w=1}^W M_N(w) - \frac{8}{\pi^2} W^2\right| \le C W \log W$ for
   $2 \le W \le 2^{(N-1)/2}$.

## Main definitions

* `PaperLib.InformationTheory.rationalComplexityCount`: level-set count $M_N(w)$ of finite binary
  words with rational complexity `w`.
* `PaperLib.InformationTheory.totientComplexityWeight`: Euler-totient complexity weight equal to
  $2 \varphi(w)$ for even $w$ and $3 \varphi(w)$ for odd $w$.
* `PaperLib.InformationTheory.reducedRationalReps`: finite set of coprime rational representation
  pairs `(q, f) ∈ ℤ × ℤ` with odd `q > 0` and cost `w`.

## Main results

* `PaperLib.InformationTheory.rationalComplexityCount_eq_card_twoAdicComplexity`,
  `PaperLib.InformationTheory.sum_rationalComplexityCount_Icc_eq_card_le`,
  `PaperLib.InformationTheory.sum_rationalComplexityCount_Icc`: $2$-adic complexity reformulation,
  sublevel cumulative sum, and total word count $2^N$.
* `PaperLib.InformationTheory.card_reducedRationalReps`,
  `PaperLib.InformationTheory.rationalComplexityCount_le_totientComplexityWeight`,
  `PaperLib.InformationTheory.rationalComplexityCount_le_totient`,
  `PaperLib.InformationTheory.sum_rationalComplexityCount_le_three_mul_sq`: reduced representation
  enumeration, universal totient upper bound, and quadratic sublevel bound.
* `PaperLib.InformationTheory.two_mul_sq_le_two_pow_iff`,
  `PaperLib.InformationTheory.isMinRationalRep_of_gcd_eq_one_of_two_mul_sq_le`,
  `PaperLib.InformationTheory.rationalComplexityCount_eq_totient_of_two_mul_sq_le`,
  `PaperLib.InformationTheory.rationalComplexityCount_eq_totient`,
  `PaperLib.InformationTheory.rationalComplexityCount_one_one`,
  `PaperLib.InformationTheory.rationalComplexityCount_three_three`: exact Tian--Qi enumeration for
  $w \le 2^{(N-1)/2}$ and hypothesis-sharpness evaluations.
* `PaperLib.InformationTheory.sum_totientComplexityWeight_eq`,
  `PaperLib.InformationTheory.sum_totient_two_mul_eq_dyadic`,
  `PaperLib.InformationTheory.sum_totientComplexityWeight_add_dyadic_eq`,
  `PaperLib.InformationTheory.exists_abs_sum_totientComplexityWeight_sub_le`,
  `PaperLib.InformationTheory.exists_abs_sum_rationalComplexityCount_sub_le`: dyadic totient
  decomposition and $(8 / \pi^2) W^2 + O(W \log W)$ cumulative asymptotic.

## References

* H. Xiong, L. Qu, and C. Li, *A new method to compute the 2-adic complexity of binary sequences*,
  IEEE Trans. Inform. Theory **60** (2014), 2399–2406, doi:10.1109/TIT.2014.2304451.
* Y. Sun, Q. Wang, and T. Yan, *The exact autocorrelation distribution and 2-adic complexity of a
  class of binary sequences with almost optimal autocorrelation*, Cryptography and Communications
  (2017), doi:10.1007/s12095-017-0233-x.
* R. Hofer and A. Winterhof, *On the 2-adic complexity of the two-prime generator*,
  IEEE Trans. Inform. Theory (2018), doi:10.1109/TIT.2018.2811507.
-/

public section

namespace PaperLib.InformationTheory

/-! ### Rational Complexity Level-Set Counting Function -/

section ComplexityCount

/-- Number $M_N(w)$ of binary words `s : Fin N → Fin 2` whose rational complexity equals `w`. -/
noncomputable def rationalComplexityCount (N w : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin N → Fin 2 ↦ rationalComplexity s = w).card

/-- Defining equation for `rationalComplexityCount`. -/
theorem rationalComplexityCount_def (N w : ℕ) :
    rationalComplexityCount N w =
      (Finset.univ.filter fun s : Fin N → Fin 2 ↦ rationalComplexity s = w).card := by rfl

/-- No finite binary word has rational complexity `0`. -/
@[simp, grind =]
theorem rationalComplexityCount_zero_right (N : ℕ) : rationalComplexityCount N 0 = 0 := by
  rw [rationalComplexityCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _
  have h1 := one_le_rationalComplexity s
  omega

/-- For `1 ≤ w`, counting length-`N` binary words with `rationalComplexity s = w` agrees with
counting words with `twoAdicComplexity s = log₂ w`. -/
theorem rationalComplexityCount_eq_card_twoAdicComplexity (N : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    rationalComplexityCount N w =
      (Finset.univ.filter fun s : Fin N → Fin 2 ↦ twoAdicComplexity s = Real.logb 2 w).card := by
  rw [rationalComplexityCount_def]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoAdicComplexity_eq_logb_iff hw]

/-- Summing `rationalComplexityCount N w` over `1 ≤ w ≤ W` counts all length-`N` binary words of
rational complexity at most `W`. -/
theorem sum_rationalComplexityCount_Icc_eq_card_le (N W : ℕ) :
    ∑ w ∈ Finset.Icc 1 W, rationalComplexityCount N w =
      (Finset.univ.filter fun s : Fin N → Fin 2 ↦ rationalComplexity s ≤ W).card := by
  simp_rw [rationalComplexityCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨_, hwW⟩, hsw⟩ ↦ hsw ▸ hwW,
      fun hsW ↦ ⟨rationalComplexity s, ⟨one_le_rationalComplexity s, hsW⟩, rfl⟩⟩
  · intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    exact hs₁.symm.trans hs₂

/-- For `1 ≤ N`, summing `rationalComplexityCount N w` over `1 ≤ w ≤ 2 ^ (N - 1)` accounts for all
`2 ^ N` binary words of length `N`. -/
theorem sum_rationalComplexityCount_Icc {N : ℕ} (hN : 1 ≤ N) :
    ∑ w ∈ Finset.Icc 1 (2 ^ (N - 1)), rationalComplexityCount N w = 2 ^ N := by
  rw [sum_rationalComplexityCount_Icc_eq_card_le]
  have huniv :
      (Finset.univ.filter fun s : Fin N → Fin 2 ↦ rationalComplexity s ≤ 2 ^ (N - 1)) =
        Finset.univ :=
    Finset.filter_true_of_mem fun s _ ↦ rationalComplexity_le_two_pow_sub_one hN s
  rw [huniv, Finset.card_univ, Fintype.card_pi]
  simp

end ComplexityCount

/-! ### Totient Complexity Weight and Reduced Rational Representations -/

section TotientBound

/-- Euler-totient complexity weight equal to `2 * φ(w)` for even `w` and `3 * φ(w)` for odd `w`. -/
def totientComplexityWeight (w : ℕ) : ℕ :=
  (if Even w then 2 else 3) * w.totient

/-- Defining equation for `totientComplexityWeight`. -/
theorem totientComplexityWeight_def (w : ℕ) :
    totientComplexityWeight w = (if Even w then 2 else 3) * w.totient := by rfl

@[simp, grind =]
theorem totientComplexityWeight_zero : totientComplexityWeight 0 = 0 := by
  simp [totientComplexityWeight_def]

@[simp, grind =]
theorem totientComplexityWeight_one : totientComplexityWeight 1 = 3 := by
  simp [totientComplexityWeight_def]

/-- For even `w`, `totientComplexityWeight w = 2 * w.totient`. -/
theorem totientComplexityWeight_of_even {w : ℕ} (hw : Even w) :
    totientComplexityWeight w = 2 * w.totient := by
  simp [totientComplexityWeight_def, hw]

/-- For odd `w`, `totientComplexityWeight w = 3 * w.totient`. -/
theorem totientComplexityWeight_of_odd {w : ℕ} (hw : Odd w) :
    totientComplexityWeight w = 3 * w.totient := by
  simp [totientComplexityWeight_def, Nat.not_even_iff_odd.mpr hw]

/-- Finite set of reduced rational representation pairs `(q, f) ∈ ℤ × ℤ` of cost `w`, satisfying
`0 < q`, `Odd q`, `Int.gcd q f = 1`, and `rationalRepCost q f = w`. -/
def reducedRationalReps (w : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (1 : ℤ) (w : ℤ)) ×ˢ (Finset.Icc (-(w : ℤ)) (w : ℤ))).filter
    fun p ↦ Odd p.1 ∧ Int.gcd p.1 p.2 = 1 ∧ rationalRepCost p.1 p.2 = w

/-- Defining equation for `reducedRationalReps`. -/
theorem reducedRationalReps_def (w : ℕ) :
    reducedRationalReps w =
      ((Finset.Icc (1 : ℤ) (w : ℤ)) ×ˢ (Finset.Icc (-(w : ℤ)) (w : ℤ))).filter
        fun p ↦ Odd p.1 ∧ Int.gcd p.1 p.2 = 1 ∧ rationalRepCost p.1 p.2 = w := by rfl

@[simp, grind =]
theorem mem_reducedRationalReps {w : ℕ} {p : ℤ × ℤ} :
    p ∈ reducedRationalReps w ↔
      0 < p.1 ∧ Odd p.1 ∧ Int.gcd p.1 p.2 = 1 ∧ rationalRepCost p.1 p.2 = w := by
  rw [reducedRationalReps_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨fun ⟨⟨_hq, _⟩, hodd, hgcd, hcost⟩ ↦ ⟨by omega, hodd, hgcd, hcost⟩, ?_⟩
  rintro ⟨hq_pos, hodd, hgcd, hcost⟩
  have hmax : (w : ℤ) = max p.1 |p.2| := by
    rw [← hcost, natCast_rationalRepCost_of_nonneg hq_pos.le]
  have hq_le : p.1 ≤ (w : ℤ) := hmax.symm ▸ le_max_left p.1 |p.2|
  have hf_bounds := abs_le.mp (hmax.symm ▸ le_max_right p.1 |p.2|)
  exact ⟨⟨⟨by omega, hq_le⟩, hf_bounds⟩, hodd, hgcd, hcost⟩

@[simp, grind =]
theorem reducedRationalReps_zero : reducedRationalReps 0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨hq, _, _, hcost⟩ := mem_reducedRationalReps.mp hp
  rw [rationalRepCost_apply] at hcost
  have h1 : 1 ≤ p.1.natAbs := Int.natAbs_pos.mpr hq.ne'
  have h2 : p.1.natAbs ≤ max p.1.natAbs p.2.natAbs := le_max_left _ _
  omega

private def totativesIco (w : ℕ) : Finset ℕ :=
  (Finset.Ico 1 w).filter fun x ↦ Nat.Coprime x w

private lemma card_totativesIco {w : ℕ} (hw : 2 ≤ w) : (totativesIco w).card = w.totient := by
  rw [totativesIco, Nat.totient_eq_card_coprime]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Nat.coprime_comm]
  refine ⟨fun ⟨⟨_, hxw⟩, hcop⟩ ↦ ⟨hxw, hcop⟩, fun ⟨hxw, hcop⟩ ↦ ⟨⟨?_, hxw⟩, hcop⟩⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [Nat.coprime_zero_right] at hcop; omega
  · omega

private lemma odd_of_mem_totativesIco_of_even {w x : ℕ} (hw : Even w) (hx : x ∈ totativesIco w) :
    Odd x := by
  rw [totativesIco, Finset.mem_filter] at hx
  rcases Nat.even_or_odd x with hex | hox
  · exfalso
    have hdvd : 2 ∣ Nat.gcd x w := Nat.dvd_gcd hex.two_dvd hw.two_dvd
    rw [hx.2.gcd_eq_one] at hdvd; omega
  · exact hox

private lemma two_mul_card_odd_totativesIco {w : ℕ} (hw : 3 ≤ w) (hodd : Odd w) :
    2 * ((totativesIco w).filter Odd).card = w.totient := by
  have hunion : totativesIco w = (totativesIco w).filter Odd ∪ (totativesIco w).filter Even := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (Nat.even_or_odd x).symm.imp (fun ho ↦ ⟨hx, ho⟩) (fun he ↦ ⟨hx, he⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint ((totativesIco w).filter Odd) ((totativesIco w).filter Even) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hx₁).2) (Finset.mem_filter.mp hx₂).2
  have hpart :
      w.totient = ((totativesIco w).filter Odd).card + ((totativesIco w).filter Even).card := by
    conv_lhs => rw [← card_totativesIco (by omega), hunion]
    exact Finset.card_union_of_disjoint hdisj
  have hbij : ((totativesIco w).filter Odd).card = ((totativesIco w).filter Even).card := by
    refine Finset.card_bij (fun x _ ↦ w - x) ?_ ?_ ?_
    · intro x hx
      simp only [totativesIco, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      rcases hx with ⟨⟨⟨_, hxw⟩, hcop⟩, ⟨b, rfl⟩⟩
      rcases hodd with ⟨a, rfl⟩
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ⟨a - b, by omega⟩⟩
      simpa [Nat.coprime_comm] using (Nat.coprime_self_sub_right hxw.le).mpr hcop.symm
    · intro x₁ hx₁ x₂ hx₂ _
      simp only [totativesIco, Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      omega
    · intro y hy
      simp only [totativesIco, Finset.mem_filter, Finset.mem_Ico] at hy
      rcases hy with ⟨⟨⟨_, hyw⟩, hcop⟩, ⟨b, rfl⟩⟩
      rcases hodd with ⟨a, rfl⟩
      refine ⟨2 * a + 1 - (b + b), ?_, by omega⟩
      simp only [totativesIco, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ⟨a - b, by omega⟩⟩
      simpa [Nat.coprime_comm] using (Nat.coprime_self_sub_right hyw.le).mpr hcop.symm
  omega

private lemma mem_reducedRationalReps_cases {w : ℕ} (hw : 2 ≤ w) {p : ℤ × ℤ}
    (hp : p ∈ reducedRationalReps w) :
    (p.1 = (w : ℤ) ∧ p.2 ≠ 0 ∧ p.2.natAbs < w ∧ Nat.Coprime p.2.natAbs w) ∨
      (p.1 < (w : ℤ) ∧ (p.2 = (w : ℤ) ∨ p.2 = -(w : ℤ)) ∧ Odd p.1.natAbs ∧
        Nat.Coprime p.1.natAbs w) := by
  obtain ⟨hq_pos, hq_odd, hgcd, hcost⟩ := mem_reducedRationalReps.mp hp
  rw [rationalRepCost_apply] at hcost
  have hq_nat : (p.1.natAbs : ℤ) = p.1 := Int.natAbs_of_nonneg hq_pos.le
  have hf_ne : p.2 ≠ 0 := fun hf0 ↦ by
    rw [hf0, Int.gcd_zero_right] at hgcd
    rw [hf0, hgcd, Int.natAbs_zero, Nat.max_zero] at hcost; omega
  have hneq_abs : p.1.natAbs ≠ p.2.natAbs := fun heq ↦ by
    have hdvd1 : p.1.natAbs ∣ Int.gcd p.1 p.2 := Nat.dvd_gcd dvd_rfl (heq ▸ dvd_rfl)
    rw [hgcd, Nat.dvd_one] at hdvd1
    rw [← heq, hdvd1, max_self] at hcost; omega
  rcases le_total p.2.natAbs p.1.natAbs with hle | hle
  · left
    have hqw : p.1.natAbs = w := by rwa [max_eq_left hle] at hcost
    exact ⟨by rw [← hq_nat, hqw], hf_ne, lt_of_le_of_ne (hle.trans_eq hqw) (hqw ▸ hneq_abs).symm,
      by rw [Nat.Coprime, ← hqw, Nat.gcd_comm]; exact hgcd⟩
  · right
    have hfw : p.2.natAbs = w := by rwa [max_eq_right hle] at hcost
    have hq_lt : p.1.natAbs < w := lt_of_le_of_ne (hle.trans_eq hfw) (hfw ▸ hneq_abs)
    have hq_lt_int : p.1 < (w : ℤ) := by rw [← hq_nat]; exact_mod_cast hq_lt
    have habs : |p.2| = (w : ℤ) := (Int.natCast_natAbs p.2).symm.trans (by rw [hfw])
    exact ⟨hq_lt_int, (abs_eq (by positivity)).mp habs, Int.natAbs_odd.mpr hq_odd,
      by rw [Nat.Coprime, ← hfw]; exact hgcd⟩

private lemma odd_natCast_int {x : ℕ} (hx : Odd x) : Odd (x : ℤ) := by
  rcases hx with ⟨k, rfl⟩
  exact ⟨(k : ℤ), by push_cast; ring⟩

private lemma mk_left_mem_reducedRationalReps {x w : ℕ} {f : ℤ} (hx1 : 1 ≤ x) (hxw : x < w)
    (hx_odd : Odd x) (hcop : Nat.Coprime x w) (hf_abs : f.natAbs = w) :
    ((x : ℤ), f) ∈ reducedRationalReps w := by
  rw [mem_reducedRationalReps]
  dsimp only
  refine ⟨Nat.cast_pos.mpr hx1, odd_natCast_int hx_odd, ?_, ?_⟩
  · rw [Int.gcd, Int.natAbs_natCast, hf_abs]; exact hcop
  · rw [rationalRepCost_apply, Int.natAbs_natCast, hf_abs, max_eq_right hxw.le]

private lemma card_reducedRationalReps_of_even {w : ℕ} (hw : 2 ≤ w) (heven : Even w) :
    (reducedRationalReps w).card = 2 * w.totient := by
  let Bpos : Finset (ℤ × ℤ) := (totativesIco w).image fun x : ℕ ↦ ((x : ℤ), (w : ℤ))
  let Bneg : Finset (ℤ × ℤ) := (totativesIco w).image fun x : ℕ ↦ ((x : ℤ), -(w : ℤ))
  have heq : reducedRationalReps w = Bpos ∪ Bneg := by
    ext p
    simp only [Finset.mem_union, Bpos, Bneg, Finset.mem_image, totativesIco, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · intro hp
      rcases mem_reducedRationalReps_cases hw hp with ⟨hqw, -⟩ | ⟨hq_lt, hfpm, _, hcop⟩
      · exfalso
        have hq_odd := (mem_reducedRationalReps.mp hp).2.1
        rw [hqw] at hq_odd
        rcases heven with ⟨k, rfl⟩; rcases hq_odd with ⟨m, hm⟩; omega
      · have hq_pos := (mem_reducedRationalReps.mp hp).1
        have hq_eq : (p.1.natAbs : ℤ) = p.1 := Int.natAbs_of_nonneg hq_pos.le
        have hq1 : 1 ≤ p.1.natAbs := Int.natAbs_pos.mpr hq_pos.ne'
        have hqw : p.1.natAbs < w := by zify; rw [abs_of_pos hq_pos]; exact hq_lt
        exact hfpm.imp (fun hf ↦ ⟨p.1.natAbs, ⟨⟨hq1, hqw⟩, hcop⟩, Prod.ext hq_eq hf.symm⟩)
          (fun hf ↦ ⟨p.1.natAbs, ⟨⟨hq1, hqw⟩, hcop⟩, Prod.ext hq_eq hf.symm⟩)
    · rintro (⟨x, ⟨⟨hx1, hxw⟩, hcop⟩, rfl⟩ | ⟨x, ⟨⟨hx1, hxw⟩, hcop⟩, rfl⟩)
      · exact mk_left_mem_reducedRationalReps hx1 hxw
          (odd_of_mem_totativesIco_of_even heven
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx1, hxw⟩, hcop⟩))
          hcop (Int.natAbs_natCast w)
      · exact mk_left_mem_reducedRationalReps hx1 hxw
          (odd_of_mem_totativesIco_of_even heven
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx1, hxw⟩, hcop⟩))
          hcop (by simp)
  have hdisj : Disjoint Bpos Bneg := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Bpos, Bneg, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, heq2⟩
    have hw0 : (w : ℤ) = -(w : ℤ) := (Prod.mk.inj heq2).2.symm; omega
  have hinj1 : Function.Injective (fun x : ℕ ↦ ((x : ℤ), (w : ℤ))) :=
    fun _ _ h ↦ Int.ofNat.inj (Prod.mk.inj h).1
  have hinj2 : Function.Injective (fun x : ℕ ↦ ((x : ℤ), -(w : ℤ))) :=
    fun _ _ h ↦ Int.ofNat.inj (Prod.mk.inj h).1
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2, card_totativesIco hw, two_mul]

private lemma card_reducedRationalReps_of_odd {w : ℕ} (hw : 3 ≤ w) (hodd : Odd w) :
    (reducedRationalReps w).card = 3 * w.totient := by
  let Apos : Finset (ℤ × ℤ) := (totativesIco w).image fun x : ℕ ↦ ((w : ℤ), (x : ℤ))
  let Aneg : Finset (ℤ × ℤ) := (totativesIco w).image fun x : ℕ ↦ ((w : ℤ), -(x : ℤ))
  let Bpos : Finset (ℤ × ℤ) := ((totativesIco w).filter Odd).image fun x : ℕ ↦ ((x : ℤ), (w : ℤ))
  let Bneg : Finset (ℤ × ℤ) := ((totativesIco w).filter Odd).image fun x : ℕ ↦ ((x : ℤ), -(w : ℤ))
  have hw_odd_int : Odd (w : ℤ) := odd_natCast_int hodd
  have heq : reducedRationalReps w = (Apos ∪ Aneg) ∪ (Bpos ∪ Bneg) := by
    ext p
    simp only [Finset.mem_union, Apos, Aneg, Bpos, Bneg, Finset.mem_image, totativesIco,
      Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro hp
      rcases mem_reducedRationalReps_cases (by omega) hp with
          ⟨hqw, hf_ne, hflt, hcop⟩ | ⟨hq_lt, hfpm, hq_odd, hcop⟩
      · left
        have hf1 : 1 ≤ p.2.natAbs := Int.natAbs_pos.mpr hf_ne
        rcases lt_or_gt_of_ne hf_ne with hf_neg | hf_pos
        · right
          refine ⟨p.2.natAbs, ⟨⟨hf1, hflt⟩, hcop⟩, Prod.ext hqw.symm ?_⟩
          have habs : (p.2.natAbs : ℤ) = -p.2 :=
            (Int.natCast_natAbs p.2).trans (abs_of_neg hf_neg)
          linarith
        · left
          exact ⟨p.2.natAbs, ⟨⟨hf1, hflt⟩, hcop⟩,
            Prod.ext hqw.symm (Int.natAbs_of_nonneg hf_pos.le)⟩
      · right
        have hq_pos := (mem_reducedRationalReps.mp hp).1
        have hq_eq : (p.1.natAbs : ℤ) = p.1 := Int.natAbs_of_nonneg hq_pos.le
        have hq1 : 1 ≤ p.1.natAbs := Int.natAbs_pos.mpr hq_pos.ne'
        have hqw : p.1.natAbs < w := by zify; rw [abs_of_pos hq_pos]; exact hq_lt
        exact hfpm.imp (fun hf ↦ ⟨p.1.natAbs, ⟨⟨⟨hq1, hqw⟩, hcop⟩, hq_odd⟩, Prod.ext hq_eq hf.symm⟩)
          (fun hf ↦ ⟨p.1.natAbs, ⟨⟨⟨hq1, hqw⟩, hcop⟩, hq_odd⟩, Prod.ext hq_eq hf.symm⟩)
    · rintro ((⟨x, ⟨⟨_, hxw⟩, hcop⟩, rfl⟩ | ⟨x, ⟨⟨_, hxw⟩, hcop⟩, rfl⟩) |
          (⟨x, ⟨⟨⟨hx1, hxw⟩, hcop⟩, hx_odd⟩, rfl⟩ | ⟨x, ⟨⟨⟨hx1, hxw⟩, hcop⟩, hx_odd⟩, rfl⟩))
      · rw [mem_reducedRationalReps]; dsimp only
        exact ⟨by positivity, hw_odd_int,
          by rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_comm]; exact hcop,
          by rw [rationalRepCost_apply, Int.natAbs_natCast, Int.natAbs_natCast, max_eq_left hxw.le]⟩
      · rw [mem_reducedRationalReps]; dsimp only
        exact ⟨by positivity, hw_odd_int,
          by rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm];
             exact hcop,
          by rw [rationalRepCost_apply, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast,
               max_eq_left hxw.le]⟩
      · exact mk_left_mem_reducedRationalReps hx1 hxw hx_odd hcop (Int.natAbs_natCast w)
      · exact mk_left_mem_reducedRationalReps hx1 hxw hx_odd hcop (by simp)
  have hdisj_AB : Disjoint (Apos ∪ Aneg) (Bpos ∪ Bneg) := by
    refine Finset.disjoint_left.mpr fun p hpA hpB ↦ ?_
    have hp1A : p.1 = (w : ℤ) := by
      simp only [Finset.mem_union, Apos, Aneg, Finset.mem_image] at hpA
      rcases hpA with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    have hp1B : p.1 < (w : ℤ) := by
      simp only [Finset.mem_union, Bpos, Bneg, Finset.mem_image, totativesIco, Finset.mem_filter,
        Finset.mem_Ico] at hpB
      rcases hpB with ⟨x, ⟨⟨⟨_, hxw⟩, _⟩, _⟩, rfl⟩ | ⟨x, ⟨⟨⟨_, hxw⟩, _⟩, _⟩, rfl⟩ <;>
        exact Nat.cast_lt.mpr hxw
    omega
  have hdisj_A : Disjoint Apos Aneg := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Apos, Aneg, Finset.mem_image, totativesIco, Finset.mem_filter,
      Finset.mem_Ico] at hp₁ hp₂
    rcases hp₁ with ⟨x₁, ⟨⟨hx1, _⟩, _⟩, rfl⟩; rcases hp₂ with ⟨x₂, _, heq2⟩
    have h2 : -(x₂ : ℤ) = (x₁ : ℤ) := (Prod.mk.inj heq2).2; omega
  have hdisj_B : Disjoint Bpos Bneg := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Bpos, Bneg, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, heq2⟩
    have hw0 : -(w : ℤ) = (w : ℤ) := (Prod.mk.inj heq2).2; omega
  have hinjA1 : Function.Injective (fun x : ℕ ↦ ((w : ℤ), (x : ℤ))) :=
    fun _ _ h ↦ Int.ofNat.inj (Prod.mk.inj h).2
  have hinjA2 : Function.Injective (fun x : ℕ ↦ ((w : ℤ), -(x : ℤ))) :=
    fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp (Prod.mk.inj h).2)
  have hinjB1 : Function.Injective (fun x : ℕ ↦ ((x : ℤ), (w : ℤ))) :=
    fun _ _ h ↦ Int.ofNat.inj (Prod.mk.inj h).1
  have hinjB2 : Function.Injective (fun x : ℕ ↦ ((x : ℤ), -(w : ℤ))) :=
    fun _ _ h ↦ Int.ofNat.inj (Prod.mk.inj h).1
  rw [heq, Finset.card_union_of_disjoint hdisj_AB, Finset.card_union_of_disjoint hdisj_A,
    Finset.card_union_of_disjoint hdisj_B, Finset.card_image_of_injective _ hinjA1,
    Finset.card_image_of_injective _ hinjA2, Finset.card_image_of_injective _ hinjB1,
    Finset.card_image_of_injective _ hinjB2, card_totativesIco (by omega)]
  have hodd_card := two_mul_card_odd_totativesIco hw hodd
  omega

/-- For every `1 ≤ w`, the number of reduced rational representations of cost `w` equals
`totientComplexityWeight w`. -/
theorem card_reducedRationalReps {w : ℕ} (hw : 1 ≤ w) :
    (reducedRationalReps w).card = totientComplexityWeight w := by
  rcases eq_or_lt_of_le hw with rfl | hw2
  · have h1 : reducedRationalReps 1 = {(1, -1), (1, 0), (1, 1)} := by
      ext ⟨q, f⟩
      simp only [mem_reducedRationalReps, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hq, _, _, hcost⟩
        rw [rationalRepCost_apply] at hcost
        have hq_le : q.natAbs ≤ 1 := (le_max_left _ _).trans_eq hcost
        have hf_le : f.natAbs ≤ 1 := (le_max_right _ _).trans_eq hcost
        have hq1 : q = 1 := by zify at hq_le; rw [abs_of_pos hq] at hq_le; omega
        have hf_abs : -1 ≤ f ∧ f ≤ 1 := abs_le.mp (by zify at hf_le; exact hf_le)
        omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [odd_one]
    rw [h1, totientComplexityWeight_one]
    decide
  · rcases Nat.even_or_odd w with heven | hodd
    · rw [card_reducedRationalReps_of_even hw2 heven, totientComplexityWeight_of_even heven]
    · have hw3 : 3 ≤ w := by rcases hodd with ⟨k, rfl⟩; omega
      rw [card_reducedRationalReps_of_odd hw3 hodd, totientComplexityWeight_of_odd hodd]

private noncomputable def seqOfRep (N : ℕ) (p : ℤ × ℤ) : Fin N → Fin 2 :=
  if h : 0 < p.1 ∧ Odd p.1 then
    (existsUnique_isRationalRep N (q := p.1) (f := p.2) h.1 h.2).choose
  else 0

private lemma isRationalRep_seqOfRep (N : ℕ) {p : ℤ × ℤ} (hq : 0 < p.1) (hodd : Odd p.1) :
    IsRationalRep (seqOfRep N p) p.1 p.2 := by
  simp only [seqOfRep, hq, hodd, and_self, ↓reduceDIte]
  exact (existsUnique_isRationalRep N (q := p.1) (f := p.2) hq hodd).choose_spec.1

private lemma seqOfRep_eq_of_isRationalRep {N : ℕ} {s : Fin N → Fin 2} {p : ℤ × ℤ}
    (hrep : IsRationalRep s p.1 p.2) : seqOfRep N p = s := by
  obtain ⟨hq, hodd, _⟩ := isRationalRep_iff.mp hrep
  exact eq_of_isRationalRep (isRationalRep_seqOfRep N hq hodd) hrep

private lemma filter_rationalComplexity_subset_image (N w : ℕ) :
    (Finset.univ.filter fun s : Fin N → Fin 2 ↦ rationalComplexity s = w) ⊆
      (reducedRationalReps w).image (seqOfRep N) := by
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  obtain ⟨q, f, hmin⟩ := exists_isMinRationalRep s
  have hgcd : Int.gcd q f = 1 := hmin.gcd_eq_one
  obtain ⟨hrep, hcost⟩ := isMinRationalRep_iff.mp hmin
  obtain ⟨hq_pos, hq_odd, _⟩ := isRationalRep_iff.mp hrep
  exact Finset.mem_image.mpr
    ⟨(q, f), mem_reducedRationalReps.mpr ⟨hq_pos, hq_odd, hgcd, hcost.trans hs⟩,
      seqOfRep_eq_of_isRationalRep hrep⟩

/-- Universal upper bound: for all `N` and `w`, `rationalComplexityCount N w` never exceeds
`totientComplexityWeight w`. -/
theorem rationalComplexityCount_le_totientComplexityWeight (N w : ℕ) :
    rationalComplexityCount N w ≤ totientComplexityWeight w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · calc
      rationalComplexityCount N w
        ≤ ((reducedRationalReps w).image (seqOfRep N)).card :=
          Finset.card_le_card (filter_rationalComplexity_subset_image N w)
      _ ≤ (reducedRationalReps w).card := Finset.card_image_le
      _ = totientComplexityWeight w := card_reducedRationalReps (Nat.one_le_iff_ne_zero.mpr hw0)

/-- Universal Euler-totient upper bound: for all `N` and `1 ≤ w`,
`rationalComplexityCount N w ≤ (if Even w then 2 else 3) * w.totient`. -/
theorem rationalComplexityCount_le_totient (N : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    rationalComplexityCount N w ≤ (if Even w then 2 else 3) * w.totient := by
  calc
    rationalComplexityCount N w
      ≤ ((reducedRationalReps w).image (seqOfRep N)).card :=
        Finset.card_le_card (filter_rationalComplexity_subset_image N w)
    _ ≤ (reducedRationalReps w).card := Finset.card_image_le
    _ = (if Even w then 2 else 3) * w.totient := by
        rw [card_reducedRationalReps hw, totientComplexityWeight_def]

/-- Elementary quadratic sublevel bound: for all `N` and `W`, the number of binary words of length
`N` with rational complexity at most `W` is at most `3 * W ^ 2`. -/
theorem sum_rationalComplexityCount_le_three_mul_sq (N W : ℕ) :
    ∑ w ∈ Finset.Icc 1 W, rationalComplexityCount N w ≤ 3 * W ^ 2 := by
  calc
    ∑ w ∈ Finset.Icc 1 W, rationalComplexityCount N w
      ≤ ∑ w ∈ Finset.Icc 1 W, 3 * w.totient := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        refine (rationalComplexityCount_le_totientComplexityWeight N w).trans ?_
        rw [totientComplexityWeight_def]; split_ifs <;> omega
    _ = 3 * Nat.totientPartialSum W := by rw [Nat.totientPartialSum_def, Finset.mul_sum]
    _ ≤ 3 * W ^ 2 := Nat.mul_le_mul_left 3 (Nat.totientPartialSum_le W)

end TotientBound

/-! ### Exact Tian–Qi Enumeration and Hypothesis Sharpness -/

section ExactEnumeration

/-- For natural numbers `N` and `w`, `2 * w ^ 2 ≤ 2 ^ N` holds if and only if
`(w : ℝ) ≤ 2 ^ (((N : ℝ) - 1) / 2)`. -/
theorem two_mul_sq_le_two_pow_iff {N w : ℕ} :
    2 * w ^ 2 ≤ 2 ^ N ↔ (w : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) - 1) / 2) := by
  have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hrpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) - 1) / 2) := Real.rpow_nonneg (by norm_num) _
  have hsq_rpow : (2 : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / 2)) ^ 2 = (2 : ℝ) ^ N := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((N : ℝ) - 1) / 2 * (2 : ℕ) = (N : ℝ) - 1 := by push_cast; ring
    rw [hexp]
    calc
      (2 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - 1)
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - 1) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((1 : ℝ) + ((N : ℝ) - 1)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 ((N : ℝ) - 1)).symm
      _ = (2 : ℝ) ^ (N : ℝ) := by congr 1; ring
      _ = (2 : ℝ) ^ N := Real.rpow_natCast 2 N
  constructor
  · intro h
    have hR : 2 * (w : ℝ) ^ 2 ≤ (2 : ℝ) ^ N := by exact_mod_cast h
    exact (sq_le_sq₀ hw0 hrpow0).mp (by linarith [hsq_rpow])
  · intro h
    have hsq := (sq_le_sq₀ hw0 hrpow0).mpr h
    have hR : 2 * (w : ℝ) ^ 2 ≤ (2 : ℝ) ^ N := by linarith [hsq_rpow]
    exact_mod_cast hR

private lemma eq_of_isRationalRep_of_two_mul_sq_le {N w : ℕ} (hN : 2 ≤ N)
    (hwN : 2 * w ^ 2 ≤ 2 ^ N) {s : Fin N → Fin 2} {q₁ f₁ q₂ f₂ : ℤ}
    (hrep₁ : IsRationalRep s q₁ f₁) (hgcd₁ : Int.gcd q₁ f₁ = 1)
    (hcost₁ : rationalRepCost q₁ f₁ ≤ w)
    (hrep₂ : IsRationalRep s q₂ f₂) (hgcd₂ : Int.gcd q₂ f₂ = 1)
    (hcost₂ : rationalRepCost q₂ f₂ ≤ w) :
    q₁ = q₂ ∧ f₁ = f₂ := by
  obtain ⟨hq₁_pos, hq₁_odd, hmod₁⟩ := isRationalRep_iff.mp hrep₁
  obtain ⟨hq₂_pos, hq₂_odd, hmod₂⟩ := isRationalRep_iff.mp hrep₂
  have hmax₁ : max q₁ |f₁| ≤ (w : ℤ) := by
    rw [← natCast_rationalRepCost_of_nonneg hq₁_pos.le]; exact_mod_cast hcost₁
  have hmax₂ : max q₂ |f₂| ≤ (w : ℤ) := by
    rw [← natCast_rationalRepCost_of_nonneg hq₂_pos.le]; exact_mod_cast hcost₂
  have hq₁_le : q₁ ≤ (w : ℤ) := (le_max_left _ _).trans hmax₁
  have hf₁_le : |f₁| ≤ (w : ℤ) := (le_max_right _ _).trans hmax₁
  have hq₂_le : q₂ ≤ (w : ℤ) := (le_max_left _ _).trans hmax₂
  have hf₂_le : |f₂| ≤ (w : ℤ) := (le_max_right _ _).trans hmax₂
  have hw_pos : 1 ≤ (w : ℤ) := by omega
  have hdvd : (2 : ℤ) ^ N ∣ q₁ * f₂ - q₂ * f₁ := by
    refine Int.modEq_iff_dvd.mp ((hmod₁.mul_left q₂).symm.trans ?_)
    have hcomm : q₂ * (q₁ * dyadicEval s) = q₁ * (q₂ * dyadicEval s) := by ring
    exact hcomm ▸ hmod₂.mul_left q₁
  have htri : |q₁ * f₂ - q₂ * f₁| ≤ q₁ * |f₂| + q₂ * |f₁| := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos hq₁_pos, abs_of_pos hq₂_pos]
  have hlt_pow : |q₁ * f₂ - q₂ * f₁| < (2 : ℤ) ^ N := by
    rcases lt_or_eq_of_le hwN with hlt | heq
    · have h1 := mul_le_mul hq₁_le hf₂_le (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hq₂_le hf₁_le (abs_nonneg _) (by positivity)
      have _hltZ : 2 * (w : ℤ) ^ 2 < (2 : ℤ) ^ N := by exact_mod_cast hlt
      nlinarith
    · have hpow_split : 2 ^ N = 2 * 2 ^ (N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), pow_succ']
      have hw_sq : w ^ 2 = 2 ^ (N - 1) := by omega
      have heven_w : Even w := by
        rcases Nat.even_or_odd w with he | ho
        · exact he
        · exfalso
          have hodd_sq : Odd (w ^ 2) := ho.pow
          have hdvd2 : 2 ∣ 2 ^ (N - 1) := dvd_pow_self 2 (by omega)
          rw [← hw_sq] at hdvd2
          rcases hodd_sq with ⟨a, ha⟩; rcases hdvd2 with ⟨b, hb⟩; omega
      have hq_ne : ∀ {q : ℤ}, Odd q → q ≠ (w : ℤ) := fun hqo hqeq ↦ by
        rw [hqeq] at hqo; rcases heven_w with ⟨a, rfl⟩; rcases hqo with ⟨b, hb⟩; omega
      have hq₁_ne : q₁ ≠ (w : ℤ) := hq_ne hq₁_odd
      have hq₂_ne : q₂ ≠ (w : ℤ) := hq_ne hq₂_odd
      have hq₁_le' : q₁ ≤ (w : ℤ) - 1 := by omega
      have hq₂_le' : q₂ ≤ (w : ℤ) - 1 := by omega
      have h1 := mul_le_mul hq₁_le' hf₂_le (abs_nonneg _) (by omega)
      have h2 := mul_le_mul hq₂_le' hf₁_le (abs_nonneg _) (by omega)
      have _heqZ : 2 * (w : ℤ) ^ 2 = (2 : ℤ) ^ N := by exact_mod_cast heq
      nlinarith
  have hzero_diff : q₁ * f₂ - q₂ * f₁ = 0 := by
    by_contra hne
    rcases hdvd with ⟨k, hk⟩
    have hk_abs : 1 ≤ |k| := Int.one_le_abs fun hk0 ↦ hne (by simp [hk, hk0])
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ N := by positivity
    rw [hk, abs_mul, abs_of_pos hpow_pos] at hlt_pow
    nlinarith
  have hcross_eq : q₁ * f₂ = q₂ * f₁ := sub_eq_zero.mp hzero_diff
  have hdvd₁₂ : q₁ ∣ q₂ :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hgcd₁).dvd_of_dvd_mul_right ⟨f₂, hcross_eq.symm⟩
  have hdvd₂₁ : q₂ ∣ q₁ :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hgcd₂).dvd_of_dvd_mul_right ⟨f₁, hcross_eq⟩
  have hq_eq : q₁ = q₂ := Int.dvd_antisymm hq₁_pos.le hq₂_pos.le hdvd₁₂ hdvd₂₁
  subst hq_eq
  exact ⟨rfl, mul_left_cancel₀ hq₁_pos.ne' hcross_eq.symm⟩

/-- For `2 ≤ N` and `2 * w ^ 2 ≤ 2 ^ N`, every coprime rational representation `(q, f)` of `s` with
cost at most `w` is a minimal rational representation of `s`. -/
theorem isMinRationalRep_of_gcd_eq_one_of_two_mul_sq_le {N w : ℕ} (hN : 2 ≤ N)
    (hwN : 2 * w ^ 2 ≤ 2 ^ N) {s : Fin N → Fin 2} {q f : ℤ}
    (hrep : IsRationalRep s q f) (hgcd : Int.gcd q f = 1) (hcost : rationalRepCost q f ≤ w) :
    IsMinRationalRep s q f := by
  obtain ⟨q', f', hmin⟩ := exists_isMinRationalRep s
  have hgcd' : Int.gcd q' f' = 1 := hmin.gcd_eq_one
  obtain ⟨hrep', hcost'⟩ := isMinRationalRep_iff.mp hmin
  have hcost'_le : rationalRepCost q' f' ≤ w :=
    (hcost'.trans_le (rationalComplexity_le_of_isRationalRep hrep)).trans hcost
  obtain ⟨rfl, rfl⟩ :=
    eq_of_isRationalRep_of_two_mul_sq_le hN hwN hrep hgcd hcost hrep' hgcd' hcost'_le
  exact hmin

/-- Exact Euler-totient enumeration under `2 * w ^ 2 ≤ 2 ^ N`: for `2 ≤ N` and `1 ≤ w`, the number
of length-`N` binary words of rational complexity `w` equals `2 * w.totient` when `w` is even and
`3 * w.totient` when `w` is odd. -/
theorem rationalComplexityCount_eq_totient_of_two_mul_sq_le {N w : ℕ} (hN : 2 ≤ N) (hw : 1 ≤ w)
    (hwN : 2 * w ^ 2 ≤ 2 ^ N) :
    rationalComplexityCount N w = (if Even w then 2 else 3) * w.totient := by
  rw [rationalComplexityCount_def, ← totientComplexityWeight_def, ← card_reducedRationalReps hw]
  symm
  refine Finset.card_bij (fun p _ ↦ seqOfRep N p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hq, hodd, hgcd, hcost⟩ := mem_reducedRationalReps.mp hp
    have hrep := isRationalRep_seqOfRep N hq hodd
    have hmin := isMinRationalRep_of_gcd_eq_one_of_two_mul_sq_le hN hwN hrep hgcd hcost.le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isMinRationalRep_iff.mp hmin).2.symm.trans hcost
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hq₁, hodd₁, hgcd₁, hcost₁⟩ := mem_reducedRationalReps.mp hp₁
    obtain ⟨hq₂, hodd₂, hgcd₂, hcost₂⟩ := mem_reducedRationalReps.mp hp₂
    have hrep₁ : IsRationalRep (seqOfRep N p₁) p₁.1 p₁.2 := isRationalRep_seqOfRep N hq₁ hodd₁
    have hrep₂ : IsRationalRep (seqOfRep N p₁) p₂.1 p₂.2 :=
      heq ▸ isRationalRep_seqOfRep N hq₂ hodd₂
    obtain ⟨hq_eq, hf_eq⟩ := eq_of_isRationalRep_of_two_mul_sq_le hN hwN
      hrep₁ hgcd₁ hcost₁.le hrep₂ hgcd₂ hcost₂.le
    exact Prod.ext hq_eq hf_eq
  · intro s hs
    obtain ⟨p, hp, hseq⟩ := Finset.mem_image.mp (filter_rationalComplexity_subset_image N w hs)
    exact ⟨p, hp, hseq⟩

/-- Exact Euler-totient enumeration under `(w : ℝ) ≤ 2 ^ (((N : ℝ) - 1) / 2)` for `2 ≤ N` and
`1 ≤ w`. -/
theorem rationalComplexityCount_eq_totient {N w : ℕ} (hN : 2 ≤ N) (hw : 1 ≤ w)
    (hwN : (w : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) - 1) / 2)) :
    rationalComplexityCount N w = (if Even w then 2 else 3) * w.totient :=
  rationalComplexityCount_eq_totient_of_two_mul_sq_le hN hw (two_mul_sq_le_two_pow_iff.mpr hwN)

/-- At `N = 1` and `w = 1`, `rationalComplexityCount 1 1 = 2`, showing that the hypothesis
`2 ≤ N` in `rationalComplexityCount_eq_totient` cannot be weakened to `1 ≤ N`. -/
theorem rationalComplexityCount_one_one : rationalComplexityCount 1 1 = 2 := by
  rw [rationalComplexityCount_def]
  have huniv :
      (Finset.univ.filter fun s : Fin 1 → Fin 2 ↦ rationalComplexity s = 1) = Finset.univ := by
    ext s; simp
  rw [huniv, Finset.card_univ, Fintype.card_pi]
  simp

private lemma rationalComplexityCount_three_four : rationalComplexityCount 3 4 = 1 := by
  let s₄ : Fin 3 → Fin 2 := (dyadicEvalEquiv 3).symm ⟨4, by decide⟩
  have hs₄_eval : dyadicEval s₄ = 4 := dyadicEval_dyadicEvalEquiv_symm ⟨4, by decide⟩
  have hs₄_comp : rationalComplexity s₄ = 4 := by
    simpa using rationalComplexity_eq_two_pow_of_trailing (N := 3) (k := 2) (s := s₄)
      (by omega) (by omega)
      (fun i hi ↦ by
        fin_cases i
        · simp only [s₄, dyadicEvalEquiv_symm_apply]; decide
        · simp only [s₄, dyadicEvalEquiv_symm_apply]; decide
        · simp at hi)
      (by simp only [s₄, dyadicEvalEquiv_symm_apply]; decide)
  have hfilt :
      (Finset.univ.filter fun s : Fin 3 → Fin 2 ↦ rationalComplexity s = 4) = {s₄} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ hs₄_comp⟩
    have hS0 := dyadicEval_nonneg s
    have hS8 : dyadicEval s < 8 := by simpa using dyadicEval_lt_two_pow s
    have hnot_le3 : ¬(dyadicEval s ≤ 3) := fun hle3 ↦ by
      have hle := rationalComplexity_le_of_isRationalRep (isRationalRep_one_dyadicEval s)
      rw [rationalRepCost_apply] at hle
      have habs : (dyadicEval s).natAbs ≤ 3 := by zify; rw [abs_of_nonneg hS0]; exact hle3
      have hmax : max (1 : ℤ).natAbs (dyadicEval s).natAbs ≤ 3 := max_le (by decide) habs
      omega
    have hnot_ge5 : ¬(5 ≤ dyadicEval s) := fun hge5 ↦ by
      have hrep : IsRationalRep s 1 (dyadicEval s - 8) :=
        isRationalRep_iff.mpr ⟨by positivity, odd_one,
          by rw [one_mul, Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩⟩
      have hle := rationalComplexity_le_of_isRationalRep hrep
      rw [rationalRepCost_apply] at hle
      have habs : (dyadicEval s - 8).natAbs ≤ 3 := by zify; rw [abs_of_neg (by omega)]; omega
      have hmax : max (1 : ℤ).natAbs (dyadicEval s - 8).natAbs ≤ 3 := max_le (by decide) habs
      omega
    exact dyadicEval_injective 3 ((by omega : dyadicEval s = 4).trans hs₄_eval.symm)
  rw [rationalComplexityCount_def, hfilt, Finset.card_singleton]

/-- At `N = 3` and `w = 3 > 2 ^ ((3 - 1) / 2) = 2`, `rationalComplexityCount 3 3 = 2`, showing
that the bound `w ≤ 2 ^ ((N - 1) / 2)` in `rationalComplexityCount_eq_totient` is sharp. -/
theorem rationalComplexityCount_three_three : rationalComplexityCount 3 3 = 2 := by
  have hsum := sum_rationalComplexityCount_Icc (N := 3) (by omega)
  have hIcc : Finset.Icc 1 (2 ^ (3 - 1)) = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hIcc] at hsum
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton] at hsum
  have h1 : rationalComplexityCount 3 1 = 3 := by
    simpa using rationalComplexityCount_eq_totient_of_two_mul_sq_le (N := 3) (w := 1)
      (by omega) (by omega) (by omega)
  have h2 : rationalComplexityCount 3 2 = 2 := by
    simpa using rationalComplexityCount_eq_totient_of_two_mul_sq_le (N := 3) (w := 2)
      (by omega) (by omega) (by omega)
  have h4 := rationalComplexityCount_three_four
  omega

end ExactEnumeration

/-! ### Dyadic Totient Decomposition and Quadratic Cumulative Asymptotic -/

section DyadicAsymptotic

/-- Exact partial-sum relation between `totientComplexityWeight`, even-argument totients, and
`3 * Nat.totientPartialSum W`. -/
theorem sum_totientComplexityWeight_eq (W : ℕ) :
    ∑ w ∈ Finset.Icc 1 W, totientComplexityWeight w +
      ∑ w ∈ Finset.Icc 1 (W / 2), (2 * w).totient =
    3 * Nat.totientPartialSum W := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.totientPartialSum_succ]
    rcases Nat.even_or_odd (W + 1) with ⟨m, hm⟩ | hodd
    · have hm1 : 1 ≤ m := by omega
      have hdiv1 : (W + 1) / 2 = m := by omega
      have hdiv0 : W / 2 = m - 1 := by omega
      have h2m : W + 1 = 2 * m := by omega
      rw [hdiv0] at ih
      rw [hdiv1]
      have hsplit := Finset.sum_Icc_succ_top (f := fun w ↦ (2 * w).totient)
        (a := 1) (b := m - 1) (by omega)
      rw [Nat.sub_add_cancel hm1] at hsplit
      rw [hsplit, totientComplexityWeight_of_even ⟨m, hm⟩, h2m]
      linarith
    · have hdiv : (W + 1) / 2 = W / 2 := by rcases hodd with ⟨m, hm⟩; omega
      rw [hdiv, totientComplexityWeight_of_odd hodd]
      linarith

private lemma sum_totient_two_mul_step (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (2 * m).totient =
      Nat.totientPartialSum M + ∑ m ∈ Finset.Icc 1 (M / 2), (2 * m).totient := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.totientPartialSum_succ, ih]
    rcases Nat.even_or_odd (M + 1) with ⟨k, hk⟩ | hodd
    · have hk1 : 1 ≤ k := by omega
      have hdiv1 : (M + 1) / 2 = k := by omega
      have hdiv0 : M / 2 = k - 1 := by omega
      have h2k : M + 1 = 2 * k := by omega
      rw [hdiv1, hdiv0]
      have hsplit := Finset.sum_Icc_succ_top (f := fun m ↦ (2 * m).totient)
        (a := 1) (b := k - 1) (by omega)
      rw [Nat.sub_add_cancel hk1] at hsplit
      rw [hsplit, Nat.totient_two_mul_of_even ⟨k, hk⟩, h2k]
      ring
    · have hdiv : (M + 1) / 2 = M / 2 := by rcases hodd with ⟨k, hk⟩; omega
      rw [hdiv, Nat.totient_two_mul_of_odd hodd]
      ring

/-- Dyadic unfolding of `∑ w ∈ Finset.Icc 1 (W / 2), (2 * w).totient` into unweighted totient
partial sums at dyadic scales `W / 2 ^ j` for `1 ≤ W`. -/
theorem sum_totient_two_mul_eq_dyadic {W : ℕ} (hW : 1 ≤ W) :
    ∑ w ∈ Finset.Icc 1 (W / 2), (2 * w).totient =
      ∑ j ∈ Finset.Icc 1 (Nat.log 2 W), Nat.totientPartialSum (W / 2 ^ j) := by
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    rcases eq_or_lt_of_le hW with rfl | hW2
    · simp
    · have hdiv_pos : 1 ≤ W / 2 := by omega
      have hdiv_lt : W / 2 < W := Nat.div_lt_self (by omega) (by decide)
      rw [sum_totient_two_mul_step (W / 2), ih (W / 2) hdiv_lt hdiv_pos,
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) hW2]
      set K := Nat.log 2 (W / 2)
      have hbij :
          ∑ j ∈ Finset.Icc 1 K, Nat.totientPartialSum (W / 2 / 2 ^ j) =
            ∑ j ∈ Finset.Icc 2 (K + 1), Nat.totientPartialSum (W / 2 ^ j) := by
        refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro _ _ _ _ hab; omega
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have hset : Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hbij, hset, Finset.sum_insert (by simp), pow_one]

/-- Combined dyadic totient decomposition for `1 ≤ W`:
`∑ w ∈ Icc 1 W, totientComplexityWeight w + ∑ j ∈ Icc 1 (log₂ W), Φ(W / 2^j) = 3 * Φ(W)`. -/
theorem sum_totientComplexityWeight_add_dyadic_eq {W : ℕ} (hW : 1 ≤ W) :
    ∑ w ∈ Finset.Icc 1 W, totientComplexityWeight w +
      ∑ j ∈ Finset.Icc 1 (Nat.log 2 W), Nat.totientPartialSum (W / 2 ^ j) =
    3 * Nat.totientPartialSum W := by
  rw [← sum_totient_two_mul_eq_dyadic hW, sum_totientComplexityWeight_eq]

private lemma two_pow_sq_eq_four_pow (j : ℕ) : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma sum_Icc_inv_four_pow (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((4 : ℝ) ^ j)⁻¹ = (1 - ((4 : ℝ) ^ K)⁻¹) / 3 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    have h4 : (4 : ℝ) ^ K ≠ 0 := by positivity
    field_simp [h4]; ring

private lemma sum_Icc_inv_two_pow_le_one (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((2 : ℝ) ^ j)⁻¹ ≤ 1 := by
  have heq : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, ((2 : ℝ) ^ j)⁻¹ = 1 - ((2 : ℝ) ^ m)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_Icc_succ_top (by omega), ihm, pow_succ]
      have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2]; ring
  rw [heq K]
  have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹ := by positivity
  linarith

private lemma abs_natCast_div_sq_sub_le {W j : ℕ} (hjW : 2 ^ j ≤ W) :
    |(((W / 2 ^ j : ℕ) : ℝ) ^ 2 - ((W : ℝ) / (2 : ℝ) ^ j) ^ 2)| ≤
      2 * ((W : ℝ) / (2 : ℝ) ^ j) := by
  set M : ℝ := ((W / 2 ^ j : ℕ) : ℝ)
  set x : ℝ := (W : ℝ) / (2 : ℝ) ^ j
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hM_nonneg : 0 ≤ M := Nat.cast_nonneg _
  have hx_ge_one : 1 ≤ x := (one_le_div hpow_pos).mpr (by exact_mod_cast hjW)
  have hM_le_x : M ≤ x := by
    dsimp only [M, x]
    rw [le_div_iff₀ hpow_pos]
    exact_mod_cast Nat.div_mul_le_self W (2 ^ j)
  have hx_lt_M1 : x < M + 1 := by
    dsimp only [M, x]
    rw [div_lt_iff₀ hpow_pos]
    have h1 := Nat.lt_div_mul_add (a := W) (b := 2 ^ j) (by positivity)
    have hlt : W < (W / 2 ^ j + 1) * 2 ^ j := by linarith [Nat.add_one_mul (W / 2 ^ j) (2 ^ j)]
    exact_mod_cast hlt
  refine abs_le.mpr ⟨?_, by nlinarith⟩
  have _hdiff : x ^ 2 - M ^ 2 = (x - M) * (x + M) := by ring
  have hprod : (x - M) * (x + M) ≤ 1 * (2 * x) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
  linarith

private lemma abs_totientPartialSum_div_two_pow_sub_le {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ N : ℕ, 2 ≤ N →
      |(Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| ≤ C₀ * N * Real.log N)
    {W j : ℕ} (hW : 2 ≤ W) (hjW : 2 ^ j ≤ W) :
    |(Nat.totientPartialSum (W / 2 ^ j) : ℝ) -
        3 / Real.pi ^ 2 * ((W : ℝ) / (2 : ℝ) ^ j) ^ 2| ≤
      (C₀ + (1 + 9 / Real.pi ^ 2) / Real.log 2) * ((W : ℝ) / (2 : ℝ) ^ j) * Real.log W := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_le_log : 1 ≤ Real.log W / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hW))
  set x : ℝ := (W : ℝ) / (2 : ℝ) ^ j
  have hx_ge_one : 1 ≤ x := (one_le_div (by positivity)).mpr (by exact_mod_cast hjW)
  have hxj_pos : 0 < x := by linarith
  have hfloor_err :
      |3 / Real.pi ^ 2 * (((W / 2 ^ j : ℕ) : ℝ) ^ 2 - x ^ 2)| ≤
        (6 / Real.pi ^ 2 / Real.log 2) * x * Real.log W := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      3 / Real.pi ^ 2 * |(((W / 2 ^ j : ℕ) : ℝ) ^ 2 - x ^ 2)|
        ≤ 3 / Real.pi ^ 2 * (2 * x) :=
          mul_le_mul_of_nonneg_left (abs_natCast_div_sq_sub_le hjW) (by positivity)
      _ = (6 / Real.pi ^ 2) * x * 1 := by ring
      _ ≤ (6 / Real.pi ^ 2) * x * (Real.log W / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1_le_log (by positivity)
      _ = (6 / Real.pi ^ 2 / Real.log 2) * x * Real.log W := by ring
  set M : ℕ := W / 2 ^ j
  have hM_pos : 1 ≤ M := Nat.div_pos hjW (by positivity)
  have htot_err :
      |(Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * (M : ℝ) ^ 2| ≤
        (C₀ + (1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W := by
    rcases eq_or_lt_of_le hM_pos with hM1 | hM2
    · rw [← hM1, Nat.totientPartialSum_one]
      push_cast
      have habs1 : |(1 : ℝ) - 3 / Real.pi ^ 2 * 1 ^ 2| ≤ 1 + 3 / Real.pi ^ 2 := by
        have hsub : |(1 : ℝ) - 3 / Real.pi ^ 2 * 1 ^ 2| = |(1 : ℝ) - 3 / Real.pi ^ 2| := by ring_nf
        rw [hsub]
        refine (abs_sub _ _).trans ?_
        rw [abs_one, abs_of_nonneg (by positivity)]
      have h1_le_prod : 1 ≤ x * (Real.log W / Real.log 2) :=
        one_le_mul_of_one_le_of_one_le hx_ge_one h1_le_log
      have hextra : 0 ≤ C₀ * x * Real.log W := by positivity
      calc
        |(1 : ℝ) - 3 / Real.pi ^ 2 * 1 ^ 2|
          ≤ (1 + 3 / Real.pi ^ 2) * 1 := by linarith
        _ ≤ (1 + 3 / Real.pi ^ 2) * (x * (Real.log W / Real.log 2)) :=
            mul_le_mul_of_nonneg_left h1_le_prod (by positivity)
        _ = ((1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W := by ring
        _ ≤ (C₀ + (1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W := by
            have _hlin : (C₀ + (1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W =
                C₀ * x * Real.log W + ((1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W := by
              ring
            linarith
    · have hM_le_x : (M : ℝ) ≤ x :=
        (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self W (2 ^ j))
      have hlogM_le : Real.log M ≤ Real.log W :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self W (2 ^ j))
      have hprod_le : (M : ℝ) * Real.log M ≤ x * Real.log W :=
        mul_le_mul hM_le_x hlogM_le (Real.log_nonneg (by exact_mod_cast hM_pos)) hxj_pos.le
      have hextra : 0 ≤ ((1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W := by positivity
      have _hlin : (C₀ + (1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W =
          C₀ * (x * Real.log W) + ((1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W := by ring
      calc
        |(Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * (M : ℝ) ^ 2|
          ≤ C₀ * (M : ℝ) * Real.log M := hC₀ M hM2
        _ = C₀ * ((M : ℝ) * Real.log M) := by ring
        _ ≤ C₀ * (x * Real.log W) := mul_le_mul_of_nonneg_left hprod_le hC₀_pos.le
        _ ≤ (C₀ + (1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W := by linarith
  have hsplit :
      (Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * x ^ 2 =
        ((Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * (M : ℝ) ^ 2) +
          3 / Real.pi ^ 2 * ((M : ℝ) ^ 2 - x ^ 2) := by ring
  have hcomb :
      (C₀ + (1 + 3 / Real.pi ^ 2) / Real.log 2) * x * Real.log W +
        (6 / Real.pi ^ 2 / Real.log 2) * x * Real.log W =
      (C₀ + (1 + 9 / Real.pi ^ 2) / Real.log 2) * x * Real.log W := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith [htot_err, hfloor_err, hcomb])

private lemma dyadic_four_pow_tail_le {W : ℕ} (hW : 2 ≤ W) :
    |(1 / Real.pi ^ 2) * ((W : ℝ) ^ 2 * ((4 : ℝ) ^ Nat.log 2 W)⁻¹)| ≤
      (2 / Real.log 2) * (W : ℝ) * Real.log W := by
  set K : ℕ := Nat.log 2 W
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_le_log : 1 ≤ Real.log W / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hW))
  have hlt_pow : W < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) W
  have hle_pow : (W : ℝ) ≤ 2 * (2 : ℝ) ^ K := by
    have hltR : (W : ℝ) ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow.le
    simpa [pow_succ'] using hltR
  have hsq_le : (W : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ K := by
    have h1 : (W : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ K) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr hle_pow
    have h2 : (2 * (2 : ℝ) ^ K) ^ 2 = 4 * (4 : ℝ) ^ K := by
      rw [mul_pow, two_pow_sq_eq_four_pow]; norm_num
    linarith
  have hratio_le : (W : ℝ) ^ 2 * ((4 : ℝ) ^ K)⁻¹ ≤ 4 := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ K := by positivity
    calc
      (W : ℝ) ^ 2 * ((4 : ℝ) ^ K)⁻¹ ≤ (4 * (4 : ℝ) ^ K) * ((4 : ℝ) ^ K)⁻¹ :=
        mul_le_mul_of_nonneg_right hsq_le (by positivity)
      _ = 4 := by field_simp [h4pos.ne']
  have hpi_gt_two : (2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hinv_pi : 1 / Real.pi ^ 2 ≤ (1 : ℝ) / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [abs_of_nonneg (by positivity)]
  have hle_one : (1 / Real.pi ^ 2) * ((W : ℝ) ^ 2 * ((4 : ℝ) ^ K)⁻¹) ≤ 1 := by
    calc
      (1 / Real.pi ^ 2) * ((W : ℝ) ^ 2 * ((4 : ℝ) ^ K)⁻¹) ≤ (1 / 4) * 4 :=
        mul_le_mul hinv_pi hratio_le (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hprod_ge : 2 ≤ (W : ℝ) * (Real.log W / Real.log 2) := by
    have h2W : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    simpa using mul_le_mul h2W h1_le_log zero_le_one (by positivity)
  have hrew : (2 / Real.log 2) * (W : ℝ) * Real.log W =
      2 * ((W : ℝ) * (Real.log W / Real.log 2)) := by ring
  linarith

/-- Quadratic asymptotic for the partial sums of `totientComplexityWeight`: there exists an
absolute constant `C > 0` such that for all `2 ≤ W`,
`|∑ w ∈ Icc 1 W, totientComplexityWeight w - (8 / π ^ 2) * W ^ 2| ≤ C * W * log W`. -/
theorem exists_abs_sum_totientComplexityWeight_sub_le :
    ∃ C > 0, ∀ W : ℕ, 2 ≤ W →
      |(∑ w ∈ Finset.Icc 1 W, (totientComplexityWeight w : ℝ)) -
          8 / Real.pi ^ 2 * (W : ℝ) ^ 2| ≤
        C * (W : ℝ) * Real.log W := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Nat.exists_abs_totientPartialSum_sub_le
  have _hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₁ : ℝ := C₀ + (1 + 9 / Real.pi ^ 2) / Real.log 2
  let C : ℝ := 3 * C₀ + C₁ + 2 / Real.log 2
  refine ⟨C, by positivity, fun W hW ↦ ?_⟩
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by exact_mod_cast hW)
  set K : ℕ := Nat.log 2 W
  have hdyadic_R :
      (∑ w ∈ Finset.Icc 1 W, (totientComplexityWeight w : ℝ)) =
        3 * (Nat.totientPartialSum W : ℝ) -
          ∑ j ∈ Finset.Icc 1 K, (Nat.totientPartialSum (W / 2 ^ j) : ℝ) := by
    have hnat := congrArg (Nat.cast (R := ℝ))
      (sum_totientComplexityWeight_add_dyadic_eq (by omega : 1 ≤ W))
    push_cast at hnat; linarith
  have hfour_sum :
      3 * (3 / Real.pi ^ 2 * (W : ℝ) ^ 2) -
          (∑ j ∈ Finset.Icc 1 K, 3 / Real.pi ^ 2 * ((W : ℝ) / (2 : ℝ) ^ j) ^ 2) =
        8 / Real.pi ^ 2 * (W : ℝ) ^ 2 +
          (1 / Real.pi ^ 2) * ((W : ℝ) ^ 2 * ((4 : ℝ) ^ K)⁻¹) := by
    have hrew :
        (∑ j ∈ Finset.Icc 1 K, 3 / Real.pi ^ 2 * ((W : ℝ) / (2 : ℝ) ^ j) ^ 2) =
          3 / Real.pi ^ 2 * (W : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 K, ((4 : ℝ) ^ j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, two_pow_sq_eq_four_pow, div_eq_mul_inv]; ring
    rw [hrew, sum_Icc_inv_four_pow K]; ring
  have hdecomp :
      (∑ w ∈ Finset.Icc 1 W, (totientComplexityWeight w : ℝ)) -
          8 / Real.pi ^ 2 * (W : ℝ) ^ 2 =
        3 * ((Nat.totientPartialSum W : ℝ) - 3 / Real.pi ^ 2 * (W : ℝ) ^ 2) -
          (∑ j ∈ Finset.Icc 1 K,
            ((Nat.totientPartialSum (W / 2 ^ j) : ℝ) -
              3 / Real.pi ^ 2 * ((W : ℝ) / (2 : ℝ) ^ j) ^ 2)) +
          (1 / Real.pi ^ 2) * ((W : ℝ) ^ 2 * ((4 : ℝ) ^ K)⁻¹) := by
    rw [hdyadic_R, Finset.sum_sub_distrib]; linarith [hfour_sum]
  have hterm_main :
      |3 * ((Nat.totientPartialSum W : ℝ) - 3 / Real.pi ^ 2 * (W : ℝ) ^ 2)| ≤
        3 * C₀ * (W : ℝ) * Real.log W := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith [hC₀ W hW]
  have hsum_j_bound :
      |∑ j ∈ Finset.Icc 1 K,
          ((Nat.totientPartialSum (W / 2 ^ j) : ℝ) -
            3 / Real.pi ^ 2 * ((W : ℝ) / (2 : ℝ) ^ j) ^ 2)| ≤
        C₁ * (W : ℝ) * Real.log W := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j ∈ Finset.Icc 1 K,
          |(Nat.totientPartialSum (W / 2 ^ j) : ℝ) -
            3 / Real.pi ^ 2 * ((W : ℝ) / (2 : ℝ) ^ j) ^ 2|
        ≤ ∑ j ∈ Finset.Icc 1 K, C₁ * ((W : ℝ) / (2 : ℝ) ^ j) * Real.log W := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjW : 2 ^ j ≤ W :=
            (Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp hj).2).trans
              (Nat.pow_log_le_self 2 (by omega))
          exact abs_totientPartialSum_div_two_pow_sub_le hC₀_pos hC₀ hW hjW
      _ = C₁ * (W : ℝ) * Real.log W * ∑ j ∈ Finset.Icc 1 K, ((2 : ℝ) ^ j)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [div_eq_mul_inv]; ring
      _ ≤ C₁ * (W : ℝ) * Real.log W * 1 :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_two_pow_le_one K) (by positivity)
      _ = C₁ * (W : ℝ) * Real.log W := mul_one _
  have htail := dyadic_four_pow_tail_le hW
  rw [hdecomp]
  have habs_tri :
      |3 * ((Nat.totientPartialSum W : ℝ) - 3 / Real.pi ^ 2 * (W : ℝ) ^ 2) -
          (∑ j ∈ Finset.Icc 1 K,
            ((Nat.totientPartialSum (W / 2 ^ j) : ℝ) -
              3 / Real.pi ^ 2 * ((W : ℝ) / (2 : ℝ) ^ j) ^ 2)) +
          (1 / Real.pi ^ 2) * ((W : ℝ) ^ 2 * ((4 : ℝ) ^ K)⁻¹)| ≤
        |3 * ((Nat.totientPartialSum W : ℝ) - 3 / Real.pi ^ 2 * (W : ℝ) ^ 2)| +
          |∑ j ∈ Finset.Icc 1 K,
            ((Nat.totientPartialSum (W / 2 ^ j) : ℝ) -
              3 / Real.pi ^ 2 * ((W : ℝ) / (2 : ℝ) ^ j) ^ 2)| +
          |(1 / Real.pi ^ 2) * ((W : ℝ) ^ 2 * ((4 : ℝ) ^ K)⁻¹)| := by
    refine (abs_add_le _ _).trans ?_
    gcongr
    exact abs_sub _ _
  have _hC_expand :
      3 * C₀ * (W : ℝ) * Real.log W + C₁ * (W : ℝ) * Real.log W +
          (2 / Real.log 2) * (W : ℝ) * Real.log W =
        C * (W : ℝ) * Real.log W := by
    dsimp only [C]; ring
  linarith

/-- Cumulative rational-complexity asymptotic: there exists an absolute constant `C > 0` such that
for all `N` and `W` with `2 ≤ W` and `(W : ℝ) ≤ 2 ^ (((N : ℝ) - 1) / 2)`,
`|∑ w ∈ Icc 1 W, rationalComplexityCount N w - (8 / π ^ 2) * W ^ 2| ≤ C * W * log W`. -/
theorem exists_abs_sum_rationalComplexityCount_sub_le :
    ∃ C > 0, ∀ ⦃N W : ℕ⦄, 2 ≤ W → (W : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) - 1) / 2) →
      |(∑ w ∈ Finset.Icc 1 W, (rationalComplexityCount N w : ℝ)) -
          8 / Real.pi ^ 2 * (W : ℝ) ^ 2| ≤
        C * (W : ℝ) * Real.log W := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sum_totientComplexityWeight_sub_le
  refine ⟨C, hC_pos, fun {N W} hW hWN ↦ ?_⟩
  have h2W : 2 * W ^ 2 ≤ 2 ^ N := two_mul_sq_le_two_pow_iff.mpr hWN
  have h8 : 8 ≤ 2 ^ N := by
    have h4 : 4 ≤ W ^ 2 := by nlinarith
    omega
  have hN2 : 2 ≤ N := by
    by_contra hlt
    rcases N with _ | _ | N
    · norm_num at h8
    · norm_num at h8
    · omega
  have hsum_eq :
      (∑ w ∈ Finset.Icc 1 W, (rationalComplexityCount N w : ℝ)) =
        ∑ w ∈ Finset.Icc 1 W, (totientComplexityWeight w : ℝ) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    obtain ⟨hw1, hwW⟩ := Finset.mem_Icc.mp hw
    have hwR : (w : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) - 1) / 2) :=
      (by exact_mod_cast hwW : (w : ℝ) ≤ (W : ℝ)).trans hWN
    rw [rationalComplexityCount_eq_totient hN2 hw1 hwR, totientComplexityWeight_def]
  rw [hsum_eq]
  exact hC W hW

end DyadicAsymptotic

end PaperLib.InformationTheory
