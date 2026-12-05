module

public import PaperLib.Combinatorics.IntegerTiling.SaturatingSet
public import PaperLib.Combinatorics.IntegerTiling.ScaleFiber

import PaperLib.Combinatorics.IntegerTiling.ArrayCoord

/-!
# Periodic Integer Tilings: 1D Line Saturation and Cofiber Structure

This module establishes the 1D line saturation and cofiber structure theory for periodic integer
tilings $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$):

1. **Ultrametricity and base-$p$ tree bounds along $\ell_p(x)$**
   (`ZMod.gcd_val_sub_eq_of_mem_line_of_lt`, `ZMod.setBoxNat_div_pow_le_of_notMem_divSet`,
   `ZMod.cyclotomic_dvd_setMaskPoly_of_setBoxNat_div_pow_eq`, `ZMod.setBoxNat_div_pow_le_of_mem`,
   `ZMod.cyclotomic_dvd_inter_grid_of_forall_setBoxNat_div_pow_eq`): along $\ell_p(x)$
   ($p \mid M$, $n = v_p(M)$), $\gcd(\mathrm{val}(x - z), M)$ takes values $M / p^s$
   ($1 \le s \le n$) satisfying the ultrametric identity and base-$p$ tree cardinality bounds
   with cyclotomic divisibility at equality.
2. **General depth-$\gamma$ 1D line saturation**
   (`ZMod.IsTiling.exists_unique_depth_of_pairSaturatingSet_subset_line`,
   `ZMod.IsTiling.cofiber_structure_of_saturatingSet_subset_line`): when $x \notin A$ and
   $\mathcal{S}(A, B; x, b) \subseteq \ell_p(x)$ (or $\mathcal{S}(A, B; x) \subseteq \ell_p(x)$),
   there is a unique $\gamma \in \{1, \dots, n\}$ and partition
   $P_A \sqcup P_B = \{1, \dots, \gamma\}$ with $\gamma \in P_B$,
   $\mathbb{A}_{M/p^\gamma}^M[x] = p^{|P_A|}$,
   $\mathbb{B}_{M/p^\gamma}^M[b] = (p - 1) p^{|P_B| - 1}$,
   and cyclotomic divisibility on $T$ and $B$.
3. **Depth-$2$ $(1, 2)$-cofiber saturation** (`ZMod.IsTiling.line_saturation_pair_sq`,
   `ZMod.IsTiling.line_saturation_sq`): when $v_p(M) = 2$ and $M / p \notin \mathrm{Div}(B)$ (e.g.,
   $M / p \in \mathrm{Div}(A)$), $\gamma = 2$, $A$ contains $a + F_p$ at distance $M / p^2$ on
   $\ell_p(x)$, and $B$ is $(M / p)$-fibered of multiplicity $1$.
4. **Concrete witnesses on `ZMod 12`** (`ZMod.line_saturation_sq_zmod_twelve_witness`,
   `ZMod.line_saturation_depth_one_sharpness_zmod_twelve_witness`): non-vacuity and sharpness
   showing that $M / p \in \mathrm{Div}(B)$ collapses the depth to $\gamma = 1$.
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace ZMod

section SetBoxNat

/-- The natural-number $N$-box $\mathbb{A}_m^N[x] =
|\{a \in A : \gcd(\mathrm{val}(x - a), N) = m\}| \in \mathbb{N}$ of a finite subset
$A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def setBoxNat {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (x : ZMod M) (m : ℕ) : ℕ :=
  (A.filter fun a ↦ Nat.gcd (x - a).val N = m).card

theorem setBoxNat_def {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    setBoxNat N A x m = (A.filter fun a ↦ Nat.gcd (x - a).val N = m).card := rfl

@[simp, grind =]
theorem cast_setBoxNat {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    (setBoxNat N A x m : ℝ) = setBox N A x m := rfl

end SetBoxNat

section TreeDivisibilityHelpers

private lemma prime_of_mem_primeFactors {M p : ℕ} (hp : p ∈ M.primeFactors) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

private lemma dvd_of_mem_primeFactors {M p : ℕ} (hp : p ∈ M.primeFactors) : p ∣ M :=
  Nat.dvd_of_mem_primeFactors hp

private lemma pow_dvd_M_of_le {M p s : ℕ} (hs : s ≤ M.factorization p) : p ^ s ∣ M :=
  (pow_dvd_pow p hs).trans (Nat.ordProj_dvd M p)

private lemma div_pow_dvd_M {M p s : ℕ} (hs : s ≤ M.factorization p) : M / p ^ s ∣ M :=
  Nat.div_dvd_of_dvd (pow_dvd_M_of_le hs)

private lemma factorization_pos_of_mem_primeFactors {M p : ℕ} [NeZero M]
    (hp : p ∈ M.primeFactors) : 1 ≤ M.factorization p :=
  Nat.Prime.factorization_pos_of_dvd (prime_of_mem_primeFactors hp) (NeZero.ne M)
    (dvd_of_mem_primeFactors hp)

private lemma div_pow_pos {M p s : ℕ} [NeZero M] (hp : p ∈ M.primeFactors)
    (hs : s ≤ M.factorization p) : 0 < M / p ^ s :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) (pow_dvd_M_of_le hs))
    (pow_pos (prime_of_mem_primeFactors hp).pos s)

private lemma div_pow_ne_zero {M p s : ℕ} [NeZero M] (hp : p ∈ M.primeFactors)
    (hs : s ≤ M.factorization p) : M / p ^ s ≠ 0 := (div_pow_pos hp hs).ne'

private lemma setMaskPoly_biUnion_disjoint {M : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Finset (ZMod M)) (hdisj : (S : Set ι).PairwiseDisjoint f) :
    setMaskPoly (S.biUnion f) = ∑ i ∈ S, setMaskPoly (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have hdisj_a : Disjoint (f a) (S.biUnion f) := Finset.disjoint_left.mpr fun x hxa hbi ↦
      let ⟨b, hbS, hxb⟩ := Finset.mem_biUnion.mp hbi
      Finset.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbS)) fun h ↦ ha (h ▸ hbS)) hxa hxb
    rw [Finset.biUnion_insert, setMaskPoly_disjoint_union hdisj_a, Finset.sum_insert ha,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a S)))]

private lemma div_pow_eq_primeCofactor_mul_pow {M p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs : s ≤ M.factorization p) :
    M / p ^ s = primeCofactor M p * p ^ (M.factorization p - s) := by
  refine Nat.eq_of_mul_eq_mul_right (pow_pos (prime_of_mem_primeFactors hp).pos s) ?_
  rw [Nat.div_mul_cancel (pow_dvd_M_of_le hs), mul_assoc, ← pow_add, Nat.sub_add_cancel hs,
    primeCofactor_mul_pow_factorization]

private lemma factorization_div_pow_same {M p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs : s ≤ M.factorization p) : (M / p ^ s).factorization p = M.factorization p - s := by
  rw [Nat.factorization_div (pow_dvd_M_of_le hs), Finsupp.tsub_apply,
    (prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_same]

private lemma factorization_div_pow_of_ne {M p q s : ℕ} (hp : p ∈ M.primeFactors)
    (hs : s ≤ M.factorization p) (hqp : q ≠ p) :
    (M / p ^ s).factorization q = M.factorization q := by
  rw [Nat.factorization_div (pow_dvd_M_of_le hs), Finsupp.tsub_apply,
    (prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_of_ne hqp, Nat.sub_zero]

private lemma div_pow_dvd_div_pow_of_le {M p t s : ℕ} (hp : p ∈ M.primeFactors) (hts : t ≤ s)
    (hsn : s ≤ M.factorization p) : M / p ^ s ∣ M / p ^ t := by
  rw [div_pow_eq_primeCofactor_mul_pow hp hsn, div_pow_eq_primeCofactor_mul_pow hp (hts.trans hsn)]
  exact mul_dvd_mul_left _ (pow_dvd_pow p (Nat.sub_le_sub_left hts _))

private lemma div_pow_sub_one_eq_mul {M p s : ℕ} (hp : p ∈ M.primeFactors) (hs1 : 1 ≤ s)
    (hsn : s ≤ M.factorization p) : M / p ^ (s - 1) = (M / p ^ s) * p := by
  refine Nat.eq_of_mul_eq_mul_right (pow_pos (prime_of_mem_primeFactors hp).pos (s - 1)) ?_
  rw [Nat.div_mul_cancel (pow_dvd_M_of_le (by lia)), mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hs1, Nat.div_mul_cancel (pow_dvd_M_of_le hsn)]

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
private lemma div_pow_injOn {p : ℕ} (hp : p ∈ M.primeFactors) :
    Set.InjOn (fun s ↦ M / p ^ s) (Finset.Icc 0 (M.factorization p)) := by
  intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
  have hfac := congrArg (fun m ↦ m.factorization p) heq
  rw [factorization_div_pow_same hp hs₁.2, factorization_div_pow_same hp hs₂.2] at hfac; lia

private lemma dvd_div_pow_sub_one_of_factorization_eq {p r d : ℕ} (hp : p ∈ M.primeFactors)
    (hr1 : 1 ≤ r) (hrn : r ≤ M.factorization p) (hdM : d ∣ M)
    (hdp : d.factorization p = M.factorization p + 1 - r) : d ∣ M / p ^ (r - 1) := by
  have hd_ne : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)).ne'
  rw [← Nat.factorization_le_iff_dvd hd_ne (div_pow_ne_zero hp (by lia))]; intro q
  rcases eq_or_ne q p with rfl | hqp
  · rw [hdp, factorization_div_pow_same hp (by lia)]; lia
  · rw [factorization_div_pow_of_ne hp (by lia) hqp]
    exact (Nat.factorization_le_iff_dvd hd_ne (NeZero.ne M)).mpr hdM q

private lemma cyclotomic_dvd_X_pow_sub_X_pow_of_mod_eq {d a b : ℕ} (hd_pos : 0 < d)
    (hmod_eq : a % d = b % d) : Polynomial.cyclotomic d ℤ ∣ (X : Polynomial ℤ) ^ a - X ^ b := by
  have hmod : ∀ n : ℕ, (X ^ d - 1 : Polynomial ℤ) ∣ (X : Polynomial ℤ) ^ n - X ^ (n % d) := by
    intro n; conv_rhs => arg 1; rw [(Nat.div_add_mod n d).symm, pow_add, pow_mul]
    rw [show ((X : Polynomial ℤ) ^ d) ^ (n / d) * X ^ (n % d) - X ^ (n % d) =
        (((X : Polynomial ℤ) ^ d) ^ (n / d) - 1 ^ (n / d)) * X ^ (n % d) by rw [one_pow]; ring]
    exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow ((X : Polynomial ℤ) ^ d) 1 (n / d)) _
  have h1 := hmod a; rw [hmod_eq] at h1
  have hcyc : Polynomial.cyclotomic d ℤ ∣ (X ^ d - 1 : Polynomial ℤ) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hd_pos.ne'⟩)
  exact hcyc.trans (by simpa using dvd_sub h1 (hmod b))

private lemma cyclotomic_dvd_X_pow_sub_X_pow_of_dvd_sub {d : ℕ} (hd_pos : 0 < d) {x y : ZMod M}
    (hdM : d ∣ M) (hsub : d ∣ (x - y).val) :
    Polynomial.cyclotomic d ℤ ∣ (X : Polynomial ℤ) ^ x.val - X ^ y.val := by
  have hcast : ((x - y).val : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hsub
  rw [natCast_val_eq_castHom hdM, map_sub, sub_eq_zero, ← natCast_val_eq_castHom hdM,
    ← natCast_val_eq_castHom hdM, ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hcast
  exact cyclotomic_dvd_X_pow_sub_X_pow_of_mod_eq hd_pos hcast

end TreeDivisibilityHelpers

/-! ### Part A: Ultrametricity and Base-$p$ Tree Bounds along a Line -/

section LineUltrametric

variable {M : ℕ} [NeZero M]

/-- For $p \in \mathrm{primeFactors}(M)$ and $s \le v_p(M)$, the grid $\Lambda(x, M / p^s)$ is
contained in the $p$-line $\ell_p(x)$. -/
theorem mem_grid_div_pow_subset_line {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs : s ≤ M.factorization p) (x : ZMod M) : grid x (M / p ^ s) ⊆ line p x := by
  intro z hz; rw [line_def, mem_grid_iff_dvd_val_sub (div_pow_dvd_M le_rfl)]
  rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M hs)] at hz
  exact (div_pow_dvd_div_pow_of_le hp hs le_rfl).trans hz

private lemma mem_grid_and_line_of_gcd_eq_div_pow {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hsn : s ≤ M.factorization p) {x a : ZMod M} (hgcd : Nat.gcd (x - a).val M = M / p ^ s) :
    a ∈ grid x (M / p ^ s) ∧ a ∈ line p x := by
  have hgrid : a ∈ grid x (M / p ^ s) :=
    (mem_grid_iff_dvd_val_sub (div_pow_dvd_M hsn)).mpr (hgcd ▸ Nat.gcd_dvd_left _ M)
  exact ⟨hgrid, mem_grid_div_pow_subset_line hp hsn x hgrid⟩

/-- Along $\ell_p(x)$ ($p \in \mathrm{primeFactors}(M)$), every point $z \ne x$ satisfies
$\gcd(\mathrm{val}(x - z), M) = M / p^s$ for a unique depth $s \in \{1, \dots, v_p(M)\}$. -/
theorem gcd_val_sub_eq_div_pow_of_mem_line_ne {p : ℕ} (hp : p ∈ M.primeFactors) {x z : ZMod M}
    (hz : z ∈ line p x) (hne : z ≠ x) :
    ∃! s ∈ Finset.Icc 1 (M.factorization p), Nat.gcd (x - z).val M = M / p ^ s := by
  set n := M.factorization p; set g := Nat.gcd (x - z).val M
  have hg_dvd : g ∣ M := Nat.gcd_dvd_right (x - z).val M
  have hg_ne : g ≠ 0 := (Nat.gcd_pos_of_pos_right (x - z).val (NeZero.pos M)).ne'
  have hk_le : g.factorization p ≤ n :=
    (Nat.factorization_le_iff_dvd hg_ne (NeZero.ne M)).mpr hg_dvd p
  have hq_eq : ∀ q ∈ M.primeFactors, q ≠ p → g.factorization q = M.factorization q := fun q hq hqp ↦
    factorization_gcd_val_sub_of_arrayCoord_eq (Nat.prime_of_mem_primeFactors hq)
      ((mem_line_iff_forall_arrayCoord_eq p).mp hz q hq hqp).symm
  have hk_ne_n : g.factorization p ≠ n := by
    intro hkn
    have hg_eq_M : g = M := by
      refine Nat.dvd_antisymm hg_dvd ?_
      rw [← Nat.factorization_le_iff_dvd (NeZero.ne M) hg_ne]; intro q
      by_cases hq : q ∈ M.primeFactors
      · rcases eq_or_ne q p with rfl | hqp
        · exact hkn.ge
        · exact (hq_eq q hq hqp).ge
      · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]; exact Nat.zero_le _
    have hM_dvd : M ∣ (x - z).val := by
      have hdvd_g : g ∣ (x - z).val := Nat.gcd_dvd_left (x - z).val M; rwa [hg_eq_M] at hdvd_g
    exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero (x - z)).mp
      (Nat.eq_zero_of_dvd_of_lt hM_dvd (val_lt _)))).symm
  have hg_eq_div : ∀ s ≤ n, g.factorization p = n - s → g = M / p ^ s := by
    intro s hsn hfac; have hm_ne : M / p ^ s ≠ 0 := div_pow_ne_zero hp hsn
    refine Nat.dvd_antisymm ?_ ?_
    · rw [← Nat.factorization_le_iff_dvd hg_ne hm_ne]; intro q
      rcases eq_or_ne q p with rfl | hqp
      · rw [hfac, factorization_div_pow_same hp hsn]
      · rw [factorization_div_pow_of_ne hp hsn hqp]
        exact (Nat.factorization_le_iff_dvd hg_ne (NeZero.ne M)).mpr hg_dvd q
    · rw [← Nat.factorization_le_iff_dvd hm_ne hg_ne]; intro q
      by_cases hq : q ∈ M.primeFactors
      · rcases eq_or_ne q p with rfl | hqp
        · rw [hfac, factorization_div_pow_same hp hsn]
        · rw [factorization_div_pow_of_ne hp hsn hqp, hq_eq q hq hqp]
      · have hqp : q ≠ p := fun h ↦ hq (h ▸ hp)
        rw [factorization_div_pow_of_ne hp hsn hqp,
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]; exact Nat.zero_le _
  refine ⟨n - g.factorization p, ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩,
    hg_eq_div _ (by lia) (by lia)⟩, fun s ⟨hs_mem, hs_eq⟩ ↦ ?_⟩
  rw [Finset.mem_Icc] at hs_mem
  have hfac_s : g.factorization p = n - s := by rw [hs_eq, factorization_div_pow_same hp hs_mem.2]
  lia

/-- Shell characterization along $\ell_p(x)$: for $p \in \mathrm{primeFactors}(M)$,
$1 \le s \le v_p(M)$, and $z \in \ell_p(x)$, $\gcd(\mathrm{val}(x - z), M) = M / p^s$ if and
only if $z \in \Lambda(x, M / p^s) \setminus \Lambda(x, M / p^{s - 1})$. -/
theorem gcd_val_sub_eq_div_pow_iff_of_mem_line {p s : ℕ} (hp : p ∈ M.primeFactors) (hs1 : 1 ≤ s)
    (hsn : s ≤ M.factorization p) {x z : ZMod M} (hz : z ∈ line p x) :
    Nat.gcd (x - z).val M = M / p ^ s ↔
      z ∈ grid x (M / p ^ s) ∧ z ∉ grid x (M / p ^ (s - 1)) := by
  have h_in : z ∈ grid x (M / p ^ s) ↔ M / p ^ s ∣ Nat.gcd (x - z).val M := by
    rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M hsn), Nat.dvd_gcd_iff,
      and_iff_left (div_pow_dvd_M hsn)]
  have h_prev : z ∈ grid x (M / p ^ (s - 1)) ↔ M / p ^ (s - 1) ∣ Nat.gcd (x - z).val M := by
    rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M (by lia)), Nat.dvd_gcd_iff,
      and_iff_left (div_pow_dvd_M (by lia))]
  rw [h_in, h_prev]
  refine ⟨fun heq ↦ ⟨heq ▸ dvd_rfl, fun hdvd ↦ ?_⟩, fun ⟨hdvd_s, hndvd_prev⟩ ↦ ?_⟩
  · rw [heq, div_pow_sub_one_eq_mul hp hs1 hsn] at hdvd
    exact (lt_mul_of_one_lt_right (div_pow_pos hp hsn)
      (prime_of_mem_primeFactors hp).one_lt).not_ge (Nat.le_of_dvd (div_pow_pos hp hsn) hdvd)
  · by_cases hzx : z = x
    · subst hzx; simp only [sub_self, val_zero, Nat.gcd_zero_left] at hndvd_prev
      exact absurd (div_pow_dvd_M (by lia)) hndvd_prev
    · obtain ⟨t, ⟨ht_mem, ht_eq⟩, _⟩ := gcd_val_sub_eq_div_pow_of_mem_line_ne hp hz hzx
      rw [Finset.mem_Icc] at ht_mem; rw [ht_eq] at hdvd_s hndvd_prev ⊢
      have hts : t ≤ s := by
        have hfac := (Nat.factorization_le_iff_dvd (div_pow_ne_zero hp hsn)
          (div_pow_ne_zero hp ht_mem.2)).mpr hdvd_s p
        rw [factorization_div_pow_same hp hsn, factorization_div_pow_same hp ht_mem.2] at hfac; lia
      have hgt : s - 1 < t := by
        by_contra hle; exact hndvd_prev (div_pow_dvd_div_pow_of_le hp (by lia) (by lia))
      exact congrArg (fun k ↦ M / p ^ k) (by lia)

/-- **Ultrametric identity on a $p$-line**: if $a_1, a_2 \in \ell_p(x)$ satisfy
$\gcd(\mathrm{val}(x - a_1), M) = M / p^{s_1}$ and $\gcd(\mathrm{val}(x - a_2), M) = M / p^{s_2}$
with $1 \le s_1 < s_2 \le v_p(M)$, then $\gcd(\mathrm{val}(a_1 - a_2), M) = M / p^{s_2}$. -/
theorem gcd_val_sub_eq_of_mem_line_of_lt {p s₁ s₂ : ℕ} (hp : p ∈ M.primeFactors)
    {x a₁ a₂ : ZMod M} (ha₁ : a₁ ∈ line p x) (ha₂ : a₂ ∈ line p x)
    (h₁ : Nat.gcd (x - a₁).val M = M / p ^ s₁) (h₂ : Nat.gcd (x - a₂).val M = M / p ^ s₂)
    (hs1 : 1 ≤ s₁) (hs12 : s₁ < s₂) (hs2n : s₂ ≤ M.factorization p) :
    Nat.gcd (a₁ - a₂).val M = M / p ^ s₂ := by
  have ha₂_line : a₂ ∈ line p a₁ := by
    rw [mem_line_iff_forall_arrayCoord_eq] at ha₁ ha₂ ⊢
    exact fun q hq hqp ↦ (ha₂ q hq hqp).trans (ha₁ q hq hqp).symm
  have h1_shell := (gcd_val_sub_eq_div_pow_iff_of_mem_line hp hs1 (hs12.le.trans hs2n) ha₁).mp h₁
  have h2_shell := (gcd_val_sub_eq_div_pow_iff_of_mem_line hp (by lia) hs2n ha₂).mp h₂
  rw [gcd_val_sub_eq_div_pow_iff_of_mem_line hp (by lia) hs2n ha₂_line]
  have ha₁_s2m1 : a₁ ∈ grid x (M / p ^ (s₂ - 1)) := by
    rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M (by lia))]
    rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M (hs12.le.trans hs2n))] at h1_shell
    exact (div_pow_dvd_div_pow_of_le hp (by lia : s₁ ≤ s₂ - 1) (by lia)).trans h1_shell.1
  have ha₁_s2 : a₁ ∈ grid x (M / p ^ s₂) := by
    rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M hs2n)]
    rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M (by lia))] at ha₁_s2m1
    exact (div_pow_dvd_div_pow_of_le hp (Nat.sub_le s₂ 1) hs2n).trans ha₁_s2m1
  rw [grid_eq_of_mem (div_pow_dvd_M hs2n) ha₁_s2,
    grid_eq_of_mem (div_pow_dvd_M (by lia)) ha₁_s2m1]; exact h2_shell

/-- When $M / p^s \notin \mathrm{Div}(S)$ ($1 \le s \le v_p(M)$), all elements of the shell
$T = \{a \in S : \gcd(\mathrm{val}(x - a), M) = M / p^s\}$ lie in a single
$\Lambda(a_0, M / p^{s - 1})$ coset. -/
theorem filter_gcd_val_sub_eq_div_pow_subset_grid {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) {S : Finset (ZMod M)}
    (hnot : M / p ^ s ∉ divSet S) (x : ZMod M)
    {a₀ : ZMod M} (ha₀ : a₀ ∈ S.filter fun a ↦ Nat.gcd (x - a).val M = M / p ^ s) :
    (S.filter fun a ↦ Nat.gcd (x - a).val M = M / p ^ s) ⊆ grid a₀ (M / p ^ (s - 1)) := by
  rcases Finset.mem_filter.mp ha₀ with ⟨ha₀S, ha₀_gcd⟩
  obtain ⟨ha₀_grid, ha₀_line⟩ := mem_grid_and_line_of_gcd_eq_div_pow hp hsn ha₀_gcd
  intro a ha; rcases Finset.mem_filter.mp ha with ⟨haS, ha_gcd⟩
  by_cases haa₀ : a = a₀
  · subst haa₀; exact self_mem_grid a _
  · obtain ⟨_, ha_line⟩ := mem_grid_and_line_of_gcd_eq_div_pow hp hsn ha_gcd
    have ha_line_a₀ : a ∈ line p a₀ := by
      rw [mem_line_iff_forall_arrayCoord_eq] at ha₀_line ha_line ⊢
      exact fun q hq hqp ↦ (ha_line q hq hqp).trans (ha₀_line q hq hqp).symm
    obtain ⟨t, ⟨ht_mem, ht_eq⟩, _⟩ := gcd_val_sub_eq_div_pow_of_mem_line_ne hp ha_line_a₀ haa₀
    rw [Finset.mem_Icc] at ht_mem
    have ha_in_a₀_s : a ∈ grid a₀ (M / p ^ s) := by
      rwa [grid_eq_of_mem (div_pow_dvd_M hsn) ha₀_grid]
    rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M hsn)] at ha_in_a₀_s
    have hts : t ≤ s := by
      have hfac := (Nat.factorization_le_iff_dvd (div_pow_ne_zero hp hsn)
        (div_pow_ne_zero hp ht_mem.2)).mpr
        (ht_eq ▸ Nat.dvd_gcd ha_in_a₀_s (div_pow_dvd_M hsn)) p
      rw [factorization_div_pow_same hp hsn, factorization_div_pow_same hp ht_mem.2] at hfac; lia
    have ht_ne_s : t ≠ s := fun hts_eq ↦ hnot <|
      mem_divSet_iff.mpr ⟨a₀, ha₀S, a, haS, by rw [ht_eq, hts_eq]⟩
    rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M (by lia))]
    exact (div_pow_dvd_div_pow_of_le hp (by lia : t ≤ s - 1) (by lia)).trans
      (ht_eq ▸ Nat.gcd_dvd_left _ M)

end LineUltrametric

/-! ### Part A (continued): Base-$p$ Tree Counting Bounds and Equality Rigidity -/

section TreeCounting

variable {M : ℕ} [NeZero M]

private def branchBase (M p k : ℕ) (y : ZMod M) (c : ℕ) : ZMod M :=
  y + ((c * (M / p ^ k) : ℕ) : ZMod M)

private def branchDepths (M p k : ℕ) (S : Finset (ZMod M)) : Finset ℕ :=
  (Finset.Icc 1 k).filter fun t ↦ M / p ^ t ∈ divSet S

private lemma branchBase_mem_grid {p k : ℕ} (y : ZMod M) (c : ℕ) :
    branchBase M p k y c ∈ grid y (M / p ^ k) := by
  rw [branchBase, mem_grid_iff]; exact ⟨(c : ZMod M), by rw [Nat.cast_mul, mul_comm]⟩

private lemma branchDepths_zero (M p : ℕ) (S : Finset (ZMod M)) :
    branchDepths M p 0 S = ∅ := by simp [branchDepths]

private lemma grid_branchBase_subset {p k : ℕ} (hp : p ∈ M.primeFactors) (hk1 : 1 ≤ k)
    (hkn : k ≤ M.factorization p) (y : ZMod M) (c : ℕ) :
    grid (branchBase M p k y c) (M / p ^ (k - 1)) ⊆ grid y (M / p ^ k) := by
  intro z hz; rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M (by lia))] at hz
  have h1 : M / p ^ k ∣ (branchBase M p k y c - z).val :=
    (div_pow_dvd_div_pow_of_le hp (Nat.sub_le k 1) hkn).trans hz
  have h2 : M / p ^ k ∣ (y - branchBase M p k y c).val :=
    (mem_grid_iff_dvd_val_sub (div_pow_dvd_M hkn)).mp (branchBase_mem_grid y c)
  rw [← mem_grid_iff_dvd_val_sub (div_pow_dvd_M hkn)] at h1 h2; rw [mem_grid_iff] at h1 h2 ⊢
  obtain ⟨u₁, hu₁⟩ := h2; obtain ⟨u₂, hu₂⟩ := h1; exact ⟨u₁ + u₂, by rw [hu₂, hu₁]; ring⟩

private lemma grid_branchBase_disjoint {p k : ℕ} (hp : p ∈ M.primeFactors) (hk1 : 1 ≤ k)
    (hkn : k ≤ M.factorization p) (y : ZMod M) {c₁ c₂ : ℕ} (hc₁ : c₁ < p) (hc₂ : c₂ < p)
    (hne : c₁ ≠ c₂) :
    Disjoint (grid (branchBase M p k y c₁) (M / p ^ (k - 1)))
      (grid (branchBase M p k y c₂) (M / p ^ (k - 1))) := by
  rw [Finset.disjoint_left]; intro z hz₁ hz₂
  have hgrid_eq := (grid_eq_of_mem (div_pow_dvd_M (by lia)) hz₁).symm.trans
    (grid_eq_of_mem (div_pow_dvd_M (by lia)) hz₂)
  have hmem : branchBase M p k y c₂ ∈ grid (branchBase M p k y c₁) (M / p ^ (k - 1)) := by
    rw [hgrid_eq]; exact self_mem_grid _ _
  have hdvd : ∀ a b : ℕ, a ≤ b → b < p →
      M / p ^ (k - 1) ∣ (branchBase M p k y b - branchBase M p k y a).val → a = b := by
    intro a b hab hbp hd
    have hdiff : branchBase M p k y b - branchBase M p k y a =
        (((b - a) * (M / p ^ k) : ℕ) : ZMod M) := by
      simp only [branchBase, Nat.cast_sub hab, Nat.cast_mul]; ring
    have hlt : (b - a) * (M / p ^ k) < M :=
      calc (b - a) * (M / p ^ k) < p * (M / p ^ k) :=
            Nat.mul_lt_mul_of_pos_right (by lia) (div_pow_pos hp hkn)
        _ = M / p ^ (k - 1) := by rw [mul_comm, ← div_pow_sub_one_eq_mul hp hk1 hkn]
        _ ≤ M := Nat.div_le_self M _
    rw [hdiff, val_natCast_of_lt hlt, div_pow_sub_one_eq_mul hp hk1 hkn, mul_comm (M / p ^ k) p,
      Nat.mul_dvd_mul_iff_right (div_pow_pos hp hkn)] at hd
    have hba0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hd (by lia); lia
  rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M (by lia))] at hmem
  rcases le_total c₁ c₂ with h12 | h21
  · exact hne (hdvd c₁ c₂ h12 hc₂ (Nat.dvd_gcd_iff.mp ((gcd_val_sub_comm dvd_rfl
      (branchBase M p k y c₂) (branchBase M p k y c₁)).symm ▸
      Nat.dvd_gcd hmem (div_pow_dvd_M (by lia)))).1)
  · exact hne (hdvd c₂ c₁ h21 hc₁ hmem).symm

private lemma grid_eq_biUnion_branchBase {p k : ℕ} (hp : p ∈ M.primeFactors) (hk1 : 1 ≤ k)
    (hkn : k ≤ M.factorization p) (y : ZMod M) :
    grid y (M / p ^ k) =
      (Finset.range p).biUnion fun c ↦ grid (branchBase M p k y c) (M / p ^ (k - 1)) := by
  refine (Finset.eq_of_subset_of_card_le
    (Finset.biUnion_subset.mpr fun c _ ↦ grid_branchBase_subset hp hk1 hkn y c) ?_).symm
  rw [Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ grid_branchBase_disjoint hp hk1 hkn y
    (Finset.mem_range.mp hc₁) (Finset.mem_range.mp hc₂) hne)]
  have hcard_each : ∀ c ∈ Finset.range p,
      (grid (branchBase M p k y c) (M / p ^ (k - 1))).card = p ^ (k - 1) := fun c _ ↦ by
    rw [card_grid _ (div_pow_dvd_M (by lia)),
      Nat.div_div_self (pow_dvd_M_of_le (by lia)) (NeZero.ne M)]
  rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, Finset.card_range, smul_eq_mul,
    card_grid _ (div_pow_dvd_M hkn), Nat.div_div_self (pow_dvd_M_of_le hkn) (NeZero.ne M),
    ← pow_succ', Nat.sub_add_cancel hk1]

private lemma two_branches_nonempty_imp_mem_divSet {p k : ℕ} (hp : p ∈ M.primeFactors) (hk1 : 1 ≤ k)
    (hkn : k ≤ M.factorization p) {S : Finset (ZMod M)} {x y u₁ u₂ : ZMod M}
    (hy : y ∈ line p x) {c₁ c₂ : ℕ} (hc₁ : c₁ < p) (hc₂ : c₂ < p) (hne : c₁ ≠ c₂)
    (hu₁ : u₁ ∈ S ∩ grid (branchBase M p k y c₁) (M / p ^ (k - 1)))
    (hu₂ : u₂ ∈ S ∩ grid (branchBase M p k y c₂) (M / p ^ (k - 1))) :
    M / p ^ k ∈ divSet S := by
  rcases Finset.mem_inter.mp hu₁ with ⟨hu₁S, hu₁g⟩; rcases Finset.mem_inter.mp hu₂ with ⟨hu₂S, hu₂g⟩
  have hu₁_y : u₁ ∈ grid y (M / p ^ k) := grid_branchBase_subset hp hk1 hkn y c₁ hu₁g
  have hu₂_y : u₂ ∈ grid y (M / p ^ k) := grid_branchBase_subset hp hk1 hkn y c₂ hu₂g
  have hu₁_line : u₁ ∈ line p x := by
    have hsub := mem_grid_div_pow_subset_line hp hkn y hu₁_y
    rwa [line_def, grid_eq_of_mem (div_pow_dvd_M le_rfl) hy] at hsub
  have hu₂_line : u₂ ∈ line p x := by
    have hsub := mem_grid_div_pow_subset_line hp hkn y hu₂_y
    rwa [line_def, grid_eq_of_mem (div_pow_dvd_M le_rfl) hy] at hsub
  have hu₂_line_u₁ : u₂ ∈ line p u₁ := by
    rw [mem_line_iff_forall_arrayCoord_eq] at hu₁_line hu₂_line ⊢
    exact fun q hq hqp ↦ (hu₂_line q hq hqp).trans (hu₁_line q hq hqp).symm
  have hne_u : u₂ ≠ u₁ := fun h ↦ Finset.disjoint_left.mp
    (grid_branchBase_disjoint hp hk1 hkn y hc₁ hc₂ hne) hu₁g (h ▸ hu₂g)
  obtain ⟨t, ⟨ht_mem, ht_eq⟩, _⟩ := gcd_val_sub_eq_div_pow_of_mem_line_ne hp hu₂_line_u₁ hne_u
  rw [Finset.mem_Icc] at ht_mem
  have hu₂_u₁_k : u₂ ∈ grid u₁ (M / p ^ k) := by rwa [grid_eq_of_mem (div_pow_dvd_M hkn) hu₁_y]
  rw [mem_grid_iff_dvd_val_sub (div_pow_dvd_M hkn)] at hu₂_u₁_k
  have htk : t ≤ k := by
    have hfac := (Nat.factorization_le_iff_dvd (div_pow_ne_zero hp hkn)
      (div_pow_ne_zero hp ht_mem.2)).mpr (ht_eq ▸ Nat.dvd_gcd hu₂_u₁_k (div_pow_dvd_M hkn)) p
    rw [factorization_div_pow_same hp hkn, factorization_div_pow_same hp ht_mem.2] at hfac; lia
  have hnot_lt : ¬ t ≤ k - 1 := fun hle ↦ by
    have hu₂_u₁_prev : u₂ ∈ grid u₁ (M / p ^ (k - 1)) :=
      (mem_grid_iff_dvd_val_sub (div_pow_dvd_M (by lia))).mpr
        ((div_pow_dvd_div_pow_of_le hp hle (by lia)).trans (ht_eq ▸ Nat.gcd_dvd_left _ M))
    have hgrid1 := grid_eq_of_mem (div_pow_dvd_M (by lia : k - 1 ≤ M.factorization p)) hu₁g
    have hgrid2 := grid_eq_of_mem (div_pow_dvd_M (by lia : k - 1 ≤ M.factorization p)) hu₂g
    have hgrid12 := grid_eq_of_mem (div_pow_dvd_M (by lia : k - 1 ≤ M.factorization p)) hu₂_u₁_prev
    exact Finset.disjoint_left.mp (grid_branchBase_disjoint hp hk1 hkn y hc₁ hc₂ hne)
      (by rw [← hgrid1, ← hgrid12, hgrid2]; exact hu₂g) hu₂g
  exact mem_divSet_iff.mpr ⟨u₁, hu₁S, u₂, hu₂S, by rw [ht_eq, show t = k by lia]⟩

omit [NeZero M] in
private lemma branchDepths_succ {p k : ℕ} (S : Finset (ZMod M)) :
    branchDepths M p (k + 1) S =
      if M / p ^ (k + 1) ∈ divSet S then insert (k + 1) (branchDepths M p k S)
      else branchDepths M p k S := by
  ext t; rw [branchDepths, Finset.mem_filter, Finset.mem_Icc]; split_ifs with hmem
  · rw [Finset.mem_insert, branchDepths, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨ht1, htk⟩, hdiv⟩ ↦ (eq_or_lt_of_le htk).imp id (fun _ ↦ ⟨⟨ht1, by lia⟩, hdiv⟩),
      ?_⟩
    rintro (rfl | ⟨⟨ht1, htk⟩, hdiv⟩)
    · exact ⟨⟨by lia, le_rfl⟩, hmem⟩
    · exact ⟨⟨ht1, by lia⟩, hdiv⟩
  · rw [branchDepths, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨ht1, htk⟩, hdiv⟩ ↦ ⟨⟨ht1, ?_⟩, hdiv⟩,
      fun ⟨⟨ht1, htk⟩, hdiv⟩ ↦ ⟨⟨ht1, by lia⟩, hdiv⟩⟩
    have hne : t ≠ k + 1 := fun h ↦ hmem (h ▸ hdiv); lia

private lemma split_branchBase_step {p k : ℕ} (hp : p ∈ M.primeFactors) (hk1 : 1 ≤ k + 1)
    (hk1n : k + 1 ≤ M.factorization p) {S : Finset (ZMod M)} {x y : ZMod M} (hy : y ∈ line p x)
    {U : Finset (ZMod M)} (hU : U ⊆ S ∩ grid y (M / p ^ (k + 1))) :
    U = (Finset.range p).biUnion (fun c ↦ U ∩ grid (branchBase M p (k + 1) y c) (M / p ^ k)) ∧
      ((Finset.range p : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun c ↦ U ∩ grid (branchBase M p (k + 1) y c) (M / p ^ k)) ∧
      (∀ c < p, branchBase M p (k + 1) y c ∈ line p x) ∧
      (∀ c, U ∩ grid (branchBase M p (k + 1) y c) (M / p ^ k) ⊆
        S ∩ grid (branchBase M p (k + 1) y c) (M / p ^ k)) := by
  refine ⟨?_, ?_, ?_, fun _ ↦ Finset.inter_subset_inter_right (hU.trans Finset.inter_subset_left)⟩
  · have hbi := grid_eq_biUnion_branchBase hp hk1 hk1n y; rw [Nat.add_sub_cancel] at hbi
    rw [← Finset.inter_biUnion, ← hbi,
      Finset.inter_eq_left.mpr (hU.trans Finset.inter_subset_right)]
  · exact fun c₁ hc₁ c₂ hc₂ hne ↦
      (grid_branchBase_disjoint hp hk1 hk1n y (Finset.mem_range.mp hc₁)
        (Finset.mem_range.mp hc₂) hne).mono Finset.inter_subset_right Finset.inter_subset_right
  · intro c _; have hsub := mem_grid_div_pow_subset_line hp hk1n y (branchBase_mem_grid y c)
    rwa [line_def, grid_eq_of_mem (div_pow_dvd_M le_rfl) hy] at hsub

private lemma card_le_pow_branchDepths {p : ℕ} (hp : p ∈ M.primeFactors) (S : Finset (ZMod M)) :
    ∀ k ≤ M.factorization p, ∀ {x y : ZMod M}, y ∈ line p x →
      ∀ {U : Finset (ZMod M)}, U ⊆ S ∩ grid y (M / p ^ k) →
        U.card ≤ p ^ (branchDepths M p k S).card := by
  intro k; induction k with
  | zero =>
    intro _ x y _ U hU
    have hgrid0 : grid y (M / p ^ 0) = {y} := by
      rw [pow_zero, Nat.div_one, grid_eq_filter_castHom y dvd_rfl]; ext z; simp
    have hsub : U ⊆ {y} := fun z hz ↦ by
      have hz' := (Finset.mem_inter.mp (hU hz)).2; rwa [hgrid0] at hz'
    rw [branchDepths_zero, Finset.card_empty, pow_zero]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    intro hk1n x y hy U hU; have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    obtain ⟨hsplit, hdisj, hy_branch, hbranch_sub⟩ := split_branchBase_step hp hk1 hk1n hy hU
    have hbranch_le : ∀ c < p, (U ∩ grid (branchBase M p (k + 1) y c) (M / p ^ k)).card ≤
        p ^ (branchDepths M p k S).card :=
      fun c hc ↦ ih (by lia) (hy_branch c hc) (hbranch_sub c)
    rw [hsplit, Finset.card_biUnion hdisj, branchDepths_succ]; split_ifs with hmem
    · rw [Finset.card_insert_of_notMem (by simp [branchDepths]), pow_succ']
      calc ∑ c ∈ Finset.range p, (U ∩ grid (branchBase M p (k + 1) y c) (M / p ^ k)).card
          ≤ ∑ _c ∈ Finset.range p, p ^ (branchDepths M p k S).card :=
            Finset.sum_le_sum fun c hc ↦ hbranch_le c (Finset.mem_range.mp hc)
        _ = p * p ^ (branchDepths M p k S).card := by simp
    · by_cases hempty : ∀ c ∈ Finset.range p,
          U ∩ grid (branchBase M p (k + 1) y c) (M / p ^ k) = ∅
      · rw [Finset.sum_eq_zero fun c hc ↦ by rw [hempty c hc, Finset.card_empty]]
        exact Nat.zero_le _
      · push Not at hempty; obtain ⟨c₀, hc₀, u₀, hu₀⟩ := hempty
        have huniq : ∀ c ∈ Finset.range p, c ≠ c₀ →
            U ∩ grid (branchBase M p (k + 1) y c) (M / p ^ k) = ∅ := by
          intro c hc hcc₀; by_contra hne_c
          obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne_c
          exact hmem (two_branches_nonempty_imp_mem_divSet hp hk1 hk1n hy
            (Finset.mem_range.mp hc₀) (Finset.mem_range.mp hc) hcc₀.symm
            (hbranch_sub c₀ hu₀) (hbranch_sub c hu))
        rw [Finset.sum_eq_single c₀ (fun c hc hne ↦ by rw [huniq c hc hne, Finset.card_empty])
          (fun hnot ↦ absurd hc₀ hnot)]
        exact hbranch_le c₀ (Finset.mem_range.mp hc₀)

private lemma cyclotomic_dvd_of_card_eq_pow_branchDepths {p : ℕ} (hp : p ∈ M.primeFactors)
    (S : Finset (ZMod M)) :
    ∀ k ≤ M.factorization p, ∀ {x y : ZMod M}, y ∈ line p x →
      ∀ {U : Finset (ZMod M)}, U ⊆ S ∩ grid y (M / p ^ k) →
        U.card = p ^ (branchDepths M p k S).card →
        (∀ r ∈ branchDepths M p k S, ∀ d, d ∣ M →
          d.factorization p = M.factorization p + 1 - r →
          Polynomial.cyclotomic d ℤ ∣ setMaskPoly U) ∧
        (1 ≤ k → M / p ∈ divSet S → ∀ u ∈ U, u +ᵥ stdFiber p ⊆ U) := by
  intro k; induction k with
  | zero =>
    intro _ _ _ _ _ _ _
    exact ⟨fun r hr ↦ by simp [branchDepths] at hr,
      fun hk1 ↦ absurd hk1 (Nat.not_le_of_gt zero_lt_one)⟩
  | succ k ih =>
    intro hk1n x y hy U hU hcard; have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hp_prime := prime_of_mem_primeFactors hp
    obtain ⟨hsplit, hdisj, hy_branch, hbranch_sub⟩ := split_branchBase_step hp hk1 hk1n hy hU
    set B : ℕ → Finset (ZMod M) := fun c ↦ U ∩ grid (branchBase M p (k + 1) y c) (M / p ^ k)
    have hbranch_le : ∀ c < p, (B c).card ≤ p ^ (branchDepths M p k S).card := fun c hc ↦
      card_le_pow_branchDepths hp S k (by lia) (hy_branch c hc) (hbranch_sub c)
    rw [hsplit, Finset.card_biUnion hdisj, branchDepths_succ] at hcard; rw [branchDepths_succ]
    split_ifs at hcard ⊢ with hmem
    · rw [Finset.card_insert_of_notMem (by simp [branchDepths]), pow_succ'] at hcard
      have hcard_each : ∀ c ∈ Finset.range p, (B c).card = p ^ (branchDepths M p k S).card := by
        intro c hc; by_contra hne_card
        have hsum_lt : ∑ i ∈ Finset.range p, (B i).card <
            ∑ _i ∈ Finset.range p, p ^ (branchDepths M p k S).card :=
          Finset.sum_lt_sum (fun i hi ↦ hbranch_le i (Finset.mem_range.mp hi))
            ⟨c, hc, lt_of_le_of_ne (hbranch_le c (Finset.mem_range.mp hc)) hne_card⟩
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt; omega
      refine ⟨?_, ?_⟩
      · intro r hr d hdM hdp; have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)
        rw [hsplit, setMaskPoly_biUnion_disjoint (Finset.range p) B hdisj]
        rcases Finset.mem_insert.mp hr with rfl | hr_prev
        · have hd_dvd_prev : d ∣ M / p ^ k :=
            dvd_div_pow_sub_one_of_factorization_eq hp hk1 hk1n hdM hdp
          set Pcoeff : Polynomial ℤ := Polynomial.C ((p : ℤ) ^ (branchDepths M p k S).card)
          have hcongr_c : ∀ c ∈ Finset.range p, Polynomial.cyclotomic d ℤ ∣ setMaskPoly (B c) -
              Pcoeff * ((X : Polynomial ℤ) ^ y.val * ((X ^ (M / p ^ (k + 1))) ^ c)) := by
            intro c hc
            have hbase_diff : Polynomial.cyclotomic d ℤ ∣
                (X : Polynomial ℤ) ^ (branchBase M p (k + 1) y c).val -
                  X ^ (y.val + c * (M / p ^ (k + 1))) := by
              have hval_mod : ((branchBase M p (k + 1) y c).val : ZMod d) =
                  ((y.val + c * (M / p ^ (k + 1)) : ℕ) : ZMod d) := by
                rw [branchBase, natCast_val_eq_castHom hdM, map_add, map_natCast,
                  ← natCast_val_eq_castHom hdM, Nat.cast_add]
              have : NeZero d := ⟨hd_pos.ne'⟩
              exact cyclotomic_dvd_X_pow_sub_X_pow_of_mod_eq hd_pos
                ((ZMod.natCast_eq_natCast_iff _ _ d).mp hval_mod)
            have hsum_Bc : Polynomial.cyclotomic d ℤ ∣ setMaskPoly (B c) -
                Pcoeff * (X : Polynomial ℤ) ^ (branchBase M p (k + 1) y c).val := by
              rw [setMaskPoly_def, show Pcoeff = ∑ _u ∈ B c, (1 : Polynomial ℤ) by
                simp [Pcoeff, hcard_each c hc], Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.dvd_sum fun u hu ↦ ?_; rw [one_mul]
              have hu_grid := (mem_grid_iff_dvd_val_sub (div_pow_dvd_M (by lia))).mp
                (Finset.mem_inter.mp hu).2
              exact dvd_neg.mp (by simpa [neg_sub] using
                cyclotomic_dvd_X_pow_sub_X_pow_of_dvd_sub hd_pos hdM (hd_dvd_prev.trans hu_grid))
            rw [show setMaskPoly (B c) -
                  Pcoeff * ((X : Polynomial ℤ) ^ y.val * ((X ^ (M / p ^ (k + 1))) ^ c)) =
                (setMaskPoly (B c) -
                    Pcoeff * (X : Polynomial ℤ) ^ (branchBase M p (k + 1) y c).val) +
                Pcoeff * ((X : Polynomial ℤ) ^ (branchBase M p (k + 1) y c).val -
                    X ^ (y.val + c * (M / p ^ (k + 1)))) by
              rw [pow_add (X : Polynomial ℤ) y.val, ← pow_mul, mul_comm (M / p ^ (k + 1)) c]; ring]
            exact dvd_add hsum_Bc (dvd_mul_of_dvd_right hbase_diff _)
          have hsum_dvd : Polynomial.cyclotomic d ℤ ∣
              (∑ c ∈ Finset.range p, setMaskPoly (B c)) -
                Pcoeff * (X : Polynomial ℤ) ^ y.val * scaleFiberPoly M p (k + 1) := by
            rw [scaleFiberPoly_prime_eq_sum hp_prime M (k + 1), Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            refine Finset.dvd_sum fun c hc ↦ ?_
            rw [show setMaskPoly (B c) -
                  Pcoeff * (X : Polynomial ℤ) ^ y.val * X ^ (c * (M / p ^ (k + 1))) =
                setMaskPoly (B c) -
                  Pcoeff * ((X : Polynomial ℤ) ^ y.val * ((X ^ (M / p ^ (k + 1))) ^ c)) by
              rw [← pow_mul, mul_comm c (M / p ^ (k + 1))]; ring]
            exact hcongr_c c hc
          simpa using dvd_add hsum_dvd (dvd_mul_of_dvd_right
            ((cyclotomic_dvd_scaleFiberPoly_iff hp_prime hk1n hdM).mpr hdp)
            (Pcoeff * (X : Polynomial ℤ) ^ y.val))
        · exact Finset.dvd_sum fun c hc ↦ (ih (by lia) (hy_branch c (Finset.mem_range.mp hc))
            (hbranch_sub c) (hcard_each c hc)).1 r hr_prev d hdM hdp
      · intro _ hMp u hu; rcases Finset.mem_biUnion.mp (hsplit ▸ hu) with ⟨c, hc, huc⟩
        rcases eq_or_ne k 0 with rfl | hk_ne
        · have hmem_eq : ∀ {j : ℕ} {w : ZMod M},
              w ∈ B j → w = branchBase M p 1 y j := fun {j w} hw ↦ by
            have hz_grid := (Finset.mem_inter.mp hw).2
            rw [pow_zero, Nat.div_one, grid_eq_filter_castHom _ dvd_rfl,
              Finset.mem_filter] at hz_grid
            simpa [natCast_val_eq_castHom dvd_rfl] using hz_grid.2
          have hall_y : ∀ j < p, branchBase M p 1 y j ∈ U := fun j hj ↦ by
            have hcard_j := hcard_each j (Finset.mem_range.mpr hj)
            rw [branchDepths_zero, Finset.card_empty, pow_zero, Finset.card_eq_one] at hcard_j
            obtain ⟨z, hz⟩ := hcard_j; have hz_mem : z ∈ B j := hz ▸ Finset.mem_singleton_self z
            exact (hmem_eq hz_mem) ▸ (Finset.mem_inter.mp hz_mem).1
          have hgrid_u : u +ᵥ stdFiber p = grid y (M / p) := by
            rw [vadd_stdFiber_eq_grid hp_prime (dvd_of_mem_primeFactors hp), hmem_eq huc,
              ← pow_one p, grid_eq_of_mem (div_pow_dvd_M (by lia : 1 ≤ M.factorization p))]
            simpa only [pow_one] using branchBase_mem_grid (M := M) (p := p) (k := 1) y c
          rw [hgrid_u, ← vadd_stdFiber_eq_grid hp_prime (dvd_of_mem_primeFactors hp)]
          intro z hz; rcases Finset.mem_vadd_finset.mp hz with ⟨f, hf, rfl⟩
          rcases mem_stdFiber_iff.mp hf with ⟨j, hj, rfl⟩
          simpa [branchBase, pow_one, vadd_eq_add] using hall_y j hj
        · refine ((ih (by lia) (hy_branch c (Finset.mem_range.mp hc))
            (hbranch_sub c) (hcard_each c hc)).2 (by lia) hMp u huc).trans ?_
          conv_rhs => rw [hsplit]
          exact Finset.subset_biUnion_of_mem B hc
    · have hex : ∃ c ∈ Finset.range p, (B c).Nonempty := by
        by_contra hnot; push Not at hnot
        rw [Finset.sum_eq_zero fun c hc ↦ by
          change (B c).card = 0; rw [hnot c hc, Finset.card_empty]] at hcard
        exact (pow_pos hp_prime.pos _).ne' hcard.symm
      obtain ⟨c₀, hc₀, u₀, hu₀⟩ := hex
      have huniq : ∀ c ∈ Finset.range p, c ≠ c₀ → B c = ∅ := by
        intro c hc hcc₀; by_contra hne_c
        obtain ⟨u₁, hu₁⟩ := Finset.nonempty_iff_ne_empty.mpr hne_c
        exact hmem (two_branches_nonempty_imp_mem_divSet hp hk1 hk1n hy
          (Finset.mem_range.mp hc₀) (Finset.mem_range.mp hc) hcc₀.symm
          (hbranch_sub c₀ hu₀) (hbranch_sub c hu₁))
      have hU_eq : U = B c₀ := by
        rw [hsplit]; ext z; simp only [Finset.mem_biUnion]
        refine ⟨fun ⟨c, hc, hzc⟩ ↦ ?_, fun hzc ↦ ⟨c₀, hc₀, hzc⟩⟩
        rcases eq_or_ne c c₀ with rfl | hne
        · exact hzc
        · change z ∈ B c at hzc; rw [huniq c hc hne] at hzc
          exact absurd hzc (Finset.notMem_empty _)
      rw [Finset.sum_eq_single c₀ (fun c hc hne ↦ by
          change (B c).card = 0; rw [huniq c hc hne, Finset.card_empty])
        (fun hnot ↦ absurd hc₀ hnot)] at hcard
      obtain ⟨hih1, hih2⟩ :=
        ih (by lia) (hy_branch c₀ (Finset.mem_range.mp hc₀)) (hbranch_sub c₀) hcard
      refine ⟨fun r hr d hdM hdp ↦ ?_, fun _ hMp u hu ↦ ?_⟩
      · rw [hU_eq]; exact hih1 r hr d hdM hdp
      · rcases eq_or_ne k 0 with rfl | hk_ne
        · rw [zero_add, pow_one] at hmem; exact absurd hMp hmem
        · rw [hU_eq] at hu ⊢; exact hih2 (by lia) hMp u hu

/-- Base-$p$ tree upper bound on shell counts when $M / p^s \notin \mathrm{Div}(S)$
($p \in \mathrm{primeFactors}(M)$, $1 \le s \le v_p(M)$):
$\mathbb{S}_{M / p^s}^M[x] \le p^{|\{1 \le t \le s - 1 : M / p^t \in \mathrm{Div}(S)\}|}$. -/
theorem setBoxNat_div_pow_le_of_notMem_divSet {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) (S : Finset (ZMod M))
    (hnot : M / p ^ s ∉ divSet S) (x : ZMod M) :
    setBoxNat M S x (M / p ^ s) ≤
      p ^ ((Finset.Icc 1 (s - 1)).filter fun t ↦ M / p ^ t ∈ divSet S).card := by
  set T := S.filter fun a ↦ Nat.gcd (x - a).val M = M / p ^ s
  change T.card ≤ p ^ (branchDepths M p (s - 1) S).card
  rcases T.eq_empty_or_nonempty with hT_empty | ⟨a₀, ha₀⟩
  · rw [hT_empty, Finset.card_empty]; exact Nat.zero_le _
  · exact card_le_pow_branchDepths hp S (s - 1) (by lia)
      (mem_grid_and_line_of_gcd_eq_div_pow hp hsn (Finset.mem_filter.mp ha₀).2).2
      (Finset.subset_inter (Finset.filter_subset _ _)
        (filter_gcd_val_sub_eq_div_pow_subset_grid hp hs1 hsn hnot x ha₀))

/-- Real-valued form of `ZMod.setBoxNat_div_pow_le_of_notMem_divSet`. -/
theorem setBox_div_pow_le_of_notMem_divSet {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) (S : Finset (ZMod M))
    (hnot : M / p ^ s ∉ divSet S) (x : ZMod M) :
    setBox M S x (M / p ^ s) ≤
      (p ^ ((Finset.Icc 1 (s - 1)).filter fun t ↦ M / p ^ t ∈ divSet S).card : ℝ) := by
  rw [← cast_setBoxNat]; exact_mod_cast setBoxNat_div_pow_le_of_notMem_divSet hp hs1 hsn S hnot x

/-- Equality rigidity for shell counts when $M / p^s \notin \mathrm{Div}(S)$: if
$\mathbb{S}_{M / p^s}^M[x] = p^{|D_S|}$ where
$D_S = \{1 \le t \le s - 1 : M / p^t \in \mathrm{Div}(S)\}$, then the shell
$T = \{a \in S : \gcd(\mathrm{val}(x - a), M) = M / p^s\}$ is nonempty, satisfies
$\Phi_d(X) \mid T(X)$ for every $r \in D_S$ and every $d \mid M$ with $v_p(d) = v_p(M) + 1 - r$,
and satisfies $a_0 + F_p \subseteq T$ for every $a_0 \in T$ whenever $1 \in D_S$. -/
theorem cyclotomic_dvd_setMaskPoly_of_setBoxNat_div_pow_eq {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) {S : Finset (ZMod M)}
    (hnot : M / p ^ s ∉ divSet S) {x : ZMod M}
    (heq : setBoxNat M S x (M / p ^ s) =
      p ^ ((Finset.Icc 1 (s - 1)).filter fun t ↦ M / p ^ t ∈ divSet S).card) :
    let T := S.filter fun a ↦ Nat.gcd (x - a).val M = M / p ^ s
    let D_S := (Finset.Icc 1 (s - 1)).filter fun t ↦ M / p ^ t ∈ divSet S
    T.Nonempty ∧
      (∀ r ∈ D_S, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
        Polynomial.cyclotomic d ℤ ∣ setMaskPoly T) ∧
      (1 ∈ D_S → ∀ a₀ ∈ T, a₀ +ᵥ stdFiber p ⊆ T) := by
  intro T D_S
  have hT_ne : T.Nonempty := by
    rw [← Finset.card_pos]; change 0 < setBoxNat M S x (M / p ^ s); rw [heq]
    exact pow_pos (prime_of_mem_primeFactors hp).pos _
  obtain ⟨a₀, ha₀⟩ := hT_ne
  obtain ⟨hcyc, hfib⟩ := cyclotomic_dvd_of_card_eq_pow_branchDepths hp S (s - 1) (by lia)
    (mem_grid_and_line_of_gcd_eq_div_pow hp hsn (Finset.mem_filter.mp ha₀).2).2
    (Finset.subset_inter (Finset.filter_subset _ _)
      (filter_gcd_val_sub_eq_div_pow_subset_grid hp hs1 hsn hnot x ha₀)) heq
  refine ⟨⟨a₀, ha₀⟩, hcyc, fun h1 ↦ ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc, pow_one] at h1; exact hfib h1.1.2 h1.2

private lemma filter_gcd_eq_div_pow_eq_biUnion_branchBase {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) (S : Finset (ZMod M)) (x : ZMod M) :
    (S.filter fun b ↦ Nat.gcd (x - b).val M = M / p ^ s) =
      (Finset.Ico 1 p).biUnion fun c ↦ S ∩ grid (branchBase M p s x c) (M / p ^ (s - 1)) := by
  ext z; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_inter]
  refine ⟨fun ⟨hzS, hzgcd⟩ ↦ ?_, fun ⟨c, ⟨_, hcp⟩, hzS, hzgrid⟩ ↦ ⟨hzS, ?_⟩⟩
  · obtain ⟨hz_grid, hz_line⟩ := mem_grid_and_line_of_gcd_eq_div_pow hp hsn hzgcd
    have hz_not_prev := ((gcd_val_sub_eq_div_pow_iff_of_mem_line hp hs1 hsn hz_line).mp hzgcd).2
    rw [grid_eq_biUnion_branchBase hp hs1 hsn x, Finset.mem_biUnion] at hz_grid
    obtain ⟨c, hc, hzc⟩ := hz_grid
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [show branchBase M p s x 0 = x by simp [branchBase]] at hzc
      exact hz_not_prev hzc
    exact ⟨c, ⟨by lia, Finset.mem_range.mp hc⟩, hzS, hzc⟩
  · have hz_grid : z ∈ grid x (M / p ^ s) := grid_branchBase_subset hp hs1 hsn x c hzgrid
    rw [gcd_val_sub_eq_div_pow_iff_of_mem_line hp hs1 hsn
      (mem_grid_div_pow_subset_line hp hsn x hz_grid)]
    refine ⟨hz_grid, fun hz_prev ↦ ?_⟩
    rw [show grid x (M / p ^ (s - 1)) = grid (branchBase M p s x 0) (M / p ^ (s - 1)) by
      simp [branchBase]] at hz_prev
    exact Finset.disjoint_left.mp (grid_branchBase_disjoint hp hs1 hsn x
      (prime_of_mem_primeFactors hp).pos hcp (by lia)) hz_prev hzgrid

/-- Base-$p$ tree upper bound on shell counts centered at an element $x \in S$
($p \in \mathrm{primeFactors}(M)$, $1 \le s \le v_p(M)$):
$\mathbb{S}_{M / p^s}^M[x] \le (p - 1) \cdot
p^{|\{1 \le t \le s - 1 : M / p^t \in \mathrm{Div}(S)\}|}$. -/
theorem setBoxNat_div_pow_le_of_mem {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) {S : Finset (ZMod M)} {x : ZMod M}
    (_hx : x ∈ S) :
    setBoxNat M S x (M / p ^ s) ≤
      (p - 1) * p ^ ((Finset.Icc 1 (s - 1)).filter fun t ↦ M / p ^ t ∈ divSet S).card := by
  rw [setBoxNat_def, filter_gcd_eq_div_pow_eq_biUnion_branchBase hp hs1 hsn S x,
    Finset.card_biUnion fun c₁ hc₁ c₂ hc₂ hne ↦ (grid_branchBase_disjoint hp hs1 hsn x
      (Finset.mem_Ico.mp (Finset.mem_coe.mp hc₁)).2
      (Finset.mem_Ico.mp (Finset.mem_coe.mp hc₂)).2 hne).mono
      Finset.inter_subset_right Finset.inter_subset_right]
  calc ∑ c ∈ Finset.Ico 1 p, (S ∩ grid (branchBase M p s x c) (M / p ^ (s - 1))).card
      ≤ ∑ _c ∈ Finset.Ico 1 p, p ^ (branchDepths M p (s - 1) S).card :=
        Finset.sum_le_sum fun c _ ↦ card_le_pow_branchDepths hp S (s - 1) (by lia)
          (mem_grid_div_pow_subset_line hp hsn x (branchBase_mem_grid x c)) Finset.Subset.rfl
    _ = (p - 1) * p ^ ((Finset.Icc 1 (s - 1)).filter fun t ↦ M / p ^ t ∈ divSet S).card := by
        simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; rfl

/-- Real-valued form of `ZMod.setBoxNat_div_pow_le_of_mem`. -/
theorem setBox_div_pow_le_of_mem {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) {S : Finset (ZMod M)} {x : ZMod M}
    (hx : x ∈ S) :
    setBox M S x (M / p ^ s) ≤
      (((p - 1) * p ^ ((Finset.Icc 1 (s - 1)).filter fun t ↦ M / p ^ t ∈ divSet S).card : ℕ) :
        ℝ) := by
  rw [← cast_setBoxNat]; exact_mod_cast setBoxNat_div_pow_le_of_mem hp hs1 hsn hx

private lemma inter_grid_eq_union_filter_gcd {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) (S : Finset (ZMod M)) (y : ZMod M) :
    S ∩ grid y (M / p ^ s) =
      (S ∩ grid y (M / p ^ (s - 1))) ∪ (S.filter fun z ↦ Nat.gcd (y - z).val M = M / p ^ s) ∧
    Disjoint (S ∩ grid y (M / p ^ (s - 1)))
      (S.filter fun z ↦ Nat.gcd (y - z).val M = M / p ^ s) := by
  have hp0 := (prime_of_mem_primeFactors hp).pos; refine ⟨?_, ?_⟩
  · rw [filter_gcd_eq_div_pow_eq_biUnion_branchBase hp hs1 hsn S y,
      grid_eq_biUnion_branchBase hp hs1 hsn y, Finset.inter_biUnion]
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext c; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; lia
    rw [hrange, Finset.biUnion_insert, show branchBase M p s y 0 = y by simp [branchBase]]
  · rw [filter_gcd_eq_div_pow_eq_biUnion_branchBase hp hs1 hsn S y,
      Finset.disjoint_biUnion_right]; intro c hc
    rw [show grid y (M / p ^ (s - 1)) = grid (branchBase M p s y 0) (M / p ^ (s - 1)) by
      simp [branchBase]]
    exact (grid_branchBase_disjoint hp hs1 hsn y hp0 (Finset.mem_Ico.mp hc).2
      (Nat.ne_of_lt (Finset.mem_Ico.mp hc).1)).mono
      Finset.inter_subset_right Finset.inter_subset_right

private lemma card_inter_grid_eq_pow_of_forall_setBoxNat_eq {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) {S : Finset (ZMod M)} {b₀ : ZMod M}
    (hb₀ : b₀ ∈ S) (hs_div : M / p ^ s ∈ divSet S)
    (hunif : ∀ y ∈ S ∩ grid b₀ (M / p ^ s),
      setBoxNat M S y (M / p ^ s) = (p - 1) * p ^ (branchDepths M p (s - 1) S).card) :
    (S ∩ grid b₀ (M / p ^ s)).card = p ^ (branchDepths M p s S).card := by
  have hp_prime := prime_of_mem_primeFactors hp; have hp0 := hp_prime.pos
  set C := S ∩ grid b₀ (M / p ^ s); set d' := (branchDepths M p (s - 1) S).card
  let B : ℕ → Finset (ZMod M) := fun c ↦ S ∩ grid (branchBase M p s b₀ c) (M / p ^ (s - 1))
  have hC_split : C = (Finset.range p).biUnion B := by
    rw [← Finset.inter_biUnion, ← grid_eq_biUnion_branchBase hp hs1 hsn b₀]
  have hB_disj : ((Finset.range p : Finset ℕ) : Set ℕ).PairwiseDisjoint B :=
    fun c₁ hc₁ c₂ hc₂ hne ↦ (grid_branchBase_disjoint hp hs1 hsn b₀ (Finset.mem_range.mp hc₁)
      (Finset.mem_range.mp hc₂) hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hB0_eq : B 0 = S ∩ grid b₀ (M / p ^ (s - 1)) := by simp [B, branchBase]
  have hC_card_eq : ∀ y ∈ C, C.card = (S ∩ grid y (M / p ^ (s - 1))).card + (p - 1) * p ^ d' := by
    intro y hy
    have hCy : C = S ∩ grid y (M / p ^ s) := by
      dsimp [C]; rw [grid_eq_of_mem (div_pow_dvd_M hsn) (Finset.mem_inter.mp hy).2]
    obtain ⟨hsplit_y, hdisj_y⟩ := inter_grid_eq_union_filter_gcd hp hs1 hsn S y
    rw [hCy, hsplit_y, Finset.card_union_of_disjoint hdisj_y, ← setBoxNat_def, hunif y hy]
  have hb₀C : b₀ ∈ C := Finset.mem_inter.mpr ⟨hb₀, self_mem_grid b₀ _⟩
  have hB0_pos : 1 ≤ (B 0).card := Finset.card_pos.mpr
    ⟨b₀, by rw [hB0_eq]; exact Finset.mem_inter.mpr ⟨hb₀, self_mem_grid b₀ _⟩⟩
  have hB0_le : (B 0).card ≤ p ^ d' := by
    rw [hB0_eq]
    exact card_le_pow_branchDepths hp S (s - 1) (by lia) (self_mem_grid b₀ _) Finset.Subset.rfl
  let I := (Finset.range p).filter fun c ↦ (B c).Nonempty
  have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp0, Finset.card_pos.mp (by lia)⟩⟩
  have hI_le : I.card ≤ p := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hBc_card : ∀ c ∈ I, (B c).card = (B 0).card := by
    intro c hc; obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hc).2
    have hyC : y ∈ C := hC_split ▸ Finset.mem_biUnion.mpr ⟨c, (Finset.mem_filter.mp hc).1, hy⟩
    have hBy : B c = S ∩ grid y (M / p ^ (s - 1)) := by
      dsimp [B]; rw [grid_eq_of_mem (div_pow_dvd_M (by lia)) (Finset.mem_inter.mp hy).2]
    have h1 := hC_card_eq y hyC; have h2 := hC_card_eq b₀ hb₀C
    rw [← hBy] at h1; rw [← hB0_eq] at h2; omega
  have hC_eq_mul : C.card = I.card * (B 0).card := by
    have hfilter : ∑ c ∈ Finset.range p, (B c).card = ∑ c ∈ I, (B c).card := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with hne <;> simp [Finset.not_nonempty_iff_eq_empty.mp, *]
    rw [hC_split, Finset.card_biUnion hB_disj, hfilter, Finset.sum_congr rfl hBc_card,
      Finset.sum_const, smul_eq_mul]
  have hC_b₀ := hC_card_eq b₀ hb₀C; rw [← hB0_eq] at hC_b₀
  have hmul_eq : (I.card - 1) * (B 0).card = (p - 1) * p ^ d' := by
    have := Nat.sub_mul I.card 1 (B 0).card; omega
  have hB0_eq_pow : (B 0).card = p ^ d' := by
    by_contra hne
    have hlt_mul : (I.card - 1) * (B 0).card < (p - 1) * p ^ d' :=
      calc (I.card - 1) * (B 0).card ≤ (p - 1) * (B 0).card := Nat.mul_le_mul_right _ (by lia)
        _ < (p - 1) * p ^ d' := Nat.mul_lt_mul_of_pos_left
            (lt_of_le_of_ne hB0_le hne) (Nat.sub_pos_of_lt hp_prime.one_lt)
    omega
  have hC_pow : C.card = p ^ (d' + 1) := by
    rw [hC_b₀, hB0_eq_pow, pow_succ']
    calc p ^ d' + (p - 1) * p ^ d' = (1 + (p - 1)) * p ^ d' := by ring
      _ = p * p ^ d' := by rw [Nat.add_sub_cancel' hp_prime.one_le]
  have hs_eq : s = s - 1 + 1 := (Nat.sub_add_cancel hs1).symm
  have hdepths_card : (branchDepths M p s S).card = d' + 1 := by
    conv_lhs => rw [hs_eq, branchDepths_succ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hs_eq ▸ hs_div) h),
      Finset.card_insert_of_notMem (by simp [branchDepths])]
  rw [hC_pow, hdepths_card]

/-- Uniformity and cyclotomic divisibility on a coset $C = S \cap \Lambda(x, M / p^s)$ ($x \in S$,
$M / p^s \in \mathrm{Div}(S)$): if every $y \in C$ attains the upper bound
$\mathbb{S}_{M / p^s}^M[y] = (p - 1) p^{|D_S'|}$, then $|C| = p^{|D_S'| + 1}$ and
$\Phi_d(X) \mid C(X)$ for every $r \in D_S' \cup \{s\}$ and every $d \mid M$ with
$v_p(d) = v_p(M) + 1 - r$. -/
theorem cyclotomic_dvd_inter_grid_of_forall_setBoxNat_div_pow_eq {p s : ℕ} (hp : p ∈ M.primeFactors)
    (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p) {S : Finset (ZMod M)} {x : ZMod M}
    (hx : x ∈ S) (hs_div : M / p ^ s ∈ divSet S)
    (hunif : ∀ y ∈ S ∩ grid x (M / p ^ s),
      setBoxNat M S y (M / p ^ s) =
        (p - 1) * p ^ ((Finset.Icc 1 (s - 1)).filter fun t ↦ M / p ^ t ∈ divSet S).card) :
    (S ∩ grid x (M / p ^ s)).card =
        p ^ ((Finset.Icc 1 s).filter fun t ↦ M / p ^ t ∈ divSet S).card ∧
      ∀ r ∈ (Finset.Icc 1 s).filter fun t ↦ M / p ^ t ∈ divSet S,
        ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
          Polynomial.cyclotomic d ℤ ∣ setMaskPoly (S ∩ grid x (M / p ^ s)) := by
  have hcard := card_inter_grid_eq_pow_of_forall_setBoxNat_eq hp hs1 hsn hx hs_div hunif
  exact ⟨hcard, (cyclotomic_dvd_of_card_eq_pow_branchDepths hp S s hsn (self_mem_grid x _)
    Finset.Subset.rfl hcard).1⟩

/-- Depth-$2$ fiber extraction on $S \cap \Lambda(x, M / p^2)$: if $p \in \mathrm{primeFactors}(M)$,
$2 \le v_p(M)$, $x \in S$, $M / p \notin \mathrm{Div}(S)$, and
$\mathbb{S}_{M / p^2}^M[x] = p - 1$, then $G := S \cap \Lambda(x, M / p^2)$ has cardinality $p$
and is an $(M / p)$-fiber of multiplicity $1$ rooted at $x$. -/
theorem isNFiberWithMult_inter_grid_div_prime_sq_of_setBoxNat_eq {p : ℕ} (hp : p ∈ M.primeFactors)
    (h2 : 2 ≤ M.factorization p) {S : Finset (ZMod M)} {x : ZMod M}
    (hx : x ∈ S) (hnot1 : M / p ∉ divSet S) (heq : setBoxNat M S x (M / p ^ 2) = p - 1) :
    (S ∩ grid x (M / p ^ 2)).card = p ∧
      IsNFiberWithMult (M / p) p 1 x (S ∩ grid x (M / p ^ 2)) := by
  have hp_prime := prime_of_mem_primeFactors hp; have hp1 := hp_prime.one_le
  have hNM : M / p ∣ M := Nat.div_dvd_of_dvd (dvd_of_mem_primeFactors hp)
  have hMp_pos : 0 < M / p := by
    simpa only [pow_one] using div_pow_pos hp (by lia : 1 ≤ M.factorization p)
  have : NeZero (M / p) := ⟨hMp_pos.ne'⟩; set G := S ∩ grid x (M / p ^ 2)
  have hd1_empty : branchDepths M p 1 S = ∅ := by
    ext t; simp only [branchDepths, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
      iff_false, not_and]
    intro ht1 hdiv; have ht_eq : t = 1 := by lia
    subst ht_eq; exact hnot1 (by simpa only [pow_one] using hdiv)
  have hle1 : ∀ y ∈ line p x, (S ∩ grid y (M / p)).card ≤ 1 := fun y hy ↦ by
    have h := card_le_pow_branchDepths hp S 1 (by lia) hy
      (U := S ∩ grid y (M / p ^ 1)) Finset.Subset.rfl
    rw [hd1_empty, Finset.card_empty, pow_zero] at h; simpa only [pow_one] using h
  have hB0_eq : (S ∩ grid x (M / p)).card = 1 := le_antisymm (hle1 x (self_mem_grid x _))
    (Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, self_mem_grid x _⟩⟩)
  let B' : ℕ → Finset (ZMod M) := fun j ↦ S ∩ grid (branchBase M p 2 x j) (M / p)
  have hG_union : G = (Finset.range p).biUnion B' := by
    dsimp [G, B']; have hbi := grid_eq_biUnion_branchBase hp (by decide) h2 x
    rw [show 2 - 1 = 1 by decide, pow_one] at hbi; rw [← Finset.inter_biUnion, ← hbi]
  have hG_disj : ((Finset.range p : Finset ℕ) : Set ℕ).PairwiseDisjoint B' :=
    fun j₁ hj₁ j₂ hj₂ hne ↦ by
      have h := grid_branchBase_disjoint hp (by decide) h2 x (Finset.mem_range.mp hj₁)
        (Finset.mem_range.mp hj₂) hne
      rw [show 2 - 1 = 1 by decide, pow_one] at h
      exact h.mono Finset.inter_subset_right Finset.inter_subset_right
  have hG_card : G.card = p := by
    obtain ⟨hsplit, hdisj⟩ := inter_grid_eq_union_filter_gcd hp (by decide) h2 S x
    rw [show 2 - 1 = 1 by decide, pow_one] at hsplit hdisj
    change G = _ at hsplit; rw [hsplit, Finset.card_union_of_disjoint hdisj, hB0_eq,
      ← setBoxNat_def, heq]; omega
  have hbranch_card : ∀ c < p, (B' c).card = 1 := fun c hc ↦ by
    have hle := hle1 _ (mem_grid_div_pow_subset_line hp h2 x (branchBase_mem_grid x c))
    by_contra hne1
    have hsum_lt : ∑ j ∈ Finset.range p, (B' j).card < ∑ _j ∈ Finset.range p, 1 :=
      Finset.sum_lt_sum
        (fun j _ ↦ hle1 _ (mem_grid_div_pow_subset_line hp h2 x (branchBase_mem_grid x j)))
        ⟨c, Finset.mem_range.mpr hc, lt_of_le_of_ne hle hne1⟩
    rw [← Finset.card_biUnion hG_disj, ← hG_union, hG_card] at hsum_lt; simp at hsum_lt
  refine ⟨hG_card, Nat.one_pos, ?_⟩
  ext y; rw [inducedWeight_eq_sum_castHom hNM, Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul,
    setWeight_apply]
  have hcast_branch : ∀ c : ℕ, ZMod.castHom hNM (ZMod (M / p)) (branchBase M p 2 x c) =
      (x.val : ZMod (M / p)) + ((c * ((M / p) / p) : ℕ) : ZMod (M / p)) := fun c ↦ by
    rw [branchBase, map_add, map_natCast, ← natCast_val_eq_castHom hNM, Nat.div_div_eq_div_mul,
      ← pow_two]
  by_cases hy_mem : y ∈ (x.val : ZMod (M / p)) +ᵥ stdFiber (M := M / p) p
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_mem h)]
    rcases Finset.mem_vadd_finset.mp hy_mem with ⟨f, hf, rfl⟩
    rcases mem_stdFiber_iff.mp hf with ⟨c, hc, rfl⟩
    have hfilt_eq : (Finset.univ.filter fun z : ZMod M ↦ ZMod.castHom hNM (ZMod (M / p)) z =
          (x.val : ZMod (M / p)) + ((c * ((M / p) / p) : ℕ) : ZMod (M / p))) =
        grid (branchBase M p 2 x c) (M / p) := by
      rw [grid_eq_filter_castHom _ hNM, hcast_branch c]
    rw [← vadd_eq_add] at hfilt_eq
    rw [Finset.sum_congr rfl (fun z _ ↦ setWeight_apply G z), Finset.sum_ite_mem,
      hfilt_eq, Finset.inter_comm, show G ∩ grid (branchBase M p 2 x c) (M / p) = B' c by
        dsimp [G, B']; have hsub := grid_branchBase_subset hp (by decide) h2 x c
        rw [show 2 - 1 = 1 by decide, pow_one] at hsub
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub],
      Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hbranch_card c hc
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy_mem)]
    refine Finset.sum_eq_zero fun z hz ↦ ?_; rw [setWeight_apply, ite_eq_right_iff]
    intro hzG; exfalso; have hz_grid : z ∈ grid x (M / p ^ 2) := (Finset.mem_inter.mp hzG).2
    rw [grid_eq_biUnion_branchBase hp (by decide) h2 x, Finset.mem_biUnion] at hz_grid
    obtain ⟨c, hc, hzc⟩ := hz_grid
    rw [show 2 - 1 = 1 by decide, pow_one, grid_eq_filter_castHom _ hNM, Finset.mem_filter] at hzc
    have hcast_z := (Finset.mem_filter.mp hz).2; rw [hzc.2, hcast_branch c] at hcast_z
    exact hy_mem (hcast_z ▸ Finset.mem_vadd_finset.mpr
      ⟨((c * ((M / p) / p) : ℕ) : ZMod (M / p)),
        mem_stdFiber_iff.mpr ⟨c, Finset.mem_range.mp hc, rfl⟩, rfl⟩)

end TreeCounting

/-! ### Part B: General Depth-$\gamma$ 1D Line Saturation Theorem -/

section GeneralLineSaturation

variable {M : ℕ} [NeZero M]

private lemma IsTiling.div_pow_notMem_divSet_left {A B : Finset (ZMod M)} (h : IsTiling A B)
    {p s : ℕ} (hp : p ∈ M.primeFactors) (hs1 : 1 ≤ s) (hsn : s ≤ M.factorization p)
    (hs_divB : M / p ^ s ∈ divSet B) : M / p ^ s ∉ divSet A := by
  intro hdivA; have hmem : M / p ^ s ∈ divSet A ∩ divSet B := Finset.mem_inter.mpr ⟨hdivA, hs_divB⟩
  rw [h.divSet_inter_eq_singleton, Finset.mem_singleton] at hmem
  have hfac := congrArg (fun m ↦ m.factorization p) hmem
  rw [factorization_div_pow_same hp hsn] at hfac; lia

private lemma IsTiling.depth_unique_of_setBoxNat_pos {A B : Finset (ZMod M)} (h : IsTiling A B)
    {p s₁ s₂ : ℕ} (hp : p ∈ M.primeFactors) (hs₁ : s₁ ∈ Finset.Icc 1 (M.factorization p))
    (hs₂ : s₂ ∈ Finset.Icc 1 (M.factorization p)) {x : ZMod M}
    (hA₁ : 0 < setBoxNat M A x (M / p ^ s₁)) (hA₂ : 0 < setBoxNat M A x (M / p ^ s₂))
    (hB₁ : M / p ^ s₁ ∈ divSet B) (hB₂ : M / p ^ s₂ ∈ divSet B) : s₁ = s₂ := by
  rw [Finset.mem_Icc] at hs₁ hs₂
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp hA₁; obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp hA₂
  rcases Finset.mem_filter.mp ha₁ with ⟨ha₁A, ha₁_gcd⟩
  rcases Finset.mem_filter.mp ha₂ with ⟨ha₂A, ha₂_gcd⟩
  obtain ⟨_, ha₁_line⟩ := mem_grid_and_line_of_gcd_eq_div_pow hp hs₁.2 ha₁_gcd
  obtain ⟨_, ha₂_line⟩ := mem_grid_and_line_of_gcd_eq_div_pow hp hs₂.2 ha₂_gcd
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd (mem_divSet_iff.mpr ⟨a₁, ha₁A, a₂, ha₂A,
      gcd_val_sub_eq_of_mem_line_of_lt hp ha₁_line ha₂_line ha₁_gcd ha₂_gcd hs₁.1 hlt hs₂.2⟩)
      (h.div_pow_notMem_divSet_left hp hs₂.1 hs₂.2 hB₂)
  · rfl
  · exact absurd (mem_divSet_iff.mpr ⟨a₂, ha₂A, a₁, ha₁A,
      gcd_val_sub_eq_of_mem_line_of_lt hp ha₂_line ha₁_line ha₂_gcd ha₁_gcd hs₂.1 hgt hs₁.2⟩)
      (h.div_pow_notMem_divSet_left hp hs₁.1 hs₁.2 hB₁)

private lemma coset_partition_biUnion (B : Finset (ZMod M)) (d : ℕ) (hdM : d ∣ M) :
    let cosets := B.image fun b ↦ B ∩ grid b d
    (cosets : Set (Finset (ZMod M))).PairwiseDisjoint id ∧ B = cosets.biUnion id := by
  intro cosets; refine ⟨?_, ?_⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨b₂, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]; intro z hz₁ hz₂
    exact hne (by rw [(grid_eq_of_mem hdM (Finset.mem_inter.mp hz₁).2).symm.trans
      (grid_eq_of_mem hdM (Finset.mem_inter.mp hz₂).2)])
  · ext z; simp only [cosets, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun hzB ↦ ⟨B ∩ grid z d, ⟨z, hzB, rfl⟩, Finset.mem_inter.mpr ⟨hzB, self_mem_grid z _⟩⟩,
      fun ⟨_, ⟨_, _, rfl⟩, hz_inter⟩ ↦ (Finset.mem_inter.mp hz_inter).1⟩

/-- **General depth-$\gamma$ 1D pair-line saturation theorem**: if
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), $p \in \mathrm{primeFactors}(M)$, $x \notin A$,
$b \in B$, and $\mathcal{S}(A, B; x, b) \subseteq \ell_p(x)$, then there exists a unique depth
$\gamma \in \{1, \dots, v_p(M)\}$ such that:
1. $\mathbb{A}_{M/p^\gamma}^M[x] \, \mathbb{B}_{M/p^\gamma}^M[b] = \varphi(p^\gamma)$
   (equivalently $(p - 1) p^{\gamma - 1}$ in $\mathbb{N}$),
2. $M / p^\gamma \in \mathrm{Div}(B)$,
3. setting $P_A := \{1 \le t \le \gamma - 1 : M / p^t \in \mathrm{Div}(A)\}$ and
   $P_B := \{1 \le t \le \gamma : M / p^t \in \mathrm{Div}(B)\}$, we have
   $P_A \sqcup P_B = \{1, \dots, \gamma\}$, $\gamma \in P_B$,
   $\mathbb{A}_{M/p^\gamma}^M[x] = p^{|P_A|}$, and
   $\mathbb{B}_{M/p^\gamma}^M[b] = (p - 1) p^{|P_B| - 1}$,
4. the shell $T := \{a \in A : \gcd(\mathrm{val}(x - a), M) = M / p^\gamma\}$ satisfies
   $T \subseteq A$, $T \ne \emptyset$, $T \subseteq \ell_p(x)$,
   $T \subseteq \Lambda(a_0, M / p^{\gamma - 1})$ for every $a_0 \in T$, and
   $\Phi_d(X) \mid T(X)$ for every $r \in P_A$ and every $d \mid M$ with
   $v_p(d) = v_p(M) + 1 - r$,
5. moreover, if $M / p \notin \mathrm{Div}(B)$, then $2 \le \gamma$, $1 \in P_A$, and
   $a_0 + F_p \subseteq T \subseteq A$ for every $a_0 \in T$. -/
theorem IsTiling.exists_unique_depth_of_pairSaturatingSet_subset_line {A B : Finset (ZMod M)}
    (h : IsTiling A B) {p : ℕ} (hp : p ∈ M.primeFactors) {x b : ZMod M}
    (hx : x ∉ A) (hb : b ∈ B) (hsub : pairSaturatingSet A B x b ⊆ line p x) :
    ∃! γ ∈ Finset.Icc 1 (M.factorization p),
      setBox M A x (M / p ^ γ) * setBox M B b (M / p ^ γ) = (Nat.totient (p ^ γ) : ℝ) ∧
      setBoxNat M A x (M / p ^ γ) * setBoxNat M B b (M / p ^ γ) = (p - 1) * p ^ (γ - 1) ∧
      M / p ^ γ ∈ divSet B ∧
      let P_A := (Finset.Icc 1 (γ - 1)).filter fun t ↦ M / p ^ t ∈ divSet A
      let P_B := (Finset.Icc 1 γ).filter fun t ↦ M / p ^ t ∈ divSet B
      let T := A.filter fun a ↦ Nat.gcd (x - a).val M = M / p ^ γ
      Disjoint P_A P_B ∧ P_A ∪ P_B = Finset.Icc 1 γ ∧ γ ∈ P_B ∧
        setBox M A x (M / p ^ γ) = (p ^ P_A.card : ℝ) ∧
        setBox M B b (M / p ^ γ) = (((p - 1) * p ^ (P_B.card - 1) : ℕ) : ℝ) ∧
        T ⊆ A ∧ T.Nonempty ∧ T ⊆ line p x ∧
        (∀ a₀ ∈ T, T ⊆ grid a₀ (M / p ^ (γ - 1))) ∧
        (∀ r ∈ P_A, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
          Polynomial.cyclotomic d ℤ ∣ setMaskPoly T) ∧
        (M / p ∉ divSet B → 2 ≤ γ ∧ 1 ∈ P_A ∧ ∀ a₀ ∈ T, a₀ +ᵥ stdFiber p ⊆ T) := by
  have hp_prime := prime_of_mem_primeFactors hp; set n := M.factorization p
  have hn_pos : 1 ≤ n := factorization_pos_of_mem_primeFactors hp
  have hbox1 := h.boxInner_restrictedSetBox_of_pairSaturatingSet_subset hsub
  have hrestr_eq : ∀ s ∈ Finset.Icc 1 n,
      restrictedSetBox M A (line p x) x (M / p ^ s) = setBox M A x (M / p ^ s) := by
    intro s hs; have hsn := (Finset.mem_Icc.mp hs).2
    rw [restrictedSetBox_def, setBox_def, setBox_def]; congr 2; ext a
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨⟨haA, _⟩, hgcd⟩ ↦ ⟨haA, hgcd⟩,
      fun ⟨haA, hgcd⟩ ↦ ⟨⟨haA, (mem_grid_and_line_of_gcd_eq_div_pow hp hsn hgcd).2⟩, hgcd⟩⟩
  let imgS := (Finset.Icc 1 n).image fun s ↦ M / p ^ s
  have himg_sub : imgS ⊆ M.divisors := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
    exact Nat.mem_divisors.mpr ⟨div_pow_dvd_M (Finset.mem_Icc.mp hs).2, NeZero.ne M⟩
  have hsum_Icc : ∑ s ∈ Finset.Icc 1 n,
      setBox M A x (M / p ^ s) * setBox M B b (M / p ^ s) / (Nat.totient (p ^ s) : ℝ) = 1 := by
    rw [← hbox1, boxInner_def, ← Finset.sum_subset himg_sub]
    · rw [Finset.sum_image (div_pow_injOn hp |>.mono fun s hs ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hs ⊢; exact ⟨by lia, hs.2⟩)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hrestr_eq s hs, Nat.div_div_self (pow_dvd_M_of_le (Finset.mem_Icc.mp hs).2) (NeZero.ne M)]
    · intro m _ hm_not; by_cases h0 : restrictedSetBox M A (line p x) x m = 0
      · simp [h0]
      · exfalso
        obtain ⟨a, ha_inter, ha_gcd⟩ := (restrictedSetBox_pos_iff _ _ _ _ _).mp
          (lt_of_le_of_ne (restrictedSetBox_nonneg _ _ _ _ _) (Ne.symm h0))
        rcases Finset.mem_inter.mp ha_inter with ⟨haA, ha_line⟩
        obtain ⟨s, ⟨hs_mem, hs_eq⟩, _⟩ :=
          gcd_val_sub_eq_div_pow_of_mem_line_ne hp ha_line (fun hax ↦ hx (hax ▸ haA))
        exact hm_not (Finset.mem_image.mpr ⟨s, hs_mem, hs_eq.symm.trans ha_gcd⟩)
  have hex_gamma : ∃ γ ∈ Finset.Icc 1 n,
      0 < setBoxNat M A x (M / p ^ γ) ∧ 0 < setBoxNat M B b (M / p ^ γ) := by
    by_contra hnot; push Not at hnot
    have hzero : ∑ s ∈ Finset.Icc 1 n,
        setBox M A x (M / p ^ s) * setBox M B b (M / p ^ s) / (Nat.totient (p ^ s) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [← cast_setBoxNat, ← cast_setBoxNat]
      by_cases hA0 : setBoxNat M A x (M / p ^ s) = 0
      · simp [hA0]
      · simp [Nat.eq_zero_of_le_zero (hnot s hs (Nat.pos_of_ne_zero hA0))]
    linarith
  obtain ⟨γ, hγ_mem, hγ_A_pos, hγ_B_pos⟩ := hex_gamma; rw [Finset.mem_Icc] at hγ_mem
  have hγ_divB : M / p ^ γ ∈ divSet B := by
    obtain ⟨b', hb'⟩ := Finset.card_pos.mp hγ_B_pos
    rcases Finset.mem_filter.mp hb' with ⟨hb'B, hb'_gcd⟩
    exact mem_divSet_iff.mpr ⟨b, hb, b', hb'B, hb'_gcd⟩
  have hγ_ndivA : M / p ^ γ ∉ divSet A := h.div_pow_notMem_divSet_left hp hγ_mem.1 hγ_mem.2 hγ_divB
  have huniq_pos : ∀ s ∈ Finset.Icc 1 n,
      0 < setBoxNat M A x (M / p ^ s) → M / p ^ s ∈ divSet B → s = γ :=
    fun s hs hsA hsB ↦ h.depth_unique_of_setBoxNat_pos hp hs
      (Finset.mem_Icc.mpr hγ_mem) hsA hγ_A_pos hsB hγ_divB
  have hprod_tot : setBox M A x (M / p ^ γ) * setBox M B b (M / p ^ γ) =
      (Nat.totient (p ^ γ) : ℝ) := by
    rw [Finset.sum_eq_single γ] at hsum_Icc
    · exact (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr
        (Nat.totient_pos.mpr (pow_pos hp_prime.pos γ)).ne')).mp hsum_Icc
    · intro s hs hsne; rw [← cast_setBoxNat, ← cast_setBoxNat]
      by_cases hA0 : setBoxNat M A x (M / p ^ s) = 0; · simp [hA0]
      · by_cases hB0 : setBoxNat M B b (M / p ^ s) = 0; · simp [hB0]
        · obtain ⟨b', hb'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)
          rcases Finset.mem_filter.mp hb' with ⟨hb'B, hb'_gcd⟩
          exact absurd (huniq_pos s hs (Nat.pos_of_ne_zero hA0)
            (mem_divSet_iff.mpr ⟨b, hb, b', hb'B, hb'_gcd⟩)) hsne
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr hγ_mem) hnot
  have hprod_nat : setBoxNat M A x (M / p ^ γ) * setBoxNat M B b (M / p ^ γ) =
      (p - 1) * p ^ (γ - 1) := by
    have hcast : ((setBoxNat M A x (M / p ^ γ) * setBoxNat M B b (M / p ^ γ) : ℕ) : ℝ) =
        ((Nat.totient (p ^ γ) : ℕ) : ℝ) := by push_cast; exact hprod_tot
    rw [Nat.cast_injective (R := ℝ) hcast, Nat.totient_prime_pow hp_prime (by lia : 0 < γ),
      mul_comm]
  set P_A := (Finset.Icc 1 (γ - 1)).filter fun t ↦ M / p ^ t ∈ divSet A
  set P_B := (Finset.Icc 1 γ).filter fun t ↦ M / p ^ t ∈ divSet B
  set D_B' := (Finset.Icc 1 (γ - 1)).filter fun t ↦ M / p ^ t ∈ divSet B
  have hγ_in_PB : γ ∈ P_B := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hγ_mem.1, le_rfl⟩, hγ_divB⟩
  have hPB_eq_insert : P_B = insert γ D_B' := by
    ext t; simp only [P_B, D_B', Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨ht1, htγ⟩, hdiv⟩ ↦ (eq_or_lt_of_le htγ).imp id fun _ ↦ ⟨⟨ht1, by lia⟩, hdiv⟩, ?_⟩
    rintro (rfl | ⟨⟨ht1, htγ⟩, hdiv⟩)
    · exact ⟨⟨hγ_mem.1, le_rfl⟩, hγ_divB⟩
    · exact ⟨⟨ht1, by lia⟩, hdiv⟩
  have hPB_card : P_B.card = D_B'.card + 1 := by
    rw [hPB_eq_insert,
      Finset.card_insert_of_notMem (by rw [Finset.mem_filter, Finset.mem_Icc]; lia)]
  have hdisj_AB : Disjoint P_A P_B := Finset.disjoint_left.mpr fun t htA htB ↦
    h.div_pow_notMem_divSet_left hp (Finset.mem_Icc.mp (Finset.mem_filter.mp htA).1).1
      ((Finset.mem_Icc.mp (Finset.mem_filter.mp htB).1).2.trans hγ_mem.2)
      (Finset.mem_filter.mp htB).2 (Finset.mem_filter.mp htA).2
  have hdisj_ADB' : Disjoint P_A D_B' :=
    hdisj_AB.mono_right (hPB_eq_insert ▸ Finset.subset_insert _ _)
  have hunion_sub : P_A ∪ D_B' ⊆ Finset.Icc 1 (γ - 1) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_sum_le : P_A.card + D_B'.card ≤ γ - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_ADB']
    exact (Finset.card_le_card hunion_sub).trans (by simp [Nat.card_Icc])
  have hA_le := setBoxNat_div_pow_le_of_notMem_divSet hp hγ_mem.1 hγ_mem.2 A hγ_ndivA x
  have hB_le := setBoxNat_div_pow_le_of_mem hp hγ_mem.1 hγ_mem.2 hb
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_prime.one_lt
  have hmax_prod : p ^ P_A.card * ((p - 1) * p ^ D_B'.card) ≤ (p - 1) * p ^ (γ - 1) := by
    calc p ^ P_A.card * ((p - 1) * p ^ D_B'.card) = (p - 1) * p ^ (P_A.card + D_B'.card) := by
          rw [pow_add]; ring
      _ ≤ (p - 1) * p ^ (γ - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp_prime.pos hcard_sum_le)
  have hA_eq : setBoxNat M A x (M / p ^ γ) = p ^ P_A.card := by
    by_contra hne
    have hmul_lt := calc setBoxNat M A x (M / p ^ γ) * setBoxNat M B b (M / p ^ γ)
        < p ^ P_A.card * setBoxNat M B b (M / p ^ γ) :=
          Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hA_le hne) hγ_B_pos
      _ ≤ p ^ P_A.card * ((p - 1) * p ^ D_B'.card) := Nat.mul_le_mul_left _ hB_le
    omega
  have hB_eq : setBoxNat M B b (M / p ^ γ) = (p - 1) * p ^ D_B'.card := by
    rw [hA_eq] at hprod_nat; by_contra hne
    have hmul_lt : p ^ P_A.card * setBoxNat M B b (M / p ^ γ) <
        p ^ P_A.card * ((p - 1) * p ^ D_B'.card) :=
      Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hB_le hne) (pow_pos hp_prime.pos _)
    omega
  have hcard_sum_eq : P_A.card + D_B'.card = γ - 1 := by
    rw [hA_eq, hB_eq] at hprod_nat
    exact Nat.pow_right_injective hp_prime.one_lt (Nat.eq_of_mul_eq_mul_left hp_sub_pos
      (by linarith [show p ^ P_A.card * ((p - 1) * p ^ D_B'.card) =
        (p - 1) * p ^ (P_A.card + D_B'.card) by rw [pow_add]; ring]))
  have hunion_eq : P_A ∪ P_B = Finset.Icc 1 γ := by
    have hsub_eq : P_A ∪ D_B' = Finset.Icc 1 (γ - 1) :=
      Finset.eq_of_subset_of_card_le hunion_sub (by
        rw [Finset.card_union_of_disjoint hdisj_ADB', hcard_sum_eq]; simp [Nat.card_Icc])
    rw [hPB_eq_insert, Finset.union_insert, hsub_eq]
    ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; lia
  set T := A.filter fun a ↦ Nat.gcd (x - a).val M = M / p ^ γ
  obtain ⟨hT_ne, hT_cyc, hT_fib⟩ :=
    cyclotomic_dvd_setMaskPoly_of_setBoxNat_div_pow_eq hp hγ_mem.1 hγ_mem.2 hγ_ndivA hA_eq
  refine ⟨γ, ⟨Finset.mem_Icc.mpr hγ_mem, hprod_tot, hprod_nat, hγ_divB, hdisj_AB, hunion_eq,
    hγ_in_PB, ?_, ?_, Finset.filter_subset _ _, hT_ne,
    fun a ha ↦ (mem_grid_and_line_of_gcd_eq_div_pow hp hγ_mem.2 (Finset.mem_filter.mp ha).2).2,
    fun a₀ ha₀ ↦ filter_gcd_val_sub_eq_div_pow_subset_grid hp hγ_mem.1 hγ_mem.2 hγ_ndivA x ha₀,
    hT_cyc, fun hnotB1 ↦ ?_⟩, ?_⟩
  · rw [← cast_setBoxNat, hA_eq, Nat.cast_pow]
  · rw [← cast_setBoxNat, hB_eq, hPB_card, Nat.add_sub_cancel]
  · have hγ_ge2 : 2 ≤ γ := by
      by_contra hlt2; have hγ1 : γ = 1 := by lia
      exact hnotB1 (by simpa [hγ1] using hγ_divB)
    have h1_in_PA : 1 ∈ P_A := by
      rcases Finset.mem_union.mp (hunion_eq ▸ Finset.mem_Icc.mpr ⟨le_rfl, hγ_mem.1⟩) with h1A | h1B
      · exact h1A
      · exact absurd (by simpa using (Finset.mem_filter.mp h1B).2) hnotB1
    exact ⟨hγ_ge2, h1_in_PA, hT_fib h1_in_PA⟩
  · rintro γ' ⟨hγ'_mem, _, _, hγ'_divB, _, _, _, hγ'_A_eq, _⟩
    have hγ'_A_pos : 0 < setBoxNat M A x (M / p ^ γ') := by
      rw [← Nat.cast_pos (α := ℝ), cast_setBoxNat, hγ'_A_eq]
      exact pow_pos (Nat.cast_pos.mpr hp_prime.pos) _
    exact huniq_pos γ' hγ'_mem hγ'_A_pos hγ'_divB

/-- **General depth-$\gamma$ 1D line saturation and cofiber structure theorem**: if
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), $p \in \mathrm{primeFactors}(M)$, $x \notin A$,
and $\mathcal{S}(A, B; x) \subseteq \ell_p(x)$, then there exist a depth
$\gamma \in \{1, \dots, v_p(M)\}$, subsets $P_A \subseteq \{1, \dots, \gamma - 1\}$ and
$P_B \subseteq \{1, \dots, \gamma\}$, and a shell $T \subseteq A$ such that:
1. $P_A \sqcup P_B = \{1, \dots, \gamma\}$ and $\gamma \in P_B$,
2. $T = \{a \in A : \gcd(\mathrm{val}(x - a), M) = M / p^\gamma\}$ is nonempty and satisfies
   $T \subseteq \Lambda(a_0, M / p^{\gamma - 1})$ for every $a_0 \in T$,
3. $\Phi_d(X) \mid T(X)$ for every $r \in P_A$ and every $d \mid M$ with
   $v_p(d) = v_p(M) + 1 - r$,
4. $\Phi_d(X) \mid B(X)$ for every $r \in P_B$ and every $d \mid M$ with
   $v_p(d) = v_p(M) + 1 - r$,
5. moreover, if $M / p \notin \mathrm{Div}(B)$ (in particular, if $M / p \in \mathrm{Div}(A)$),
   then $2 \le \gamma$, $1 \in P_A$, and $a_0 + F_p \subseteq T$ for every $a_0 \in T$. -/
theorem IsTiling.cofiber_structure_of_saturatingSet_subset_line {A B : Finset (ZMod M)}
    (h : IsTiling A B) {p : ℕ} (hp : p ∈ M.primeFactors) {x : ZMod M}
    (hx : x ∉ A) (hsub : saturatingSet A B x ⊆ line p x) :
    ∃ γ ∈ Finset.Icc 1 (M.factorization p), ∃ P_A P_B : Finset ℕ, ∃ T : Finset (ZMod M),
      P_A ⊆ Finset.Icc 1 (γ - 1) ∧ P_B ⊆ Finset.Icc 1 γ ∧
      Disjoint P_A P_B ∧ P_A ∪ P_B = Finset.Icc 1 γ ∧ γ ∈ P_B ∧
      T ⊆ A ∧ T.Nonempty ∧ T = (A.filter fun a ↦ Nat.gcd (x - a).val M = M / p ^ γ) ∧
      (∀ a₀ ∈ T, T ⊆ grid a₀ (M / p ^ (γ - 1))) ∧
      (∀ r ∈ P_A, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
        Polynomial.cyclotomic d ℤ ∣ setMaskPoly T) ∧
      (∀ r ∈ P_B, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
        Polynomial.cyclotomic d ℤ ∣ setMaskPoly B) ∧
      (M / p ∉ divSet B → 2 ≤ γ ∧ 1 ∈ P_A ∧ ∀ a₀ ∈ T, a₀ +ᵥ stdFiber p ⊆ T) := by
  have hp_prime := prime_of_mem_primeFactors hp; obtain ⟨b₀, hb₀⟩ := h.nonempty_right
  obtain ⟨γ, ⟨hγ_mem, _, _, hγ_divB, hdisj, hunion, hγ_in_PB, _, _, hT_sub, hT_ne, _,
    hT_grid, hT_cyc, hT_fib⟩, _⟩ :=
    h.exists_unique_depth_of_pairSaturatingSet_subset_line hp hx hb₀
      ((pairSaturatingSet_subset_saturatingSet hb₀).trans hsub)
  rw [Finset.mem_Icc] at hγ_mem
  set P_A := (Finset.Icc 1 (γ - 1)).filter fun t ↦ M / p ^ t ∈ divSet A
  set P_B := (Finset.Icc 1 γ).filter fun t ↦ M / p ^ t ∈ divSet B
  set T := A.filter fun a ↦ Nat.gcd (x - a).val M = M / p ^ γ
  have hB_unif : ∀ b ∈ B, setBoxNat M B b (M / p ^ γ) =
      (p - 1) * p ^ ((Finset.Icc 1 (γ - 1)).filter fun t ↦ M / p ^ t ∈ divSet B).card := by
    intro b hb
    obtain ⟨γ', ⟨hγ'_mem, _, _, hγ'_divB, _, _, _, hγ'_A_eq, hB_eq, _⟩, _⟩ :=
      h.exists_unique_depth_of_pairSaturatingSet_subset_line hp hx hb
        ((pairSaturatingSet_subset_saturatingSet hb).trans hsub)
    have hγ'_A_pos : 0 < setBoxNat M A x (M / p ^ γ') := by
      rw [← Nat.cast_pos (α := ℝ), cast_setBoxNat, hγ'_A_eq]
      exact pow_pos (Nat.cast_pos.mpr hp_prime.pos) _
    have hγ'_eq : γ' = γ := h.depth_unique_of_setBoxNat_pos hp hγ'_mem
      (Finset.mem_Icc.mpr hγ_mem) hγ'_A_pos (Finset.card_pos.mpr hT_ne) hγ'_divB hγ_divB
    subst γ'; rw [← cast_setBoxNat] at hB_eq
    have hPB_erase : (Finset.Icc 1 (γ - 1)).filter (fun t ↦ M / p ^ t ∈ divSet B) =
        P_B.erase γ := by
      ext t; simp only [P_B, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨ht1, htγ⟩, hdiv⟩ ↦ ⟨by lia, ⟨ht1, by lia⟩, hdiv⟩,
        fun ⟨_, ⟨ht1, htγ⟩, hdiv⟩ ↦ ⟨⟨ht1, by lia⟩, hdiv⟩⟩
    rw [Nat.cast_injective (R := ℝ) hB_eq, hPB_erase, Finset.card_erase_of_mem hγ_in_PB]
  obtain ⟨hcosets_disj, hB_eq_biUnion⟩ :=
    coset_partition_biUnion B (M / p ^ γ) (div_pow_dvd_M hγ_mem.2)
  refine ⟨γ, Finset.mem_Icc.mpr hγ_mem, P_A, P_B, T, Finset.filter_subset _ _,
    Finset.filter_subset _ _, hdisj, hunion, hγ_in_PB, hT_sub, hT_ne, rfl, hT_grid,
    hT_cyc, fun r hr d hdM hdp ↦ ?_, hT_fib⟩
  rw [hB_eq_biUnion, setMaskPoly_biUnion_disjoint _ id hcosets_disj]
  refine Finset.dvd_sum fun C hC ↦ ?_; rcases Finset.mem_image.mp hC with ⟨b, hbB, rfl⟩
  exact (cyclotomic_dvd_inter_grid_of_forall_setBoxNat_div_pow_eq hp hγ_mem.1 hγ_mem.2
    hbB hγ_divB (fun y hy ↦ hB_unif y (Finset.mem_inter.mp hy).1)).2 r hr d hdM hdp

end GeneralLineSaturation

/-! ### Part C: Depth-$2$ $(1, 2)$-Cofiber Saturation Specialization -/

section DepthTwoLineSaturation

variable {M : ℕ} [NeZero M]

private lemma IsTiling.div_prime_notMem_divSet_right {A B : Finset (ZMod M)} (h : IsTiling A B)
    {p : ℕ} (hp : p ∈ M.primeFactors) (hn : M.factorization p = 2)
    (hdivA : M / p ∈ divSet A) : M / p ∉ divSet B := by
  intro hdivB; have hmem : M / p ∈ divSet A ∩ divSet B := Finset.mem_inter.mpr ⟨hdivA, hdivB⟩
  rw [h.divSet_inter_eq_singleton, Finset.mem_singleton] at hmem
  have hfac := congrArg (fun m ↦ m.factorization p) hmem
  have hfac1 : (M / p).factorization p = M.factorization p - 1 := by
    simpa only [pow_one] using factorization_div_pow_same hp (by lia : 1 ≤ M.factorization p)
  rw [hfac1, hn] at hfac; lia

/-- **Depth-$2$ $(1, 2)$-pair-line saturation**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$), $p \in \mathrm{primeFactors}(M)$ with $v_p(M) = 2$, $x \notin A$, $b \in B$,
$M / p \notin \mathrm{Div}(B)$, and $\mathcal{S}(A, B; x, b) \subseteq \ell_p(x)$, then:
1. $\mathbb{A}_{M/p^2}^M[x] \, \mathbb{B}_{M/p^2}^M[b] = \varphi(p^2)$,
2. $\mathbb{A}_{M/p^2}^M[x] = p$ and $\mathbb{B}_{M/p^2}^M[b] = p - 1$,
3. there exists $a \in A$ with $a + F_p \subseteq A$, $d_{M,p}(a, x) = M / p^2$, and
   $a \in \ell_p(x)$,
4. there exists $G \subseteq B$ that is an $(M / p)$-fiber of multiplicity $1$ rooted at $b$. -/
theorem IsTiling.line_saturation_pair_sq {A B : Finset (ZMod M)} (h : IsTiling A B)
    {p : ℕ} (hp : p ∈ M.primeFactors) (hn : M.factorization p = 2) {x b : ZMod M}
    (hx : x ∉ A) (hb : b ∈ B) (hnotB : M / p ∉ divSet B)
    (hsub : pairSaturatingSet A B x b ⊆ line p x) :
    setBox M A x (M / p ^ 2) * setBox M B b (M / p ^ 2) = (Nat.totient (p ^ 2) : ℝ) ∧
      setBox M A x (M / p ^ 2) = (p : ℝ) ∧
      setBox M B b (M / p ^ 2) = ((p - 1 : ℕ) : ℝ) ∧
      (∃ a ∈ A, a +ᵥ stdFiber p ⊆ A ∧ topFiberDist p a x = M / p ^ 2 ∧ a ∈ line p x) ∧
      (∃ G ⊆ B, IsNFiberWithMult (M / p) p 1 b G) := by
  have hp_prime := prime_of_mem_primeFactors hp; have hpM := dvd_of_mem_primeFactors hp
  obtain ⟨γ, ⟨hγ_mem, hprod, _, hγ_divB, _, _, _, hA_eq, hB_eq,
    hT_sub, hT_ne, hT_line, _, _, hT_fib⟩, _⟩ :=
    h.exists_unique_depth_of_pairSaturatingSet_subset_line hp hx hb hsub
  obtain ⟨_, h1_in_PA, hfib_T⟩ := hT_fib hnotB; rw [Finset.mem_Icc, hn] at hγ_mem
  have hγ_eq : γ = 2 := by lia
  subst hγ_eq
  have hPA_eq : ((Finset.Icc 1 (2 - 1)).filter fun t ↦ M / p ^ t ∈ divSet A) = {1} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨ht1, ht2⟩, _⟩ ↦ by lia, ?_⟩
    rintro rfl; exact ⟨⟨le_rfl, by lia⟩, (Finset.mem_filter.mp h1_in_PA).2⟩
  have hPB_eq : ((Finset.Icc 1 2).filter fun t ↦ M / p ^ t ∈ divSet B) = {2} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨ht1, ht2⟩, hdiv⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨⟨by lia, le_rfl⟩, hγ_divB⟩⟩
    rcases eq_or_lt_of_le ht2 with rfl | hlt; · rfl
    · exfalso; have ht_eq : t = 1 := by lia
      subst ht_eq; exact hnotB (by simpa only [pow_one] using hdiv)
  have hA_val : setBox M A x (M / p ^ 2) = (p : ℝ) := by
    rw [hA_eq, hPA_eq, Finset.card_singleton, pow_one]
  have hB_val : setBox M B b (M / p ^ 2) = ((p - 1 : ℕ) : ℝ) := by
    rw [hB_eq, hPB_eq, Finset.card_singleton, Nat.sub_self, pow_zero, mul_one]
  have hB_nat : setBoxNat M B b (M / p ^ 2) = p - 1 :=
    Nat.cast_injective (R := ℝ) (by simpa [cast_setBoxNat] using hB_val)
  obtain ⟨a, haT⟩ := hT_ne; rcases Finset.mem_filter.mp haT with ⟨haA, ha_gcd⟩
  have ha_dist : topFiberDist p a x = M / p ^ 2 := by
    have hfac_lt : (topFiberDist p a x).factorization p < M.factorization p := by
      by_contra hge
      have hfac_eq : (topFiberDist p a x).factorization p = M.factorization p := le_antisymm
        ((Nat.factorization_le_iff_dvd (topFiberDist_pos hp_prime.pos a x).ne' (NeZero.ne M)).mpr
          (topFiberDist_dvd hp_prime.pos a x) p) (not_lt.mp hge)
      obtain ⟨z, hz_fib, hz_eq⟩ := exists_mem_vadd_stdFiber_gcd_eq_topFiberDist hp_prime.pos a x
      have hz_gcd : Nat.gcd (z - x).val M = M / p ^ 2 :=
        (gcd_val_sub_comm dvd_rfl z x).trans (Finset.mem_filter.mp (hfib_T a haT hz_fib)).2
      rw [hz_eq] at hz_gcd; have hfac_contra := congrArg (fun m ↦ m.factorization p) hz_gcd
      rw [hfac_eq, factorization_div_pow_same hp (by lia : 2 ≤ M.factorization p),
        hn] at hfac_contra; lia
    have ha_self_fib : a ∈ a +ᵥ stdFiber p :=
      Finset.mem_vadd_finset.mpr ⟨0, mem_stdFiber_iff.mpr ⟨0, hp_prime.pos, by simp⟩, by simp⟩
    exact (gcd_val_sub_eq_of_factorization_topFiberDist_lt hp_prime hpM hfac_lt
      ha_self_fib).symm.trans ((gcd_val_sub_comm dvd_rfl a x).trans ha_gcd)
  obtain ⟨_, hG_fib⟩ := isNFiberWithMult_inter_grid_div_prime_sq_of_setBoxNat_eq hp
    (by lia : 2 ≤ M.factorization p) hb hnotB hB_nat
  exact ⟨hprod, hA_val, hB_val, ⟨a, haA, (hfib_T a haT).trans hT_sub, ha_dist, hT_line haT⟩,
    ⟨B ∩ grid b (M / p ^ 2), Finset.inter_subset_left, hG_fib⟩⟩

/-- Corollary of `ZMod.IsTiling.line_saturation_pair_sq` under $M / p \in \mathrm{Div}(A)$. -/
theorem IsTiling.line_saturation_pair_sq_of_div_prime_mem_divSet {A B : Finset (ZMod M)}
    (h : IsTiling A B) {p : ℕ} (hp : p ∈ M.primeFactors) (hn : M.factorization p = 2)
    (hdivA : M / p ∈ divSet A) {x b : ZMod M} (hx : x ∉ A) (hb : b ∈ B)
    (hsub : pairSaturatingSet A B x b ⊆ line p x) :
    setBox M A x (M / p ^ 2) * setBox M B b (M / p ^ 2) = (Nat.totient (p ^ 2) : ℝ) ∧
      setBox M A x (M / p ^ 2) = (p : ℝ) ∧
      setBox M B b (M / p ^ 2) = ((p - 1 : ℕ) : ℝ) ∧
      (∃ a ∈ A, a +ᵥ stdFiber p ⊆ A ∧ topFiberDist p a x = M / p ^ 2 ∧ a ∈ line p x) ∧
      (∃ G ⊆ B, IsNFiberWithMult (M / p) p 1 b G) :=
  h.line_saturation_pair_sq hp hn hx hb (h.div_prime_notMem_divSet_right hp hn hdivA) hsub

/-- **Depth-$2$ $(1, 2)$-line saturation theorem**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$), $p \in \mathrm{primeFactors}(M)$ with $v_p(M) = 2$, $x \notin A$,
$M / p \notin \mathrm{Div}(B)$, and $\mathcal{S}(A, B; x) \subseteq \ell_p(x)$, then $B$ is
$(M / p)$-fibered of multiplicity $1$ in the $p$-direction and there exists $a \in A$ with
$a + F_p \subseteq A$, $d_{M,p}(a, x) = M / p^2$, and $a \in \ell_p(x)$. -/
theorem IsTiling.line_saturation_sq {A B : Finset (ZMod M)} (h : IsTiling A B)
    {p : ℕ} (hp : p ∈ M.primeFactors) (hn : M.factorization p = 2) {x : ZMod M}
    (hx : x ∉ A) (hnotB : M / p ∉ divSet B) (hsub : saturatingSet A B x ⊆ line p x) :
    IsNFiberedWithMult (M / p) p 1 B ∧
      ∃ a ∈ A, a +ᵥ stdFiber p ⊆ A ∧ topFiberDist p a x = M / p ^ 2 ∧ a ∈ line p x := by
  obtain ⟨b₀, hb₀⟩ := h.nonempty_right
  obtain ⟨_, _, _, ha_ex, _⟩ := h.line_saturation_pair_sq hp hn hx hb₀ hnotB
    ((pairSaturatingSet_subset_saturatingSet hb₀).trans hsub)
  obtain ⟨hcosets_disj, hB_eq⟩ := coset_partition_biUnion B (M / p ^ 2)
    (div_pow_dvd_M (by lia : 2 ≤ M.factorization p))
  refine ⟨⟨_, hcosets_disj, fun C hC ↦ ?_, hB_eq⟩, ha_ex⟩
  rcases Finset.mem_image.mp hC with ⟨b, hb, rfl⟩
  obtain ⟨_, _, hB_val, _, _⟩ := h.line_saturation_pair_sq hp hn hx hb hnotB
    ((pairSaturatingSet_subset_saturatingSet hb).trans hsub)
  exact ⟨b, (isNFiberWithMult_inter_grid_div_prime_sq_of_setBoxNat_eq hp
    (by lia : 2 ≤ M.factorization p) hb hnotB
    (Nat.cast_injective (R := ℝ) (by simpa [cast_setBoxNat] using hB_val))).2⟩

/-- Corollary of `ZMod.IsTiling.line_saturation_sq` under $M / p \in \mathrm{Div}(A)$. -/
theorem IsTiling.line_saturation_sq_of_div_prime_mem_divSet {A B : Finset (ZMod M)}
    (h : IsTiling A B) {p : ℕ} (hp : p ∈ M.primeFactors) (hn : M.factorization p = 2)
    (hdivA : M / p ∈ divSet A) {x : ZMod M} (hx : x ∉ A)
    (hsub : saturatingSet A B x ⊆ line p x) :
    IsNFiberedWithMult (M / p) p 1 B ∧
      ∃ a ∈ A, a +ᵥ stdFiber p ⊆ A ∧ topFiberDist p a x = M / p ^ 2 ∧ a ∈ line p x :=
  h.line_saturation_sq hp hn hx (h.div_prime_notMem_divSet_right hp hn hdivA) hsub

end DepthTwoLineSaturation

/-! ### Part D: Concrete Non-Vacuity and Sharpness Witnesses on `ZMod 12` -/

section LineSaturationWitnesses

private lemma twelve_two_mem_primeFactors : 2 ∈ (12 : ℕ).primeFactors := by
  rw [Nat.mem_primeFactors]; exact ⟨Nat.prime_two, by decide, by decide⟩

private lemma twelve_factorization_two : (12 : ℕ).factorization 2 = 2 := by
  change (2 ^ 2 * 3 : ℕ).factorization 2 = 2
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization]; simp

private lemma isTiling_fiber_interval_zmod_twelve :
    IsTiling ({0, 6} : Finset (ZMod 12)) ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)) := by
  rw [isTiling_iff_isComplement]
  change Function.Bijective
    (fun p : ↥(({0, 6} : Finset (ZMod 12)) : Set (ZMod 12)) ×
        ↥(({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)) : Set (ZMod 12)) ↦ p.1.1 + p.2.1)
  rw [Fintype.bijective_iff_injective_and_card]; exact ⟨by decide, by decide⟩

/-- Concrete non-vacuity witness on $\mathbb{Z}/12\mathbb{Z}$ ($12 = 2^2 \cdot 3$, $p = 2$,
$v_2(12) = 2$): for $A = \{0, 6\}$, $B = \{0, 1, 2, 3, 4, 5\}$, and $x = 3 \notin A$, we have
$A \oplus B = \mathbb{Z}/12\mathbb{Z}$, $6 \in \mathrm{Div}(A)$,
$\mathcal{S}(A, B; 3) = \{0, 6\} \subseteq \ell_2(3) = \{0, 3, 6, 9\}$, $B$ is $6$-fibered of
multiplicity $1$, and $0 + F_2 = \{0, 6\} \subseteq A$ lies at distance $d_{12,2}(0, 3) = 3$. -/
theorem line_saturation_sq_zmod_twelve_witness :
    let A : Finset (ZMod 12) := {0, 6}
    let B : Finset (ZMod 12) := {0, 1, 2, 3, 4, 5}
    IsTiling A B ∧ (3 : ZMod 12) ∉ A ∧ 6 ∈ divSet A ∧
      saturatingSet A B 3 ⊆ line 2 (3 : ZMod 12) ∧
      IsNFiberedWithMult 6 2 1 B ∧
      ((0 : ZMod 12) ∈ A ∧ (0 : ZMod 12) +ᵥ stdFiber 2 ⊆ A ∧
        topFiberDist (M := 12) 2 0 3 = 3 ∧ (0 : ZMod 12) ∈ line 2 (3 : ZMod 12)) ∧
      setBox 12 A 3 3 = 2 ∧ setBox 12 B 0 3 = 1 := by
  intro A B; have htil := isTiling_fiber_interval_zmod_twelve
  have hx : (3 : ZMod 12) ∉ A := by decide
  have hdivA : 6 ∈ divSet A := mem_divSet_iff.mpr ⟨6, by decide, 0, by decide, by decide⟩
  have hline3 : line 2 (3 : ZMod 12) = grid (3 : ZMod 12) 3 := by
    rw [line_def, twelve_factorization_two]; rfl
  have hsub : saturatingSet A B 3 ⊆ line 2 (3 : ZMod 12) := by
    rw [hline3]; intro a ha; have haA := saturatingSet_subset A B 3 ha; fin_cases haA <;> decide
  obtain ⟨hB_fib, _⟩ := htil.line_saturation_sq_of_div_prime_mem_divSet
    twelve_two_mem_primeFactors twelve_factorization_two hdivA hx hsub
  obtain ⟨_, hA_box, hB_box, _, _⟩ := htil.line_saturation_pair_sq_of_div_prime_mem_divSet
    twelve_two_mem_primeFactors twelve_factorization_two hdivA hx (by decide : (0 : ZMod 12) ∈ B)
    ((pairSaturatingSet_subset_saturatingSet (by decide : (0 : ZMod 12) ∈ B)).trans hsub)
  refine ⟨htil, hx, hdivA, hsub, hB_fib, ⟨by decide, by decide, by decide, by rw [hline3]; decide⟩,
    by simpa using hA_box, by simpa using hB_box⟩

/-- Concrete sharpness witness on $\mathbb{Z}/12\mathbb{Z}$ showing that when
$M / p = 6 \in \mathrm{Div}(B)$, the saturation depth collapses to $\gamma = 1$ instead of
$\gamma = 2$: for $A = \{0, 1, 2, 3, 4, 5\}$, $B = \{0, 6\}$, and $x = 6 \notin A$, we have
$A \oplus B = \mathbb{Z}/12\mathbb{Z}$, $6 \in \mathrm{Div}(B)$,
$\mathcal{S}(A, B; 6) = \{0\} \subseteq \ell_2(6)$, unique depth $\gamma = 1$ with
$\mathbb{A}_6^{12}[6] = 1$, $\mathbb{B}_6^{12}[0] = 1$, and
$\neg\,\mathrm{IsNFiberedWithMult}\,6\,2\,1\,B$. -/
theorem line_saturation_depth_one_sharpness_zmod_twelve_witness :
    let A : Finset (ZMod 12) := {0, 1, 2, 3, 4, 5}
    let B : Finset (ZMod 12) := {0, 6}
    IsTiling A B ∧ (6 : ZMod 12) ∉ A ∧ 6 ∈ divSet B ∧
      saturatingSet A B 6 ⊆ line 2 (6 : ZMod 12) ∧
      setBox 12 A 6 6 = 1 ∧ setBox 12 B 0 6 = 1 ∧
      ¬ IsNFiberedWithMult 6 2 1 B := by
  intro A B; have htil := isTiling_fiber_interval_zmod_twelve.symm
  have hx : (6 : ZMod 12) ∉ A := by decide
  have hdivB : 6 ∈ divSet B := mem_divSet_iff.mpr ⟨6, by decide, 0, by decide, by decide⟩
  have hline6 : line 2 (6 : ZMod 12) = grid (6 : ZMod 12) 3 := by
    rw [line_def, twelve_factorization_two]; rfl
  have hsub : saturatingSet A B 6 ⊆ line 2 (6 : ZMod 12) := by
    rw [hline6]; intro a ha; rcases mem_saturatingSet_iff.mp ha with ⟨haA, hgcd⟩
    fin_cases haA <;> first | exact absurd hgcd (by decide) | decide
  have hnot_fib : ¬ IsNFiberedWithMult 6 2 1 B := by
    rintro ⟨Fs, hdisj, hfib, hB_eq⟩
    have hcard := IsNFiberedWithMult.card_eq_mul (by decide : 6 ∣ 12) Nat.prime_two
      (by decide : 2 ∣ 6) hdisj hfib hB_eq
    rw [show B.card = 2 by decide] at hcard
    obtain ⟨F, hFs_eq⟩ := Finset.card_eq_one.mp (by omega : Fs.card = 1)
    rcases hfib F (hFs_eq ▸ Finset.mem_singleton_self F) with ⟨a, _, hw⟩
    rw [show F = B by simpa [hFs_eq] using hB_eq.symm] at hw
    have hw0 := congrFun hw (0 : ZMod 6)
    rw [show inducedWeight 6 (setWeight B) (0 : ZMod 6) = 2 by decide] at hw0
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul, setWeight_apply] at hw0
    split_ifs at hw0 <;> omega
  refine ⟨htil, hx, hdivB, hsub,
    by rw [← cast_setBoxNat, show setBoxNat 12 A 6 6 = 1 by decide, Nat.cast_one],
    by rw [← cast_setBoxNat, show setBoxNat 12 B 0 6 = 1 by decide, Nat.cast_one], hnot_fib⟩

end LineSaturationWitnesses

end ZMod
