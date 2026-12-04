module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Minkowski's Mod-3 Theorem and the Uniform Bieberbach Index Bound

This module proves Minkowski's classical congruence theorem for finite subgroups of
$\mathrm{GL}(k, \mathbb{Z})$ reduced modulo $3$, together with the resulting uniform upper bound
on finite subgroups of $\mathrm{GL}(k, \mathbb{Z})$ and the positive trigonometric threshold
entering Bieberbach's small-displacement lemma:

* **Reduction modulo $3$**: `EuclideanGeometry.glIntMod3Hom` maps
  $\mathrm{GL}(\mathrm{Fin}\,k, \mathbb{Z}) \to
  \mathrm{GL}(\mathrm{Fin}\,k, \mathbb{Z}/3\mathbb{Z})$.
* **Minkowski's theorem**: any finite-order element $M \in \mathrm{GL}(k, \mathbb{Z})$ satisfying
  $M \equiv I \pmod{3}$ equals $I$
  (`EuclideanGeometry.eq_one_of_isOfFinOrder_of_glIntMod3Hom_eq_one`), so reduction modulo $3$ is
  injective on every finite subgroup $F \le \mathrm{GL}(k, \mathbb{Z})$
  (`EuclideanGeometry.injective_glIntMod3Hom_restrict`), yielding
  $|F| \le 3^{k^2}$ (`EuclideanGeometry.natCard_le_three_pow_sq_of_finite_subgroup`).
* **Uniform Bieberbach index bound**: defines
  `EuclideanGeometry.bieberbachIndexBound k := max 2 (3 ^ (k ^ 2))`, which satisfies
  $2 \le J(k)$ and $3^{k^2} \le J(k)$ for all $k \in \mathbb{N}$ (including $k = 0$),
  ensuring $\sin(\pi / J(k)) > 0$ unconditionally.

## Main declarations

* `EuclideanGeometry.glIntMod3Hom`, `EuclideanGeometry.glIntMod3Hom_def`,
  `EuclideanGeometry.glIntMod3Hom_apply_val`.
* `EuclideanGeometry.eq_one_of_pow_prime_eq_one_of_mod_three`,
  `EuclideanGeometry.eq_one_of_isOfFinOrder_of_glIntMod3Hom_eq_one`,
  `EuclideanGeometry.injective_glIntMod3Hom_restrict`,
  `EuclideanGeometry.natCard_le_three_pow_sq_of_finite_subgroup`.
* `EuclideanGeometry.bieberbachIndexBound`, `EuclideanGeometry.bieberbachIndexBound_def`,
  `EuclideanGeometry.two_le_bieberbachIndexBound`,
  `EuclideanGeometry.three_pow_sq_le_bieberbachIndexBound`,
  `EuclideanGeometry.sin_pi_div_bieberbachIndexBound_pos`.
-/

@[expose] public section

namespace EuclideanGeometry

section Minkowski

/-- The reduction-modulo-$3$ group homomorphism
$\mathrm{GL}(\mathrm{Fin}\,k, \mathbb{Z}) \to^*
\mathrm{GL}(\mathrm{Fin}\,k, \mathbb{Z}/3\mathbb{Z})$. -/
def glIntMod3Hom (k : ℕ) : GL (Fin k) ℤ →* GL (Fin k) (ZMod 3) :=
  Units.map (RingHom.mapMatrix (Int.castRingHom (ZMod 3))).toMonoidHom

/-- Definitional unfolding of `EuclideanGeometry.glIntMod3Hom`. -/
theorem glIntMod3Hom_def (k : ℕ) :
    glIntMod3Hom k = Units.map (RingHom.mapMatrix (Int.castRingHom (ZMod 3))).toMonoidHom := rfl

@[simp]
theorem glIntMod3Hom_apply_val {k : ℕ} (M : GL (Fin k) ℤ) (i j : Fin k) :
    ((glIntMod3Hom k M : Matrix (Fin k) (Fin k) (ZMod 3)) i j) =
      ((M.1 i j : ℤ) : ZMod 3) := rfl

/-- If $M \in M_k(\mathbb{Z})$ satisfies $M^p = I$ for a prime $p$ and $M \equiv I \pmod{3}$, then
$M = I$. -/
theorem eq_one_of_pow_prime_eq_one_of_mod_three {k p : ℕ} (hp : p.Prime)
    {M : Matrix (Fin k) (Fin k) ℤ} (hpow : M ^ p = 1)
    (hmod : ∀ i j : Fin k, (3 : ℤ) ∣ (M - 1) i j) : M = 1 := by
  by_contra hne
  have hex : ∃ i j : Fin k, (M - 1) i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    apply sub_eq_zero.mp
    ext i j
    exact h i j
  obtain ⟨i₀, j₀, hnz⟩ := hex
  -- Choose the maximal exponent `r ≥ 1` with `3^r ∣ (M - 1)` entrywise.
  let bound : ℕ := ((M - 1) i₀ j₀).natAbs
  let S : Finset ℕ := (Finset.range (bound + 1)).filter
    fun r ↦ ∀ i j : Fin k, (M - 1) i j % (3 : ℤ) ^ r = 0
  have h1S : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun i j ↦ ?_⟩
    · have hpos : 0 < bound := Int.natAbs_pos.mpr hnz
      omega
    · simpa using Int.emod_eq_zero_of_dvd (hmod i j)
  let r : ℕ := S.max' ⟨1, h1S⟩
  have hrS : r ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  have hr_ge : 1 ≤ r := Finset.le_max' S 1 h1S
  have hr_dvd : ∀ i j : Fin k, (3 : ℤ) ^ r ∣ (M - 1) i j := fun i j ↦
    Int.dvd_of_emod_eq_zero ((Finset.mem_filter.mp hrS).2 i j)
  have hr_max : ¬ ∀ i j : Fin k, (3 : ℤ) ^ (r + 1) ∣ (M - 1) i j := by
    intro hnext
    have hbound : r + 1 ≤ bound := by
      have hd := hnext i₀ j₀
      have hnat : 3 ^ (r + 1) ∣ bound := by
        have := Int.natAbs_dvd_natAbs.mpr hd
        simpa [bound] using this
      have hle : 3 ^ (r + 1) ≤ bound := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hnat
      have hexp : r + 1 < 3 ^ (r + 1) := Nat.lt_pow_self (by norm_num)
      omega
    have hmem : r + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        fun i j ↦ Int.emod_eq_zero_of_dvd (hnext i j)⟩
    have := Finset.le_max' S (r + 1) hmem
    omega
  -- Write `M = 1 + 3^r • B` where `3` does not divide all entries of `B`.
  let B : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j ↦ (M - 1) i j / (3 : ℤ) ^ r
  have hB : M - 1 = ((3 : ℤ) ^ r) • B := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply]
    exact (Int.mul_ediv_cancel' (hr_dvd i j)).symm
  have hM : M = 1 + ((3 : ℤ) ^ r) • B := eq_add_of_sub_eq' hB
  have hnot_dvd_B : ¬ ∀ i j : Fin k, (3 : ℤ) ∣ B i j := by
    intro hB3
    apply hr_max
    intro i j
    obtain ⟨c, hc⟩ := hB3 i j
    have h1 := congrFun (congrFun hB i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    refine ⟨c, ?_⟩
    rw [h1, hc, pow_succ]
    ring
  -- Expand `(1 + 3^r • B)^p = 1` via the binomial theorem.
  have hbinom : (1 + ((3 : ℤ) ^ r) • B) ^ p =
      ∑ m ∈ Finset.range (p + 1), (p.choose m : ℤ) • (((3 : ℤ) ^ r) • B) ^ m := by
    have hcomm : Commute (((3 : ℤ) ^ r) • B) (1 : Matrix (Fin k) (Fin k) ℤ) := Commute.one_right _
    rw [add_comm, hcomm.add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', natCast_zsmul]
  have hsum0 : ∑ m ∈ Finset.Ico 1 (p + 1),
      ((p.choose m : ℤ) * (3 : ℤ) ^ (r * m)) • B ^ m = 0 := by
    have h1 : ∑ m ∈ Finset.range (p + 1), (p.choose m : ℤ) • (((3 : ℤ) ^ r) • B) ^ m = 1 := by
      rw [← hbinom, ← hM, hpow]
    have hsplit : ∑ m ∈ Finset.range (p + 1), (p.choose m : ℤ) • (((3 : ℤ) ^ r) • B) ^ m =
        (1 : Matrix (Fin k) (Fin k) ℤ) +
          ∑ m ∈ Finset.Ico 1 (p + 1), (p.choose m : ℤ) • (((3 : ℤ) ^ r) • B) ^ m := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p)]
      simp
    have h0 : ∑ m ∈ Finset.Ico 1 (p + 1), (p.choose m : ℤ) • (((3 : ℤ) ^ r) • B) ^ m = 0 := by
      have := hsplit.symm.trans h1
      simpa using sub_eq_zero.mpr this
    rw [← h0]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_pow, smul_smul, pow_mul]
  -- Pull out `m = 1` and cancel `3^r`.
  have hp2 : 2 ≤ p := hp.two_le
  have hsum_split : ((p : ℤ) * (3 : ℤ) ^ r) • B +
      ∑ m ∈ Finset.Ico 2 (p + 1), ((p.choose m : ℤ) * (3 : ℤ) ^ (r * m)) • B ^ m = 0 := by
    rw [← hsum0, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p + 1)]
    simp [Nat.choose_one_right]
  have hdiv_3r : (p : ℤ) • B +
      ∑ m ∈ Finset.Ico 2 (p + 1), ((p.choose m : ℤ) * (3 : ℤ) ^ (r * (m - 1))) • B ^ m = 0 := by
    have hfac : ((3 : ℤ) ^ r) • ((p : ℤ) • B +
        ∑ m ∈ Finset.Ico 2 (p + 1), ((p.choose m : ℤ) * (3 : ℤ) ^ (r * (m - 1))) • B ^ m) = 0 := by
      rw [smul_add, smul_smul, mul_comm ((3 : ℤ) ^ r), Finset.smul_sum]
      rw [← hsum_split]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ico.mp hm).1; omega
      rw [smul_smul]
      congr 1
      have hrm : r + r * (m - 1) = r * m := by
        have : 1 + (m - 1) = m := by omega
        calc r + r * (m - 1) = r * (1 + (m - 1)) := by ring
          _ = r * m := by rw [this]
      calc (3 : ℤ) ^ r * ((p.choose m : ℤ) * (3 : ℤ) ^ (r * (m - 1)))
          = (p.choose m : ℤ) * ((3 : ℤ) ^ r * (3 : ℤ) ^ (r * (m - 1))) := by ring
        _ = (p.choose m : ℤ) * (3 : ℤ) ^ (r + r * (m - 1)) := by rw [pow_add]
        _ = (p.choose m : ℤ) * (3 : ℤ) ^ (r * m) := by rw [hrm]
    have h3r_ne : ((3 : ℤ) ^ r) ≠ 0 := by positivity
    ext i j
    have hij := congrFun (congrFun hfac i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
    exact (mul_eq_zero.mp hij).resolve_left h3r_ne
  by_cases hp3 : p = 3
  · subst hp3
    have hico : Finset.Ico 2 4 = {2, 3} := by decide
    rw [hico, Finset.sum_pair (by norm_num)] at hdiv_3r
    have h3_dvd : ∀ i j : Fin k, (3 : ℤ) ∣ B i j := by
      intro i j
      have hij := congrFun (congrFun hdiv_3r i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
      have hch2 : (Nat.choose 3 2 : ℤ) = 3 := by norm_num
      have hch3 : (Nat.choose 3 3 : ℤ) = 1 := by norm_num
      rw [hch2, hch3] at hij
      have hpow2 : (3 : ℤ) ^ (r * 2) = 3 * (3 : ℤ) ^ (2 * r - 1) := by
        have hpos : r * 2 = (2 * r - 1) + 1 := by omega
        rw [hpos, pow_succ]
        ring
      have hcancel : B i j + (3 : ℤ) ^ r * (B ^ 2) i j +
          (3 : ℤ) ^ (2 * r - 1) * (B ^ 3) i j = 0 := by
        have hr1 : r * (2 - 1) = r := by omega
        have hr2 : r * (3 - 1) = r * 2 := by omega
        rw [hr1, hr2, hpow2] at hij
        have h3eq : (3 : ℤ) * (B i j + (3 : ℤ) ^ r * (B ^ 2) i j +
            (3 : ℤ) ^ (2 * r - 1) * (B ^ 3) i j) = 0 := by
          norm_num at hij
          linarith
        linarith
      have h3r1 : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
      have h3r2 : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * r - 1) := dvd_pow_self 3 (by omega)
      have hB_eq : B i j = -((3 : ℤ) ^ r * (B ^ 2) i j +
          (3 : ℤ) ^ (2 * r - 1) * (B ^ 3) i j) := by linarith
      rw [hB_eq]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left h3r1 _) (dvd_mul_of_dvd_left h3r2 _))
    exact hnot_dvd_B h3_dvd
  · have h3_dvd : ∀ i j : Fin k, (3 : ℤ) ∣ B i j := by
      intro i j
      have hij := congrFun (congrFun hdiv_3r i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Matrix.zero_apply] at hij
      have hsum_dvd : (3 : ℤ) ∣ ∑ m ∈ Finset.Ico 2 (p + 1),
          ((p.choose m : ℤ) * (3 : ℤ) ^ (r * (m - 1))) * (B ^ m) i j := by
        refine Finset.dvd_sum fun m hm ↦ ?_
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have hexp_pos : r * (m - 1) ≠ 0 := by
          have : 1 ≤ m - 1 := by omega
          exact mul_ne_zero (by omega) (by omega)
        have h3m : (3 : ℤ) ∣ (3 : ℤ) ^ (r * (m - 1)) := dvd_pow_self 3 hexp_pos
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3m _) _
      have hpB_dvd : (3 : ℤ) ∣ (p : ℤ) * B i j := by
        have : (p : ℤ) * B i j = -(∑ m ∈ Finset.Ico 2 (p + 1),
            ((p.choose m : ℤ) * (3 : ℤ) ^ (r * (m - 1))) * (B ^ m) i j) := by linarith
        rw [this]
        exact dvd_neg.mpr hsum_dvd
      have hcop : IsCoprime (3 : ℤ) (p : ℤ) := by
        have hnc : Nat.Coprime 3 p :=
          (Nat.prime_three.coprime_iff_not_dvd).mpr fun h3p ↦
            hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
        exact_mod_cast hnc.isCoprime
      exact hcop.dvd_of_dvd_mul_left hpB_dvd
    exact hnot_dvd_B h3_dvd

/-- **Minkowski's mod-3 theorem (element form)**: every finite-order element of
$\mathrm{GL}(\mathrm{Fin}\,k, \mathbb{Z})$ in the kernel of reduction modulo $3$ is the identity. -/
theorem eq_one_of_isOfFinOrder_of_glIntMod3Hom_eq_one {k : ℕ} {M : GL (Fin k) ℤ}
    (hfin : IsOfFinOrder M) (hmod : glIntMod3Hom k M = 1) : M = 1 := by
  by_contra hne
  have hord_pos : 0 < orderOf M := hfin.orderOf_pos
  have hord_ne1 : orderOf M ≠ 1 := fun h1 ↦ hne (orderOf_eq_one_iff.mp h1)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
  obtain ⟨q, hq⟩ := hpdvd
  let N : GL (Fin k) ℤ := M ^ q
  have hN_ne : N ≠ 1 := by
    intro hN1
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · rw [mul_zero] at hq; omega
      · exact hqp
    have hle : orderOf M ≤ q := Nat.le_of_dvd hq_pos (orderOf_dvd_of_pow_eq_one hN1)
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hN_pow : (N.1 : Matrix (Fin k) (Fin k) ℤ) ^ p = 1 := by
    have hNp : N ^ p = 1 := by
      simp only [N, ← pow_mul, mul_comm q p, ← hq, pow_orderOf_eq_one]
    have := congrArg (Units.coeHom (Matrix (Fin k) (Fin k) ℤ)) hNp
    simpa only [map_pow, map_one, Units.coeHom_apply] using this
  have hN_mod : glIntMod3Hom k N = 1 := by
    simp [N, map_pow, hmod]
  have hN_dvd : ∀ i j : Fin k, (3 : ℤ) ∣ (N.1 - 1) i j := by
    intro i j
    have hcast : (((N.1 - 1) i j : ℤ) : ZMod 3) = 0 := by
      have hmat : (glIntMod3Hom k N : Matrix (Fin k) (Fin k) (ZMod 3)) = 1 :=
        congrArg Units.val hN_mod
      have hij : ((N.1 i j : ℤ) : ZMod 3) = (1 : Matrix (Fin k) (Fin k) (ZMod 3)) i j := by
        simpa only [glIntMod3Hom_apply_val] using congrFun (congrFun hmat i) j
      simp only [Matrix.one_apply] at hij
      simp only [Matrix.sub_apply, Matrix.one_apply, Int.cast_sub]
      split_ifs at hij ⊢ <;> simp [hij]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hcast
  have hN1 : (N.1 : Matrix (Fin k) (Fin k) ℤ) = 1 :=
    eq_one_of_pow_prime_eq_one_of_mod_three hp hN_pow hN_dvd
  exact hN_ne (Units.ext hN1)

/-- **Minkowski's mod-3 theorem (subgroup form)**: reduction modulo $3$ is injective on every
finite subgroup $F \le \mathrm{GL}(\mathrm{Fin}\,k, \mathbb{Z})$. -/
theorem injective_glIntMod3Hom_restrict {k : ℕ} (F : Subgroup (GL (Fin k) ℤ)) [Finite F] :
    Function.Injective ((glIntMod3Hom k).comp F.subtype) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite g)
  have hfin_val : IsOfFinOrder g.1 :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using congrArg Subtype.val hgn⟩
  exact Subtype.ext (eq_one_of_isOfFinOrder_of_glIntMod3Hom_eq_one hfin_val hg)

/-- **Minkowski's cardinality bound**: every finite subgroup
$F \le \mathrm{GL}(\mathrm{Fin}\,k, \mathbb{Z})$ has cardinality at most $3^{k^2}$. -/
theorem natCard_le_three_pow_sq_of_finite_subgroup {k : ℕ} (F : Subgroup (GL (Fin k) ℤ))
    [Finite F] :
    Nat.card F ≤ 3 ^ (k ^ 2) := by
  let φ : F → Matrix (Fin k) (Fin k) (ZMod 3) := fun g ↦ (glIntMod3Hom k g.1).1
  have hinj : Function.Injective φ :=
    Units.val_injective.comp (injective_glIntMod3Hom_restrict F)
  have hle : Nat.card F ≤ Nat.card (Matrix (Fin k) (Fin k) (ZMod 3)) :=
    Nat.card_le_card_of_injective φ hinj
  have hcard : Nat.card (Matrix (Fin k) (Fin k) (ZMod 3)) = 3 ^ (k ^ 2) := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Fin k → Fin k → ZMod 3) = 3 ^ (k ^ 2)
    simp [ZMod.card, ← pow_mul, sq]
  omega

/-- The uniform Bieberbach index bound $J(k) = \max(2, 3^{k^2})$, bounding the index of the
maximal translation lattice in every crystallographic group of $\mathbb{R}^k$ while guaranteeing
$J(k) \ge 2$ for all $k \in \mathbb{N}$ (including $k = 0$). -/
def bieberbachIndexBound (k : ℕ) : ℕ :=
  max 2 (3 ^ (k ^ 2))

/-- Definitional unfolding of `EuclideanGeometry.bieberbachIndexBound`. -/
theorem bieberbachIndexBound_def (k : ℕ) :
    bieberbachIndexBound k = max 2 (3 ^ (k ^ 2)) := rfl

theorem two_le_bieberbachIndexBound (k : ℕ) : 2 ≤ bieberbachIndexBound k :=
  le_max_left 2 _

theorem three_pow_sq_le_bieberbachIndexBound (k : ℕ) : 3 ^ (k ^ 2) ≤ bieberbachIndexBound k :=
  le_max_right 2 _

theorem bieberbachIndexBound_pos (k : ℕ) : 0 < bieberbachIndexBound k :=
  lt_of_lt_of_le (by norm_num) (two_le_bieberbachIndexBound k)

/-- For every dimension $k \in \mathbb{N}$ (including $k = 0$), $\sin(\pi / J(k)) > 0$. -/
theorem sin_pi_div_bieberbachIndexBound_pos (k : ℕ) :
    0 < Real.sin (Real.pi / (bieberbachIndexBound k : ℝ)) := by
  have hJ_ge : (2 : ℝ) ≤ (bieberbachIndexBound k : ℝ) := by
    exact_mod_cast two_le_bieberbachIndexBound k
  have hJ_pos : (0 : ℝ) < (bieberbachIndexBound k : ℝ) := by linarith
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hJ_pos) ?_
  rw [div_lt_iff₀ hJ_pos]
  nlinarith [Real.pi_pos]

end Minkowski

end EuclideanGeometry
