module

public import PaperLib.Combinatorics.IntegerTiling.SaturatingSet
public import PaperLib.Combinatorics.IntegerTiling.ScaleFiber
public import PaperLib.Combinatorics.IntegerTiling.StandardSet

import Mathlib.Tactic.Ring

/-!
# Periodic Integer Tilings: Cofibered Structures and Cofiber Shifting

This module develops cyclotomic divisibility and divisor-set membership of $N$-fibered sets,
$(1, 2)$-cofibers and general depth-$\gamma$ $(P_A, P_B)$-cofibered structures, and general
depth-$\gamma$ and $(1, 2)$ cofiber shifting for periodic integer tilings in
$\mathbb{Z}/M\mathbb{Z}$.

## Main declarations

* `ZMod.IsNFiberWithMult.cyclotomic_dvd_of_factorization_eq`,
  `ZMod.IsNFiberedWithMult.cyclotomic_dvd_of_div_pow_factorization_eq`,
  `ZMod.IsNFiberedWithMult.div_prime_pow_succ_mem_divSet`.
* `ZMod.isNFiber_self_one_iff_exists_vadd_stdFiber`, `ZMod.IsOneTwoCofibers`,
  `ZMod.HasOneTwoCofiberedStructure`, `ZMod.IsCofiber`, `ZMod.IsCofiber.subset_line`,
  `ZMod.IsCofiberedStructure`, `ZMod.HasOneTwoCofiberedStructure.isCofiberedStructure`.
* `ZMod.IsTiling.cofiber_shift`, `ZMod.IsTiling.primePowCyclotomicDivisors_cofiber_shift`,
  `ZMod.IsTiling.cofiber_shift_of_gcd_eq`, `ZMod.IsTiling.fiber_shift_one_two`.
-/

public section

open Polynomial
open scoped Pointwise

namespace ZMod

/-! ### Cyclotomic Divisibility and Divisor-Set Membership of $N$-Fibered Sets -/

section NFiberedCyclotomic

variable {M : ℕ}

private lemma setMaskPoly_biUnion_cofib (Fs : Finset (Finset (ZMod M)))
    (hdisj : (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id) :
    setMaskPoly (Fs.biUnion id) = ∑ F ∈ Fs, setMaskPoly F := by
  classical
  induction Fs using Finset.induction with
  | empty => simp [setMaskPoly_empty]
  | insert F Fs hF ih =>
    have hdisj_F : Disjoint F (Fs.biUnion id) := Finset.disjoint_left.mpr fun x hx hbi ↦
      let ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hbi
      Finset.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self F Fs))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hG)) fun h ↦ hF (h ▸ hG)) hx hxG
    rw [Finset.biUnion_insert, id_eq, setMaskPoly_disjoint_union hdisj_F, Finset.sum_insert hF,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert F Fs)))]

private lemma inducedWeight_setWeight_eq_card [NeZero M] (N : ℕ) (S : Finset (ZMod M))
    (y : ZMod N) :
    inducedWeight N (setWeight S) y =
      ((S.filter fun x : ZMod M ↦ (x.val : ZMod N) = y).card : ℤ) := by
  rw [inducedWeight_apply]
  simp only [setWeight_apply, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext x; simp [and_comm]

private lemma factorization_div_pow {p k q : ℕ} (hp : p.Prime)
    (hk : k ≤ M.factorization p) :
    (M / p ^ k).factorization q = if q = p then M.factorization p - k else M.factorization q := by
  rw [Nat.factorization_div ((pow_dvd_pow p hk).trans (Nat.ordProj_dvd M p)),
    Finsupp.tsub_apply, hp.factorization_pow]
  split_ifs with hqp
  · subst hqp; simp
  · rw [Finsupp.single_eq_of_ne hqp, Nat.sub_zero]

private lemma div_pow_props [NeZero M] {p k : ℕ} (hp : p.Prime) (hk : k ≤ M.factorization p) :
    p ^ k ∣ M ∧ M / p ^ k ∣ M ∧ 0 < M / p ^ k ∧ M / p ^ k ≠ 0 := by
  have hpk : p ^ k ∣ M := (pow_dvd_pow p hk).trans (Nat.ordProj_dvd M p)
  have hpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpk) (pow_pos hp.pos k)
  exact ⟨hpk, Nat.div_dvd_of_dvd hpk, hpos, hpos.ne'⟩

private lemma prime_dvd_div_pow [NeZero M] {p k : ℕ} (hp : p.Prime) (hk : k < M.factorization p) :
    p ∣ M / p ^ k :=
  (hp.dvd_iff_one_le_factorization (div_pow_props hp hk.le).2.2.2).mpr (by
    have := factorization_div_pow (M := M) (q := p) hp hk.le; simp only [ite_true] at this; lia)

private lemma dvd_div_pow_iff [NeZero M] {p k d : ℕ} (hp : p.Prime) (hk : k ≤ M.factorization p)
    (hdM : d ∣ M) : d ∣ M / p ^ k ↔ d.factorization p ≤ M.factorization p - k := by
  have hd_ne : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)).ne'
  rw [← Nat.factorization_le_iff_dvd hd_ne (div_pow_props hp hk).2.2.2]
  refine ⟨fun h ↦ by simpa [factorization_div_pow hp hk] using h p, fun hle q ↦ ?_⟩
  rw [factorization_div_pow hp hk]; split_ifs with hqp
  · subst hqp; exact hle
  · exact (Nat.factorization_le_iff_dvd hd_ne (NeZero.ne M)).mpr hdM q

private lemma eq_div_pow_succ_of_dvd_of_not_dvd [NeZero M] {p k g : ℕ} (hp : p.Prime)
    (hk : k + 1 ≤ M.factorization p) (hdiv_g : M / p ^ (k + 1) ∣ g) (hgM : g ∣ M)
    (hndiv : ¬ M / p ^ k ∣ g) : g = M / p ^ (k + 1) := by
  have hk_le : k ≤ M.factorization p := Nat.le_of_succ_le hk
  have hDk1_ne := (div_pow_props (M := M) hp hk).2.2.2
  have hDk_ne := (div_pow_props (M := M) hp hk_le).2.2.2
  have hg_ne : g ≠ 0 := (Nat.pos_of_dvd_of_pos hgM (NeZero.pos M)).ne'
  have hlt_fac : g.factorization p < M.factorization p - k := by
    by_contra hge
    refine hndiv ((Nat.factorization_le_iff_dvd hDk_ne hg_ne).mp fun q ↦ ?_)
    have hq_lo := (Nat.factorization_le_iff_dvd hDk1_ne hg_ne).mpr hdiv_g q
    rw [factorization_div_pow hp hk_le]
    rw [factorization_div_pow hp hk] at hq_lo
    split_ifs at hq_lo ⊢ with hqp <;> [subst hqp; skip] <;> lia
  refine Nat.factorization_inj hg_ne hDk1_ne (Finsupp.ext fun q ↦ ?_)
  have hq_lo := (Nat.factorization_le_iff_dvd hDk1_ne hg_ne).mpr hdiv_g q
  have hq_hi := (Nat.factorization_le_iff_dvd hg_ne (NeZero.ne M)).mpr hgM q
  rw [factorization_div_pow hp hk] at hq_lo ⊢
  split_ifs at hq_lo ⊢ with hqp <;> [subst hqp; skip] <;> lia

/-- Cyclotomic divisibility $\Phi_d(X) \mid F(X)$ for an $N$-fiber $F$ of multiplicity $c$ in
direction $p \mid N$ whenever $d \mid N$ and $v_p(d) = v_p(N)$. -/
theorem IsNFiberWithMult.cyclotomic_dvd_of_factorization_eq [NeZero M] {N p c d : ℕ}
    (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N) {a : ZMod M} {F : Finset (ZMod M)}
    (hF : IsNFiberWithMult N p c a F) (hdN : d ∣ N) (hfac : d.factorization p = N.factorization p) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly F := by
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hNM (NeZero.pos M)).ne'⟩
  have hd_XN : Polynomial.cyclotomic d ℤ ∣ (X ^ N - 1 : Polynomial ℤ) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos N) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hdN, NeZero.ne N⟩)
  have hcyc_sf : Polynomial.cyclotomic d ℤ ∣ scaleFiberPoly N p 1 :=
    (cyclotomic_dvd_scaleFiberPoly_iff hp (hp.factorization_pos_of_dvd (NeZero.ne N) hpN) hdN).mpr
      (by rw [hfac]; lia)
  have hmul : Polynomial.cyclotomic d ℤ ∣ (c : ℤ) • (X ^ (a.val % N) * scaleFiberPoly N p 1) := by
    rw [zsmul_eq_mul]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hcyc_sf _) _
  simpa using dvd_add
    (hd_XN.trans (hF.X_pow_sub_one_dvd_setMaskPoly_sub_scaleFiberPoly hNM hp hpN)) hmul

/-- Cyclotomic divisibility $\Phi_d(X) \mid F(X)$ for an $N$-fiber $F$ in direction $p \mid N$
whenever $d \mid N$ and $v_p(d) = v_p(N)$. -/
theorem IsNFiber.cyclotomic_dvd_of_factorization_eq [NeZero M] {N p c d : ℕ}
    (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N) {F : Finset (ZMod M)}
    (hF : IsNFiber N p c F) (hdN : d ∣ N) (hfac : d.factorization p = N.factorization p) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly F :=
  let ⟨_, ha⟩ := hF; ha.cyclotomic_dvd_of_factorization_eq hNM hp hpN hdN hfac

/-- Cyclotomic divisibility $\Phi_d(X) \mid B(X)$ for an $N$-fibered set $B$ of multiplicity $c$
in direction $p \mid N$ whenever $d \mid N$ and $v_p(d) = v_p(N)$. -/
theorem IsNFiberedWithMult.cyclotomic_dvd_of_factorization_eq [NeZero M] {N p c d : ℕ}
    (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N) {B : Finset (ZMod M)}
    (hB : IsNFiberedWithMult N p c B) (hdN : d ∣ N) (hfac : d.factorization p = N.factorization p) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly B := by
  rcases hB with ⟨Fs, hdisj, hfib, rfl⟩; rw [setMaskPoly_biUnion_cofib Fs hdisj]
  exact Finset.dvd_sum fun F hF ↦ (hfib F hF).cyclotomic_dvd_of_factorization_eq hNM hp hpN hdN hfac

/-- Cyclotomic divisibility $\Phi_d(X) \mid B(X)$ for an $N$-fibered set $B$ in direction
$p \mid N$ whenever $d \mid N$ and $v_p(d) = v_p(N)$. -/
theorem IsNFibered.cyclotomic_dvd_of_factorization_eq [NeZero M] {N p d : ℕ}
    (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N) {B : Finset (ZMod M)} (hB : IsNFibered N p B)
    (hdN : d ∣ N) (hfac : d.factorization p = N.factorization p) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly B :=
  let ⟨_, hc⟩ := hB; hc.cyclotomic_dvd_of_factorization_eq hNM hp hpN hdN hfac

/-- Specialization of `IsNFiberedWithMult.cyclotomic_dvd_of_factorization_eq` to $N = M / p^k$
($k < v_p(M)$). -/
theorem IsNFiberedWithMult.cyclotomic_dvd_of_div_pow_factorization_eq [NeZero M] {p k c d : ℕ}
    (hp : p.Prime) (hk : k < M.factorization p) {B : Finset (ZMod M)}
    (hB : IsNFiberedWithMult (M / p ^ k) p c B) (hdM : d ∣ M)
    (hfac : d.factorization p = M.factorization p - k) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly B :=
  hB.cyclotomic_dvd_of_factorization_eq (div_pow_props hp hk.le).2.1 hp (prime_dvd_div_pow hp hk)
    ((dvd_div_pow_iff hp hk.le hdM).mpr hfac.le)
    (by simpa [factorization_div_pow hp hk.le] using hfac)

/-- Specialization of `IsNFibered.cyclotomic_dvd_of_factorization_eq` to $N = M / p^k$
($k < v_p(M)$). -/
theorem IsNFibered.cyclotomic_dvd_of_div_pow_factorization_eq [NeZero M] {p k d : ℕ}
    (hp : p.Prime) (hk : k < M.factorization p) {B : Finset (ZMod M)}
    (hB : IsNFibered (M / p ^ k) p B) (hdM : d ∣ M)
    (hfac : d.factorization p = M.factorization p - k) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly B :=
  let ⟨_, hc⟩ := hB; hc.cyclotomic_dvd_of_div_pow_factorization_eq hp hk hdM hfac

private lemma prod_cyclotomic_dvd_of_forall_dvd {S : Finset ℕ} {P : Polynomial ℤ}
    (hdvd : ∀ s ∈ S, Polynomial.cyclotomic s ℤ ∣ P) :
    (∏ s ∈ S, Polynomial.cyclotomic s ℤ) ∣ P := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hprim :
        ((Polynomial.cyclotomic a ℤ) * ∏ s ∈ S, Polynomial.cyclotomic s ℤ).IsPrimitive :=
      ((Polynomial.cyclotomic.monic a ℤ).mul
        (monic_prod_of_monic _ _ fun s _ ↦ Polynomial.cyclotomic.monic s ℤ)).isPrimitive
    refine (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim).mpr ?_
    rw [Polynomial.map_mul, Polynomial.map_prod]
    have hS_dvd : (∏ s ∈ S, (Polynomial.cyclotomic s ℤ).map (Int.castRingHom ℚ)) ∣
        P.map (Int.castRingHom ℚ) := by
      rw [← Polynomial.map_prod]
      exact Polynomial.map_dvd (Int.castRingHom ℚ)
        (ih fun s hs ↦ hdvd s (Finset.mem_insert_of_mem hs))
    exact (IsCoprime.prod_right fun s hs ↦ by
      simpa [Polynomial.map_cyclotomic] using
        Polynomial.cyclotomic.isCoprime_rat (fun h : a = s ↦ ha (h ▸ hs))).mul_dvd
      (Polynomial.map_dvd (Int.castRingHom ℚ) (hdvd a (Finset.mem_insert_self a S))) hS_dvd

private lemma divSet_mem_of_forall_cyclotomic_dvd [NeZero M] {B : Finset (ZMod M)} {p γ : ℕ}
    (hp : p ∈ M.primeFactors) (hγ1 : 1 ≤ γ) (hγn : γ ≤ M.factorization p) (hB_ne : B.Nonempty)
    (hB_cyc : ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - γ →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly B) : M / p ^ γ ∈ divSet B := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  set N := M / p ^ (γ - 1)
  rcases div_pow_props hp_prime (by lia : γ - 1 ≤ M.factorization p) with ⟨_, hNM, hN_pos, _⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hfacN_p : N.factorization p = M.factorization p + 1 - γ := by
    have := factorization_div_pow (M := M) (q := p) hp_prime (by lia : γ - 1 ≤ M.factorization p)
    simp only [ite_true] at this; lia
  have hpN : p ∣ N := prime_dvd_div_pow hp_prime (by lia)
  have hNp_eq : N / p = M / p ^ γ := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hγ1]
  have hNp_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hN_pos hpN) hp_prime.pos
  have hNp_lt : N / p < N := Nat.div_lt_self hN_pos hp_prime.one_lt
  have hNp_dvd_N : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  let w : ZMod N → ℤ := inducedWeight N (setWeight B)
  have hsf_eq : (X ^ (N / p) - 1 : Polynomial ℤ) * scaleFiberPoly N p 1 = X ^ N - 1 := by
    rw [scaleFiberPoly_prime_eq_sum hp_prime N 1, pow_one, mul_comm]
    convert geom_sum_mul ((X : Polynomial ℤ) ^ (N / p)) p using 2
    · exact Finset.sum_congr rfl fun c _ ↦ by rw [← pow_mul, mul_comm]
    · rw [← pow_mul, Nat.div_mul_cancel hpN]
  have hsf_dvd : scaleFiberPoly N p 1 ∣ maskPoly w := by
    set S := N.divisors.filter fun d ↦ d.factorization p = N.factorization p
    have hpart : N.divisors = (N / p).divisors ∪ S := by
      ext d; simp only [S, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨hdN, _⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨h.1.trans hNp_dvd_N, hN_pos.ne'⟩) (·.1)⟩
      have hd_ne : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdN hN_pos).ne'
      rcases lt_or_eq_of_le ((Nat.factorization_le_iff_dvd hd_ne hN_pos.ne').mpr hdN p) with hlt | h
      · exact Or.inl ⟨by simpa [pow_one] using
          (dvd_div_pow_iff (M := N) (k := 1) hp_prime (by lia) hdN).mpr (by lia), hNp_pos.ne'⟩
      · exact Or.inr ⟨⟨hdN, hN_pos.ne'⟩, h⟩
    have hprod_sf : (∏ d ∈ S, Polynomial.cyclotomic d ℤ) = scaleFiberPoly N p 1 := by
      refine mul_left_cancel₀ (a := (X ^ (N / p) - 1 : Polynomial ℤ)) (fun h0 ↦ by
        have := congrArg (eval 0) h0; simp [zero_pow hNp_pos.ne'] at this) ?_
      rw [hsf_eq, ← prod_cyclotomic_eq_X_pow_sub_one hN_pos ℤ,
        ← prod_cyclotomic_eq_X_pow_sub_one hNp_pos ℤ, hpart, Finset.prod_union
          (Finset.disjoint_left.mpr fun d hd1 hd2 ↦ by
            have hdNp : d ∣ N / p ^ 1 := by simpa [pow_one] using (Nat.mem_divisors.mp hd1).1
            have hle := (dvd_div_pow_iff (M := N) (k := 1) hp_prime (by lia)
              (hdNp.trans (by simpa [pow_one] using hNp_dvd_N))).mp hdNp
            have := (Finset.mem_filter.mp hd2).2; lia)]
    exact hprod_sf ▸ prod_cyclotomic_dvd_of_forall_dvd fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdN, hfac⟩; have hdN' := (Nat.mem_divisors.mp hdN).1
      rw [cyclotomic_dvd_maskPoly_inducedWeight_iff hNM hdN', ← setMaskPoly_eq_maskPoly]
      exact hB_cyc d (hdN'.trans hNM) (hfac.trans hfacN_p)
  have hper : translateWeight ((N / p : ℕ) : ZMod N) w = w := by
    have hdvd3 : (X ^ N - 1 : Polynomial ℤ) ∣
        maskPoly (translateWeight ((N / p : ℕ) : ZMod N) w - w) := by
      rw [maskPoly_sub, show maskPoly (translateWeight ((N / p : ℕ) : ZMod N) w) - maskPoly w =
          (X ^ (N / p) - 1) * maskPoly w - (X ^ (N / p) * maskPoly w -
            maskPoly (translateWeight ((N / p : ℕ) : ZMod N) w)) by ring]
      exact dvd_sub (hsf_eq ▸ mul_dvd_mul_left _ hsf_dvd) (by
        simpa [ZMod.val_natCast_of_lt hNp_lt] using
          X_pow_sub_one_dvd_X_pow_mul_maskPoly_sub_translateWeight ((N / p : ℕ) : ZMod N) w)
    by_contra hne
    have hpoly_ne : maskPoly (translateWeight ((N / p : ℕ) : ZMod N) w - w) ≠ 0 := by
      rwa [Ne, maskPoly_eq_zero_iff, sub_eq_zero]
    have h1 := natDegree_maskPoly_lt hpoly_ne; have h2 := natDegree_le_of_dvd hdvd3 hpoly_ne
    have h3 : (X ^ N - 1 : Polynomial ℤ).natDegree = N := by
      simpa using natDegree_X_pow_sub_C (n := N) (a := (1 : ℤ))
    lia
  obtain ⟨b₁, hb₁B⟩ := hB_ne; set y₂ : ZMod N := (b₁.val : ZMod N) + ((N / p : ℕ) : ZMod N)
  have hw_y2 : (1 : ℤ) ≤ w y₂ := by
    have hw1 : (1 : ℤ) ≤ w (b₁.val : ZMod N) := by
      rw [show w (b₁.val : ZMod N) = _ from inducedWeight_setWeight_eq_card N B _]
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁B, rfl⟩⟩)
    have heq := congrFun hper y₂
    rw [translateWeight_apply, show y₂ - ((N / p : ℕ) : ZMod N) = (b₁.val : ZMod N) by ring] at heq
    lia
  obtain ⟨b₂, hb₂_mem⟩ := Finset.card_pos.mp (by
    rw [show w y₂ = _ from inducedWeight_setWeight_eq_card N B y₂] at hw_y2; lia :
    0 < (B.filter fun x : ZMod M ↦ (x.val : ZMod N) = y₂).card)
  rcases Finset.mem_filter.mp hb₂_mem with ⟨hb₂B, hb₂_y2⟩
  have hcast_diff : ZMod.castHom hNM (ZMod N) (b₂ - b₁) = ((N / p : ℕ) : ZMod N) := by
    rw [map_sub, ← natCast_val_eq_castHom hNM, ← natCast_val_eq_castHom hNM, hb₂_y2]; ring
  have hdiv_g : M / p ^ γ ∣ Nat.gcd (b₂ - b₁).val M := Nat.dvd_gcd (by
    rw [← hNp_eq, ← ZMod.natCast_eq_zero_iff, natCast_val_eq_castHom (hNp_dvd_N.trans hNM),
      ← ZMod.castHom_comp hNp_dvd_N hNM, RingHom.comp_apply, hcast_diff, map_natCast,
      ZMod.natCast_self]) (div_pow_props hp_prime hγn).2.1
  have hndiv : ¬ M / p ^ (γ - 1) ∣ Nat.gcd (b₂ - b₁).val M := fun hdvd ↦ by
    have h0 : ZMod.castHom hNM (ZMod N) (b₂ - b₁) = 0 := by
      rw [← natCast_val_eq_castHom hNM, ZMod.natCast_eq_zero_iff]
      exact hdvd.trans (Nat.gcd_dvd_left _ _)
    rw [hcast_diff] at h0; have hval0 := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hNp_lt, ZMod.val_zero] at hval0; exact hNp_pos.ne' hval0
  exact mem_divSet_iff.mpr ⟨b₂, hb₂B, b₁, hb₁B, by
    simpa [Nat.sub_add_cancel hγ1] using eq_div_pow_succ_of_dvd_of_not_dvd hp_prime
      (by rwa [Nat.sub_add_cancel hγ1]) (by rwa [Nat.sub_add_cancel hγ1])
      (Nat.gcd_dvd_right _ _) hndiv⟩

/-- Nonempty $(M / p^k)$-fibered sets of multiplicity $c$ ($k + 1 \le v_p(M)$) realize
$M / p^{k + 1}$ in their full-period divisor set. -/
theorem IsNFiberedWithMult.div_prime_pow_succ_mem_divSet [NeZero M] {p k c : ℕ} (hp : p.Prime)
    (hk : k + 1 ≤ M.factorization p) {B : Finset (ZMod M)} (hB_ne : B.Nonempty)
    (hB : IsNFiberedWithMult (M / p ^ k) p c B) : M / p ^ (k + 1) ∈ divSet B :=
  divSet_mem_of_forall_cyclotomic_dvd
    (Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mpr (by lia),
      NeZero.ne M⟩) (by lia) hk hB_ne fun _ hdM hfac ↦
    hB.cyclotomic_dvd_of_div_pow_factorization_eq hp (by lia) hdM (by lia)

/-- Nonempty $(M / p^k)$-fibered sets ($k + 1 \le v_p(M)$) realize $M / p^{k + 1}$ in their
full-period divisor set. -/
theorem IsNFibered.div_prime_pow_succ_mem_divSet [NeZero M] {p k : ℕ} (hp : p.Prime)
    (hk : k + 1 ≤ M.factorization p) {B : Finset (ZMod M)} (hB_ne : B.Nonempty)
    (hB : IsNFibered (M / p ^ k) p B) : M / p ^ (k + 1) ∈ divSet B :=
  let ⟨_, hc⟩ := hB; hc.div_prime_pow_succ_mem_divSet hp hk hB_ne

end NFiberedCyclotomic

/-! ### $(1, 2)$-Cofibers and General Depth-$\gamma$ $(P_A, P_B)$-Cofibered Structures -/

section CofiberDefinitions

variable {M : ℕ}

/-- At full period $M$ and multiplicity $1$, `IsNFiber M p 1 F` holds iff $F$ is a translate of
`stdFiber p`. -/
theorem isNFiber_self_one_iff_exists_vadd_stdFiber [NeZero M] {p : ℕ} {F : Finset (ZMod M)} :
    IsNFiber M p 1 F ↔ ∃ a : ZMod M, F = a +ᵥ stdFiber p := by
  refine ⟨fun ⟨a, _, hw⟩ ↦ ⟨a, ?_⟩, fun ⟨a, hF⟩ ↦ ⟨a, Nat.one_pos, ?_⟩⟩
  · ext z; have hz := congrFun hw z
    rw [inducedWeight_self, Nat.cast_one, one_smul, natCast_zmod_val, setWeight_apply,
      setWeight_apply] at hz
    by_cases h1 : z ∈ F <;> by_cases h2 : z ∈ a +ᵥ stdFiber (M := M) p <;> simp [h1, h2] at hz ⊢
  · subst hF; ext z
    rw [inducedWeight_self, Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul, natCast_zmod_val]

/-- A pair $(F, G)$ forms *$(1, 2)$-cofibers* in direction $p$ if $F$ is an $M$-fiber and $G$ is
an $(M / p)$-fiber of multiplicity $1$. -/
def IsOneTwoCofibers [NeZero M] (p : ℕ) (F G : Finset (ZMod M)) : Prop :=
  IsNFiber M p 1 F ∧ IsNFiber (M / p) p 1 G

theorem isOneTwoCofibers_def [NeZero M] (p : ℕ) (F G : Finset (ZMod M)) :
    IsOneTwoCofibers p F G = (IsNFiber M p 1 F ∧ IsNFiber (M / p) p 1 G) := by rfl

theorem isOneTwoCofibers_iff [NeZero M] {p : ℕ} {F G : Finset (ZMod M)} :
    IsOneTwoCofibers p F G ↔ IsNFiber M p 1 F ∧ IsNFiber (M / p) p 1 G := by rfl

/-- A pair $(A, B)$ has a *$(1, 2)$-cofibered structure* in direction $p$ if $p \mid M$,
$v_p(M) \ge 2$, $B$ is $(M / p)$-fibered of multiplicity $1$, and $A$ contains an $M$-fiber. -/
def HasOneTwoCofiberedStructure [NeZero M] (A B : Finset (ZMod M)) (p : ℕ) : Prop :=
  p ∈ M.primeFactors ∧ 2 ≤ M.factorization p ∧ IsNFiberedWithMult (M / p) p 1 B ∧
    ∃ F ⊆ A, IsNFiber M p 1 F

theorem hasOneTwoCofiberedStructure_def [NeZero M] (A B : Finset (ZMod M)) (p : ℕ) :
    HasOneTwoCofiberedStructure A B p = (p ∈ M.primeFactors ∧ 2 ≤ M.factorization p ∧
      IsNFiberedWithMult (M / p) p 1 B ∧ ∃ F ⊆ A, IsNFiber M p 1 F) := by rfl

theorem hasOneTwoCofiberedStructure_iff [NeZero M] {A B : Finset (ZMod M)} {p : ℕ} :
    HasOneTwoCofiberedStructure A B p ↔ p ∈ M.primeFactors ∧ 2 ≤ M.factorization p ∧
      IsNFiberedWithMult (M / p) p 1 B ∧ ∃ F ⊆ A, IsNFiber M p 1 F := by rfl

/-- A subset $T \subseteq A$ is a *$(P_A, \gamma)$-cofiber* in direction $p \mid M$ at depth
$1 \le \gamma \le v_p(M)$ if $P_A \subseteq \{1, \dots, \gamma - 1\}$, $T$ is nonempty and lies
in one $(M / p^{\gamma - 1})$-grid coset, and $\Phi_d(X) \mid T(X)$ for $r \in P_A$,
$v_p(d) = v_p(M) + 1 - r$. -/
def IsCofiber [NeZero M] (A : Finset (ZMod M)) (p γ : ℕ) (P_A : Finset ℕ)
    (T : Finset (ZMod M)) : Prop :=
  p ∈ M.primeFactors ∧ 1 ≤ γ ∧ γ ≤ M.factorization p ∧ P_A ⊆ Finset.Icc 1 (γ - 1) ∧
    T ⊆ A ∧ T.Nonempty ∧ (∀ a₀ ∈ T, T ⊆ grid a₀ (M / p ^ (γ - 1))) ∧
    ∀ r ∈ P_A, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly T

theorem isCofiber_def [NeZero M] (A : Finset (ZMod M)) (p γ : ℕ) (P_A : Finset ℕ)
    (T : Finset (ZMod M)) :
    IsCofiber A p γ P_A T = (p ∈ M.primeFactors ∧ 1 ≤ γ ∧ γ ≤ M.factorization p ∧
      P_A ⊆ Finset.Icc 1 (γ - 1) ∧ T ⊆ A ∧ T.Nonempty ∧
      (∀ a₀ ∈ T, T ⊆ grid a₀ (M / p ^ (γ - 1))) ∧ ∀ r ∈ P_A, ∀ d, d ∣ M →
        d.factorization p = M.factorization p + 1 - r →
        Polynomial.cyclotomic d ℤ ∣ setMaskPoly T) := by
  rfl

theorem isCofiber_iff [NeZero M] {A : Finset (ZMod M)} {p γ : ℕ} {P_A : Finset ℕ}
    {T : Finset (ZMod M)} :
    IsCofiber A p γ P_A T ↔ p ∈ M.primeFactors ∧ 1 ≤ γ ∧ γ ≤ M.factorization p ∧
      P_A ⊆ Finset.Icc 1 (γ - 1) ∧ T ⊆ A ∧ T.Nonempty ∧
      (∀ a₀ ∈ T, T ⊆ grid a₀ (M / p ^ (γ - 1))) ∧ ∀ r ∈ P_A, ∀ d, d ∣ M →
        d.factorization p = M.factorization p + 1 - r →
        Polynomial.cyclotomic d ℤ ∣ setMaskPoly T := by
  rfl

/-- Every $(P_A, \gamma)$-cofiber $T$ lies inside the $p$-line $\ell_p(a_0)$ for any $a_0 \in T$. -/
theorem IsCofiber.subset_line [NeZero M] {A : Finset (ZMod M)} {p γ : ℕ} {P_A : Finset ℕ}
    {T : Finset (ZMod M)} (hT : IsCofiber A p γ P_A T) {a₀ : ZMod M} (ha₀ : a₀ ∈ T) :
    T ⊆ line p a₀ := by
  rcases hT with ⟨hp, _, hγn, _, _, _, hgrid, _⟩
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  rcases div_pow_props hp_prime (by lia : γ - 1 ≤ M.factorization p) with ⟨hpγ1_M, _, _, _⟩
  obtain ⟨k, hk⟩ : M / p ^ M.factorization p ∣ M / p ^ (γ - 1) :=
    ⟨p ^ (M.factorization p - (γ - 1)), Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos (γ - 1))
      (by rw [mul_assoc, ← pow_add, show M.factorization p - (γ - 1) + (γ - 1) =
            M.factorization p by lia, Nat.div_mul_cancel (Nat.ordProj_dvd M p),
          Nat.div_mul_cancel hpγ1_M])⟩
  intro z hz; rw [mem_line_iff, mem_grid_iff]
  rcases mem_grid_iff.mp (hgrid a₀ ha₀ hz) with ⟨y, rfl⟩
  exact ⟨(k : ZMod M) * y, by push_cast [hk]; ring⟩

/-- A pair $(A, B)$ has a *depth-$\gamma$ $(P_A, P_B)$-cofibered structure* in direction
$p \mid M$ if $P_A \cup P_B = \{1, \dots, \gamma\}$, $P_A \subseteq \{1, \dots, \gamma - 1\}$,
$B$ is $(M / p^{r - 1})$-fibered for $r \in P_B$, and $A$ contains a $(P_A, \gamma)$-cofiber. -/
def IsCofiberedStructure [NeZero M] (A B : Finset (ZMod M)) (p γ : ℕ) (P_A P_B : Finset ℕ) : Prop :=
  p ∈ M.primeFactors ∧ 1 ≤ γ ∧ γ ≤ M.factorization p ∧ P_A ∪ P_B = Finset.Icc 1 γ ∧
    P_A ⊆ Finset.Icc 1 (γ - 1) ∧ (∀ r ∈ P_B, IsNFibered (M / p ^ (r - 1)) p B) ∧
    ∃ T : Finset (ZMod M), IsCofiber A p γ P_A T

theorem isCofiberedStructure_def [NeZero M] (A B : Finset (ZMod M)) (p γ : ℕ) (P_A P_B : Finset ℕ) :
    IsCofiberedStructure A B p γ P_A P_B = (p ∈ M.primeFactors ∧ 1 ≤ γ ∧ γ ≤ M.factorization p ∧
      P_A ∪ P_B = Finset.Icc 1 γ ∧ P_A ⊆ Finset.Icc 1 (γ - 1) ∧
      (∀ r ∈ P_B, IsNFibered (M / p ^ (r - 1)) p B) ∧
      ∃ T : Finset (ZMod M), IsCofiber A p γ P_A T) := by rfl

theorem isCofiberedStructure_iff [NeZero M] {A B : Finset (ZMod M)} {p γ : ℕ} {P_A P_B : Finset ℕ} :
    IsCofiberedStructure A B p γ P_A P_B ↔ p ∈ M.primeFactors ∧ 1 ≤ γ ∧ γ ≤ M.factorization p ∧
      P_A ∪ P_B = Finset.Icc 1 γ ∧ P_A ⊆ Finset.Icc 1 (γ - 1) ∧
      (∀ r ∈ P_B, IsNFibered (M / p ^ (r - 1)) p B) ∧
      ∃ T : Finset (ZMod M), IsCofiber A p γ P_A T := by rfl

/-- Every $(1, 2)$-cofibered structure on $(A, B)$ in direction $p$ is a depth-$2$
$(\{1\}, \{2\})$-cofibered structure. -/
theorem HasOneTwoCofiberedStructure.isCofiberedStructure [NeZero M] {A B : Finset (ZMod M)}
    {p : ℕ} (h : HasOneTwoCofiberedStructure A B p) : IsCofiberedStructure A B p 2 {1} {2} := by
  rcases h with ⟨hp, hp2, hB, F, hFA, hF⟩
  have hp_prime := Nat.prime_of_mem_primeFactors hp; have hpM := Nat.dvd_of_mem_primeFactors hp
  refine ⟨hp, by decide, hp2, by decide, by decide,
    fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; exact isNFibered_iff.mpr ⟨1, by simpa using hB⟩,
    F, hp, by decide, hp2, by decide, hFA, hF.nonempty dvd_rfl hp_prime hpM, fun a₀ ha₀ ↦ ?_,
    fun r hr d hdM hfac ↦ ?_⟩
  · rcases isNFiber_self_one_iff_exists_vadd_stdFiber.mp hF with ⟨a, rfl⟩
    rw [vadd_stdFiber_eq_grid hp_prime hpM] at ha₀ ⊢
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, grid_eq_of_mem (Nat.div_dvd_of_dvd hpM) ha₀]
  · rw [Finset.mem_singleton.mp hr] at hfac
    exact hF.cyclotomic_dvd_of_factorization_eq dvd_rfl hp_prime hpM hdM (by lia)

end CofiberDefinitions

/-! ### General Depth-$\gamma$ and $(1, 2)$ Cofiber-Shifting Lemmas -/

section CofiberShift

variable {M : ℕ}

private lemma cofiber_shift_core [NeZero M] {A B T : Finset (ZMod M)} (h : IsTiling A B)
    {p γ : ℕ} (hp : p ∈ M.primeFactors) (hγ1 : 1 ≤ γ) (hγn : γ ≤ M.factorization p)
    {P_A P_B : Finset ℕ} (hP_union : P_A ∪ P_B = Finset.Icc 1 γ)
    (hB_cyc : ∀ r ∈ P_B, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly B)
    (hTA : T ⊆ A) (hT_cyc : ∀ r ∈ P_A, ∀ d, d ∣ M →
      d.factorization p = M.factorization p + 1 - r → Polynomial.cyclotomic d ℤ ∣ setMaskPoly T)
    {t : ZMod M} (ht_dvd : M / p ^ γ ∣ t.val) (hdisj : Disjoint (t +ᵥ T) A) :
    (∀ d, d ∣ M → 1 < d →
      (Polynomial.cyclotomic d ℤ ∣ setMaskPoly ((A \ T) ∪ (t +ᵥ T)) ↔
        Polynomial.cyclotomic d ℤ ∣ setMaskPoly A) ∨
      (∃ r ∈ P_B, d.factorization p = M.factorization p + 1 - r ∧
        Polynomial.cyclotomic d ℤ ∣ setMaskPoly B)) ∧
    IsTiling ((A \ T) ∪ (t +ᵥ T)) B ∧
    primePowCyclotomicDivisors ((A \ T) ∪ (t +ᵥ T)) = primePowCyclotomicDivisors A := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hdisj_AT : Disjoint (A \ T) (t +ᵥ T) := (hdisj.mono_right Finset.sdiff_subset).symm
  have hcard : ((A \ T) ∪ (t +ᵥ T)).card = A.card := by
    rw [Finset.card_union_of_disjoint hdisj_AT, Finset.card_sdiff_of_subset hTA,
      Finset.card_vadd_finset, Nat.sub_add_cancel (Finset.card_le_card hTA)]
  have hmod_XM : (X ^ M - 1 : Polynomial ℤ) ∣
      (setMaskPoly ((A \ T) ∪ (t +ᵥ T)) - setMaskPoly A) - (X ^ t.val - 1) * setMaskPoly T := by
    have hA_poly : setMaskPoly A = setMaskPoly (A \ T) + setMaskPoly T := by
      conv_lhs => rw [← Finset.sdiff_union_of_subset hTA]
      exact setMaskPoly_disjoint_union disjoint_sdiff_self_left
    rw [setMaskPoly_disjoint_union hdisj_AT, hA_poly, show setMaskPoly (A \ T) +
      setMaskPoly (t +ᵥ T) - (setMaskPoly (A \ T) + setMaskPoly T) - (X ^ t.val - 1) *
      setMaskPoly T = -(X ^ t.val * setMaskPoly T - setMaskPoly (t +ᵥ T)) by ring]
    exact dvd_neg.mpr (X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd t T)
  have hcases : ∀ d, d ∣ M → 1 < d →
      (Polynomial.cyclotomic d ℤ ∣ setMaskPoly ((A \ T) ∪ (t +ᵥ T)) ↔
        Polynomial.cyclotomic d ℤ ∣ setMaskPoly A) ∨
      (∃ r ∈ P_B, d.factorization p = M.factorization p + 1 - r ∧
        Polynomial.cyclotomic d ℤ ∣ setMaskPoly B) := fun d hdM hd1 ↦ by
    have hd_XM : Polynomial.cyclotomic d ℤ ∣ (X ^ M - 1 : Polynomial ℤ) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) ℤ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hdM, NeZero.ne M⟩)
    have hfrom : Polynomial.cyclotomic d ℤ ∣ (X ^ t.val - 1) * setMaskPoly T →
        (Polynomial.cyclotomic d ℤ ∣ setMaskPoly ((A \ T) ∪ (t +ᵥ T)) ↔
          Polynomial.cyclotomic d ℤ ∣ setMaskPoly A) := fun hdvd ↦ by
      have hsub : Polynomial.cyclotomic d ℤ ∣
          setMaskPoly ((A \ T) ∪ (t +ᵥ T)) - setMaskPoly A := by
        simpa using dvd_add (hd_XM.trans hmod_XM) hdvd
      exact ⟨fun h' ↦ by simpa using dvd_sub h' hsub, fun hA ↦ by simpa using dvd_add hsub hA⟩
    have hd_ne : d ≠ 0 := by lia
    have hfac_le := (Nat.factorization_le_iff_dvd hd_ne (NeZero.ne M)).mpr hdM p
    by_cases hle : d.factorization p ≤ M.factorization p - γ
    · refine Or.inl (hfrom (dvd_mul_of_dvd_left ?_ _))
      rcases ((dvd_div_pow_iff hp_prime hγn hdM).mpr hle).trans ht_dvd with ⟨k, hk⟩
      have hd_Xd : Polynomial.cyclotomic d ℤ ∣ (X ^ d - 1 : Polynomial ℤ) := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one (by lia : 0 < d) ℤ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hd_ne⟩)
      exact hd_Xd.trans (by
        rw [hk, pow_mul]; simpa [one_pow] using sub_dvd_pow_sub_pow ((X : Polynomial ℤ) ^ d) 1 k)
    · set r := M.factorization p + 1 - d.factorization p
      have hr_fac : d.factorization p = M.factorization p + 1 - r := by lia
      have hr_mem : r ∈ P_A ∪ P_B := by rw [hP_union, Finset.mem_Icc]; lia
      rcases Finset.mem_union.mp hr_mem with hA | hB
      · exact Or.inl (hfrom (dvd_mul_of_dvd_right (hT_cyc r hA d hdM hr_fac) _))
      · exact Or.inr ⟨r, hB, hr_fac, hB_cyc r hB d hdM hr_fac⟩
  have htil' : IsTiling ((A \ T) ∪ (t +ᵥ T)) B := by
    rw [isTiling_iff_card_and_cyclotomic_dvd]
    refine ⟨by rw [hcard, h.card_mul_card], fun d hd hd1 ↦ ?_⟩
    have hdM := Nat.dvd_of_mem_divisors hd
    rcases hcases d hdM (lt_of_le_of_ne (Nat.pos_of_mem_divisors hd) hd1.symm) with
      hiff | ⟨_, _, _, hB⟩
    · exact (h.cyclotomic_dvd_or hdM hd1).elim (fun hA ↦ dvd_mul_of_dvd_left (hiff.mpr hA) _)
        (dvd_mul_of_dvd_right · _)
    · exact dvd_mul_of_dvd_right hB _
  refine ⟨hcases, htil', ?_⟩
  ext s; simp only [mem_primePowCyclotomicDivisors_iff]
  refine and_congr_right fun hsM ↦ and_congr_right fun hsP ↦ ?_
  rcases hcases s hsM hsP.one_lt with hiff | ⟨_, _, _, hdvdB⟩
  · exact hiff
  · have hsB := mem_primePowCyclotomicDivisors_iff.mpr ⟨hsM, hsP, hdvdB⟩
    exact ⟨fun h1 ↦ absurd (mem_primePowCyclotomicDivisors_iff.mpr ⟨hsM, hsP, h1⟩)
        (Finset.disjoint_right.mp htil'.disjoint_primePowCyclotomicDivisors hsB),
      fun h1 ↦ absurd (mem_primePowCyclotomicDivisors_iff.mpr ⟨hsM, hsP, h1⟩)
        (Finset.disjoint_right.mp h.disjoint_primePowCyclotomicDivisors hsB)⟩

/-- **General depth-$\gamma$ Cofiber-Shifting Lemma**: shifting a $(P_A, \gamma)$-cofiber $T$
by $t$ with $M / p^\gamma \mid \mathrm{val}(t)$ and $(t +ᵥ T) \cap A = \emptyset$ preserves
$T_2$-equivalence (`IsT2Equivalent A ((A \ T) ∪ (t +ᵥ T)) B`). -/
theorem IsTiling.cofiber_shift [NeZero M] {A B T : Finset (ZMod M)} (h : IsTiling A B)
    {p γ : ℕ} (hp : p ∈ M.primeFactors) (hγ1 : 1 ≤ γ) (hγn : γ ≤ M.factorization p)
    {P_A P_B : Finset ℕ} (hP_union : P_A ∪ P_B = Finset.Icc 1 γ)
    (hB_cyc : ∀ r ∈ P_B, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly B)
    (hTA : T ⊆ A) (hT_cyc : ∀ r ∈ P_A, ∀ d, d ∣ M →
      d.factorization p = M.factorization p + 1 - r → Polynomial.cyclotomic d ℤ ∣ setMaskPoly T)
    {t : ZMod M} (ht_dvd : M / p ^ γ ∣ t.val) (hdisj : Disjoint (t +ᵥ T) A) :
    IsT2Equivalent A ((A \ T) ∪ (t +ᵥ T)) B := by
  obtain ⟨hcases, htil', hS_eq⟩ :=
    cofiber_shift_core h hp hγ1 hγn hP_union hB_cyc hTA hT_cyc ht_dvd hdisj
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hprod_equiv : ∀ S : Finset ℕ, S ⊆ primePowCyclotomicDivisors A →
      (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
      (Polynomial.cyclotomic (∏ s ∈ S, s) ℤ ∣ setMaskPoly ((A \ T) ∪ (t +ᵥ T)) ↔
        Polynomial.cyclotomic (∏ s ∈ S, s) ℤ ∣ setMaskPoly A) := by
    intro S hSA hcop ⟨s₀, hs₀⟩
    have hS_ne0 : ∀ s ∈ S, s ≠ 0 := fun s hs ↦
      (mem_primePowCyclotomicDivisors_iff.mp (hSA hs)).2.1.ne_zero
    have hdM : (∏ s ∈ S, s) ∣ M := prod_dvd_of_pairwise_coprime hcop fun s hs ↦
      (mem_primePowCyclotomicDivisors_iff.mp (hSA hs)).1
    have hd1 : 1 < ∏ s ∈ S, s := by
      rw [← Finset.mul_prod_erase S (fun s ↦ s) hs₀]
      exact lt_of_lt_of_le (mem_primePowCyclotomicDivisors_iff.mp (hSA hs₀)).2.1.one_lt
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun s hs ↦ hS_ne0 s (Finset.mem_of_mem_erase hs))))
    rcases hcases (∏ s ∈ S, s) hdM hd1 with hiff | ⟨r, hrB, hr_eq, _⟩
    · exact hiff
    · exfalso
      have hfac_pos : 0 < (∏ s ∈ S, s).factorization p := by
        have := (Finset.mem_Icc.mp (hP_union ▸ Finset.mem_union_right _ hrB)).2; lia
      rw [Nat.factorization_prod_apply hS_ne0] at hfac_pos
      obtain ⟨s₁, hs₁, hs₁_pos⟩ : ∃ s₁ ∈ S, 0 < s₁.factorization p := by
        by_contra hnone; push Not at hnone
        have := Finset.sum_eq_zero fun s hs ↦ Nat.eq_zero_of_le_zero (hnone s hs); lia
      obtain ⟨q, k, hq, hk, rfl⟩ :=
        (isPrimePow_nat_iff s₁).mp (mem_primePowCyclotomicDivisors_iff.mp (hSA hs₁)).2.1
      have hqp : q = p := (hq.dvd_iff_eq hp_prime.ne_one).mp (hp_prime.dvd_of_dvd_pow
        ((hp_prime.dvd_iff_one_le_factorization (hS_ne0 _ hs₁)).mpr hs₁_pos))
      rw [hqp] at hs₁ hq
      have hprod_fac : (∏ s ∈ S, s).factorization p = k := by
        rw [Nat.factorization_prod_apply hS_ne0, Finset.sum_eq_single (p ^ k)]
        · rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
        · exact fun s hs hne ↦ Nat.factorization_eq_zero_of_not_dvd fun hp_s ↦
            hp_prime.not_dvd_one
              ((hcop hs₁ hs hne.symm) ▸ Nat.dvd_gcd (dvd_pow_self p (by lia)) hp_s)
        · exact fun hnot ↦ absurd hs₁ hnot
      have hs1_M := (mem_primePowCyclotomicDivisors_iff.mp (hSA hs₁)).1
      exact Finset.disjoint_left.mp h.disjoint_primePowCyclotomicDivisors (hSA hs₁)
        (mem_primePowCyclotomicDivisors_iff.mpr ⟨hs1_M, hp_prime.isPrimePow.pow (by lia),
          hB_cyc r hrB (p ^ k) hs1_M (by rw [hp_prime.factorization_pow, Finsupp.single_eq_same,
            ← hprod_fac, hr_eq])⟩)
  refine ⟨h, htil', ?_⟩; rw [satisfiesT2_iff, satisfiesT2_iff, hS_eq]
  exact ⟨fun hT2 S hS hcop hne ↦ (hprod_equiv S hS hcop hne).mpr (hT2 S hS hcop hne),
    fun hT2' S hS hcop hne ↦ (hprod_equiv S hS hcop hne).mp (hT2' S hS hcop hne)⟩

/-- Invariance of `primePowCyclotomicDivisors` under cofiber shifting. -/
theorem IsTiling.primePowCyclotomicDivisors_cofiber_shift [NeZero M] {A B T : Finset (ZMod M)}
    (h : IsTiling A B) {p γ : ℕ} (hp : p ∈ M.primeFactors) (hγ1 : 1 ≤ γ)
    (hγn : γ ≤ M.factorization p) {P_A P_B : Finset ℕ} (hP_union : P_A ∪ P_B = Finset.Icc 1 γ)
    (hB_cyc : ∀ r ∈ P_B, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly B)
    (hTA : T ⊆ A) (hT_cyc : ∀ r ∈ P_A, ∀ d, d ∣ M →
      d.factorization p = M.factorization p + 1 - r → Polynomial.cyclotomic d ℤ ∣ setMaskPoly T)
    {t : ZMod M} (ht_dvd : M / p ^ γ ∣ t.val) (hdisj : Disjoint (t +ᵥ T) A) :
    primePowCyclotomicDivisors ((A \ T) ∪ (t +ᵥ T)) = primePowCyclotomicDivisors A :=
  (cofiber_shift_core h hp hγ1 hγn hP_union hB_cyc hTA hT_cyc ht_dvd hdisj).2.2

/-- Cofiber shifting with automatic disjointness when $T \subseteq A \cap \Lambda(a_0,
M / p^{\gamma - 1})$, $\gamma \in P_B$, and $\gcd(\mathrm{val}(t), M) = M / p^\gamma$. -/
theorem IsTiling.cofiber_shift_of_gcd_eq [NeZero M] {A B T : Finset (ZMod M)} (h : IsTiling A B)
    {p γ : ℕ} (hp : p ∈ M.primeFactors) (hγ1 : 1 ≤ γ) (hγn : γ ≤ M.factorization p)
    {P_A P_B : Finset ℕ} (hP_union : P_A ∪ P_B = Finset.Icc 1 γ) (hγB : γ ∈ P_B)
    (hB_cyc : ∀ r ∈ P_B, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly B)
    (hTA : T ⊆ A) {a₀ : ZMod M} (ha₀T : a₀ ∈ T) (hT_grid : T ⊆ grid a₀ (M / p ^ (γ - 1)))
    (hT_cyc : ∀ r ∈ P_A, ∀ d, d ∣ M → d.factorization p = M.factorization p + 1 - r →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly T)
    {t : ZMod M} (ht_gcd : Nat.gcd t.val M = M / p ^ γ) :
    Disjoint (t +ᵥ T) A ∧ IsT2Equivalent A ((A \ T) ∪ (t +ᵥ T)) B := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have ht_dvd : M / p ^ γ ∣ t.val := ht_gcd ▸ Nat.gcd_dvd_left _ _
  have hB_mem := divSet_mem_of_forall_cyclotomic_dvd hp hγ1 hγn h.nonempty_right (hB_cyc γ hγB)
  rcases div_pow_props hp_prime hγn with ⟨hpγ_M, hDγ_M, hDγ_pos, _⟩
  rcases div_pow_props hp_prime (by lia : γ - 1 ≤ M.factorization p) with ⟨hpγ1_M, hDγ1_M, _, _⟩
  have hDγ_mul_p : (M / p ^ γ) * p = M / p ^ (γ - 1) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos (γ - 1)) (by
      rw [mul_assoc, mul_comm p, ← pow_succ, Nat.sub_add_cancel hγ1,
        Nat.div_mul_cancel hpγ_M, Nat.div_mul_cancel hpγ1_M])
  have hdisj : Disjoint (t +ᵥ T) A := Finset.disjoint_left.mpr fun z' hz'T hz'A ↦ by
    rcases Finset.mem_vadd_finset.mp hz'T with ⟨z, hzT, rfl⟩
    have hza : M / p ^ (γ - 1) ∣ (z - a₀).val := ((gcd_val_sub_comm dvd_rfl a₀ z) ▸
      Nat.dvd_gcd ((mem_grid_iff_dvd_val_sub hDγ1_M).mp (hT_grid hzT)) hDγ1_M).trans
      (Nat.gcd_dvd_left _ _)
    have hdiv_g : M / p ^ γ ∣ Nat.gcd (t + z - a₀).val M :=
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp (by
        rw [natCast_val_eq_castHom hDγ_M, show t + z - a₀ = t + (z - a₀) by ring, map_add,
          ← natCast_val_eq_castHom hDγ_M, (ZMod.natCast_eq_zero_iff t.val _).mpr ht_dvd, zero_add,
          ← natCast_val_eq_castHom hDγ_M, ZMod.natCast_eq_zero_iff]
        exact dvd_trans ⟨p, hDγ_mul_p.symm⟩ hza)) hDγ_M
    have hndiv : ¬ M / p ^ (γ - 1) ∣ Nat.gcd (t + z - a₀).val M := fun hdvd ↦ by
      have hs : ((t + z - a₀).val : ZMod (M / p ^ (γ - 1))) =
          (t.val : ZMod (M / p ^ (γ - 1))) + ((z - a₀).val : ZMod (M / p ^ (γ - 1))) := by
        rw [natCast_val_eq_castHom hDγ1_M, natCast_val_eq_castHom hDγ1_M,
          natCast_val_eq_castHom hDγ1_M, show t + z - a₀ = t + (z - a₀) by ring, map_add]
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hdvd.trans (Nat.gcd_dvd_left _ _)),
        (ZMod.natCast_eq_zero_iff _ _).mpr hza, add_zero] at hs
      exact (hDγ_mul_p ▸ lt_mul_of_one_lt_right hDγ_pos hp_prime.one_lt).not_ge (Nat.le_of_dvd
        hDγ_pos (ht_gcd ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hs.symm) hDγ1_M))
    have hgcd_eq : Nat.gcd (t + z - a₀).val M = M / p ^ γ := by
      simpa [Nat.sub_add_cancel hγ1] using eq_div_pow_succ_of_dvd_of_not_dvd hp_prime
        (by rwa [Nat.sub_add_cancel hγ1]) (by rwa [Nat.sub_add_cancel hγ1])
        (Nat.gcd_dvd_right _ _) hndiv
    have hmem := Finset.mem_inter.mpr ⟨mem_divSet_iff.mpr ⟨t + z, hz'A, a₀, hTA ha₀T, hgcd_eq⟩,
      hB_mem⟩
    rw [h.divSet_inter_eq_singleton, Finset.mem_singleton] at hmem
    exact (Nat.div_lt_self (NeZero.pos M) (one_lt_pow₀ hp_prime.one_lt (by lia))).ne hmem
  exact ⟨hdisj, h.cofiber_shift hp hγ1 hγn hP_union hB_cyc hTA hT_cyc ht_dvd hdisj⟩

/-- **$(1, 2)$-Fiber Shifting Lemma (`IsTiling.fiber_shift_one_two`)**: shifting $F = a + F_p
\subseteq A$ to $x + F_p$ when `topFiberDist p a x = M / p ^ 2` and $B$ is $(M / p)$-fibered
of multiplicity $1$ produces a disjoint fiber and $T_2$-equivalent tiling. -/
theorem IsTiling.fiber_shift_one_two [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {p : ℕ} (hp : p ∈ M.primeFactors) (hp2 : 2 ≤ M.factorization p)
    (hB : IsNFiberedWithMult (M / p) p 1 B) {a x : ZMod M}
    (hFA : a +ᵥ stdFiber p ⊆ A) (hdist : topFiberDist p a x = M / p ^ 2) :
    let A' := (A \ (a +ᵥ stdFiber p)) ∪ (x +ᵥ stdFiber p)
    Disjoint (x +ᵥ stdFiber p) A ∧ IsTiling A' B ∧ IsT2Equivalent A A' B := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp; have hpM := Nat.dvd_of_mem_primeFactors hp
  set F := a +ᵥ stdFiber (M := M) p
  have haF : a ∈ F :=
    Finset.mem_vadd_finset.mpr ⟨0, mem_stdFiber_iff.mpr ⟨0, hp_prime.pos, by simp⟩, by simp⟩
  have hB1 : IsNFiberedWithMult (M / p ^ 1) p 1 B := by simpa [pow_one] using hB
  rcases h.cofiber_shift_of_gcd_eq (P_A := {1}) (P_B := {2}) hp (by decide) hp2 (by decide)
      (by decide) (fun r hr d hdM hfac ↦ by
        rw [Finset.mem_singleton.mp hr] at hfac
        exact hB1.cyclotomic_dvd_of_div_pow_factorization_eq hp_prime (by lia) hdM (by lia))
      hFA haF (by rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, ← vadd_stdFiber_eq_grid hp_prime hpM])
      (fun r hr d hdM hfac ↦ by
        rw [Finset.mem_singleton.mp hr] at hfac
        exact (isNFiber_self_one_iff_exists_vadd_stdFiber.mpr ⟨a, rfl⟩)
          |>.cyclotomic_dvd_of_factorization_eq dvd_rfl hp_prime hpM hdM (by lia))
      (t := x - a) (by
        rw [gcd_val_sub_comm dvd_rfl x a]
        exact gcd_val_sub_eq_of_topFiberDist_eq hp_prime (div_pow_props hp_prime hp2).1 hdist haF)
    with ⟨hdisj, heqv⟩
  have htF : (x - a) +ᵥ F = x +ᵥ stdFiber (M := M) p := by simp [F, vadd_vadd]
  rw [htF] at hdisj heqv; exact ⟨hdisj, heqv.2.1, heqv⟩

end CofiberShift

end ZMod
