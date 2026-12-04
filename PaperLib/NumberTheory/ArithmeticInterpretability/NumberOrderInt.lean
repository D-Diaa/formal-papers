/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ArithmeticInterpretability.InjectiveInterpretation
public import PaperLib.NumberTheory.ArithmeticInterpretability.SUnitFiniteness

/-!
# Parameter-Free Arithmetic Interpretability in Orders of Number Fields

Using the unconditional double-divisor finiteness theorem `finite_add_one_and_add_two_dvd` from
`SUnitFiniteness.lean`, this module proves that for any commutative ring `R` admitting an injective
ring homomorphism `ι : R →+* 𝓞 K` into the ring of integers of a number field `K`, the ring of
integers `ℤ` is injectively `∅`-interpretable (and in particular interpretable with parameters) in
`R` in `FirstOrder.Language.ring`.

## Proof summary

For `M₁, M₂, a ∈ R`, consider the definable subset
`T(M₁, M₂, a) = {x ∈ R | (1 + x) ∣ M₁ ∧ (1 + 2 * x) ∣ M₁ ∧ (x + a) ∣ M₂}`.
- Whenever `M₁ ≠ 0`, `T(M₁, M₂, a)` is finite (via `finite_add_one_and_add_two_dvd`) and omits `-1`
  (since `1 + (-1) = 0 ∤ M₁`). If in addition `0 ∈ T` and some `m ∈ T` satisfies
  `∀ x ∈ T, x ≠ m → x + 1 ∈ T`, then `T` must be an exact initial segment `{0, 1, ..., n}` of `ℕ`.
- Conversely, for any `n : ℕ`, taking `M₁ = ∏_{k=0}^n (1 + k)(1 + 2k)` and
  `M₂ = ∏_{k=0}^n (a + k)` with a sufficiently large `a : ℕ` excludes every non-segment element
  `x ∈ S(M₁) \ {0, ..., n}` because `(x + a) ∣ (M₂ - ∏_{k=0}^n (k - x))` would force
  `|N_{K/ℚ}(ι(x + a))| ≤ |N_{K/ℚ}(ι(∏_{k=0}^n (k - x)))|`, which fails for large `a`.
- Hence `ℕ` and `ℤ = ℕ - ℕ` are parameter-free definable in `(Language.ring, R)`.
-/

public section
noncomputable section

open FirstOrder FirstOrder.Language FirstOrder.Ring
open Finset NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped NumberField

namespace NumberField

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### Pure algebra and norm lemmas -/

/-- Any finite subset `T` of a characteristic-zero ring containing `0`, omitting `-1`, and closed
under `+ 1` except at a single endpoint `m ∈ T` is an exact initial segment `{0, 1, ..., n}`. -/
private lemma eq_nat_initial_segment_of_finite {R : Type*} [Ring R] [CharZero R]
    {T : Set R} (hT_fin : T.Finite) (h0 : (0 : R) ∈ T) (hneg1 : (-1 : R) ∉ T)
    {m : R} (hmT : m ∈ T) (hstep : ∀ x ∈ T, x ≠ m → x + 1 ∈ T) :
    ∃ n : ℕ, m = (n : R) ∧ T = {x : R | ∃ k ≤ n, x = (k : R)} := by
  have hm_nat : ∃ n : ℕ, m = (n : R) := by
    by_contra h
    push Not at h
    have hnat_mem : ∀ k : ℕ, (k : R) ∈ T := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih =>
          rw [Nat.cast_succ]
          exact hstep (k : R) ih (Ne.symm (h k))
    have hinf : (Set.range (fun k : ℕ ↦ (k : R))).Infinite :=
      Set.infinite_range_of_injective Nat.cast_injective
    exact hinf (hT_fin.subset (by rintro _ ⟨k, rfl⟩; exact hnat_mem k))
  obtain ⟨n, rfl⟩ := hm_nat
  refine ⟨n, rfl, Set.ext fun x ↦ ⟨fun hxT ↦ ?_, ?_⟩⟩
  · have hex_j : ∃ j : ℕ, x + (j : R) = (n : R) := by
      by_contra h
      push Not at h
      have hshift_mem : ∀ j : ℕ, x + (j : R) ∈ T := by
        intro j
        induction j with
        | zero => simpa using hxT
        | succ j ih =>
            rw [Nat.cast_succ, ← add_assoc]
            exact hstep (x + (j : R)) ih (h j)
      have hinj : Function.Injective (fun j : ℕ ↦ x + (j : R)) := fun a b hab ↦
        Nat.cast_injective (add_left_cancel hab)
      exact (Set.infinite_range_of_injective hinj)
        (hT_fin.subset (by rintro _ ⟨j, rfl⟩; exact hshift_mem j))
    obtain ⟨j, hj⟩ := hex_j
    by_cases hjn : j ≤ n
    · refine ⟨n - j, Nat.sub_le n j, ?_⟩
      have hcast : ((n - j : ℕ) : R) + (j : R) = (n : R) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hjn]
      exact add_right_cancel (hj.trans hcast.symm)
    · have hnj : n < j := Nat.lt_of_not_ge hjn
      let d : ℕ := j - n - 1
      have hd_eq : d + 1 + n = j := by omega
      have hmem_d : ∀ t : ℕ, t ≤ d → x + (t : R) ∈ T := by
        intro t ht
        induction t with
        | zero => simpa using hxT
        | succ t ih =>
            have ht_lt_j : t < j := by omega
            have hne : x + (t : R) ≠ (n : R) := by
              intro heq
              have htj : (t : R) = (j : R) := add_left_cancel (heq.trans hj.symm)
              exact ht_lt_j.ne (Nat.cast_injective htj)
            rw [Nat.cast_succ, ← add_assoc]
            exact hstep (x + (t : R)) (ih (Nat.le_of_succ_le ht)) hne
      have hxd_mem : x + (d : R) ∈ T := hmem_d d le_rfl
      have hxd_eq : x + (d : R) = (-1 : R) := by
        have hcast : (d : R) + 1 + (n : R) = (j : R) := by
          exact_mod_cast hd_eq
        have hsum : (x + (d : R)) + (1 + (n : R)) = (-1 : R) + (1 + (n : R)) := by
          calc
            (x + (d : R)) + (1 + (n : R)) = x + ((d : R) + 1 + (n : R)) := by abel
            _ = x + (j : R) := by rw [hcast]
            _ = (n : R) := hj
            _ = (-1 : R) + (1 + (n : R)) := by abel
        exact add_right_cancel hsum
      rw [hxd_eq] at hxd_mem
      exact False.elim (hneg1 hxd_mem)
  · rintro ⟨k, hk, rfl⟩
    induction k with
    | zero => simpa using h0
    | succ k ih =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        have hne : (k : R) ≠ (n : R) := fun h ↦ hklt.ne (Nat.cast_injective h)
        rw [Nat.cast_succ]
        exact hstep (k : R) (ih hklt.le) hne

/-- Polynomial remainder identity for shifted consecutive products:
`(x + a) ∣ (∏_{k < n} (a + k) - ∏_{k < n} (k - x))`. -/
private lemma dvd_prod_add_sub_prod_sub {R : Type*} [CommRing R] (x a : R) :
    ∀ n : ℕ, (x + a) ∣
      ((∏ k ∈ Finset.range n, (a + (k : R))) - ∏ k ∈ Finset.range n, ((k : R) - x))
  | 0 => by simp
  | n + 1 => by
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have ih := dvd_prod_add_sub_prod_sub x a n
      have hdecomp :
          (∏ k ∈ Finset.range n, (a + (k : R))) * (a + (n : R)) -
            (∏ k ∈ Finset.range n, ((k : R) - x)) * ((n : R) - x) =
          ((∏ k ∈ Finset.range n, (a + (k : R))) -
            ∏ k ∈ Finset.range n, ((k : R) - x)) * ((n : R) - x) +
          (∏ k ∈ Finset.range n, (a + (k : R))) * (x + a) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)

/-- A nonzero algebraic integer has rational field norm at least `1` in absolute value. -/
private lemma one_le_abs_norm_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    {q : 𝓞 K} (hq : q ≠ 0) :
    (1 : ℝ) ≤ (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K q)| : ℝ) := by
  classical
  have hqK : algebraMap (𝓞 K) K q ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr hq
  have hprod := finprod_normalizedAbsValue_inl hqK
  have hle1 : ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      normalizedAbsValue (Sum.inl v) (algebraMap (𝓞 K) K q) ≤ 1 := by
    have hfin := hasFiniteMulSupport_adicAbv hqK
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset) _ (fun v hv ↦
      Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (by
        simpa only [Function.mem_mulSupport, normalizedAbsValue_inl] using hv)))]
    refine Finset.induction_on hfin.toFinset (by simp) fun a s ha ih ↦ ?_
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ normalizedAbsValue (Sum.inl a) (algebraMap (𝓞 K) K q) :=
      normalizedAbsValue_nonneg _ _
    have ha1 : normalizedAbsValue (Sum.inl a) (algebraMap (𝓞 K) K q) ≤ 1 :=
      normalizedAbsValue_inl_algebraMap_le_one a q
    have hs0 : 0 ≤ ∏ v ∈ s, normalizedAbsValue (Sum.inl v) (algebraMap (𝓞 K) K q) :=
      Finset.prod_nonneg fun v _ ↦ normalizedAbsValue_nonneg _ _
    nlinarith
  rw [hprod] at hle1
  have hnorm_pos : (0 : ℝ) < (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K q)| : ℝ) := by
    have h0 : Algebra.norm ℚ (algebraMap (𝓞 K) K q) ≠ 0 := by
      simpa [Algebra.norm_eq_zero_iff] using hqK
    exact_mod_cast abs_pos.mpr h0
  have hinv : ((|(Algebra.norm ℚ) (algebraMap (𝓞 K) K q)| : ℝ))⁻¹ ≤ 1 := by
    simpa only [Rat.cast_inv, Rat.cast_abs] using hle1
  exact (inv_le_one₀ hnorm_pos).mp hinv

/-- Divisibility `y ∣ c` in `𝓞 K` with `c ≠ 0` implies `|N_{K/ℚ}(y)| ≤ |N_{K/ℚ}(c)|`. -/
private lemma abs_norm_le_of_dvd_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    {y c : 𝓞 K} (hc : c ≠ 0) (hdvd : y ∣ c) :
    (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K y)| : ℝ) ≤
      (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K c)| : ℝ) := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hq; exact hc hq
  have h1 := one_le_abs_norm_ringOfIntegers hq0
  have hmul : (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K c)| : ℝ) =
      (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K y)| : ℝ) *
        (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K q)| : ℝ) := by
    rw [hq, map_mul, map_mul, Rat.cast_mul, abs_mul]
  have hy_nn : (0 : ℝ) ≤ (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K y)| : ℝ) := by
    exact_mod_cast abs_nonneg _
  rw [hmul]
  nlinarith

/-- For any subring `R` embedding into `𝓞 K` and any `n : ℕ`, there exist `M₁, M₂, a ∈ R` with
`M₁ ≠ 0` such that `T(M₁, M₂, a) = {(k : R) | k ≤ n}`. -/
private lemma exists_params_eq_initial_segment {R K : Type*} [CommRing R] [Field K]
    [NumberField K] (ι : R →+* 𝓞 K) (hι : Function.Injective ι) (n : ℕ) :
    ∃ M₁ M₂ a : R, M₁ ≠ 0 ∧
      {x : R | (1 + x) ∣ M₁ ∧ (1 + 2 * x) ∣ M₁ ∧ (x + a) ∣ M₂} =
        {x : R | ∃ k ≤ n, x = (k : R)} := by
  classical
  have hchar0 : CharZero R :=
    ⟨fun a b h ↦ Nat.cast_injective (R := 𝓞 K) (by simpa only [map_natCast] using congrArg ι h)⟩
  let M₁ : R := ∏ k ∈ Finset.range (n + 1), (((1 + k) * (1 + 2 * k) : ℕ) : R)
  have hM₁_ne : M₁ ≠ 0 := by
    have hnat : (∏ k ∈ Finset.range (n + 1), ((1 + k) * (1 + 2 * k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ by positivity
    have hcast : M₁ = ((∏ k ∈ Finset.range (n + 1), ((1 + k) * (1 + 2 * k)) : ℕ) : R) := by
      simp only [M₁, Nat.cast_prod]
    rw [hcast]
    exact Nat.cast_ne_zero.mpr hnat
  have hιM₁_ne : ι M₁ ≠ 0 := by
    intro h0; exact hM₁_ne (hι (h0.trans (map_zero ι).symm))
  have hS_fin : {x : R | (1 + x) ∣ M₁ ∧ (1 + 2 * x) ∣ M₁}.Finite := by
    refine ((finite_add_one_and_add_two_dvd hιM₁_ne).preimage hι.injOn).subset ?_
    rintro x ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
    exact ⟨⟨ι q₁, by simpa only [map_mul, map_add, map_one] using congrArg ι hq₁⟩,
      ⟨ι q₂, by simpa only [map_mul, map_add, map_one, map_ofNat] using congrArg ι hq₂⟩⟩
  let Bad : Finset R :=
    hS_fin.toFinset \ (Finset.range (n + 1)).image (Nat.cast (R := R))
  let C : R → R := fun x ↦ ∏ k ∈ Finset.range (n + 1), ((k : R) - x)
  have hC_ne : ∀ x ∈ Bad, ι (C x) ≠ 0 := by
    intro x hx
    have hnot_img : x ∉ (Finset.range (n + 1)).image (Nat.cast (R := R)) :=
      (Finset.mem_sdiff.mp hx).2
    have hbad : ∀ k ∈ Finset.range (n + 1), x ≠ (k : R) := fun k hk heq ↦
      hnot_img (Finset.mem_image.mpr ⟨k, hk, heq.symm⟩)
    have hprod_ne : ∏ k ∈ Finset.range (n + 1), ((k : 𝓞 K) - ι x) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦ hbad k hk ?_
      have heq : ι x = ι (k : R) := by rw [map_natCast]; exact (sub_eq_zero.mp h0).symm
      exact hι heq
    simpa only [C, map_prod, map_sub, map_natCast] using hprod_ne
  let bound : ℝ :=
    (∑ x ∈ Bad, ∑ w : InfinitePlace K, ‖w.embedding (algebraMap (𝓞 K) K (ι x))‖) +
      (∑ x ∈ Bad, (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (C x)))| : ℝ)) + 2
  obtain ⟨aNat, haNat⟩ := exists_nat_gt bound
  let a : R := (aNat : R)
  let M₂ : R := ∏ k ∈ Finset.range (n + 1), (a + (k : R))
  refine ⟨M₁, M₂, a, hM₁_ne, Set.ext fun x ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, ?_⟩⟩
  · by_contra hx_not
    have hx_bad : x ∈ Bad := by
      refine Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨h1, h2⟩, fun himg ↦ ?_⟩
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp himg
      exact hx_not ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), heq.symm⟩
    -- From `(x + a) ∣ M₂` and `(x + a) ∣ (M₂ - C x)`, deduce `(x + a) ∣ C x`.
    have hdvd_C : (x + a) ∣ C x := by
      have hrem := dvd_prod_add_sub_prod_sub x a (n + 1)
      have hsub : C x = M₂ - (M₂ - C x) := by ring
      rw [hsub]
      exact dvd_sub h3 hrem
    have hι_dvd : ι (x + a) ∣ ι (C x) := map_dvd ι hdvd_C
    have hnorm_le := abs_norm_le_of_dvd_ringOfIntegers (hC_ne x hx_bad) hι_dvd
    -- On the other hand, every infinite place factor of `ι (x + a)` exceeds `|N(C x)| + 1`.
    have hterm_gt : ∀ w : InfinitePlace K,
        (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (C x)))| : ℝ) + 1 <
          w (algebraMap (𝓞 K) K (ι (x + a))) := by
      intro w
      rw [← InfinitePlace.norm_embedding_eq, map_add, map_add, map_add,
        show ι a = (aNat : 𝓞 K) from map_natCast ι aNat, map_natCast, map_natCast]
      have hrev : (aNat : ℝ) - ‖w.embedding (algebraMap (𝓞 K) K (ι x))‖ ≤
          ‖w.embedding (algebraMap (𝓞 K) K (ι x)) + (aNat : ℂ)‖ := by
        have htri := norm_sub_norm_le (aNat : ℂ) (-w.embedding (algebraMap (𝓞 K) K (ι x)))
        rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast] at htri
        exact htri
      have hnorm_x_le :
          ‖w.embedding (algebraMap (𝓞 K) K (ι x))‖ ≤
            ∑ x' ∈ Bad, ∑ w' : InfinitePlace K, ‖w'.embedding (algebraMap (𝓞 K) K (ι x'))‖ := by
        calc
          ‖w.embedding (algebraMap (𝓞 K) K (ι x))‖
              ≤ ∑ w' : InfinitePlace K, ‖w'.embedding (algebraMap (𝓞 K) K (ι x))‖ :=
            Finset.single_le_sum
              (f := fun w' : InfinitePlace K ↦ ‖w'.embedding (algebraMap (𝓞 K) K (ι x))‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ w)
          _ ≤ ∑ x' ∈ Bad, ∑ w' : InfinitePlace K, ‖w'.embedding (algebraMap (𝓞 K) K (ι x'))‖ :=
            Finset.single_le_sum
              (f := fun x' : R ↦ ∑ w' : InfinitePlace K,
                ‖w'.embedding (algebraMap (𝓞 K) K (ι x'))‖)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hx_bad
      have hnorm_C_le :
          (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (C x)))| : ℝ) ≤
            ∑ x' ∈ Bad, (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (C x')))| : ℝ) :=
        Finset.single_le_sum
          (f := fun x' : R ↦ (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (C x')))| : ℝ))
          (fun _ _ ↦ by exact_mod_cast abs_nonneg _) hx_bad
      dsimp only [bound] at haNat
      linarith
    have hnorm_gt :
        (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (C x)))| : ℝ) <
          (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (x + a)))| : ℝ) := by
      have hprod_eq :
          ∏ w : InfinitePlace K, w (algebraMap (𝓞 K) K (ι (x + a))) ^ w.mult =
            (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (x + a)))| : ℝ) := by
        simpa only [Rat.cast_abs] using
          InfinitePlace.prod_eq_abs_norm (algebraMap (𝓞 K) K (ι (x + a)))
      rw [← hprod_eq]
      let w₀ : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
      have hC_nn : (0 : ℝ) ≤ (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (C x)))| : ℝ) := by
        exact_mod_cast abs_nonneg _
      have hall_ge1 : ∀ w : InfinitePlace K,
          1 ≤ w (algebraMap (𝓞 K) K (ι (x + a))) ^ w.mult := fun w ↦ by
        have hgt1 : 1 ≤ w (algebraMap (𝓞 K) K (ι (x + a))) := by linarith [hterm_gt w]
        exact one_le_pow₀ hgt1
      have hw₀_gt :
          (|(Algebra.norm ℚ) (algebraMap (𝓞 K) K (ι (C x)))| : ℝ) <
            w₀ (algebraMap (𝓞 K) K (ι (x + a))) ^ w₀.mult := by
        have hgt := hterm_gt w₀
        have hge1 : 1 ≤ w₀ (algebraMap (𝓞 K) K (ι (x + a))) := by linarith
        have hm1 : 1 ≤ w₀.mult := by
          have : (1 : ℝ) ≤ (w₀.mult : ℝ) := w₀.one_le_mult
          exact_mod_cast this
        have hpow : w₀ (algebraMap (𝓞 K) K (ι (x + a))) ≤
            w₀ (algebraMap (𝓞 K) K (ι (x + a))) ^ w₀.mult := by
          simpa using pow_le_pow_right₀ hge1 hm1
        linarith
      have hle_prod :
          w₀ (algebraMap (𝓞 K) K (ι (x + a))) ^ w₀.mult ≤
            ∏ w : InfinitePlace K, w (algebraMap (𝓞 K) K (ι (x + a))) ^ w.mult := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
        have hrest : 1 ≤ ∏ w ∈ Finset.univ.erase w₀,
            w (algebraMap (𝓞 K) K (ι (x + a))) ^ w.mult := by
          refine Finset.induction_on (Finset.univ.erase w₀) (by simp) fun u s hu ih ↦ ?_
          rw [Finset.prod_insert hu]
          nlinarith [hall_ge1 u]
        nlinarith [hall_ge1 w₀]
      linarith
    linarith
  · rintro ⟨k, hk, rfl⟩
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    refine ⟨?_, ?_, ?_⟩
    · have hfac : (((1 + k) * (1 + 2 * k) : ℕ) : R) ∣ M₁ :=
        Finset.dvd_prod_of_mem _ hk_mem
      exact dvd_trans ⟨((1 + 2 * k : ℕ) : R), by push_cast; ring⟩ hfac
    · have hfac : (((1 + k) * (1 + 2 * k) : ℕ) : R) ∣ M₁ :=
        Finset.dvd_prod_of_mem _ hk_mem
      exact dvd_trans ⟨((1 + k : ℕ) : R), by push_cast; ring⟩ hfac
    · have hfac : (a + (k : R)) ∣ M₂ := Finset.dvd_prod_of_mem _ hk_mem
      simpa only [add_comm] using hfac

/-! ### First-order formulas in `Language.ring` defining `ℕ` and `ℤ` -/

/-- Ring-language formula `∃ q, t * q = s` expressing `t ∣ s`. -/
private def dvdRingFormula {α : Type*} (t s : Language.ring.Term α) : Language.ring.Formula α :=
  (Term.equal (t.relabel Sum.inl * Term.var (Sum.inr ())) (s.relabel Sum.inl)).iExs Unit

private lemma realize_dvdRingFormula_iff {R α : Type*} [CommRing R]
    (t s : Language.ring.Term α) (v : α → R) :
    (dvdRingFormula t s).Realize v ↔ t.realize v ∣ s.realize v := by
  simp only [dvdRingFormula, Formula.realize_iExs, Formula.realize_equal,
    FirstOrder.Ring.realize_mul, Term.realize_relabel, Term.realize_var,
    Sum.elim_inr]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q (), ?_⟩
    simpa only [Function.comp_def, Sum.elim_inl] using hq.symm
  · rintro ⟨q, hq⟩
    refine ⟨fun _ ↦ q, ?_⟩
    simpa only [Function.comp_def, Sum.elim_inl] using hq.symm

/-- Membership formula for `T(M₁, M₂, a)`:
`(1 + x) ∣ M₁ ∧ (1 + 2 * x) ∣ M₁ ∧ (x + a) ∣ M₂`. -/
private def tMemFormula {α : Type*} (tx tM₁ tM₂ ta : Language.ring.Term α) :
    Language.ring.Formula α :=
  dvdRingFormula (1 + tx) tM₁ ⊓
    dvdRingFormula (1 + (1 + 1) * tx) tM₁ ⊓
    dvdRingFormula (tx + ta) tM₂

private lemma realize_tMemFormula_iff {R α : Type*} [CommRing R]
    (tx tM₁ tM₂ ta : Language.ring.Term α) (v : α → R) :
    (tMemFormula tx tM₁ tM₂ ta).Realize v ↔
      (1 + tx.realize v) ∣ tM₁.realize v ∧
      (1 + 2 * tx.realize v) ∣ tM₁.realize v ∧
      (tx.realize v + ta.realize v) ∣ tM₂.realize v := by
  simp only [tMemFormula, Formula.realize_inf, realize_dvdRingFormula_iff,
    FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_one]
  rw [show (1 : R) + 1 = 2 by norm_num]
  tauto

/-- Parameter-goodness formula asserting `M₁ ≠ 0`, `0 ∈ T(M₁, M₂, a)`, and existence of an endpoint
`m ∈ T(M₁, M₂, a)` such that `∀ x ∈ T, x ≠ m → x + 1 ∈ T`. -/
private def goodParamsFormula {α : Type*} (tM₁ tM₂ ta : Language.ring.Term α) :
    Language.ring.Formula α :=
  let tM₁' := tM₁.relabel (Sum.inl : α → α ⊕ Unit)
  let tM₂' := tM₂.relabel (Sum.inl : α → α ⊕ Unit)
  let ta' := ta.relabel (Sum.inl : α → α ⊕ Unit)
  let tM₁'' := tM₁.relabel ((Sum.inl ∘ Sum.inl) : α → (α ⊕ Unit) ⊕ Unit)
  let tM₂'' := tM₂.relabel ((Sum.inl ∘ Sum.inl) : α → (α ⊕ Unit) ⊕ Unit)
  let ta'' := ta.relabel ((Sum.inl ∘ Sum.inl) : α → (α ⊕ Unit) ⊕ Unit)
  let tm : Language.ring.Term (α ⊕ Unit) := Term.var (Sum.inr ())
  let tm' : Language.ring.Term ((α ⊕ Unit) ⊕ Unit) := Term.var (Sum.inl (Sum.inr ()))
  let tx : Language.ring.Term ((α ⊕ Unit) ⊕ Unit) := Term.var (Sum.inr ())
  (Term.equal tM₁ 0).not ⊓
    tMemFormula 0 tM₁ tM₂ ta ⊓
    (tMemFormula tm tM₁' tM₂' ta' ⊓
      ((tMemFormula tx tM₁'' tM₂'' ta'').imp
        (((Term.equal tx tm').not).imp
          (tMemFormula (tx + 1) tM₁'' tM₂'' ta''))).iAlls Unit).iExs Unit

private lemma realize_goodParamsFormula_iff {R α : Type*} [CommRing R]
    (tM₁ tM₂ ta : Language.ring.Term α) (v : α → R) :
    (goodParamsFormula tM₁ tM₂ ta).Realize v ↔
      let T : Set R := {x : R | (1 + x) ∣ tM₁.realize v ∧
        (1 + 2 * x) ∣ tM₁.realize v ∧ (x + ta.realize v) ∣ tM₂.realize v}
      tM₁.realize v ≠ 0 ∧ (0 : R) ∈ T ∧ ∃ m ∈ T, ∀ x ∈ T, x ≠ m → x + 1 ∈ T := by
  simp only [goodParamsFormula, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    FirstOrder.Ring.realize_zero, realize_tMemFormula_iff, Formula.realize_iExs,
    Formula.realize_iAlls, Formula.realize_imp, FirstOrder.Ring.realize_add,
    FirstOrder.Ring.realize_one, Term.realize_relabel, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  have hcomp1 (u : Unit → R) (t : Language.ring.Term α) :
      t.realize (Sum.elim v u ∘ Sum.inl) = t.realize v := by
    simp [Function.comp_def]
  have hcomp2 (u w : Unit → R) (t : Language.ring.Term α) :
      t.realize (Sum.elim (Sum.elim v u) w ∘ (Sum.inl ∘ Sum.inl)) = t.realize v := by
    simp [Function.comp_def]
  simp only [hcomp1, hcomp2]
  constructor
  · rintro ⟨⟨hM1, h0⟩, m, hm, hstep⟩
    refine ⟨hM1, h0, m (), hm, fun x hx hne ↦ hstep (fun _ ↦ x) hx hne⟩
  · rintro ⟨hM1, h0, m, hm, hstep⟩
    exact ⟨⟨hM1, h0⟩, fun _ ↦ m, hm, fun x hx hne ↦ hstep (x ()) hx hne⟩

/-- Parameter-free `Language.ring` formula defining `ℕ` inside any subring of `𝓞 K`. -/
private def natMemFormula {α : Type*} (tx : Language.ring.Term α) : Language.ring.Formula α :=
  let tM₁ : Language.ring.Term (α ⊕ Fin 3) := Term.var (Sum.inr 0)
  let tM₂ : Language.ring.Term (α ⊕ Fin 3) := Term.var (Sum.inr 1)
  let ta : Language.ring.Term (α ⊕ Fin 3) := Term.var (Sum.inr 2)
  (goodParamsFormula tM₁ tM₂ ta ⊓ tMemFormula (tx.relabel Sum.inl) tM₁ tM₂ ta).iExs (Fin 3)

private lemma realize_natMemFormula_iff {R K α : Type*} [CommRing R] [Field K] [NumberField K]
    (ι : R →+* 𝓞 K) (hι : Function.Injective ι) (tx : Language.ring.Term α) (v : α → R) :
    (natMemFormula tx).Realize v ↔ ∃ n : ℕ, tx.realize v = (n : R) := by
  have hchar0 : CharZero R :=
    ⟨fun a b h ↦ Nat.cast_injective (R := 𝓞 K) (by simpa only [map_natCast] using congrArg ι h)⟩
  simp only [natMemFormula, Formula.realize_iExs, Formula.realize_inf,
    realize_goodParamsFormula_iff, realize_tMemFormula_iff, Term.realize_relabel,
    Term.realize_var, Sum.elim_inr]
  have htx (p : Fin 3 → R) : tx.realize (Sum.elim v p ∘ Sum.inl) = tx.realize v := by
    simp [Function.comp_def]
  simp only [htx]
  constructor
  · rintro ⟨p, ⟨hp0, h0, m, hm, hstep⟩, hxT⟩
    have hιp0 : ι (p 0) ≠ 0 := fun h ↦ hp0 (hι (h.trans (map_zero ι).symm))
    let T : Set R := {x : R | (1 + x) ∣ p 0 ∧ (1 + 2 * x) ∣ p 0 ∧ (x + p 2) ∣ p 1}
    have hT_fin : T.Finite := by
      refine ((finite_add_one_and_add_two_dvd hιp0).preimage hι.injOn).subset ?_
      rintro x ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, -⟩
      exact ⟨⟨ι q₁, by simpa only [map_mul, map_add, map_one] using congrArg ι hq₁⟩,
        ⟨ι q₂, by simpa only [map_mul, map_add, map_one, map_ofNat] using congrArg ι hq₂⟩⟩
    have hneg1 : (-1 : R) ∉ T := by
      rintro ⟨⟨q, hq⟩, -, -⟩
      rw [add_neg_cancel, zero_mul] at hq
      exact hp0 hq
    obtain ⟨n, -, hTeq⟩ := eq_nat_initial_segment_of_finite hT_fin h0 hneg1 hm hstep
    have hx_mem : tx.realize v ∈ T := hxT
    rw [hTeq] at hx_mem
    obtain ⟨k, -, hk⟩ := hx_mem
    exact ⟨k, hk⟩
  · rintro ⟨n, hn⟩
    obtain ⟨M₁, M₂, a, hM₁, hTeq⟩ := exists_params_eq_initial_segment ι hι n
    refine ⟨![M₁, M₂, a], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hmem_iff (x : R) :
        ((1 + x) ∣ M₁ ∧ (1 + 2 * x) ∣ M₁ ∧ (x + a) ∣ M₂) ↔ ∃ k ≤ n, x = (k : R) := by
      change x ∈ {x : R | (1 + x) ∣ M₁ ∧ (1 + 2 * x) ∣ M₁ ∧ (x + a) ∣ M₂} ↔ _
      rw [hTeq]; rfl
    refine ⟨⟨hM₁, (hmem_iff 0).mpr ⟨0, Nat.zero_le n, by simp⟩,
      (n : R), (hmem_iff (n : R)).mpr ⟨n, le_rfl, rfl⟩, fun x hx hne ↦ ?_⟩, ?_⟩
    · obtain ⟨k, hkn, rfl⟩ := (hmem_iff x).mp hx
      have hklt : k < n := lt_of_le_of_ne hkn fun h ↦ hne (congrArg Nat.cast h)
      exact (hmem_iff _).mpr ⟨k + 1, hklt, by rw [Nat.cast_succ]⟩
    · exact (hmem_iff _).mpr ⟨n, le_rfl, hn⟩

/-- Parameter-free `Language.ring` formula defining `ℤ` inside any subring of `𝓞 K`. -/
private def intInOrderDomainFormula : Language.ring.Formula (Fin 1) :=
  (natMemFormula (Term.var (Sum.inr (0 : Fin 2))) ⊓
    natMemFormula (Term.var (Sum.inr (1 : Fin 2))) ⊓
    Term.equal (Term.var (Sum.inl (0 : Fin 1)) + Term.var (Sum.inr (1 : Fin 2)))
      (Term.var (Sum.inr (0 : Fin 2)))).iExs (Fin 2)

private lemma realize_intInOrderDomainFormula_iff {R K : Type*} [CommRing R] [Field K]
    [NumberField K] (ι : R →+* 𝓞 K) (hι : Function.Injective ι) (v : Fin 1 → R) :
    intInOrderDomainFormula.Realize v ↔ ∃ z : ℤ, v 0 = (z : R) := by
  simp only [intInOrderDomainFormula, Formula.realize_iExs, Formula.realize_inf,
    realize_natMemFormula_iff ι hι, Formula.realize_equal, FirstOrder.Ring.realize_add,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨ab, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, heq⟩
    refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
    rw [ha, hb] at heq
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact eq_sub_of_add_eq heq
  · rintro ⟨z, hz⟩
    refine ⟨![((z.toNat : ℕ) : R), (((-z).toNat : ℕ) : R)],
      ⟨⟨z.toNat, rfl⟩, ⟨(-z).toNat, rfl⟩⟩, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hz]
    have hsplit : z + ((-z).toNat : ℤ) = (z.toNat : ℤ) := by omega
    have hcast := congrArg (Int.cast (R := R)) hsplit
    simpa only [Int.cast_add, Int.cast_natCast] using hcast

/-- Atomic function-graph formulas in `Language.ring[[∅]]` for the ring operations of `ℤ` on a
definable subring of `R`. -/
private noncomputable def intInOrderFunFormula (R : Type*) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[(∅ : Set R)]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
  | _, .add =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (Term.var (Sum.inl (0, 0)) + Term.var (Sum.inl (1, 0))) (Term.var (Sum.inr 0)))
  | _, .mul =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0))) (Term.var (Sum.inr 0)))
  | _, .neg =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (-Term.var (Sum.inl (0, 0))) (Term.var (Sum.inr 0)))
  | _, .zero =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal 0 (Term.var (Sum.inr 0)))
  | _, .one =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal 1 (Term.var (Sum.inr 0)))

/-- **Pillar A (Parameter-free injective interpretability of `ℤ` in every order of a number
field)**: for any commutative ring `R` admitting an injective ring homomorphism `ι : R →+* 𝓞 K`
into the ring of integers of a number field `K`, the ring `ℤ` is injectively `∅`-interpretable in
`R`. -/
theorem injectiveEmptyInterpretable_int_of_injective_ringOfIntegers
    {R K : Type*} [CommRing R] [Field K] [NumberField K]
    (ι : R →+* 𝓞 K) (hι : Function.Injective ι) :
    InjectiveEmptyInterpretable Language.ring ℤ Language.ring R := by
  have hchar0 : CharZero R :=
    ⟨fun a b h ↦ Nat.cast_injective (R := 𝓞 K) (by simpa only [map_natCast] using congrArg ι h)⟩
  let domF : Language.ring[[(∅ : Set R)]].Formula (Fin 1) :=
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula intInOrderDomainFormula
  let eqF : Language.ring[[(∅ : Set R)]].Formula (Fin 1 ⊕ Fin 1) :=
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1))))
  have hdom_iff (v : Fin 1 → R) : domF.Realize v ↔ ∃ z : ℤ, v 0 = (z : R) := by
    rw [LHom.realize_onFormula]
    exact realize_intInOrderDomainFormula_iff ι hι v
  let coord : {v : Fin 1 → R // domF.Realize v} → ℤ :=
    fun x ↦ Classical.choose ((hdom_iff x.1).mp x.2)
  have hcoord_spec (x : {v : Fin 1 → R // domF.Realize v}) : x.1 0 = (coord x : R) :=
    Classical.choose_spec ((hdom_iff x.1).mp x.2)
  have hcoord_inj : Function.Injective coord := by
    intro x y hxy
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0, hcoord_spec x, hcoord_spec y, hxy]
  have hcoord_surj : Function.Surjective coord := by
    intro z
    let v : Fin 1 → R := fun _ ↦ (z : R)
    have hv : domF.Realize v := (hdom_iff v).mpr ⟨z, rfl⟩
    refine ⟨⟨v, hv⟩, Int.cast_injective (α := R) ?_⟩
    exact (hcoord_spec ⟨v, hv⟩).symm
  have heq_iff (x y : {v : Fin 1 → R // domF.Realize v}) :
      eqF.Realize (Sum.elim x.1 y.1) ↔ coord x = coord y := by
    rw [LHom.realize_onFormula, Formula.realize_equal, Term.realize_var, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, hcoord_spec x, hcoord_spec y]
    exact Int.cast_injective.eq_iff
  have hfun_iff {l : ℕ} (f : Language.ring.Functions l)
      (x : Fin l → {v : Fin 1 → R // domF.Realize v})
      (y : {v : Fin 1 → R // domF.Realize v}) :
      (intInOrderFunFormula R f).Realize
        (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y := by
    cases f with
    | add =>
        simp only [intInOrderFunFormula, LHom.realize_onFormula, Formula.realize_equal,
          FirstOrder.Ring.realize_add, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
          CompatibleRing.funMap_add, hcoord_spec, ← Int.cast_add]
        exact Int.cast_injective.eq_iff
    | mul =>
        simp only [intInOrderFunFormula, LHom.realize_onFormula, Formula.realize_equal,
          FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
          CompatibleRing.funMap_mul, hcoord_spec, ← Int.cast_mul]
        exact Int.cast_injective.eq_iff
    | neg =>
        simp only [intInOrderFunFormula, LHom.realize_onFormula, Formula.realize_equal,
          FirstOrder.Ring.realize_neg, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
          CompatibleRing.funMap_neg, hcoord_spec, ← Int.cast_neg]
        exact Int.cast_injective.eq_iff
    | zero =>
        simp only [intInOrderFunFormula, LHom.realize_onFormula, Formula.realize_equal,
          FirstOrder.Ring.realize_zero, Term.realize_var, Sum.elim_inr,
          CompatibleRing.funMap_zero, hcoord_spec]
        rw [← Int.cast_zero]
        exact Int.cast_injective.eq_iff
    | one =>
        simp only [intInOrderFunFormula, LHom.realize_onFormula, Formula.realize_equal,
          FirstOrder.Ring.realize_one, Term.realize_var, Sum.elim_inr,
          CompatibleRing.funMap_one, hcoord_spec]
        rw [← Int.cast_one]
        exact Int.cast_injective.eq_iff
  refine ⟨Interpretation.ofAtomic 1 domF eqF coord hcoord_surj heq_iff
    (intInOrderFunFormula R) hfun_iff (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r), hcoord_inj⟩

/-- Interpretability with parameters of `ℤ` in any commutative ring embedding into `𝓞 K`. -/
theorem interpretable_int_of_injective_ringOfIntegers
    {R K : Type*} [CommRing R] [Field K] [NumberField K]
    (ι : R →+* 𝓞 K) (hι : Function.Injective ι) :
    Interpretable Language.ring ℤ Language.ring R :=
  ⟨∅, (injectiveEmptyInterpretable_int_of_injective_ringOfIntegers ι hι).emptyInterpretable⟩

/-- Interpretability of `ℤ` in any subring (in particular any order) of `𝓞 K`. -/
theorem interpretable_int_of_subring_ringOfIntegers
    {K : Type*} [Field K] [NumberField K] (R : Subring (𝓞 K)) :
    Interpretable Language.ring ℤ Language.ring R :=
  interpretable_int_of_injective_ringOfIntegers R.subtype Subtype.val_injective

end NumberField
