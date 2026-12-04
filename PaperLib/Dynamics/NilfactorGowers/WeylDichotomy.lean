module

public import PaperLib.Dynamics.NilfactorGowers.WeylEquidistribution

/-!
# Progression Smoothness Pullback and 1D Quantitative Weyl Equidistribution

Under standard Lean axioms, progression smoothness pullback
(`AddCircle.smoothnessNorm_progression_pullback`) and the
1D quantitative Weyl polynomial equidistribution dichotomy (`AddCircle.weyl_one_dim_dichotomy`,
Green–Tao Proposition 4.3).

## Main declarations

* `AddCircle.smoothnessNorm_progression_pullback`.
* `AddCircle.weyl_one_dim_dichotomy`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Real

namespace AddCircle

/-! ### Section 5: Progression Smoothness Pullback and 1D Quantitative Weyl Equidistribution -/

private def intIterFwdDiff : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f, n => f n
  | j + 1, f, n => intIterFwdDiff j f (n + 1) - intIterFwdDiff j f n

private lemma intIterFwdDiff_zero_fun (j : ℕ) (n : ℤ) :
    intIterFwdDiff j (fun _ ↦ (0 : ℤ)) n = 0 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp [intIterFwdDiff, ih]

private lemma intIterFwdDiff_add (j : ℕ) (f g : ℤ → ℤ) (n : ℤ) :
    intIterFwdDiff j (fun m ↦ f m + g m) n = intIterFwdDiff j f n + intIterFwdDiff j g n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [intIterFwdDiff, ih]; ring

private lemma intIterFwdDiff_const_mul (j : ℕ) (c : ℤ) (f : ℤ → ℤ) (n : ℤ) :
    intIterFwdDiff j (fun m ↦ c * f m) n = c * intIterFwdDiff j f n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [intIterFwdDiff, ih]; ring

private lemma intIterFwdDiff_sum {ι : Type*} (s : Finset ι) (j : ℕ) (f : ι → ℤ → ℤ) (n : ℤ) :
    intIterFwdDiff j (fun m ↦ ∑ i ∈ s, f i m) n = ∑ i ∈ s, intIterFwdDiff j (f i) n := by
  classical
  induction s using Finset.induction with
  | empty => simp [intIterFwdDiff_zero_fun]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intIterFwdDiff_add, ih]

private lemma norm_zsmul_le_natAbs (z : ℤ) (x : AddCircle (1 : ℝ)) :
    ‖z • x‖ ≤ (z.natAbs : ℝ) * ‖x‖ := by
  cases z with
  | ofNat n => simpa using (norm_nsmul_le : ‖n • x‖ ≤ (n : ℝ) * ‖x‖)
  | negSucc n =>
    rw [negSucc_zsmul, norm_neg]
    simpa using (norm_nsmul_le : ‖(n + 1) • x‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖x‖)

private lemma iterFwdDiff_int_smul (j : ℕ) (f : ℤ → ℤ) (x : AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff j (fun m ↦ f m • x) n = intIterFwdDiff j f n • x := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [iterFwdDiff_succ, intIterFwdDiff, ih, sub_smul]

private lemma intIterFwdDiff_succ_eq (k : ℕ) (f : ℤ → ℤ) (m : ℤ) :
    intIterFwdDiff (k + 1) f m = intIterFwdDiff k (fun x ↦ f (x + 1) - f x) m := by
  induction k generalizing f m with
  | zero => rfl
  | succ k ihk => rw [intIterFwdDiff, ihk, ihk]; rfl

private lemma natAbs_intIterFwdDiff_le (j : ℕ) (f : ℤ → ℤ) (n : ℤ) (B : ℕ)
    (hf : ∀ k ≤ j, (f (n + (k : ℤ))).natAbs ≤ B) :
    (intIterFwdDiff j f n).natAbs ≤ 2 ^ j * B := by
  induction j generalizing n with
  | zero => simpa [intIterFwdDiff] using hf 0 le_rfl
  | succ j ih =>
    have h1 : (intIterFwdDiff j f (n + 1)).natAbs ≤ 2 ^ j * B :=
      ih (n + 1) fun k hk ↦ by
        rw [show n + 1 + (k : ℤ) = n + ((k + 1 : ℕ) : ℤ) by push_cast; ring]
        exact hf (k + 1) (by omega)
    have h2 : (intIterFwdDiff j f n).natAbs ≤ 2 ^ j * B :=
      ih n fun k hk ↦ hf k (by omega)
    have hsub := Int.natAbs_sub_le (intIterFwdDiff j f (n + 1)) (intIterFwdDiff j f n)
    rw [intIterFwdDiff, pow_succ', mul_assoc, two_mul]; omega

private lemma intIterFwdDiff_choose_mul (P : ℕ) :
    ∀ j l : ℕ, ∀ n : ℤ,
      (l < j → intIterFwdDiff j (fun m : ℤ ↦ Ring.choose (m * (P : ℤ)) l) n = 0) ∧
      (l = j → intIterFwdDiff j (fun m : ℤ ↦ Ring.choose (m * (P : ℤ)) l) n = (P : ℤ) ^ j)
  | 0, l, n => ⟨fun h ↦ by omega, fun h ↦ by subst h; simp [intIterFwdDiff]⟩
  | j + 1, 0, n => ⟨fun _ ↦ by
      have h0 : (fun m : ℤ ↦ Ring.choose ((m + 1) * (P : ℤ)) 0 - Ring.choose (m * (P : ℤ)) 0) =
          fun _ ↦ (0 : ℤ) := funext fun m ↦ by simp
      rw [intIterFwdDiff_succ_eq, h0, intIterFwdDiff_zero_fun], fun h ↦ by omega⟩
  | j + 1, l + 1, n => by
    have hdiff : (fun m : ℤ ↦ Ring.choose ((m + 1) * (P : ℤ)) (l + 1) -
        Ring.choose (m * (P : ℤ)) (l + 1)) =
        fun m : ℤ ↦ ∑ r ∈ Finset.range (l + 1),
          Ring.choose (P : ℤ) (l + 1 - r) * Ring.choose (m * (P : ℤ)) r := by
      funext m
      rw [add_mul, one_mul, Ring.add_choose_eq (l + 1) (Commute.all (m * (P : ℤ)) (P : ℤ)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ Ring.choose (m * (P : ℤ)) a * Ring.choose (P : ℤ) b),
        Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [intIterFwdDiff_succ_eq, hdiff, intIterFwdDiff_sum]
    simp_rw [intIterFwdDiff_const_mul]
    refine ⟨fun hlt ↦ Finset.sum_eq_zero fun r hr ↦ ?_, fun heq ↦ ?_⟩
    · rw [(intIterFwdDiff_choose_mul P j r n).1 (by have := Finset.mem_range.mp hr; omega),
        mul_zero]
    · obtain rfl : j = l := by omega
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun r hr ↦ by
          rw [(intIterFwdDiff_choose_mul P j r n).1 (Finset.mem_range.mp hr), mul_zero],
        zero_add, Nat.add_sub_cancel_left, Ring.choose_one_right,
        (intIterFwdDiff_choose_mul P j j n).2 rfl, pow_succ']

private lemma iterFwdDiff_sum {ι : Type*} (s : Finset ι) (j : ℕ) (f : ι → ℤ → AddCircle (1 : ℝ))
    (n : ℤ) : iterFwdDiff j (fun m ↦ ∑ i ∈ s, f i m) n = ∑ i ∈ s, iterFwdDiff j (f i) n := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : ∀ k : ℕ, ∀ m : ℤ, iterFwdDiff k (fun _ ↦ (0 : AddCircle (1 : ℝ))) m = 0 := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ihk => intro m; simp [iterFwdDiff_succ, ihk]
    simp [h0]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [iterFwdDiff_add, ih]

private lemma nsmul_binomPoly (s q : ℕ) (α : ℕ → AddCircle (1 : ℝ)) (n : ℤ) :
    q • binomPoly s α n = binomPoly s (fun j ↦ q • α j) n := by
  simp only [binomPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm]

private lemma smoothnessNorm_scale_pullback {s P N' : ℕ} (hs : 1 ≤ s) (hP : 1 ≤ P) (hN' : 1 ≤ N')
    {γ : ℕ → AddCircle (1 : ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hQ : smoothnessNorm s N' (fun m ↦ binomPoly s γ (m * (P : ℤ))) ≤ M) :
    smoothnessNorm s N' (fun n ↦ (P ^ (s * s)) • binomPoly s γ n) ≤
      (((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s * M := by
  let a (j l : ℕ) : ℤ := intIterFwdDiff j (fun m : ℤ ↦ Ring.choose (m * (P : ℤ)) l) 0
  have ha_eval (j : ℕ) (hj : j ∈ Finset.Icc 1 s) :
      iterFwdDiff j (fun m ↦ binomPoly s γ (m * (P : ℤ))) 0 =
        (P ^ j) • γ j + ∑ l ∈ Finset.Icc (j + 1) s, a j l • γ l := by
    have hjs := (Finset.mem_Icc.mp hj).2
    simp only [binomPoly_def]
    rw [iterFwdDiff_sum]
    simp_rw [iterFwdDiff_int_smul]
    rw [show Finset.range (s + 1) = Finset.range j ∪ insert j (Finset.Icc (j + 1) s) by
        ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
        omega,
      Finset.sum_union (by
        rw [Finset.disjoint_left]; intro l hl
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hl ⊢; omega),
      Finset.sum_eq_zero fun l hl ↦ by
        rw [(intIterFwdDiff_choose_mul P j l 0).1 (Finset.mem_range.mp hl), zero_zsmul],
      zero_add, Finset.sum_insert (by simp), (intIterFwdDiff_choose_mul P j j 0).2 rfl,
      ← Nat.cast_pow, natCast_zsmul]
  have ha_bound (j l : ℕ) (hj : j ≤ s) (hl : l ≤ s) :
      ((a j l).natAbs : ℝ) ≤ ((4 * (s + 1) * P : ℕ) : ℝ) ^ s := by
    have h1 := natAbs_intIterFwdDiff_le j (fun m : ℤ ↦ Ring.choose (m * (P : ℤ)) l) 0
      ((2 * (s + 1) * P) ^ s) fun k hk ↦ by
        have hch := natAbs_ring_choose_le ((0 + (k : ℤ)) * (P : ℤ)) l
        have habs : ((0 + (k : ℤ)) * (P : ℤ)).natAbs = k * P := by
          rw [zero_add, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        rw [habs] at hch
        have hbase : k * P + l ≤ 2 * (s + 1) * P := by
          have hkP : k * P ≤ s * P := Nat.mul_le_mul_right P (hk.trans hj)
          have hlP : l ≤ (s + 1) * P :=
            hl.trans ((Nat.le_succ s).trans (Nat.le_mul_of_pos_right _ hP))
          have hsum_P : s * P + (s + 1) * P ≤ 2 * (s + 1) * P := by nlinarith
          omega
        exact hch.trans ((Nat.pow_le_pow_left hbase l).trans
          (Nat.pow_le_pow_right (by positivity) hl))
    have h2 : 2 ^ j * (2 * (s + 1) * P) ^ s ≤ (4 * (s + 1) * P) ^ s := by
      calc 2 ^ j * (2 * (s + 1) * P) ^ s
        _ ≤ 2 ^ s * (2 * (s + 1) * P) ^ s :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)
        _ = (2 * (2 * (s + 1) * P)) ^ s := (Nat.mul_pow _ _ _).symm
        _ = (4 * (s + 1) * P) ^ s := by ring
    exact_mod_cast h1.trans h2
  set K : ℝ := ((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)
  have hK_ge1 : (1 : ℝ) ≤ K := one_le_pow₀ (by exact_mod_cast (by nlinarith : 1 ≤ 4 * (s + 1) * P))
  have hPs_le_K : (P : ℝ) ^ s ≤ K := by
    have hbase : (P : ℝ) ≤ ((4 * (s + 1) * P : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : P ≤ 4 * (s + 1) * P)
    exact (pow_le_pow_left₀ (by positivity) hbase s).trans
      (pow_le_pow_right₀ (by exact_mod_cast (by nlinarith : 1 ≤ 4 * (s + 1) * P)) (by omega))
  have hstep_K : (P : ℝ) ^ s + (s : ℝ) * (P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s ≤ K := by
    have hbase : (P : ℝ) ≤ ((4 * (s + 1) * P : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : P ≤ 4 * (s + 1) * P)
    have h1 : (P : ℝ) ^ s ≤ ((4 * (s + 1) * P : ℕ) : ℝ) ^ s :=
      pow_le_pow_left₀ (by positivity) hbase s
    have h2 : (1 : ℝ) + (s : ℝ) ≤ ((4 * (s + 1) * P : ℕ) : ℝ) := by
      have : 1 + s ≤ 4 * (s + 1) * P := by nlinarith
      exact_mod_cast this
    have h3 : (1 : ℝ) ≤ ((4 * (s + 1) * P : ℕ) : ℝ) ^ s :=
      one_le_pow₀ (by exact_mod_cast (by nlinarith : 1 ≤ 4 * (s + 1) * P))
    calc (P : ℝ) ^ s + (s : ℝ) * (P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s
      _ ≤ ((4 * (s + 1) * P : ℕ) : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s +
          (s : ℝ) * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s := by
          gcongr
          exact h1.trans (le_mul_of_one_le_right (by positivity) h3)
      _ = (1 + (s : ℝ)) * (((4 * (s + 1) * P : ℕ) : ℝ) ^ s *
            ((4 * (s + 1) * P : ℕ) : ℝ) ^ s) := by ring
      _ ≤ ((4 * (s + 1) * P : ℕ) : ℝ) * (((4 * (s + 1) * P : ℕ) : ℝ) ^ s *
            ((4 * (s + 1) * P : ℕ) : ℝ) ^ s) := by gcongr
      _ = K := by dsimp only [K]; rw [← pow_add, ← pow_succ']; congr 1; omega
  have hind : ∀ t ≤ s, ∀ l ∈ Finset.Icc (s + 1 - t) s,
      (N' : ℝ) ^ l * ‖(P ^ (t * s)) • γ l‖ ≤ K ^ t * M := by
    intro t; induction t with
    | zero => intro _ l hl; simp only [Nat.sub_zero, Finset.mem_Icc] at hl; omega
    | succ t iht =>
      intro hts l hl
      have hl_bounds := Finset.mem_Icc.mp hl
      by_cases hgt : s + 1 - t ≤ l
      · have hprev := iht (by omega) l (Finset.mem_Icc.mpr ⟨hgt, hl_bounds.2⟩)
        rw [show (t + 1) * s = s + t * s by ring, pow_add, mul_smul]
        have hns : ‖(P ^ s) • ((P ^ (t * s)) • γ l)‖ ≤
            ((P ^ s : ℕ) : ℝ) * ‖(P ^ (t * s)) • γ l‖ := norm_nsmul_le
        calc (N' : ℝ) ^ l * ‖(P ^ s) • ((P ^ (t * s)) • γ l)‖
          _ ≤ (N' : ℝ) ^ l * (((P ^ s : ℕ) : ℝ) * ‖(P ^ (t * s)) • γ l‖) := by gcongr
          _ = (P : ℝ) ^ s * ((N' : ℝ) ^ l * ‖(P ^ (t * s)) • γ l‖) := by push_cast; ring
          _ ≤ K * (K ^ t * M) := mul_le_mul hPs_le_K hprev (by positivity) (by positivity)
          _ = K ^ (t + 1) * M := by rw [pow_succ', mul_assoc]
      · have hl_eq : l = s - t := by omega
        have hl1 : l ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, hl_bounds.2⟩
        have hQ_l : (N' : ℝ) ^ l * ‖iterFwdDiff l (fun m ↦ binomPoly s γ (m * (P : ℤ))) 0‖ ≤ M :=
          (smoothnessNorm_le_iff hM).mp hQ l hl1
        have hdecomp : (P ^ ((t + 1) * s)) • γ l =
            (P ^ (t * s + (s - l))) • iterFwdDiff l (fun m ↦ binomPoly s γ (m * (P : ℤ))) 0 -
              ∑ r ∈ Finset.Icc (l + 1) s,
                (((P ^ (s - l) : ℕ) : ℤ) * a l r) • ((P ^ (t * s)) • γ r) := by
          have hexp : (t + 1) * s = (t * s + (s - l)) + l := by
            have hls : s - l + l = s := Nat.sub_add_cancel hl_bounds.2
            rw [Nat.add_mul, one_mul, add_assoc, hls]
          have hsum_eq : (P ^ (t * s + (s - l))) • ∑ r ∈ Finset.Icc (l + 1) s, a l r • γ r =
              ∑ r ∈ Finset.Icc (l + 1) s,
                (((P ^ (s - l) : ℕ) : ℤ) * a l r) • ((P ^ (t * s)) • γ r) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [pow_add, mul_smul, mul_zsmul, natCast_zsmul,
              smul_comm (P ^ (t * s)) (P ^ (s - l)), smul_comm (P ^ (t * s)) (a l r)]
          rw [hexp, pow_add, mul_smul, ha_eval l hl1, smul_add, hsum_eq, add_sub_cancel_right]
        rw [hdecomp]
        have hnorm1 : (N' : ℝ) ^ l *
            ‖(P ^ (t * s + (s - l))) • iterFwdDiff l (fun m ↦ binomPoly s γ (m * (P : ℤ))) 0‖ ≤
            (P : ℝ) ^ s * K ^ t * M := by
          have h1 : ‖(P ^ (t * s + (s - l))) •
              iterFwdDiff l (fun m ↦ binomPoly s γ (m * (P : ℤ))) 0‖ ≤
              ((P ^ (t * s + (s - l)) : ℕ) : ℝ) *
                ‖iterFwdDiff l (fun m ↦ binomPoly s γ (m * (P : ℤ))) 0‖ := norm_nsmul_le
          have hpow_le : (P : ℝ) ^ (t * s + (s - l)) ≤ (P : ℝ) ^ s * K ^ t := by
            rw [pow_add, mul_comm ((P : ℝ) ^ (t * s)), mul_comm t s, pow_mul]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hP) (by omega))
              (pow_le_pow_left₀ (by positivity) hPs_le_K t) (by positivity) (by positivity)
          calc (N' : ℝ) ^ l * ‖_‖
            _ ≤ ((P : ℝ) ^ (t * s + (s - l))) *
                  ((N' : ℝ) ^ l * ‖iterFwdDiff l (fun m ↦ binomPoly s γ (m * (P : ℤ))) 0‖) := by
                push_cast at h1; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N') l]
            _ ≤ ((P : ℝ) ^ s * K ^ t) * M := mul_le_mul hpow_le hQ_l (by positivity) (by positivity)
        have hnorm2 : (N' : ℝ) ^ l *
            ‖∑ r ∈ Finset.Icc (l + 1) s,
              (((P ^ (s - l) : ℕ) : ℤ) * a l r) • ((P ^ (t * s)) • γ r)‖ ≤
            (s : ℝ) * (P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s * K ^ t * M := by
          have hterm (r : ℕ) (hr : r ∈ Finset.Icc (l + 1) s) :
              (N' : ℝ) ^ l * ‖(((P ^ (s - l) : ℕ) : ℤ) * a l r) • ((P ^ (t * s)) • γ r)‖ ≤
                (P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s * K ^ t * M := by
            have hr_b := Finset.mem_Icc.mp hr
            have hprev := iht (by omega) r (Finset.mem_Icc.mpr ⟨by omega, hr_b.2⟩)
            have hN'_le : (N' : ℝ) ^ l ≤ (N' : ℝ) ^ r :=
              pow_le_pow_right₀ (by exact_mod_cast hN') (by omega)
            have hzm := norm_zsmul_le_natAbs (((P ^ (s - l) : ℕ) : ℤ) * a l r)
              ((P ^ (t * s)) • γ r)
            have habs_mul : ((((P ^ (s - l) : ℕ) : ℤ) * a l r).natAbs : ℝ) =
                (P : ℝ) ^ (s - l) * ((a l r).natAbs : ℝ) := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]; push_cast; rfl
            have hPs_sub : (P : ℝ) ^ (s - l) ≤ (P : ℝ) ^ s :=
              pow_le_pow_right₀ (by exact_mod_cast hP) (by omega)
            calc (N' : ℝ) ^ l * ‖_‖
              _ ≤ (N' : ℝ) ^ r *
                    ((P : ℝ) ^ (s - l) * ((a l r).natAbs : ℝ) * ‖(P ^ (t * s)) • γ r‖) := by
                  rw [habs_mul] at hzm
                  exact mul_le_mul hN'_le hzm (norm_nonneg _) (by positivity)
              _ = ((P : ℝ) ^ (s - l) * ((a l r).natAbs : ℝ)) *
                    ((N' : ℝ) ^ r * ‖(P ^ (t * s)) • γ r‖) := by ring
              _ ≤ ((P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s) * (K ^ t * M) :=
                  mul_le_mul (mul_le_mul hPs_sub (ha_bound l r hl_bounds.2 hr_b.2)
                    (by positivity) (by positivity)) hprev (by positivity) (by positivity)
              _ = (P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s * K ^ t * M := by ring
          have hcard : ((Finset.Icc (l + 1) s).card : ℝ) ≤ (s : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : s + 1 - (l + 1) ≤ s)
          calc (N' : ℝ) ^ l * ‖_‖
            _ ≤ (N' : ℝ) ^ l * ∑ r ∈ Finset.Icc (l + 1) s,
                  ‖(((P ^ (s - l) : ℕ) : ℤ) * a l r) • ((P ^ (t * s)) • γ r)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ = ∑ r ∈ Finset.Icc (l + 1) s,
                  (N' : ℝ) ^ l * ‖(((P ^ (s - l) : ℕ) : ℤ) * a l r) • ((P ^ (t * s)) • γ r)‖ :=
                Finset.mul_sum _ _ _
            _ ≤ ∑ _ ∈ Finset.Icc (l + 1) s,
                  ((P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s * K ^ t * M) :=
                Finset.sum_le_sum hterm
            _ = ((Finset.Icc (l + 1) s).card : ℝ) *
                  ((P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s * K ^ t * M) := by simp
            _ ≤ (s : ℝ) * ((P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s * K ^ t * M) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = (s : ℝ) * (P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s * K ^ t * M := by ring
        calc (N' : ℝ) ^ l * ‖_‖
          _ ≤ (N' : ℝ) ^ l * (‖_‖ + ‖_‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
          _ ≤ ((P : ℝ) ^ s + (s : ℝ) * (P : ℝ) ^ s * ((4 * (s + 1) * P : ℕ) : ℝ) ^ s) *
                (K ^ t * M) := by linarith
          _ ≤ K * (K ^ t * M) := mul_le_mul_of_nonneg_right hstep_K (by positivity)
          _ = K ^ (t + 1) * M := by rw [pow_succ', mul_assoc]
  rw [show (fun n ↦ (P ^ (s * s)) • binomPoly s γ n) =
        binomPoly s (fun j ↦ (P ^ (s * s)) • γ j) from funext (nsmul_binomPoly s _ γ),
      smoothnessNorm_le_iff (by positivity)]
  intro j hj
  rw [iterFwdDiff_binomPoly_zero (Finset.mem_Icc.mp hj).2]
  exact hind s le_rfl j (by simpa [Nat.add_sub_cancel_left] using hj)

/-- **Progression Smoothness Pullback**: smoothness of a degree-$s$ binomial polynomial along an
arithmetic progression $m \mapsto n_0 + m P$ of length $N' \le N$ and step $P \ge 1$ pulls back to
smoothness of $P^{s^2} \cdot \mathrm{binomPoly}\ s\ \alpha$ on $[1, N]$. -/
theorem smoothnessNorm_progression_pullback {s P N N' : ℕ} (hs : 1 ≤ s) (hP : 1 ≤ P)
    (hN' : 1 ≤ N') (hN'N : N' ≤ N) {n₀ : ℤ} (hn₀ : n₀.natAbs ≤ N)
    (α : ℕ → AddCircle (1 : ℝ)) (c : AddCircle (1 : ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hQ : smoothnessNorm s N' (fun m ↦ binomPoly s α (n₀ + m * (P : ℤ)) + c) ≤ M) :
    smoothnessNorm s N (fun n ↦ (P ^ (s * s)) • binomPoly s α n) ≤
      ((s + 1 : ℝ) * ((s + 2 : ℝ) ^ s)) * ((N : ℝ) / (N' : ℝ)) ^ s *
        (((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s * M := by
  have hN : 1 ≤ N := hN'.trans hN'N
  have hQ0 : smoothnessNorm s N' (fun m ↦ binomPoly s α (n₀ + m * (P : ℤ))) ≤ M := by
    rwa [smoothnessNorm_add_const] at hQ
  let γ (j : ℕ) : AddCircle (1 : ℝ) := ∑ r ∈ Finset.Icc j s, Ring.choose n₀ (r - j) • α r
  have hshift_eq : (fun m : ℤ ↦ binomPoly s α (n₀ + m * (P : ℤ))) =
      fun m : ℤ ↦ binomPoly s γ (m * (P : ℤ)) := funext fun m ↦ by
    rw [add_comm n₀, binomPoly_add_shift]
  rw [hshift_eq] at hQ0
  have hscaled := smoothnessNorm_scale_pullback hs hP hN' hM hQ0
  have hN_scale : smoothnessNorm s N (fun n ↦ (P ^ (s * s)) • binomPoly s γ n) ≤
      ((N : ℝ) / (N' : ℝ)) ^ s * (((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s * M := by
    rw [smoothnessNorm_le_iff (by positivity)]
    intro j hj
    have hj_b := Finset.mem_Icc.mp hj
    have h1 := (smoothnessNorm_le_iff (by positivity)).mp hscaled j hj
    have hratio : (1 : ℝ) ≤ (N : ℝ) / (N' : ℝ) :=
      (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hN'N)
    have hpow : ((N : ℝ) / (N' : ℝ)) ^ j ≤ ((N : ℝ) / (N' : ℝ)) ^ s :=
      pow_le_pow_right₀ hratio hj_b.2
    have hN_eq : (N : ℝ) ^ j = ((N : ℝ) / (N' : ℝ)) ^ j * (N' : ℝ) ^ j := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (by positivity))]
    rw [hN_eq, mul_assoc]
    calc ((N : ℝ) / (N' : ℝ)) ^ j * ((N' : ℝ) ^ j * ‖_‖)
      _ ≤ ((N : ℝ) / (N' : ℝ)) ^ s * ((((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s * M) :=
          mul_le_mul hpow h1 (by positivity) (by positivity)
      _ = ((N : ℝ) / (N' : ℝ)) ^ s * (((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s * M := by ring
  have hback : (fun n : ℤ ↦ (P ^ (s * s)) • binomPoly s α n) =
      fun n : ℤ ↦ binomPoly s (fun j ↦ (P ^ (s * s)) • γ j) (n + (-n₀)) := funext fun n ↦ by
    rw [← nsmul_binomPoly, show binomPoly s γ (n + (-n₀)) = binomPoly s α n by
      have := (binomPoly_add_shift s α n₀ (n + (-n₀))).symm
      simpa [γ] using this]
  rw [hback]
  have hback_le := smoothnessNorm_binomPoly_add_shift_le (s := s) hN (fun j ↦ (P ^ (s * s)) • γ j)
    (h := -n₀) (by exact_mod_cast (by simpa using hn₀ : (-n₀).natAbs ≤ N))
  have hfun : (fun n : ℤ ↦ (P ^ (s * s)) • binomPoly s γ n) =
      binomPoly s (fun j ↦ (P ^ (s * s)) • γ j) := funext (nsmul_binomPoly s _ γ)
  rw [← hfun] at hback_le
  have hs_le : ((s + 1 : ℝ) ^ (s + 1)) ≤ (s + 1 : ℝ) * ((s + 2 : ℝ) ^ s) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) s) (by positivity)
  rw [← hfun]
  calc smoothnessNorm s N (fun n ↦ (fun n ↦ (P ^ (s * s)) • binomPoly s γ n) (n + -n₀))
    _ ≤ ((s + 1 : ℝ) ^ (s + 1)) *
          smoothnessNorm s N (fun n ↦ (P ^ (s * s)) • binomPoly s γ n) := hback_le
    _ ≤ ((s + 1 : ℝ) * ((s + 2 : ℝ) ^ s)) *
          (((N : ℝ) / (N' : ℝ)) ^ s * (((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s * M) :=
        mul_le_mul hs_le hN_scale (smoothnessNorm_nonneg _ _ _) (by positivity)
    _ = ((s + 1 : ℝ) * ((s + 2 : ℝ) ^ s)) * ((N : ℝ) / (N' : ℝ)) ^ s *
          (((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s * M := by ring

private lemma natCast_le_pow_of_two_le {B : ℝ} (hB : 2 ≤ B) (n : ℕ) : (n : ℝ) ≤ B ^ n := by
  have h1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  exact (by exact_mod_cast h1 : (n : ℝ) ≤ (2 : ℝ) ^ n).trans (pow_le_pow_left₀ (by norm_num) hB n)

private lemma norm_addCircle_le_half (x : AddCircle (1 : ℝ)) : ‖x‖ ≤ 1 / 2 := by
  refine QuotientAddGroup.induction_on x fun a ↦ ?_
  rw [AddCircle.norm_eq]; simp only [inv_one, one_mul, mul_one]; exact abs_sub_round a

private lemma exists_int_dvd_choose_add_mul {q s : ℕ} (hq : 1 ≤ q) (n₀ : ℤ) (m : ℕ) :
    let P := (s + 1).factorial * q
    ∃ D : ℤ, Ring.choose (n₀ + (m : ℤ) * (P : ℤ)) (s + 1) - Ring.choose n₀ (s + 1) =
        (q : ℤ) * D ∧
      (D.natAbs : ℝ) ≤
        (m : ℝ) * ((s + 1).factorial : ℝ) * (((n₀.natAbs + m * P + s : ℕ) : ℝ) ^ s) := by
  intro P
  set Δ : ℤ := Ring.choose (n₀ + (m : ℤ) * (P : ℤ)) (s + 1) - Ring.choose n₀ (s + 1)
  have hdvd : (q : ℤ) ∣ Δ := by
    have hadd : Δ = ∑ j ∈ Finset.Icc 1 (s + 1),
        Ring.choose n₀ (s + 1 - j) * Ring.choose ((m : ℤ) * (P : ℤ)) j := by
      dsimp only [Δ]
      rw [Ring.add_choose_eq (s + 1) (Commute.all n₀ ((m : ℤ) * (P : ℤ))),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ Ring.choose n₀ a * Ring.choose ((m : ℤ) * (P : ℤ)) b),
        Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one, add_sub_cancel_right]
      refine Finset.sum_nbij (fun a ↦ s + 1 - a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
        (fun j hj ↦ ?_) (fun a ha ↦ ?_)
      · rw [Finset.mem_Icc]; have := Finset.mem_range.mp ha; omega
      · dsimp only at heq
        have := Finset.mem_range.mp ha₁; have := Finset.mem_range.mp ha₂; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨s + 1 - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by
          dsimp only; omega⟩
      · have := Finset.mem_range.mp ha; rw [show s + 1 - (s + 1 - a) = a by omega]
    rw [hadd]
    refine Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right ?_ _
    have hj_b := Finset.mem_Icc.mp hj
    have hsmeval : ∀ n : ℕ, (descPochhammer ℤ n).smeval ((m : ℤ) * (P : ℤ)) =
        ∏ i ∈ Finset.range n, ((m : ℤ) * (P : ℤ) - (i : ℤ)) := fun n ↦ by
      induction n with
      | zero => simp [descPochhammer_zero]
      | succ n ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
          Polynomial.smeval_sub, Polynomial.smeval_X, ← Polynomial.C_eq_natCast,
          Polynomial.smeval_C]
        simp
    have hmul : (j.factorial : ℤ) * Ring.choose ((m : ℤ) * (P : ℤ)) j =
        ((m : ℤ) * (P : ℤ)) * ∏ i ∈ Finset.Ico 1 j, ((m : ℤ) * (P : ℤ) - (i : ℤ)) := by
      have h1 := (Ring.descPochhammer_eq_factorial_smul_choose ((m : ℤ) * (P : ℤ)) j).symm
      rw [nsmul_eq_mul, hsmeval] at h1
      rw [h1, show Finset.range j = insert 0 (Finset.Ico 1 j) by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.prod_insert (by simp)]
      simp
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hj_b.2
    refine ⟨(m : ℤ) * (c : ℤ) * ∏ i ∈ Finset.Ico 1 j, ((m : ℤ) * (P : ℤ) - (i : ℤ)), ?_⟩
    have hj_ne : (j.factorial : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero j)
    apply mul_left_cancel₀ hj_ne
    rw [hmul, show (P : ℤ) = ((j.factorial : ℤ) * (c : ℤ)) * (q : ℤ) by
      dsimp only [P]; rw [hc]; push_cast; ring]
    ring
  obtain ⟨D, hD⟩ := hdvd
  refine ⟨D, hD, ?_⟩
  have htele : Δ = ∑ k ∈ Finset.range (m * P), Ring.choose (n₀ + (k : ℤ)) s := by
    have hgen : ∀ L : ℕ, Ring.choose (n₀ + (L : ℤ)) (s + 1) - Ring.choose n₀ (s + 1) =
        ∑ k ∈ Finset.range L, Ring.choose (n₀ + (k : ℤ)) s := fun L ↦ by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc, Ring.choose_succ_succ]
        ring
    simpa [Δ] using hgen (m * P)
  have hΔ_le : Δ.natAbs ≤ m * P * (n₀.natAbs + m * P + s) ^ s := by
    have hsum_abs : ∀ T : Finset ℕ, ∀ f : ℕ → ℤ, (∑ k ∈ T, f k).natAbs ≤ ∑ k ∈ T, (f k).natAbs :=
      fun T f ↦ by
        classical
        induction T using Finset.induction with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    rw [htele]
    refine (hsum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (n₀.natAbs + m * P + s) ^ s) fun k hk ↦ ?_).trans
        (by simp))
    have hk_lt := Finset.mem_range.mp hk
    refine (natAbs_ring_choose_le (n₀ + (k : ℤ)) s).trans (Nat.pow_le_pow_left ?_ s)
    have h1 := Int.natAbs_add_le n₀ (k : ℤ)
    simp only [Int.natAbs_natCast] at h1; omega
  have hqD : q * D.natAbs ≤ q * (m * (s + 1).factorial * (n₀.natAbs + m * P + s) ^ s) := by
    have h1 := congrArg Int.natAbs hD
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [← h1]
    exact hΔ_le.trans_eq (by dsimp only [P]; ring)
  exact_mod_cast Nat.le_of_mul_le_mul_left hqD (by omega : 0 < q)

/-- **Progression Average Pigeonhole**: partitioning $[1, N]$ into arithmetic progressions of step
$P \ge 1$ and length $N' \ge 1$ with $P N' \le \delta N / 8$ yields a progression starting at $n_0$
($|n_0| \le N$) on which the average of a $1$-bounded sequence is at least $\frac{7}{8}\delta$. -/
theorem avg_progression_pigeonhole {N P N' : ℕ} {δ : ℝ} (hP1 : 1 ≤ P) (hN'1 : 1 ≤ N')
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hPN'_le : ((P * N' : ℕ) : ℝ) ≤ δ * (N : ℝ) / 8)
    {f : ℤ → ℂ} (hf : ∀ n : ℤ, ‖f n‖ ≤ 1)
    (hsum : δ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (n : ℤ)‖) :
    ∃ n₀ : ℤ, n₀.natAbs ≤ N ∧
      (7 / 8) * δ ≤ ‖(N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N', f (n₀ + (m : ℤ) * (P : ℤ))‖ := by
  have hPN'_pos : (0 : ℝ) < ((P * N' : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by nlinarith
  have hPN'_lt_N : P * N' < N := by
    have : ((P * N' : ℕ) : ℝ) < (N : ℝ) := hPN'_le.trans_lt (by nlinarith)
    exact_mod_cast this
  have hPN_le : P ≤ N := (Nat.le_mul_of_pos_right P (by omega : 0 < N')).trans hPN'_lt_N.le
  set L : ℕ := P * N'
  have hL_pos : 1 ≤ L := Nat.mul_pos hP1 hN'1
  set T : ℕ := N / L
  have hT1 : 1 ≤ T := Nat.div_pos hPN'_lt_N.le hL_pos
  have hTL_le : T * L ≤ N := Nat.div_mul_le_self N L
  have hrem_lt : N - T * L < L := by
    have hdm := Nat.div_add_mod N L; rw [mul_comm L T] at hdm
    have hml := Nat.mod_lt N hL_pos; omega
  have hpart : ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) =
      (∑ b ∈ Finset.range T, ∑ r ∈ Finset.range P, ∑ m ∈ Finset.Icc 1 N',
        f (((b * L + r + 1 : ℕ) : ℤ) - (P : ℤ) + (m : ℤ) * (P : ℤ))) +
      ∑ n ∈ Finset.Icc (T * L + 1) N, f (n : ℤ) := by
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 (T * L) ∪ Finset.Icc (T * L + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega)]
    congr 1
    rw [Finset.sum_sigma', Finset.sum_sigma']
    symm
    refine Finset.sum_nbij
      (fun p : Σ _ : (Σ _ : ℕ, ℕ), ℕ ↦ p.1.1 * L + p.1.2 + (p.2 - 1) * P + 1)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun n hn ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      have h1 : p.1.2 + (p.2 - 1) * P + 1 ≤ L := by
        have : (p.2 - 1) * P + P ≤ N' * P := by
          rw [show (p.2 - 1) * P + P = p.2 * P by
            cases hp2 : p.2 with | zero => omega | succ k => simp [Nat.succ_mul]]
          exact Nat.mul_le_mul_right P hp.2.2
        dsimp only [L]; rw [mul_comm P N']; omega
      have h2 : (p.1.1 + 1) * L ≤ T * L := Nat.mul_le_mul_right L (by omega)
      rw [Nat.add_mul, one_mul] at h2; omega
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
      have hsub1 : p₁.1.2 + (p₁.2 - 1) * P < L := by
        have : (p₁.2 - 1) * P + P ≤ N' * P := by
          rw [show (p₁.2 - 1) * P + P = p₁.2 * P by
            cases hp : p₁.2 with | zero => omega | succ k => simp [Nat.succ_mul]]
          exact Nat.mul_le_mul_right P hp₁.2.2
        dsimp only [L]; rw [mul_comm P N']; omega
      have hsub2 : p₂.1.2 + (p₂.2 - 1) * P < L := by
        have : (p₂.2 - 1) * P + P ≤ N' * P := by
          rw [show (p₂.2 - 1) * P + P = p₂.2 * P by
            cases hp : p₂.2 with | zero => omega | succ k => simp [Nat.succ_mul]]
          exact Nat.mul_le_mul_right P hp₂.2.2
        dsimp only [L]; rw [mul_comm P N']; omega
      dsimp only at heq
      have hb_eq : p₁.1.1 = p₂.1.1 := by
        have hq1 := Nat.div_eq_of_lt_le
          (show p₁.1.1 * L ≤ p₁.1.1 * L + (p₁.1.2 + (p₁.2 - 1) * P) by omega)
          (by rw [Nat.succ_mul]; omega)
        have hq2 := Nat.div_eq_of_lt_le
          (show p₂.1.1 * L ≤ p₂.1.1 * L + (p₂.1.2 + (p₂.2 - 1) * P) by omega)
          (by rw [Nat.succ_mul]; omega)
        have hsum_eq : p₁.1.1 * L + (p₁.1.2 + (p₁.2 - 1) * P) =
            p₂.1.1 * L + (p₂.1.2 + (p₂.2 - 1) * P) := by omega
        rw [← hq1, ← hq2, hsum_eq]
      have hr_eq : p₁.1.2 = p₂.1.2 := by
        have h1 : (p₁.1.2 + (p₁.2 - 1) * P) % P = p₁.1.2 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1.2]
        have h2 : (p₂.1.2 + (p₂.2 - 1) * P) % P = p₂.1.2 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1.2]
        have hsub_eq : p₁.1.2 + (p₁.2 - 1) * P = p₂.1.2 + (p₂.2 - 1) * P := by
          rw [hb_eq] at heq; omega
        rw [← h1, ← h2, hsub_eq]
      have hm_eq : p₁.2 = p₂.2 := by
        have : (p₁.2 - 1) * P = (p₂.2 - 1) * P := by rw [hb_eq, hr_eq] at heq; omega
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < P) this; omega
      rcases p₁ with ⟨⟨b₁, r₁⟩, m₁⟩; rcases p₂ with ⟨⟨b₂, r₂⟩, m₂⟩
      simp only at hb_eq hr_eq hm_eq; subst hb_eq; subst hr_eq; subst hm_eq; rfl
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hn
      set b := (n - 1) / L
      set rem := (n - 1) % L
      set r := rem % P
      set m := rem / P + 1
      refine ⟨⟨⟨b, r⟩, m⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
        have hb_lt : b < T := Nat.div_lt_of_lt_mul (by rw [mul_comm L T]; omega)
        have hr_lt : r < P := Nat.mod_lt rem (by omega)
        have hrem_lt' : rem < L := Nat.mod_lt (n - 1) hL_pos
        have hm_le : rem / P < N' :=
          Nat.div_lt_of_lt_mul (by dsimp only [L] at hrem_lt'; exact hrem_lt')
        exact ⟨⟨hb_lt, hr_lt⟩, Nat.le_add_left 1 (rem / P), Nat.succ_le_of_lt hm_le⟩
      · have hdm1 := Nat.div_add_mod (n - 1) L
        have hdm2 := Nat.div_add_mod rem P
        rw [mul_comm L b] at hdm1; rw [mul_comm P (rem / P)] at hdm2
        dsimp only [m]; rw [Nat.add_sub_cancel]; omega
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      congr 1; push_cast
      have hsub : ((p.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) - 1 := Nat.cast_sub hp.2.1
      rw [hsub]; ring
  have hex_br : ∃ b ∈ Finset.range T, ∃ r ∈ Finset.range P,
      (7 / 8) * δ ≤ ‖(N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N',
        f (((b * L + r + 1 : ℕ) : ℤ) - (P : ℤ) + (m : ℤ) * (P : ℤ))‖ := by
    by_contra hall; push Not at hall
    have htail_le : ‖∑ n ∈ Finset.Icc (T * L + 1) N, f (n : ℤ)‖ ≤ (N - T * L : ℕ) := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (s := Finset.Icc (T * L + 1) N)
          (g := fun _ : ℕ ↦ (1 : ℝ)) fun n _ ↦ hf (n : ℤ)).trans ?_)
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : N + 1 - (T * L + 1) ≤ N - T * L)
    have hmain_lt : ‖∑ b ∈ Finset.range T, ∑ r ∈ Finset.range P, ∑ m ∈ Finset.Icc 1 N',
        f (((b * L + r + 1 : ℕ) : ℤ) - (P : ℤ) + (m : ℤ) * (P : ℤ))‖ <
        (7 / 8) * δ * (N : ℝ) := by
      have hinner (b : ℕ) (hb : b ∈ Finset.range T) (r : ℕ) (hr : r ∈ Finset.range P) :
          ‖∑ m ∈ Finset.Icc 1 N',
            f (((b * L + r + 1 : ℕ) : ℤ) - (P : ℤ) + (m : ℤ) * (P : ℤ))‖ <
            (7 / 8) * δ * (N' : ℝ) := by
        have h1 := hall b hb r hr
        rw [norm_mul, norm_inv, Complex.norm_natCast] at h1
        exact (inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < N')).mp h1 |> fun h ↦ by linarith
      calc ‖∑ b ∈ Finset.range T, ∑ r ∈ Finset.range P, _‖
        _ ≤ ∑ b ∈ Finset.range T, ∑ r ∈ Finset.range P,
              ‖∑ m ∈ Finset.Icc 1 N', _‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ < ∑ _ ∈ Finset.range T, ∑ _ ∈ Finset.range P, ((7 / 8) * δ * (N' : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun b hb ↦
              Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ (hinner b hb)
        _ = ((T * L : ℕ) : ℝ) * ((7 / 8) * δ) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [L]; push_cast; ring
        _ ≤ (7 / 8) * δ * (N : ℝ) := by
            have : ((T * L : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hTL_le
            nlinarith
    have hNsum : δ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 N, f (n : ℤ)‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast] at hsum
      exact (le_inv_mul_iff₀ hN_pos).mp hsum |> fun h ↦ by linarith
    have hrem_r : ((N - T * L : ℕ) : ℝ) ≤ δ * (N : ℝ) / 8 :=
      (Nat.cast_le.mpr hrem_lt.le).trans hPN'_le
    rw [hpart] at hNsum
    linarith [norm_add_le
      (∑ b ∈ Finset.range T, ∑ r ∈ Finset.range P, ∑ m ∈ Finset.Icc 1 N',
        f (((b * L + r + 1 : ℕ) : ℤ) - (P : ℤ) + (m : ℤ) * (P : ℤ)))
      (∑ n ∈ Finset.Icc (T * L + 1) N, f (n : ℤ))]
  obtain ⟨b, hb, r, hr, hbr_ge⟩ := hex_br
  refine ⟨((b * L + r + 1 : ℕ) : ℤ) - (P : ℤ), ?_, hbr_ge⟩
  have hb_lt := Finset.mem_range.mp hb
  have hr_lt := Finset.mem_range.mp hr
  have hpos_le : b * L + r + 1 ≤ N := by
    have h1 : (b + 1) * L ≤ T * L := Nat.mul_le_mul_right L (by omega)
    have h2 : r + 1 ≤ L := (by omega : r + 1 ≤ P).trans (Nat.le_mul_of_pos_right P hN'1)
    rw [Nat.add_mul, one_mul] at h1; omega
  omega

private lemma two_pow_le_of_two_le {B : ℝ} (hB : 2 ≤ B) (n : ℕ) : (2 : ℝ) ^ n ≤ B ^ n :=
  pow_le_pow_left₀ (by norm_num) hB n

private lemma weyl_top_coeff_ctrl {d₁ C N : ℕ} {δ : ℝ} (hd₁ : 1 ≤ d₁) (hC1 : 1 ≤ C)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hN : 1 ≤ N)
    (ih : ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 → ∀ (N' : ℕ), 1 ≤ N' →
      ∀ (β : ℕ → AddCircle (1 : ℝ)),
        δ' ≤ ‖(N' : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N', charExp (binomPoly d₁ β (n : ℤ))‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (2 / δ') ^ C ∧
          smoothnessNorm d₁ N' (fun n ↦ q • binomPoly d₁ β n) ≤ (2 / δ') ^ C)
    (hN_large : (2 / δ) ^ (8 * C + 16) < (N : ℝ))
    {α : ℕ → AddCircle (1 : ℝ)}
    (hsum : δ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, charExp (binomPoly (d₁ + 1) α (n : ℤ))‖) :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ (q₀ : ℝ) ≤ (2 / δ) ^ (8 * C + 16) ∧
      (N : ℝ) ^ (d₁ + 1) * ‖q₀ • α (d₁ + 1)‖ ≤ (2 / δ) ^ (8 * C + 16) := by
  set B : ℝ := 2 / δ
  set E₁ : ℕ := 8 * C + 16
  have hB2 : 2 ≤ B := (le_div_iff₀ hδ0).mpr (by linarith)
  have hB_pos : 0 < B := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hδ_eq : δ = 2 / B := by dsimp only [B]; field_simp [hδ0.ne']
  set H : ℕ := ⌊δ ^ 2 * (N : ℝ) / 24⌋₊
  have hδ2N_ge : (48 : ℝ) ≤ δ ^ 2 * (N : ℝ) / 24 := by
    rw [hδ_eq, show (2 / B) ^ 2 * (N : ℝ) / 24 = 4 * (N : ℝ) / (24 * B ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    have hB12 : B ^ 12 ≤ (N : ℝ) :=
      (pow_le_pow_right₀ (by linarith) (by omega : 12 ≤ E₁)).trans hN_large.le
    have h210 : (1024 : ℝ) ≤ B ^ 10 :=
      (by norm_num : (1024 : ℝ) = 2 ^ 10) ▸ two_pow_le_of_two_le hB2 10
    have hmul : (1152 : ℝ) * B ^ 2 ≤ 4 * B ^ 12 := by
      nlinarith [show B ^ 12 = B ^ 10 * B ^ 2 by ring, pow_nonneg hB_pos.le 2]
    nlinarith
  have hH_ge48 : 48 ≤ H := Nat.le_floor hδ2N_ge
  have hH_pos : (0 : ℝ) < H := by positivity
  have hH_le : (H : ℝ) ≤ δ ^ 2 * (N : ℝ) / 24 := Nat.floor_le (by positivity)
  have hH_ge : δ ^ 2 * (N : ℝ) / 48 ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one (δ ^ 2 * (N : ℝ) / 24); linarith
  have hH_ge_N : (N : ℝ) / B ^ 6 ≤ (H : ℝ) := by
    refine le_trans ?_ hH_ge
    rw [hδ_eq, show (2 / B) ^ 2 * (N : ℝ) / 48 = (N : ℝ) / (12 * B ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h24 : (16 : ℝ) ≤ B ^ 4 :=
      (by norm_num : (16 : ℝ) = 2 ^ 4) ▸ two_pow_le_of_two_le hB2 4
    have : 12 * B ^ 2 ≤ B ^ 6 := by nlinarith [show B ^ 6 = B ^ 4 * B ^ 2 by ring]
    nlinarith
  have hvdc := van_der_corput_avg hN (by omega : 1 ≤ H)
    (a := fun n ↦ charExp (binomPoly (d₁ + 1) α n)) (fun n ↦ (norm_charExp _).le)
  have h6HN : 6 * ((H : ℝ) / (N : ℝ)) ≤ δ ^ 2 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hN_pos]; linarith
  have h1H : 1 / (H : ℝ) ≤ δ ^ 2 / 4 := by
    rw [div_le_div_iff₀ hH_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : (4 : ℝ) ≤ δ ^ 2 * (N : ℝ) / B ^ 6 := by
      rw [hδ_eq, show (2 / B) ^ 2 * (N : ℝ) / B ^ 6 = 4 * (N : ℝ) / B ^ 8 by ring,
        le_div_iff₀ (by positivity)]
      have hBK : B ^ 12 ≤ (N : ℝ) :=
        (pow_le_pow_right₀ (by linarith) (by omega : 12 ≤ E₁)).trans hN_large.le
      have h24 : (16 : ℝ) ≤ B ^ 4 :=
        (by norm_num : (16 : ℝ) = 2 ^ 4) ▸ two_pow_le_of_two_le hB2 4
      have : B ^ 8 ≤ B ^ 12 := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith [show B ^ 12 = B ^ 4 * B ^ 8 by ring, pow_nonneg hB_pos.le 8]
    have h2 := mul_le_mul_of_nonneg_left hH_ge_N (sq_nonneg δ)
    rw [← mul_div_assoc] at h2
    linarith
  have havg_ge : δ ^ 2 / 4 * (H : ℝ) ≤ ∑ h ∈ Finset.Icc 1 H,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) -
          binomPoly (d₁ + 1) α (n : ℤ))‖ := by
    have hrew : ∀ h : ℕ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ))) *
          star (charExp (binomPoly (d₁ + 1) α (n : ℤ)))‖ =
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) -
            binomPoly (d₁ + 1) α (n : ℤ))‖ := fun h ↦ by
      congr 2; refine Finset.sum_congr rfl fun n _ ↦ (charExp_sub _ _).symm
    simp_rw [hrew] at hvdc
    have hsq : δ ^ 2 ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        charExp (binomPoly (d₁ + 1) α (n : ℤ))‖ ^ 2 := pow_le_pow_left₀ hδ0.le hsum 2
    have h1 : δ ^ 2 / 2 ≤ (2 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) -
            binomPoly (d₁ + 1) α (n : ℤ))‖ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (H : ℝ) / 2)
    rw [← mul_assoc, show (H : ℝ) / 2 * (2 / (H : ℝ)) = 1 by field_simp [hH_pos.ne'],
      one_mul] at h2
    linarith
  set δ₁ : ℝ := δ ^ 2 / 8
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁1 : δ₁ ≤ 1 := by dsimp only [δ₁]; nlinarith
  let S : Finset ℕ := (Finset.Icc 1 H).filter fun h : ℕ ↦
    δ₁ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) - binomPoly (d₁ + 1) α (n : ℤ))‖
  have hS_card : δ₁ * (H : ℝ) ≤ (S.card : ℝ) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 H)
      (fun h : ℕ ↦ δ₁ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) - binomPoly (d₁ + 1) α (n : ℤ))‖)
      (fun h : ℕ ↦ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) -
          binomPoly (d₁ + 1) α (n : ℤ))‖)).symm
    have hpart1 : ∑ h ∈ S, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) - binomPoly (d₁ + 1) α (n : ℤ))‖ ≤
        (S.card : ℝ) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun h _ ↦ ?_).trans (by simp)
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ (norm_charExp _).le).trans
          (by simp [Nat.card_Icc]))) (by positivity)).trans_eq (inv_mul_cancel₀ hN_pos.ne')
    have hpart2 : ∑ h ∈ (Finset.Icc 1 H).filter (fun h : ℕ ↦
        ¬ δ₁ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) -
            binomPoly (d₁ + 1) α (n : ℤ))‖),
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) -
            binomPoly (d₁ + 1) α (n : ℤ))‖ ≤ (H : ℝ) * δ₁ := by
      refine (Finset.sum_le_sum (g := fun _ ↦ δ₁) fun h hh ↦
        le_of_not_ge (Finset.mem_filter.mp hh).2).trans ?_
      have hcle : ((Finset.Icc 1 H).filter (fun h : ℕ ↦
          ¬ δ₁ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) -
              binomPoly (d₁ + 1) α (n : ℤ))‖)).card ≤ H := by
        have := Finset.card_filter_le (Finset.Icc 1 H) (fun h : ℕ ↦
          ¬ δ₁ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            charExp (binomPoly (d₁ + 1) α ((n : ℤ) + (h : ℤ)) -
              binomPoly (d₁ + 1) α (n : ℤ))‖)
        rw [Nat.card_Icc] at this; omega
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcle) hδ₁0.le
    dsimp only [S] at hpart1; dsimp only [δ₁] at hpart2 ⊢; linarith
  set M₁ : ℝ := (2 / δ₁) ^ C
  have hM₁_le : M₁ ≤ B ^ (4 * C) := by
    have h2δ₁ : 2 / δ₁ ≤ B ^ 4 := by
      have h1 : 2 / δ₁ = 4 * B ^ 2 := by dsimp only [δ₁, B]; field_simp [hδ0.ne']; ring
      have h2 : (4 : ℝ) ≤ B ^ 2 := by nlinarith
      calc 2 / δ₁ = 4 * B ^ 2 := h1
        _ ≤ B ^ 2 * B ^ 2 := by gcongr
        _ = B ^ 4 := by ring
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2δ₁ C
  have hM₁_ge1 : (1 : ℝ) ≤ M₁ := one_le_pow₀ ((one_le_div hδ₁0).mpr (by linarith))
  have hS_ih : ∀ h ∈ S, ∃ qh : ℕ, 1 ≤ qh ∧ (qh : ℝ) ≤ M₁ ∧
      (N : ℝ) ^ d₁ * ‖(qh * h) • α (d₁ + 1)‖ ≤ M₁ := by
    intro h hh
    let βh (j : ℕ) : AddCircle (1 : ℝ) :=
      ∑ m ∈ Finset.Icc (j + 1) (d₁ + 1), Ring.choose (h : ℤ) (m - j) • α m
    have hdiff_eq : (fun n : ℤ ↦ binomPoly (d₁ + 1) α (n + (h : ℤ)) -
        binomPoly (d₁ + 1) α n) = binomPoly d₁ βh := funext fun n ↦ by
      rw [binomPoly_add_shift]
      simp only [binomPoly_def]
      rw [Finset.sum_range_succ (n := d₁ + 1), Finset.sum_range_succ (n := d₁ + 1)]
      have htop : ∑ m ∈ Finset.Icc (d₁ + 1) (d₁ + 1),
          Ring.choose (h : ℤ) (m - (d₁ + 1)) • α m = α (d₁ + 1) := by simp
      rw [htop, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show Finset.Icc j (d₁ + 1) = insert j (Finset.Icc (j + 1) (d₁ + 1)) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Nat.sub_self, Ring.choose_zero_right, one_zsmul,
        smul_add, add_sub_cancel_left]
    have hsum_h := (Finset.mem_filter.mp hh).2
    simp_rw [congrFun hdiff_eq] at hsum_h
    obtain ⟨qh, hqh1, hqhM, hsm⟩ := ih δ₁ hδ₁0 hδ₁1 N hN βh hsum_h
    refine ⟨qh, hqh1, hqhM, ?_⟩
    have htop_j := (smoothnessNorm_le_iff (by positivity)).mp hsm d₁
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [show (fun n ↦ qh • binomPoly d₁ βh n) = binomPoly d₁ (fun j ↦ qh • βh j) from
        funext (nsmul_binomPoly d₁ qh βh),
      iterFwdDiff_binomPoly_zero le_rfl] at htop_j
    have hβd : βh d₁ = h • α (d₁ + 1) := by simp [βh, natCast_zsmul]
    rwa [hβd, ← mul_smul] at htop_j
  choose qf hqf1 hqfM hqf_sm using hS_ih
  set Qmax : ℕ := ⌊M₁⌋₊
  have hQmax_ge1 : 1 ≤ Qmax := Nat.le_floor (by exact_mod_cast hM₁_ge1)
  have hQmax_pos : (0 : ℝ) < Qmax := Nat.cast_pos.mpr hQmax_ge1
  have hQmax_le : (Qmax : ℝ) ≤ M₁ := Nat.floor_le (by positivity)
  have hex_q₁ : ∃ q₁ ∈ Finset.Icc 1 Qmax,
      (S.card : ℝ) / (Qmax : ℝ) ≤
        ((S.filter fun h ↦ if hh : h ∈ S then qf h hh = q₁ else False).card : ℝ) := by
    by_contra hall; push Not at hall
    have hcov : S ⊆ (Finset.Icc 1 Qmax).biUnion fun q₁ ↦
        S.filter fun h ↦ if hh : h ∈ S then qf h hh = q₁ else False := by
      intro h hh
      rw [Finset.mem_biUnion]
      refine ⟨qf h hh, Finset.mem_Icc.mpr ⟨hqf1 h hh, Nat.le_floor (hqfM h hh)⟩,
        Finset.mem_filter.mpr ⟨hh, by simp [hh]⟩⟩
    have hsum_lt : (S.card : ℝ) < ∑ _ ∈ Finset.Icc 1 Qmax, (S.card : ℝ) / (Qmax : ℝ) := by
      have hle : (S.card : ℝ) ≤ ∑ q₁ ∈ Finset.Icc 1 Qmax,
          ((S.filter fun h ↦ if hh : h ∈ S then qf h hh = q₁ else False).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      exact hle.trans_lt (Finset.sum_lt_sum_of_nonempty
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQmax_ge1⟩⟩ hall)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_div_cancel₀ _ hQmax_pos.ne'] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨q₁, hq₁_mem, hS'_card⟩ := hex_q₁
  have hq₁1 : 1 ≤ q₁ := (Finset.mem_Icc.mp hq₁_mem).1
  have hq₁_le : (q₁ : ℝ) ≤ M₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hq₁_mem).2).trans hQmax_le
  let S' : Finset ℕ := S.filter fun h ↦ if hh : h ∈ S then qf h hh = q₁ else False
  set η : ℝ := δ₁ / M₁
  have hη0 : 0 < η := by positivity
  have hη_ge : 1 / B ^ (4 * C + 5) ≤ η := by
    rw [show η = 4 / (8 * B ^ 2 * M₁) by dsimp only [η, δ₁]; rw [hδ_eq]; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h23 : (8 : ℝ) ≤ B ^ 3 :=
      (by norm_num : (8 : ℝ) = 2 ^ 3) ▸ two_pow_le_of_two_le hB2 3
    calc 1 * (8 * B ^ 2 * M₁) = 8 * B ^ 2 * M₁ := by ring
      _ ≤ B ^ 3 * B ^ 2 * B ^ (4 * C) := by gcongr
      _ = B ^ (4 * C + 5) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 4 * B ^ (4 * C + 5) := by linarith [pow_nonneg hB_pos.le (4 * C + 5)]
  have hS'_sub : S' ⊆ Finset.Icc 1 H :=
    (Finset.filter_subset _ S).trans (Finset.filter_subset _ _)
  have hS'_η : η * (H : ℝ) ≤ (S'.card : ℝ) := by
    have h1 : δ₁ * (H : ℝ) / M₁ ≤ (S.card : ℝ) / (Qmax : ℝ) :=
      div_le_div₀ (Nat.cast_nonneg S.card) hS_card hQmax_pos hQmax_le
    calc η * (H : ℝ) = δ₁ * (H : ℝ) / M₁ := by dsimp only [η]; ring
      _ ≤ (S.card : ℝ) / (Qmax : ℝ) := h1
      _ ≤ (S'.card : ℝ) := hS'_card
  obtain ⟨β, hβ_mk⟩ := QuotientAddGroup.mk_surjective (q₁ • α (d₁ + 1))
  set ε : ℝ := M₁ / (N : ℝ) ^ d₁
  have hε0 : 0 < ε := by positivity
  have hηH_ge : (N : ℝ) / B ^ (4 * C + 11) ≤ η * (H : ℝ) := by
    calc (N : ℝ) / B ^ (4 * C + 11)
      _ = (1 / B ^ (4 * C + 5)) * ((N : ℝ) / B ^ 6) := by
          rw [one_div, ← div_eq_inv_mul, div_div, ← pow_add]; congr 2; omega
      _ ≤ η * (H : ℝ) := mul_le_mul hη_ge hH_ge_N (by positivity) hη0.le
  have hηH : 32 ≤ η * (H : ℝ) := by
    refine le_trans ?_ hηH_ge
    rw [le_div_iff₀ (by positivity)]
    have h25 : (32 : ℝ) ≤ B ^ 5 :=
      (by norm_num : (32 : ℝ) = 2 ^ 5) ▸ two_pow_le_of_two_le hB2 5
    calc 32 * B ^ (4 * C + 11) ≤ B ^ 5 * B ^ (4 * C + 11) := by gcongr
      _ = B ^ (4 * C + 16) := by rw [← pow_add]; congr 1; omega
      _ ≤ B ^ E₁ := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (N : ℝ) := hN_large.le
  have hεη : ε ≤ η / 64 := by
    have hNd : (N : ℝ) ≤ (N : ℝ) ^ d₁ := le_self_pow₀ (by exact_mod_cast hN) (by omega)
    have h1 : ε ≤ B ^ (4 * C) / (N : ℝ) := by
      dsimp only [ε]; exact div_le_div₀ (by positivity) hM₁_le hN_pos hNd
    refine h1.trans (le_trans ?_ (div_le_div_of_nonneg_right hη_ge (by norm_num)))
    rw [div_div, div_le_div_iff₀ hN_pos (by positivity)]
    have h26 : (64 : ℝ) ≤ B ^ 6 :=
      (by norm_num : (64 : ℝ) = 2 ^ 6) ▸ two_pow_le_of_two_le hB2 6
    calc B ^ (4 * C) * (B ^ (4 * C + 5) * 64)
      _ ≤ B ^ (4 * C) * (B ^ (4 * C + 5) * B ^ 6) := by gcongr
      _ = B ^ (8 * C + 11) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ B ^ E₁ := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (N : ℝ) := hN_large.le
      _ = 1 * (N : ℝ) := (one_mul _).symm
  have hclose_S' : ∀ h ∈ S', ‖(((h : ℝ) * β + 0 : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε := by
    intro h hh
    have hmemS : h ∈ S := (Finset.mem_filter.mp hh).1
    have hqeq : qf h hmemS = q₁ := by simpa [S', hmemS] using (Finset.mem_filter.mp hh).2
    have hsm := hqf_sm h hmemS
    rw [hqeq] at hsm
    rw [add_zero, show (((h : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) = (q₁ * h) • α (d₁ + 1) by
      rw [mul_comm q₁ h, mul_smul, ← hβ_mk, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]]
    exact (le_div_iff₀' (by positivity)).mpr hsm
  obtain ⟨q₂, hq₂1, hq₂_le, hq₂_norm⟩ :=
    vinogradov_linear_recurrence (by omega : 1 ≤ H) hη0 hε0 hηH hεη hS'_sub hS'_η hclose_S'
  set q₀ : ℕ := q₂ * q₁
  have hq₀1 : 1 ≤ q₀ := Nat.mul_pos hq₂1 hq₁1
  have hq₀_le : (q₀ : ℝ) ≤ B ^ E₁ := by
    have hq₂B : (q₂ : ℝ) ≤ B ^ (4 * C + 7) := by
      refine hq₂_le.trans ?_
      rw [div_le_iff₀ hη0]
      have h22 : (4 : ℝ) ≤ B ^ 2 :=
        (by norm_num : (4 : ℝ) = 2 ^ 2) ▸ two_pow_le_of_two_le hB2 2
      calc (4 : ℝ) ≤ B ^ 2 := h22
        _ = B ^ (4 * C + 7) * (1 / B ^ (4 * C + 5)) := by
            field_simp [hB_pos.ne']; rw [← pow_add]; congr 1; omega
        _ ≤ B ^ (4 * C + 7) * η := mul_le_mul_of_nonneg_left hη_ge (by positivity)
    calc (q₀ : ℝ) = (q₂ : ℝ) * (q₁ : ℝ) := by dsimp only [q₀]; push_cast; rfl
      _ ≤ B ^ (4 * C + 7) * B ^ (4 * C) :=
          mul_le_mul hq₂B (hq₁_le.trans hM₁_le) (by positivity) (by positivity)
      _ = B ^ (8 * C + 7) := by rw [← pow_add]; congr 1; omega
      _ ≤ B ^ E₁ := pow_le_pow_right₀ (by linarith) (by omega)
  refine ⟨q₀, hq₀1, hq₀_le, ?_⟩
  have hq₀_eq : q₀ • α (d₁ + 1) = (((q₂ : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) := by
    rw [show q₀ = q₂ * q₁ from rfl, mul_smul, ← hβ_mk, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  rw [hq₀_eq]
  have h25 : (32 : ℝ) ≤ B ^ 5 :=
    (by norm_num : (32 : ℝ) = 2 ^ 5) ▸ two_pow_le_of_two_le hB2 5
  calc (N : ℝ) ^ (d₁ + 1) * ‖(((q₂ : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖
    _ ≤ (N : ℝ) ^ (d₁ + 1) * (32 * ε / (η * (H : ℝ))) :=
        mul_le_mul_of_nonneg_left hq₂_norm (by positivity)
    _ = 32 * M₁ * ((N : ℝ) / (η * (H : ℝ))) := by
        dsimp only [ε]; rw [pow_succ]
        field_simp [hN_pos.ne', (by positivity : η * (H : ℝ) ≠ 0)]
    _ ≤ 32 * B ^ (4 * C) * B ^ (4 * C + 11) := by
        have hdiv : (N : ℝ) / (η * (H : ℝ)) ≤ B ^ (4 * C + 11) := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ (by positivity)).mp hηH_ge
          linarith
        gcongr
    _ ≤ B ^ 5 * B ^ (4 * C) * B ^ (4 * C + 11) := by gcongr
    _ = B ^ E₁ := by rw [← pow_add, ← pow_add]; congr 1; omega

private lemma weyl_drop_top_coeff {d₁ C N N' q₀ E₁ : ℕ} {δ : ℝ} {n₀ : ℤ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hN : 1 ≤ N) (hN'1 : 1 ≤ N') (hq₀1 : 1 ≤ q₀)
    (hd₁N : d₁ ≤ N) (hn₀_abs : n₀.natAbs ≤ N)
    (hPN'_lt_N : (d₁ + 1).factorial * q₀ * N' < N)
    (ih : ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 → ∀ (N'' : ℕ), 1 ≤ N'' →
      ∀ (β : ℕ → AddCircle (1 : ℝ)),
        δ' ≤ ‖(N'' : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N'', charExp (binomPoly d₁ β (n : ℤ))‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (2 / δ') ^ C ∧
          smoothnessNorm d₁ N'' (fun n ↦ q • binomPoly d₁ β n) ≤ (2 / δ') ^ C)
    (α : ℕ → AddCircle (1 : ℝ))
    (hN'_le : (N' : ℝ) ≤ (N : ℝ) /
      (((32 * (d₁ + 1).factorial * 3 ^ d₁ * (d₁ + 1) : ℕ) : ℝ) * (2 / δ) ^ (E₁ + 2)))
    (htop : (N : ℝ) ^ (d₁ + 1) * ‖q₀ • α (d₁ + 1)‖ ≤ (2 / δ) ^ E₁)
    (hbr_ge : (7 / 8) * δ ≤ ‖(N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N',
      charExp (binomPoly (d₁ + 1) α
        (n₀ + (m : ℤ) * (((d₁ + 1).factorial * q₀ : ℕ) : ℤ)))‖) :
    ∃ q₃ : ℕ, 1 ≤ q₃ ∧ (q₃ : ℝ) ≤ (2 / δ) ^ (2 * C) ∧
      smoothnessNorm d₁ N' (fun m ↦ binomPoly d₁ (fun j ↦ q₃ • α j)
        (n₀ + m * (((d₁ + 1).factorial * q₀ : ℕ) : ℤ)) +
        q₃ • (Ring.choose n₀ (d₁ + 1) • α (d₁ + 1))) ≤ (2 / δ) ^ (2 * C) := by
  set B : ℝ := 2 / δ
  have hB2 : 2 ≤ B := (le_div_iff₀ hδ0).mpr (by linarith)
  have hB_pos : 0 < B := by linarith
  have hδ_eq : δ = 2 / B := by dsimp only [B]; field_simp [hδ0.ne']
  have hN_pos : (0 : ℝ) < N := by positivity
  set P : ℕ := (d₁ + 1).factorial * q₀
  set D_div : ℕ := 32 * (d₁ + 1).factorial * 3 ^ d₁ * (d₁ + 1)
  have hD_pos : (0 : ℝ) < D_div := by positivity
  let c₀ : AddCircle (1 : ℝ) := Ring.choose n₀ (d₁ + 1) • α (d₁ + 1)
  let Q (m : ℤ) : AddCircle (1 : ℝ) := binomPoly d₁ α (n₀ + m * (P : ℤ)) + c₀
  have hQ_close (m : ℕ) (hm : m ∈ Finset.Icc 1 N') :
      ‖charExp (binomPoly (d₁ + 1) α (n₀ + (m : ℤ) * (P : ℤ))) - charExp (Q (m : ℤ))‖ ≤
        δ / 8 := by
    obtain ⟨D, hD_eq, hD_le⟩ := exists_int_dvd_choose_add_mul (s := d₁) hq₀1 n₀ m
    have hdiff_phase : binomPoly (d₁ + 1) α (n₀ + (m : ℤ) * (P : ℤ)) - Q (m : ℤ) =
        D • (q₀ • α (d₁ + 1)) := by
      dsimp only [Q, c₀]
      rw [binomPoly_def (d₁ + 1), binomPoly_def d₁, Finset.sum_range_succ (n := d₁ + 1)]
      have hsub : (∑ x ∈ Finset.range (d₁ + 1), Ring.choose (n₀ + (m : ℤ) * (P : ℤ)) x • α x +
            Ring.choose (n₀ + (m : ℤ) * (P : ℤ)) (d₁ + 1) • α (d₁ + 1)) -
          (∑ x ∈ Finset.range (d₁ + 1), Ring.choose (n₀ + (m : ℤ) * (P : ℤ)) x • α x +
            Ring.choose n₀ (d₁ + 1) • α (d₁ + 1)) =
          (Ring.choose (n₀ + (m : ℤ) * (P : ℤ)) (d₁ + 1) - Ring.choose n₀ (d₁ + 1)) •
            α (d₁ + 1) := by rw [sub_smul]; abel
      rw [hsub, hD_eq, mul_comm (q₀ : ℤ) D, mul_zsmul, natCast_zsmul]
    rw [show charExp (binomPoly (d₁ + 1) α (n₀ + (m : ℤ) * (P : ℤ))) - charExp (Q (m : ℤ)) =
        charExp (Q (m : ℤ)) * (charExp (D • (q₀ • α (d₁ + 1))) - 1) by
        rw [mul_sub, mul_one, ← charExp_add, ← hdiff_phase, add_sub_cancel],
      norm_mul, norm_charExp, one_mul]
    refine (norm_charExp_sub_one_le _).trans ?_
    have hm_le : m ≤ N' := (Finset.mem_Icc.mp hm).2
    have harg_le : ((n₀.natAbs + m * P + d₁ : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      have hmP : m * P ≤ N := (Nat.mul_le_mul_right P hm_le).trans
        (by rw [mul_comm]; exact hPN'_lt_N.le)
      exact_mod_cast (by omega : n₀.natAbs + m * P + d₁ ≤ 3 * N)
    have hD_bound : (D.natAbs : ℝ) ≤
        (N' : ℝ) * ((d₁ + 1).factorial : ℝ) * (3 ^ d₁ * (N : ℝ) ^ d₁) := by
      refine hD_le.trans ?_
      have h1 : (((n₀.natAbs + m * P + d₁ : ℕ) : ℝ) ^ d₁) ≤ (3 * (N : ℝ)) ^ d₁ :=
        pow_le_pow_left₀ (by positivity) harg_le d₁
      rw [mul_pow] at h1
      have hm_r : (m : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr hm_le
      gcongr
    have h2pi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    calc 2 * Real.pi * ‖D • (q₀ • α (d₁ + 1))‖
      _ ≤ 8 * ((D.natAbs : ℝ) * ‖q₀ • α (d₁ + 1)‖) :=
          mul_le_mul h2pi (norm_zsmul_le_natAbs _ _) (norm_nonneg _) (by positivity)
      _ ≤ 8 * (((N' : ℝ) * ((d₁ + 1).factorial : ℝ) * (3 ^ d₁ * (N : ℝ) ^ d₁)) *
            (B ^ E₁ / (N : ℝ) ^ (d₁ + 1))) := by
          have htop' : ‖q₀ • α (d₁ + 1)‖ ≤ B ^ E₁ / (N : ℝ) ^ (d₁ + 1) :=
            (le_div_iff₀' (by positivity)).mpr htop
          gcongr
      _ = 8 * ((d₁ + 1).factorial : ℝ) * 3 ^ d₁ * B ^ E₁ * ((N' : ℝ) / (N : ℝ)) := by
          rw [pow_succ]; field_simp [hN_pos.ne']
      _ ≤ 8 * ((d₁ + 1).factorial : ℝ) * 3 ^ d₁ * B ^ E₁ *
            (1 / ((D_div : ℝ) * B ^ (E₁ + 2))) := by
          have hNN' : (N' : ℝ) / (N : ℝ) ≤ 1 / ((D_div : ℝ) * B ^ (E₁ + 2)) := by
            rw [div_le_div_iff₀ hN_pos (by positivity), one_mul]
            exact (le_div_iff₀ (by positivity)).mp hN'_le
          gcongr
      _ = 1 / (4 * ((d₁ + 1 : ℕ) : ℝ) * B ^ 2) := by
          have hD_cast : (D_div : ℝ) =
              32 * ((d₁ + 1).factorial : ℝ) * (3 : ℝ) ^ d₁ * ((d₁ + 1 : ℕ) : ℝ) := by
            dsimp only [D_div]; push_cast; ring
          rw [hD_cast, pow_add B E₁ 2]
          field_simp [hB_pos.ne', (by positivity : ((d₁ + 1).factorial : ℝ) ≠ 0),
            (by positivity : ((d₁ + 1 : ℕ) : ℝ) ≠ 0)]
          ring
      _ ≤ 1 / (4 * B) := by
          have h1 : (1 : ℝ) ≤ ((d₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d₁ + 1)
          have h2 : B ≤ B ^ 2 := by nlinarith
          have h3 : 4 * B ≤ 4 * ((d₁ + 1 : ℕ) : ℝ) * B ^ 2 := by nlinarith
          exact one_div_le_one_div_of_le (by positivity) h3
      _ = δ / 8 := by rw [hδ_eq]; field_simp [hB_pos.ne']; ring
  have hQ_avg : δ / 2 ≤ ‖(N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N', charExp (Q (m : ℤ))‖ := by
    have hdiff_le : ‖(N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N',
          charExp (binomPoly (d₁ + 1) α (n₀ + (m : ℤ) * (P : ℤ))) -
        (N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N', charExp (Q (m : ℤ))‖ ≤ δ / 8 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ m ∈ Finset.Icc 1 N',
          (charExp (binomPoly (d₁ + 1) α (n₀ + (m : ℤ) * (P : ℤ))) - charExp (Q (m : ℤ)))‖ ≤
          (N' : ℝ) * (δ / 8) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hQ_close).trans ?_)
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      calc ((N' : ℝ)⁻¹) * ‖∑ m ∈ Finset.Icc 1 N',
            (charExp (binomPoly (d₁ + 1) α (n₀ + (m : ℤ) * (P : ℤ))) - charExp (Q (m : ℤ)))‖
        _ ≤ (N' : ℝ)⁻¹ * ((N' : ℝ) * (δ / 8)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = δ / 8 := by field_simp [(by positivity : (N' : ℝ) ≠ 0)]
    have htri := norm_sub_norm_le
      ((N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N',
        charExp (binomPoly (d₁ + 1) α (n₀ + (m : ℤ) * (P : ℤ))))
      ((N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N', charExp (Q (m : ℤ)))
    linarith
  have hQ_poly : ∃ βQ : ℕ → AddCircle (1 : ℝ), Q = binomPoly d₁ βQ := by
    have h0 : ∀ n : ℤ, iterFwdDiff (d₁ + 1) Q n = 0 := by
      intro n
      have hQ_eq : Q = fun m ↦ binomPoly d₁ (fun j ↦
          ∑ r ∈ Finset.Icc j d₁, Ring.choose n₀ (r - j) • α r) (m * (P : ℤ)) + c₀ :=
        funext fun m ↦ by dsimp only [Q]; rw [add_comm n₀, binomPoly_add_shift]
      rw [hQ_eq, iterFwdDiff_add, iterFwdDiff_const _ (by omega : 1 ≤ d₁ + 1), add_zero]
      simp only [binomPoly_def]
      rw [iterFwdDiff_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [iterFwdDiff_int_smul,
        (intIterFwdDiff_choose_mul P (d₁ + 1) j n).1 (Finset.mem_range.mp hj), zero_zsmul]
    exact ⟨fun j ↦ iterFwdDiff j Q 0, eq_binomPoly_of_iterFwdDiff_eq_zero h0⟩
  obtain ⟨βQ, hβQ⟩ := hQ_poly
  have hQ_avg' : δ / 2 ≤
      ‖(N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N', charExp (binomPoly d₁ βQ (m : ℤ))‖ := by
    simpa [hβQ] using hQ_avg
  obtain ⟨q₃, hq₃1, hq₃_le, hq₃_sm⟩ :=
    ih (δ / 2) (by positivity) (by linarith) N' hN'1 βQ hQ_avg'
  have h4δ : 2 / (δ / 2) ≤ B ^ 2 := by
    rw [div_div_eq_mul_div, show (2 : ℝ) * 2 / δ = 2 * B by dsimp only [B]; ring]
    nlinarith
  have hq₃B : (q₃ : ℝ) ≤ B ^ (2 * C) :=
    hq₃_le.trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h4δ C)
  have hq₃_smB : smoothnessNorm d₁ N' (fun m ↦ q₃ • Q m) ≤ B ^ (2 * C) := by
    rw [hβQ]
    exact hq₃_sm.trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h4δ C)
  have hq₃Q_eq : (fun m : ℤ ↦ q₃ • Q m) =
      fun m : ℤ ↦ binomPoly d₁ (fun j ↦ q₃ • α j) (n₀ + m * (P : ℤ)) + q₃ • c₀ :=
    funext fun m ↦ by dsimp only [Q]; rw [smul_add, nsmul_binomPoly]
  rw [hq₃Q_eq] at hq₃_smB
  exact ⟨q₃, hq₃1, hq₃B, hq₃_smB⟩

private lemma weyl_combine_pullback {d₁ C N N' q₀ q₃ P D_div E₁ E_P E_pb C' : ℕ} {B : ℝ} {n₀ : ℤ}
    (hd₁ : 1 ≤ d₁) (hN : 1 ≤ N) (hP1 : 1 ≤ P) (hN'1 : 1 ≤ N') (hN'N : N' ≤ N)
    (hq₀1 : 1 ≤ q₀) (hq₃1 : 1 ≤ q₃) (hB2 : 2 ≤ B) (hD_pos : 0 < D_div)
    (hn₀_abs : n₀.natAbs ≤ N)
    (hEpb : (d₁ + 2) ^ (d₁ + 1) + d₁ * (D_div + E₁ + 3) +
      d₁ * (2 * d₁ + 1) * (4 * (d₁ + 1) + E_P) + 2 * C ≤ E_pb)
    (hC'1 : E₁ + 2 * C + d₁ * d₁ * E_P ≤ C') (hC'2 : E₁ + E_pb ≤ C')
    (hq₀B : (q₀ : ℝ) ≤ B ^ E₁) (hq₃B : (q₃ : ℝ) ≤ B ^ (2 * C)) (hP_le : (P : ℝ) ≤ B ^ E_P)
    (hN'_ge : (N : ℝ) / (2 * (D_div : ℝ) * B ^ (E₁ + 2)) ≤ (N' : ℝ))
    (α : ℕ → AddCircle (1 : ℝ))
    (htopB : (N : ℝ) ^ (d₁ + 1) * ‖q₀ • α (d₁ + 1)‖ ≤ B ^ E₁)
    (hq₃_smB : smoothnessNorm d₁ N' (fun m ↦ binomPoly d₁ (fun j ↦ q₃ • α j)
      (n₀ + m * (P : ℤ)) + q₃ • (Ring.choose n₀ (d₁ + 1) • α (d₁ + 1))) ≤ B ^ (2 * C)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ B ^ C' ∧
      smoothnessNorm (d₁ + 1) N (fun n ↦ q • binomPoly (d₁ + 1) α n) ≤ B ^ C' := by
  have hB_pos : 0 < B := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hpb := smoothnessNorm_progression_pullback hd₁ hP1 hN'1 hN'N hn₀_abs
    (fun j ↦ q₃ • α j) (q₃ • (Ring.choose n₀ (d₁ + 1) • α (d₁ + 1))) (by positivity) hq₃_smB
  have hpb_bound : smoothnessNorm d₁ N
      (fun n ↦ (P ^ (d₁ * d₁)) • binomPoly d₁ (fun j ↦ q₃ • α j) n) ≤ B ^ E_pb := by
    refine hpb.trans ?_
    have h1 : ((d₁ + 1 : ℝ) * ((d₁ + 2 : ℝ) ^ d₁)) ≤ B ^ ((d₁ + 2) ^ (d₁ + 1)) := by
      have hle : (d₁ + 1) * (d₁ + 2) ^ d₁ ≤ (d₁ + 2) ^ (d₁ + 1) := by
        calc (d₁ + 1) * (d₁ + 2) ^ d₁ ≤ (d₁ + 2) * (d₁ + 2) ^ d₁ :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (d₁ + 2) ^ (d₁ + 1) := (pow_succ' _ _).symm
      have hle_r : ((d₁ + 1 : ℝ) * ((d₁ + 2 : ℝ) ^ d₁)) ≤ (((d₁ + 2) ^ (d₁ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hle
      exact hle_r.trans (natCast_le_pow_of_two_le hB2 _)
    have h2 : ((N : ℝ) / (N' : ℝ)) ^ d₁ ≤ B ^ (d₁ * (D_div + E₁ + 3)) := by
      have hrat : (N : ℝ) / (N' : ℝ) ≤ B ^ (D_div + E₁ + 3) := by
        rw [div_le_iff₀ (by positivity)]
        have h := (div_le_iff₀ (by positivity)).mp hN'_ge
        have h2D : 2 * (D_div : ℝ) * B ^ (E₁ + 2) ≤ B ^ (D_div + E₁ + 3) := by
          calc 2 * (D_div : ℝ) * B ^ (E₁ + 2)
            _ ≤ B * B ^ D_div * B ^ (E₁ + 2) := by
                gcongr; exact natCast_le_pow_of_two_le hB2 D_div
            _ = B ^ (D_div + E₁ + 3) := by rw [← pow_succ', ← pow_add]; congr 1; omega
        calc (N : ℝ) ≤ (N' : ℝ) * (2 * (D_div : ℝ) * B ^ (E₁ + 2)) := by linarith
          _ ≤ (N' : ℝ) * B ^ (D_div + E₁ + 3) := by gcongr
          _ = B ^ (D_div + E₁ + 3) * (N' : ℝ) := mul_comm _ _
      rw [mul_comm d₁, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hrat d₁
    have h3 : (((4 * (d₁ + 1) * P : ℕ) : ℝ) ^ (2 * d₁ + 1)) ^ d₁ ≤
        B ^ (d₁ * (2 * d₁ + 1) * (4 * (d₁ + 1) + E_P)) := by
      have hbase : ((4 * (d₁ + 1) * P : ℕ) : ℝ) ≤ B ^ (4 * (d₁ + 1) + E_P) := by
        rw [Nat.cast_mul, pow_add]
        exact mul_le_mul (natCast_le_pow_of_two_le hB2 _) hP_le (by positivity) (by positivity)
      calc (((4 * (d₁ + 1) * P : ℕ) : ℝ) ^ (2 * d₁ + 1)) ^ d₁
        _ ≤ ((B ^ (4 * (d₁ + 1) + E_P)) ^ (2 * d₁ + 1)) ^ d₁ :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase _) _
        _ = B ^ (d₁ * (2 * d₁ + 1) * (4 * (d₁ + 1) + E_P)) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
    calc ((d₁ + 1 : ℝ) * ((d₁ + 2 : ℝ) ^ d₁)) * ((N : ℝ) / (N' : ℝ)) ^ d₁ *
          (((4 * (d₁ + 1) * P : ℕ) : ℝ) ^ (2 * d₁ + 1)) ^ d₁ * B ^ (2 * C)
      _ ≤ B ^ ((d₁ + 2) ^ (d₁ + 1)) * B ^ (d₁ * (D_div + E₁ + 3)) *
          B ^ (d₁ * (2 * d₁ + 1) * (4 * (d₁ + 1) + E_P)) * B ^ (2 * C) := by gcongr
      _ = B ^ ((d₁ + 2) ^ (d₁ + 1) + d₁ * (D_div + E₁ + 3) +
          d₁ * (2 * d₁ + 1) * (4 * (d₁ + 1) + E_P) + 2 * C) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ B ^ E_pb := pow_le_pow_right₀ (by linarith) hEpb
  set q : ℕ := q₀ * q₃ * P ^ (d₁ * d₁)
  have hq1 : 1 ≤ q := Nat.mul_pos (Nat.mul_pos hq₀1 hq₃1) (Nat.pow_pos hP1)
  have hPsq_le : ((P ^ (d₁ * d₁) : ℕ) : ℝ) ≤ B ^ (d₁ * d₁ * E_P) := by
    rw [Nat.cast_pow, show d₁ * d₁ * E_P = E_P * (d₁ * d₁) by ring, pow_mul B E_P (d₁ * d₁)]
    exact pow_le_pow_left₀ (by positivity) hP_le (d₁ * d₁)
  have hq_le : (q : ℝ) ≤ B ^ C' := by
    calc (q : ℝ) = (q₀ : ℝ) * (q₃ : ℝ) * ((P ^ (d₁ * d₁) : ℕ) : ℝ) := by
          dsimp only [q]; push_cast; ring
      _ ≤ B ^ E₁ * B ^ (2 * C) * B ^ (d₁ * d₁ * E_P) := by gcongr
      _ = B ^ (E₁ + 2 * C + d₁ * d₁ * E_P) := by rw [← pow_add, ← pow_add]
      _ ≤ B ^ C' := pow_le_pow_right₀ (by linarith) hC'1
  refine ⟨q, hq1, hq_le, ?_⟩
  rw [show (fun n ↦ q • binomPoly (d₁ + 1) α n) = binomPoly (d₁ + 1) (fun j ↦ q • α j) from
        funext (nsmul_binomPoly (d₁ + 1) q α),
      smoothnessNorm_le_iff (by positivity)]
  intro j hj
  have hj_b := Finset.mem_Icc.mp hj
  rw [iterFwdDiff_binomPoly_zero hj_b.2]
  by_cases htop : j = d₁ + 1
  · subst htop
    rw [show q = (q₃ * P ^ (d₁ * d₁)) * q₀ by dsimp only [q]; ring, mul_smul]
    have hzm : ‖(q₃ * P ^ (d₁ * d₁)) • (q₀ • α (d₁ + 1))‖ ≤
        ((q₃ * P ^ (d₁ * d₁) : ℕ) : ℝ) * ‖q₀ • α (d₁ + 1)‖ := norm_nsmul_le
    calc (N : ℝ) ^ (d₁ + 1) * ‖_‖
      _ ≤ ((q₃ * P ^ (d₁ * d₁) : ℕ) : ℝ) * ((N : ℝ) ^ (d₁ + 1) * ‖q₀ • α (d₁ + 1)‖) := by
          nlinarith [pow_nonneg hN_pos.le (d₁ + 1)]
      _ ≤ (B ^ (2 * C) * B ^ (d₁ * d₁ * E_P)) * B ^ E₁ := by
          rw [Nat.cast_mul]; gcongr
      _ = B ^ (E₁ + 2 * C + d₁ * d₁ * E_P) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ B ^ C' := pow_le_pow_right₀ (by linarith) hC'1
  · have hjd : j ∈ Finset.Icc 1 d₁ := Finset.mem_Icc.mpr ⟨hj_b.1, by omega⟩
    have hlow := (smoothnessNorm_le_iff (by positivity)).mp hpb_bound j hjd
    rw [show (fun n ↦ (P ^ (d₁ * d₁)) • binomPoly d₁ (fun i ↦ q₃ • α i) n) =
          binomPoly d₁ (fun i ↦ (P ^ (d₁ * d₁) * q₃) • α i) from funext fun n ↦ by
            rw [nsmul_binomPoly]; simp only [mul_smul],
        iterFwdDiff_binomPoly_zero (by omega)] at hlow
    rw [show q = q₀ * (P ^ (d₁ * d₁) * q₃) by dsimp only [q]; ring, mul_smul]
    have hzm : ‖q₀ • ((P ^ (d₁ * d₁) * q₃) • α j)‖ ≤
        (q₀ : ℝ) * ‖(P ^ (d₁ * d₁) * q₃) • α j‖ := norm_nsmul_le
    calc (N : ℝ) ^ j * ‖_‖
      _ ≤ (q₀ : ℝ) * ((N : ℝ) ^ j * ‖(P ^ (d₁ * d₁) * q₃) • α j‖) := by
          nlinarith [pow_nonneg hN_pos.le j]
      _ ≤ B ^ E₁ * B ^ E_pb := mul_le_mul hq₀B hlow (by positivity) (by positivity)
      _ = B ^ (E₁ + E_pb) := (pow_add _ _ _).symm
      _ ≤ B ^ C' := pow_le_pow_right₀ (by linarith) hC'2

/-- **1D Quantitative Weyl Equidistribution** (Green–Tao Prop. 4.3): for every degree $s \ge 1$,
there exists $C \ge 1$ such that for all $\delta \in (0, 1]$, $N \ge 1$, and degree-$s$ binomial
phase polynomial $P = \mathrm{binomPoly}\ s\ \alpha$, if
$\left|N^{-1} \sum_{n=1}^N e(P(n))\right| \ge \delta$, then there exists $1 \le q \le (2/\delta)^C$
with $\|q \cdot P\|_{C^\infty[N]} \le (2/\delta)^C$. -/
theorem weyl_one_dim_dichotomy :
    ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 1 ≤ C ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (N : ℕ), 1 ≤ N →
      ∀ (α : ℕ → AddCircle (1 : ℝ)),
        δ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, charExp (binomPoly s α (n : ℤ))‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (2 / δ) ^ C ∧
          smoothnessNorm s N (fun n ↦ q • binomPoly s α n) ≤ (2 / δ) ^ C
  | 0, hs => absurd hs (by omega)
  | 1, _ => by
    refine ⟨1, le_rfl, fun δ hδ0 hδ1 N hN α hsum ↦ ⟨1, le_rfl, ?_, ?_⟩⟩
    · simp only [Nat.cast_one, pow_one]; rw [le_div_iff₀ hδ0]; linarith
    · rw [pow_one, show (fun n : ℤ ↦ (1 : ℕ) • binomPoly 1 α n) = binomPoly 1 α by
          ext n; simp, smoothnessNorm_binomPoly]
      simp only [Finset.Icc_self, Finset.fold_singleton, pow_one]
      refine max_le ?_ (by positivity)
      by_cases hα1 : α 1 = 0
      · rw [hα1, norm_zero, mul_zero]; positivity
      · have hrew : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, charExp (binomPoly 1 α (n : ℤ))‖ =
            (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, charExp (n • α 1)‖ := by
          have hsum_eq : ∑ n ∈ Finset.Icc 1 N, charExp (binomPoly 1 α (n : ℤ)) =
              charExp (α 0) * ∑ n ∈ Finset.Icc 1 N, charExp (n • α 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [← charExp_add, binomPoly_def, Finset.sum_range_succ, Finset.range_one,
              Finset.sum_singleton, Ring.choose_zero_right, Ring.choose_one_right, one_zsmul,
              natCast_zsmul]
          rw [hsum_eq, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_charExp, one_mul]
        rw [hrew] at hsum
        have hgeom := (norm_sum_charExp_nsmul_le N (α 1)).2 hα1
        have hN_pos : (0 : ℝ) < N := by positivity
        have hα_pos : 0 < ‖α 1‖ := norm_pos_iff.mpr hα1
        have h1 : δ ≤ (N : ℝ)⁻¹ * (1 / (2 * ‖α 1‖)) :=
          hsum.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
        have h2 : δ * (2 * ((N : ℝ) * ‖α 1‖)) ≤ 1 := by
          have h1' : δ ≤ 1 / (2 * ((N : ℝ) * ‖α 1‖)) := by
            convert h1 using 1; field_simp [hN_pos.ne', hα_pos.ne']
          exact (le_div_iff₀ (by positivity)).mp h1'
        rw [le_div_iff₀ hδ0]; nlinarith
  | s + 2, _ => by
    obtain ⟨C, hC1, ih⟩ := weyl_one_dim_dichotomy (s + 1) (by omega)
    set d₁ : ℕ := s + 1
    set E₁ : ℕ := 8 * C + 16
    set D_div : ℕ := 32 * (d₁ + 1).factorial * 3 ^ d₁ * (d₁ + 1)
    set K : ℕ := D_div + E₁ + 8 * C + 25
    set E_P : ℕ := (d₁ + 1).factorial + E₁
    set E_pb : ℕ := (d₁ + 2) ^ (d₁ + 1) + d₁ * (D_div + E₁ + 3) +
      d₁ * (2 * d₁ + 1) * (4 * (d₁ + 1) + E_P) + 2 * C + 2
    set C' : ℕ := max ((d₁ + 1) * K + 1) (E₁ + 2 * C + d₁ * d₁ * E_P + E_pb + 4)
    have hC'_pos : 1 ≤ C' := by dsimp only [C']; omega
    refine ⟨C', hC'_pos, fun δ hδ0 hδ1 N hN α hsum ↦ ?_⟩
    set B : ℝ := 2 / δ
    have hB2 : 2 ≤ B := (le_div_iff₀ hδ0).mpr (by linarith)
    have hB_pos : 0 < B := by linarith
    have hN_pos : (0 : ℝ) < N := by positivity
    by_cases hN_small : (N : ℝ) ≤ B ^ K
    · refine ⟨1, le_rfl, by
        rw [Nat.cast_one]
        exact (by norm_num : (1 : ℝ) ≤ 2).trans
          (hB2.trans (le_self_pow₀ (by linarith) (Nat.ne_of_gt hC'_pos))), ?_⟩
      rw [show (fun n : ℤ ↦ (1 : ℕ) • binomPoly (d₁ + 1) α n) = binomPoly (d₁ + 1) α by
            ext n; simp, smoothnessNorm_le_iff (by positivity)]
      intro j hj
      rw [iterFwdDiff_binomPoly_zero (Finset.mem_Icc.mp hj).2]
      have h1 : (N : ℝ) ^ j ≤ (N : ℝ) ^ (d₁ + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast hN) (Finset.mem_Icc.mp hj).2
      have h2 : (N : ℝ) ^ (d₁ + 1) ≤ (B ^ K) ^ (d₁ + 1) :=
        pow_le_pow_left₀ (by positivity) hN_small (d₁ + 1)
      rw [← pow_mul, mul_comm K] at h2
      calc (N : ℝ) ^ j * ‖α j‖
        _ ≤ (N : ℝ) ^ (d₁ + 1) * (1 / 2) :=
            mul_le_mul h1 (norm_addCircle_le_half _) (norm_nonneg _) (by positivity)
        _ ≤ B ^ ((d₁ + 1) * K) := by
            nlinarith [pow_nonneg hB_pos.le ((d₁ + 1) * K)]
        _ ≤ B ^ C' := pow_le_pow_right₀ (by linarith) (by omega)
    · push Not at hN_small
      have hδ_eq : δ = 2 / B := by dsimp only [B]; field_simp [hδ0.ne']
      have hN_large : B ^ E₁ < (N : ℝ) :=
        (pow_le_pow_right₀ (by linarith) (by omega : E₁ ≤ K)).trans_lt hN_small
      obtain ⟨q₀, hq₀1, hq₀_le, htop_ctrl⟩ :=
        weyl_top_coeff_ctrl (by omega : 1 ≤ d₁) hC1 hδ0 hδ1 hN ih hN_large hsum
      have hq₀B : (q₀ : ℝ) ≤ B ^ E₁ := hq₀_le
      have htopB : (N : ℝ) ^ (d₁ + 1) * ‖q₀ • α (d₁ + 1)‖ ≤ B ^ E₁ := htop_ctrl
      set P : ℕ := (d₁ + 1).factorial * q₀
      have hP1 : 1 ≤ P := Nat.mul_pos (Nat.factorial_pos _) hq₀1
      have hP_le : (P : ℝ) ≤ B ^ E_P := by
        calc (P : ℝ) = ((d₁ + 1).factorial : ℝ) * (q₀ : ℝ) := by dsimp only [P]; push_cast; rfl
          _ ≤ B ^ (d₁ + 1).factorial * B ^ E₁ :=
              mul_le_mul (natCast_le_pow_of_two_le hB2 _) hq₀B (by positivity) (by positivity)
          _ = B ^ E_P := by rw [← pow_add]
      set N' : ℕ := ⌊(N : ℝ) / ((D_div : ℝ) * B ^ (E₁ + 2))⌋₊
      have hD_pos : (0 : ℝ) < D_div := by positivity
      have hratio_N' : 2 ≤ (N : ℝ) / ((D_div : ℝ) * B ^ (E₁ + 2)) := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * ((D_div : ℝ) * B ^ (E₁ + 2))
          _ ≤ B * (B ^ D_div * B ^ (E₁ + 2)) := by
              gcongr; exact natCast_le_pow_of_two_le hB2 D_div
          _ = B ^ (1 + D_div + (E₁ + 2)) := by rw [← pow_add, ← pow_succ']; congr 1; omega
          _ ≤ B ^ K := pow_le_pow_right₀ (by linarith) (by omega)
          _ ≤ (N : ℝ) := hN_small.le
      have hN'1 : 1 ≤ N' := (by omega : 1 ≤ 2).trans (Nat.le_floor hratio_N')
      have hN'_le : (N' : ℝ) ≤ (N : ℝ) / ((D_div : ℝ) * B ^ (E₁ + 2)) :=
        Nat.floor_le (by positivity)
      have hN'_ge : (N : ℝ) / (2 * (D_div : ℝ) * B ^ (E₁ + 2)) ≤ (N' : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((N : ℝ) / ((D_div : ℝ) * B ^ (E₁ + 2)))
        have h1 : (N : ℝ) / ((D_div : ℝ) * B ^ (E₁ + 2)) / 2 ≤ (N' : ℝ) := by linarith
        rwa [div_div, mul_comm ((D_div : ℝ) * B ^ (E₁ + 2)), ← mul_assoc] at h1
      have hPN'_le : ((P * N' : ℕ) : ℝ) ≤ δ * (N : ℝ) / 8 := by
        have hD_ge : 32 * ((d₁ + 1).factorial : ℝ) ≤ (D_div : ℝ) := by
          dsimp only [D_div]
          have : 1 ≤ 3 ^ d₁ * (d₁ + 1) :=
            Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)
          exact_mod_cast (by nlinarith : 32 * (d₁ + 1).factorial ≤
            32 * (d₁ + 1).factorial * 3 ^ d₁ * (d₁ + 1))
        calc ((P * N' : ℕ) : ℝ) = ((d₁ + 1).factorial : ℝ) * (q₀ : ℝ) * (N' : ℝ) := by
              dsimp only [P]; push_cast; ring
          _ ≤ ((d₁ + 1).factorial : ℝ) * B ^ E₁ * ((N : ℝ) / ((D_div : ℝ) * B ^ (E₁ + 2))) := by
              gcongr
          _ = ((d₁ + 1).factorial : ℝ) * (N : ℝ) / ((D_div : ℝ) * B ^ 2) := by
              rw [pow_add B E₁ 2]; field_simp [hB_pos.ne', hD_pos.ne']
          _ ≤ ((d₁ + 1).factorial : ℝ) * (N : ℝ) / ((32 * ((d₁ + 1).factorial : ℝ)) * B ^ 2) := by
              gcongr
          _ = (N : ℝ) / (32 * B ^ 2) := by
              field_simp [(by positivity : ((d₁ + 1).factorial : ℝ) ≠ 0), hB_pos.ne']
          _ ≤ (N : ℝ) / (4 * B) := by
              have h4B : 4 * B ≤ 32 * B ^ 2 := by nlinarith
              exact div_le_div_of_nonneg_left hN_pos.le (by positivity) h4B
          _ = δ * (N : ℝ) / 8 := by rw [hδ_eq]; field_simp [hB_pos.ne']; ring
      have hPN'_lt_N : P * N' < N := by
        have : ((P * N' : ℕ) : ℝ) < (N : ℝ) := hPN'_le.trans_lt (by nlinarith)
        exact_mod_cast this
      have hN'N : N' ≤ N := (Nat.le_mul_of_pos_left N' (by omega : 0 < P)).trans hPN'_lt_N.le
      have hd₁N : d₁ ≤ N := by
        have h1 : (d₁ : ℝ) ≤ B ^ d₁ := natCast_le_pow_of_two_le hB2 d₁
        have hD_ge_d₁ : d₁ + 1 ≤ D_div := by
          dsimp only [D_div]
          have hpos : 0 < 32 * (d₁ + 1).factorial * 3 ^ d₁ :=
            Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _))
              (Nat.one_le_pow _ _ (by omega))
          exact Nat.le_mul_of_pos_left (d₁ + 1) hpos
        have h2 : B ^ d₁ ≤ B ^ K := pow_le_pow_right₀ (by linarith) (by omega)
        exact_mod_cast (by linarith : (d₁ : ℝ) ≤ (N : ℝ))
      obtain ⟨n₀, hn₀_abs, hbr_ge⟩ := avg_progression_pigeonhole hP1 hN'1 hδ0 hδ1 hPN'_le
        (fun n ↦ (norm_charExp (binomPoly (d₁ + 1) α n)).le) hsum
      obtain ⟨q₃, hq₃1, hq₃B, hq₃_smB⟩ := weyl_drop_top_coeff hδ0 hδ1 hN hN'1 hq₀1 hd₁N hn₀_abs
        hPN'_lt_N ih α hN'_le htopB hbr_ge
      exact weyl_combine_pullback (E_pb := E_pb) (by omega : 1 ≤ d₁) hN hP1 hN'1 hN'N hq₀1 hq₃1 hB2
        (by exact_mod_cast hD_pos : 0 < D_div) hn₀_abs (by omega) (by omega) (by omega)
        hq₀B hq₃B hP_le hN'_ge α htopB hq₃_smB

end AddCircle
