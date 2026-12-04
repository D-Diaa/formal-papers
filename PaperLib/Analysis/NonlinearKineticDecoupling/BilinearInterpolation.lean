module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DiscreteDecoupling

/-!
# Bilinear Interpolation, Subdivision, and Parabolic Rescaling

This module establishes the three structural inequalities for the discrete `p`-adic decoupling
constants `D_k(p, N)` and bilinear constants `B_r(p, k, N; a, b)`: trivial subdivision, two-sided
Hölder interpolation, and parabolic rescaling along residue classes modulo `p^h`.

## Main declarations

* `MeasureTheory.padicBilinearConst_subdivide`: refining residue scales `(a₀, b₀) ≤ (a, b)`
  increases `B_r` by at most `p ^ ((a - a₀) + (b - b₀))`.
* `MeasureTheory.padicBilinearConst_holder_step`, `MeasureTheory.padicBilinearConst_one_holder`:
  two-sided Hölder interpolation of `B_r` between `B_{r-1}` and `B_{k-r}` (and between
  `D_k(N - b)` and `B_{k-1}` at `r = 1`).
* `MeasureTheory.padicDecoupling_parabolic`, `MeasureTheory.padicBilinearConst_le_parabolic`,
  `MeasureTheory.padicBilinear_parabolic`: parabolic rescaling of residue classes `ξ mod p^h`
  down to modulus `p ^ (k * (N - h))` by averaging over polynomial frequency shifts.
-/

public section

namespace MeasureTheory

/-! ### Section 1: Trivial Subdivision and Two-Sided Hölder Interpolation -/

private lemma bilinear_exponents_props {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) :
    1 ≤ k ∧ 0 < k * (k + 1) ∧ 0 < r * (r + 1) ∧ r * (r + 1) < k * (k + 1) :=
  ⟨by omega, Nat.mul_pos (by omega) (Nat.succ_pos k), Nat.mul_pos hr1 (Nat.succ_pos r),
    Nat.mul_lt_mul_of_lt_of_le hrk (Nat.add_le_add_right hrk.le 1) (Nat.succ_pos k)⟩

/-- Trivial subdivision inequality for bilinear decoupling constants:
increasing scales from `(a₀, b₀)` to `(a, b)` loses at most `p ^ ((a - a₀) + (b - b₀))`. -/
theorem padicBilinearConst_subdivide (p k r N a₀ b₀ a b : ℕ) [NeZero p]
    (hr1 : 1 ≤ r) (hrk : r < k) (ha₀1 : 1 ≤ a₀) (hb₀1 : 1 ≤ b₀)
    (ha₀a : a₀ ≤ a) (ha : a ≤ N) (hb₀b : b₀ ≤ b) (hb : b ≤ N) :
    padicBilinearConst p k r N a₀ b₀ ≤
      (p : ℝ) ^ ((a - a₀) + (b - b₀)) * padicBilinearConst p k r N a b := by
  set q : ℕ := k * (k + 1)
  set er : ℕ := r * (r + 1)
  set dr : ℕ := q - er
  obtain ⟨hk, hqpos, her_pos, her_lt⟩ := bilinear_exponents_props hr1 hrk
  have hdr_pos : 0 < dr := Nat.sub_pos_of_lt her_lt
  have her_even : 2 ∣ er := Nat.even_mul_succ_self r |>.two_dvd
  have hq_even : 2 ∣ q := Nat.even_mul_succ_self k |>.two_dvd
  have hdr_even : 2 ∣ dr := Nat.dvd_sub hq_even her_even
  have her2 : 1 ≤ er / 2 := by obtain ⟨m, hm⟩ := her_even; omega
  have hdr2 : 1 ≤ dr / 2 := by obtain ⟨m, hm⟩ := hdr_even; omega
  have hdiv_pa0 : p ∣ p ^ a₀ := dvd_pow_self p (by omega)
  have hdiv_pb0 : p ∣ p ^ b₀ := dvd_pow_self p (by omega)
  apply padicBilinearConst_le_of_forall p k r N a₀ b₀
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (padicBilinearConst_nonneg _ _ _ _ _ _))
  intro f ξ η hsep
  let Sa : Finset (ZMod (p ^ a)) :=
    Finset.univ.filter (fun ξ' : ZMod (p ^ a) ↦ ξ'.val % p ^ a₀ = ξ.val % p ^ a₀)
  let Sb : Finset (ZMod (p ^ b)) :=
    Finset.univ.filter (fun η' : ZMod (p ^ b) ↦ η'.val % p ^ b₀ = η.val % p ^ b₀)
  have hsplit : ∀ (m₀ m e : ℕ), m₀ ≤ m → 0 < e → ∀ (ζ : ZMod (p ^ m₀))
      (c : Fin k → ZMod (p ^ (k * N))),
      ‖padicExt p k N (padicRestrict p k N m₀ ζ f) c‖ ^ e ≤
        ((p ^ (m - m₀) : ℕ) : ℝ) ^ (e - 1) *
          ∑ ζ' ∈ Finset.univ.filter (fun ζ' : ZMod (p ^ m) ↦ ζ'.val % p ^ m₀ = ζ.val % p ^ m₀),
            ‖padicExt p k N (padicRestrict p k N m ζ' f) c‖ ^ e := by
    intro m₀ m e hm₀m he ζ c
    have hfun : padicRestrict p k N m₀ ζ f = fun n ↦ ∑ ζ' ∈ Finset.univ.filter
        (fun ζ' : ZMod (p ^ m) ↦ ζ'.val % p ^ m₀ = ζ.val % p ^ m₀),
        padicRestrict p k N m ζ' f n := by
      ext n; exact (padicRestrict_subdivide p k N m₀ m hm₀m ζ f n).symm
    have htri : ‖padicExt p k N (padicRestrict p k N m₀ ζ f) c‖ ≤
        ∑ ζ' ∈ Finset.univ.filter (fun ζ' : ZMod (p ^ m) ↦ ζ'.val % p ^ m₀ = ζ.val % p ^ m₀),
          ‖padicExt p k N (padicRestrict p k N m ζ' f) c‖ := by
      rw [hfun, padicExt_sum]; exact norm_sum_le _ _
    calc ‖padicExt p k N (padicRestrict p k N m₀ ζ f) c‖ ^ e
        ≤ _ ^ e := pow_le_pow_left₀ (norm_nonneg _) htri e
      _ ≤ _ := finset_sum_pow_le_card_pow_mul_sum_pow _ he _ (fun _ _ ↦ norm_nonneg _)
      _ = _ := by rw [card_filter_zmod_mod p m₀ m hm₀m ζ]
  have hBpow : ∀ ξ' ∈ Sa, ∀ η' ∈ Sb,
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η' f) c‖ ^ dr) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) ≤
        padicBilinearConst p k r N a b ^ q *
          padicClassL2Norm p k N a ξ' f ^ er *
          padicClassL2Norm p k N b η' f ^ dr := by
    intro ξ' hξ' η' hη'
    simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hξ' hη'
    have hsep' : ξ'.val % p ≠ η'.val % p := by
      have h1 : ξ'.val % p = ξ.val % p := by
        simpa only [Nat.mod_mod_of_dvd _ hdiv_pa0] using congrArg (· % p) hξ'
      have h2 : η'.val % p = η.val % p := by
        simpa only [Nat.mod_mod_of_dvd _ hdiv_pb0] using congrArg (· % p) hη'
      rw [h1, h2]; exact hsep
    have hbil := padicBilinear_le_padicBilinearConst p k r N a b hr1 hrk ha hb f ξ' η' hsep'
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
        (Nat.cast_nonneg _)) _) hbil (Nat.cast_nonneg q)
    rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
      Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hpow
    exact hpow
  have hsumL2 : ∀ (m₀ m e : ℕ), m₀ ≤ m → 2 ∣ e → 1 ≤ e / 2 → ∀ (ζ : ZMod (p ^ m₀)),
      ∑ ζ' ∈ Finset.univ.filter (fun ζ' : ZMod (p ^ m) ↦ ζ'.val % p ^ m₀ = ζ.val % p ^ m₀),
        padicClassL2Norm p k N m ζ' f ^ e ≤ padicClassL2Norm p k N m₀ ζ f ^ e := by
    intro m₀ m e hm₀m heven he2 ζ
    have heq : ∀ ζ', padicClassL2Norm p k N m ζ' f ^ e =
        (padicClassL2Norm p k N m ζ' f ^ 2) ^ (e / 2) := fun ζ' ↦ by
      rw [← pow_mul, Nat.mul_div_cancel' heven]
    simp_rw [heq]
    calc ∑ ζ' ∈ Finset.univ.filter (fun ζ' : ZMod (p ^ m) ↦ ζ'.val % p ^ m₀ = ζ.val % p ^ m₀),
          (padicClassL2Norm p k N m ζ' f ^ 2) ^ (e / 2)
        ≤ _ ^ (e / 2) := finset_sum_pow_le_pow_sum _ he2 _ (fun _ _ ↦ sq_nonneg _)
      _ = (padicClassL2Norm p k N m₀ ζ f ^ 2) ^ (e / 2) := by
          rw [padicClassL2Norm_partition p k N m₀ m hm₀m ζ f]
      _ = padicClassL2Norm p k N m₀ ζ f ^ e := by rw [← pow_mul, Nat.mul_div_cancel' heven]
  have havg_le :
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a₀ ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b₀ η f) c‖ ^ dr) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) ≤
        ((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) * ((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) *
          padicBilinearConst p k r N a b ^ q *
          padicClassL2Norm p k N a₀ ξ f ^ er *
          padicClassL2Norm p k N b₀ η f ^ dr := by
    calc (∑ c : Fin k → ZMod (p ^ (k * N)),
            ‖padicExt p k N (padicRestrict p k N a₀ ξ f) c‖ ^ er *
            ‖padicExt p k N (padicRestrict p k N b₀ η f) c‖ ^ dr) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)
        ≤ (∑ c : Fin k → ZMod (p ^ (k * N)),
            (((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) *
              ∑ ξ' ∈ Sa, ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖ ^ er) *
            (((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) *
              ∑ η' ∈ Sb, ‖padicExt p k N (padicRestrict p k N b η' f) c‖ ^ dr)) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦
            mul_le_mul (hsplit a₀ a er ha₀a her_pos ξ c) (hsplit b₀ b dr hb₀b hdr_pos η c)
              (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
                (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)))
            (Nat.cast_nonneg _)
      _ = ((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) * ((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) *
            ∑ ξ' ∈ Sa, ∑ η' ∈ Sb,
              ((∑ c : Fin k → ZMod (p ^ (k * N)),
                  ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖ ^ er *
                  ‖padicExt p k N (padicRestrict p k N b η' f) c‖ ^ dr) /
                (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) := by
          simp_rw [← Finset.sum_div]
          have hreorder : ∀ c : Fin k → ZMod (p ^ (k * N)),
              (((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) *
                ∑ ξ' ∈ Sa, ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖ ^ er) *
              (((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) *
                ∑ η' ∈ Sb, ‖padicExt p k N (padicRestrict p k N b η' f) c‖ ^ dr) =
              ((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) * ((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) *
                ∑ ξ' ∈ Sa, ∑ η' ∈ Sb,
                  ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖ ^ er *
                  ‖padicExt p k N (padicRestrict p k N b η' f) c‖ ^ dr := fun c ↦ by
            rw [← Finset.sum_mul_sum]; ring
          simp_rw [hreorder]
          rw [← Finset.mul_sum, mul_div_assoc]
          congr 2
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) * ((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) *
            ∑ ξ' ∈ Sa, ∑ η' ∈ Sb,
              (padicBilinearConst p k r N a b ^ q *
                padicClassL2Norm p k N a ξ' f ^ er *
                padicClassL2Norm p k N b η' f ^ dr) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
          exact Finset.sum_le_sum fun ξ' hξ' ↦ Finset.sum_le_sum fun η' hη' ↦
            hBpow ξ' hξ' η' hη'
      _ = ((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) * ((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) *
            padicBilinearConst p k r N a b ^ q *
            (∑ ξ' ∈ Sa, padicClassL2Norm p k N a ξ' f ^ er) *
            (∑ η' ∈ Sb, padicClassL2Norm p k N b η' f ^ dr) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ ≤ ((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) * ((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) *
            padicBilinearConst p k r N a b ^ q *
            padicClassL2Norm p k N a₀ ξ f ^ er *
            padicClassL2Norm p k N b₀ η f ^ dr := by
          have hfac0 : 0 ≤ ((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) *
              ((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) * padicBilinearConst p k r N a b ^ q :=
            mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
              (pow_nonneg (Nat.cast_nonneg _) _))
              (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hsumL2 a₀ a er ha₀a her_even her2 ξ) hfac0)
            (hsumL2 b₀ b dr hb₀b hdr_even hdr2 η)
            (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
            (mul_nonneg hfac0 (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hpre_le : ((p ^ (a - a₀) : ℕ) : ℝ) ^ (er - 1) * ((p ^ (b - b₀) : ℕ) : ℝ) ^ (dr - 1) ≤
      ((p : ℝ) ^ ((a - a₀) + (b - b₀))) ^ q := by
    have hpa1 : (1 : ℝ) ≤ (p : ℝ) ^ (a - a₀) := one_le_pow₀ hp1
    have hpb1 : (1 : ℝ) ≤ (p : ℝ) ^ (b - b₀) := one_le_pow₀ hp1
    rw [Nat.cast_pow, Nat.cast_pow, pow_add, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hpa1 (by omega)) (pow_le_pow_right₀ hpb1 (by omega))
      (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _)
  have havg_le2 :
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a₀ ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b₀ η f) c‖ ^ dr) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) ≤
        (((p : ℝ) ^ ((a - a₀) + (b - b₀)) * padicBilinearConst p k r N a b) ^ q) *
          padicClassL2Norm p k N a₀ ξ f ^ er *
          padicClassL2Norm p k N b₀ η f ^ dr := by
    refine havg_le.trans ?_
    rw [mul_pow]
    have hnonneg : 0 ≤ padicBilinearConst p k r N a b ^ q *
        padicClassL2Norm p k N a₀ ξ f ^ er * padicClassL2Norm p k N b₀ η f ^ dr :=
      mul_nonneg (mul_nonneg (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
        (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
        (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
    have hmul := mul_le_mul_of_nonneg_right hpre_le hnonneg
    simpa only [mul_assoc] using hmul
  have hroot := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _))
    havg_le2 (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  have hC0 : 0 ≤ (p : ℝ) ^ ((a - a₀) + (b - b₀)) * padicBilinearConst p k r N a b :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (padicBilinearConst_nonneg _ _ _ _ _ _)
  rw [Real.mul_rpow (mul_nonneg (pow_nonneg hC0 _)
      (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
      (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
    Real.mul_rpow (pow_nonneg hC0 _) (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
    ← Real.rpow_natCast _ q, ← Real.rpow_natCast _ er, ← Real.rpow_natCast _ dr,
    ← Real.rpow_mul hC0, ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
    ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
    mul_one_div, mul_one_div] at hroot
  exact hroot

/-- Two-sided Hölder interpolation for `2 ≤ r < k`:
`B_r(a, b) ≤ B_{r - 1}(a, b)^((k - r)/(k - r + 1)) * B_{k - r}(b, a)^(1/(k - r + 1))`. -/
theorem padicBilinearConst_holder_step (p k r N a b : ℕ) [NeZero p]
    (hr2 : 2 ≤ r) (hrk : r < k) (ha : a ≤ N) (hb : b ≤ N) :
    padicBilinearConst p k r N a b ≤
      padicBilinearConst p k (r - 1) N a b ^ (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
      padicBilinearConst p k (k - r) N b a ^ ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) := by
  set q : ℕ := k * (k + 1)
  set er : ℕ := r * (r + 1)
  set er1 : ℕ := (r - 1) * (r - 1 + 1)
  set ekr : ℕ := (k - r) * (k - r + 1)
  have hk : 1 ≤ k := by omega
  have hqpos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hkr_pos : 0 < k - r := Nat.sub_pos_of_lt hrk
  have hkr1_pos : 0 < k - r + 1 := Nat.succ_pos _
  set α : ℝ := ((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)
  have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr hkr_pos) (Nat.cast_pos.mpr hkr1_pos)
  have hα1 : α < 1 := (div_lt_one (Nat.cast_pos.mpr hkr1_pos)).mpr (by
    exact_mod_cast Nat.lt_succ_self (k - r))
  have h1α : 1 - α = (1 : ℝ) / ((k - r + 1 : ℕ) : ℝ) := by
    have hne : ((k - r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkr1_pos.ne'
    simp only [α, Nat.cast_add, Nat.cast_one]
    field_simp [hne]; ring
  have her1_le : er1 ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have hekr_le : ekr ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have her_le : er ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have hcomb1 : α * (er1 : ℝ) + (1 - α) * ((q - ekr : ℕ) : ℝ) = (er : ℝ) := by
    rw [h1α, Nat.cast_sub hekr_le]
    have hkr_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk.le
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hne : (k : ℝ) - (r : ℝ) + 1 ≠ 0 := by
      have : (r : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hrk
      linarith
    simp only [α, er, er1, ekr, q, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hkr_cast, hr1_cast]
    field_simp [hne]; ring
  have hcomb2 : α * ((q - er1 : ℕ) : ℝ) + (1 - α) * (ekr : ℝ) = ((q - er : ℕ) : ℝ) := by
    rw [Nat.cast_sub her1_le, Nat.cast_sub her_le]
    have h1 := hcomb1
    rw [Nat.cast_sub hekr_le] at h1
    linarith
  apply padicBilinearConst_le_of_forall p k r N a b
    (mul_nonneg (Real.rpow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
      (Real.rpow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _))
  intro f ξ η hsep
  have hterm : ∀ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er) =
      (‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er1 *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er1)) ^ α *
      (‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ ekr *
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (q - ekr)) ^ (1 - α) := by
    intro c
    set A := ‖padicExt p k N (padicRestrict p k N a ξ f) c‖
    set B := ‖padicExt p k N (padicRestrict p k N b η f) c‖
    have hA0 : 0 ≤ A := norm_nonneg _
    have hB0 : 0 ≤ B := norm_nonneg _
    rw [Real.mul_rpow (pow_nonneg hA0 _) (pow_nonneg hB0 _),
      Real.mul_rpow (pow_nonneg hB0 _) (pow_nonneg hA0 _),
      ← Real.rpow_natCast A er1, ← Real.rpow_natCast B (q - er1),
      ← Real.rpow_natCast B ekr, ← Real.rpow_natCast A (q - ekr),
      ← Real.rpow_mul hA0, ← Real.rpow_mul hB0,
      ← Real.rpow_mul hB0, ← Real.rpow_mul hA0]
    by_cases hA : A = 0
    · rw [hA]
      have her_ne : er ≠ 0 := (Nat.mul_pos (by omega) (Nat.succ_pos r)).ne'
      have hqekr_pos : 0 < q - ekr :=
        Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (Nat.succ_pos k))
      have hexp : ((q - ekr : ℕ) : ℝ) * (1 - α) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hqekr_pos.ne') (sub_ne_zero.mpr hα1.ne')
      rw [zero_pow her_ne, zero_mul, Real.zero_rpow hexp, mul_zero, mul_zero]
    · by_cases hB : B = 0
      · rw [hB]
        have hqer_pos : 0 < q - er :=
          Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le hrk (by omega) (Nat.succ_pos k))
        have hekr_pos : 0 < ekr := Nat.mul_pos hkr_pos (Nat.succ_pos _)
        have hexp : (ekr : ℝ) * (1 - α) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hekr_pos.ne') (sub_ne_zero.mpr hα1.ne')
        rw [zero_pow hqer_pos.ne', mul_zero, Real.zero_rpow hexp, zero_mul, mul_zero]
      · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
        have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
        calc A ^ er * B ^ (q - er)
            = A ^ (er : ℝ) * B ^ ((q - er : ℕ) : ℝ) := by
              rw [Real.rpow_natCast, Real.rpow_natCast]
          _ = A ^ ((er1 : ℝ) * α + ((q - ekr : ℕ) : ℝ) * (1 - α)) *
              B ^ (((q - er1 : ℕ) : ℝ) * α + (ekr : ℝ) * (1 - α)) := by
              congr 2 <;> linarith [hcomb1, hcomb2]
          _ = (A ^ ((er1 : ℝ) * α) * A ^ (((q - ekr : ℕ) : ℝ) * (1 - α))) *
              (B ^ (((q - er1 : ℕ) : ℝ) * α) * B ^ ((ekr : ℝ) * (1 - α))) := by
              rw [Real.rpow_add hApos, Real.rpow_add hBpos]
          _ = (A ^ ((er1 : ℝ) * α) * B ^ (((q - er1 : ℕ) : ℝ) * α)) *
              (B ^ ((ekr : ℝ) * (1 - α)) * A ^ (((q - ekr : ℕ) : ℝ) * (1 - α))) := by ring
  change ((∑ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) / _) ^ (1 / (q : ℝ)) ≤ _
  simp_rw [hterm]
  have hhold := avg_holder_le hα0 hα1
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er1 *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er1))
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ ekr *
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (q - ekr))
    (fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
    (fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (pow_nonneg (norm_nonneg _) _)) _)
        (Real.rpow_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
          (pow_nonneg (norm_nonneg _) _)) _)) (Nat.cast_nonneg _))
    hhold (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  set I1 := (∑ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er1 *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er1)) /
    (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)
  set I2 := (∑ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ ekr *
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (q - ekr)) /
    (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)
  have hI1_0 : 0 ≤ I1 := div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  have hI2_0 : 0 ≤ I2 := div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  rw [Real.mul_rpow (Real.rpow_nonneg hI1_0 _) (Real.rpow_nonneg hI2_0 _),
    ← Real.rpow_mul hI1_0, ← Real.rpow_mul hI2_0,
    mul_comm α, mul_comm (1 - α),
    Real.rpow_mul hI1_0, Real.rpow_mul hI2_0] at hpow
  have hB1 := padicBilinear_le_padicBilinearConst p k (r - 1) N a b (by omega) (by omega)
    ha hb f ξ η hsep
  have hB2 := padicBilinear_le_padicBilinearConst p k (k - r) N b a (by omega) (by omega)
    hb ha f η ξ hsep.symm
  have hmul := mul_le_mul
    (Real.rpow_le_rpow (Real.rpow_nonneg hI1_0 _) hB1 hα0.le)
    (Real.rpow_le_rpow (Real.rpow_nonneg hI2_0 _) hB2 (sub_nonneg.mpr hα1.le))
    (Real.rpow_nonneg (Real.rpow_nonneg hI2_0 _) _)
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _)
      (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
      (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)) _)
  refine (hpow.trans hmul).trans_eq ?_
  set Lξ := padicClassL2Norm p k N a ξ f
  set Lη := padicClassL2Norm p k N b η f
  have hLξ0 : 0 ≤ Lξ := padicClassL2Norm_nonneg _ _ _ _ _ _
  have hLη0 : 0 ≤ Lη := padicClassL2Norm_nonneg _ _ _ _ _ _
  rw [Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLξ0 _))
      (Real.rpow_nonneg hLη0 _),
    Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLξ0 _),
    Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLη0 _))
      (Real.rpow_nonneg hLξ0 _),
    Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLη0 _),
    ← Real.rpow_mul hLξ0, ← Real.rpow_mul hLη0, ← Real.rpow_mul hLη0, ← Real.rpow_mul hLξ0,
    h1α]
  have hLξ_comb : Lξ ^ ((er1 : ℝ) / (q : ℝ) * α) *
      Lξ ^ (((q - ekr : ℕ) : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ))) =
      Lξ ^ ((er : ℝ) / (q : ℝ)) := by
    have hexp : (er1 : ℝ) / (q : ℝ) * α +
        ((q - ekr : ℕ) : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) =
        (er : ℝ) / (q : ℝ) := by
      rw [← h1α, ← hcomb1]; ring
    by_cases h0 : Lξ = 0
    · rw [h0]
      have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
      have h1 : (er : ℝ) / (q : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hqne
      have hqekr_pos : 0 < q - ekr :=
        Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (Nat.succ_pos k))
      have h2 : ((q - ekr : ℕ) : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ≠ 0 :=
        mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hqekr_pos.ne') hqne)
          (one_div_ne_zero (Nat.cast_ne_zero.mpr hkr1_pos.ne'))
      rw [Real.zero_rpow h2, mul_zero, Real.zero_rpow h1]
    · rw [← Real.rpow_add (lt_of_le_of_ne hLξ0 (Ne.symm h0)), hexp]
  have hLη_comb : Lη ^ (((q - er1 : ℕ) : ℝ) / (q : ℝ) * α) *
      Lη ^ ((ekr : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ))) =
      Lη ^ (((q - er : ℕ) : ℝ) / (q : ℝ)) := by
    have hexp : ((q - er1 : ℕ) : ℝ) / (q : ℝ) * α +
        (ekr : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) =
        ((q - er : ℕ) : ℝ) / (q : ℝ) := by
      rw [← h1α, ← hcomb2]; ring
    by_cases h0 : Lη = 0
    · rw [h0]
      have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
      have hqer_pos : 0 < q - er :=
        Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le hrk (by omega) (Nat.succ_pos k))
      have h1 : ((q - er : ℕ) : ℝ) / (q : ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hqer_pos.ne') hqne
      have hekr_pos : 0 < ekr := Nat.mul_pos hkr_pos (Nat.succ_pos _)
      have h2 : (ekr : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ≠ 0 :=
        mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hekr_pos.ne') hqne)
          (one_div_ne_zero (Nat.cast_ne_zero.mpr hkr1_pos.ne'))
      rw [Real.zero_rpow h2, mul_zero, Real.zero_rpow h1]
    · rw [← Real.rpow_add (lt_of_le_of_ne hLη0 (Ne.symm h0)), hexp]
  calc
    padicBilinearConst p k (r - 1) N a b ^ α * Lξ ^ ((er1 : ℝ) / (q : ℝ) * α) *
        Lη ^ (((q - er1 : ℕ) : ℝ) / (q : ℝ) * α) *
      (padicBilinearConst p k (k - r) N b a ^ ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
        Lη ^ ((ekr : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ))) *
        Lξ ^ (((q - ekr : ℕ) : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ))))
        = padicBilinearConst p k (r - 1) N a b ^ α *
          padicBilinearConst p k (k - r) N b a ^ ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
          (Lξ ^ ((er1 : ℝ) / (q : ℝ) * α) *
            Lξ ^ (((q - ekr : ℕ) : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)))) *
          (Lη ^ (((q - er1 : ℕ) : ℝ) / (q : ℝ) * α) *
            Lη ^ ((ekr : ℝ) / (q : ℝ) * ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)))) := by ring
    _ = _ := by rw [hLξ_comb, hLη_comb]

/-- Hölder interpolation at `r = 1` before applying parabolic rescaling on the `η`-class. -/
private theorem padicBilinear_one_holder_aux (p k N a b : ℕ) [NeZero p]
    (hk2 : 2 ≤ k) (ha : a ≤ N) (hb : b ≤ N)
    (f : ZMod (p ^ (k * N)) → ℂ) (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b))
    (hsep : ξ.val % p ≠ η.val % p) :
    ((∑ c : Fin k → ZMod (p ^ (k * N)),
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (1 * (1 + 1)) *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (k * (k + 1) - 1 * (1 + 1))) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
        ((1 : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤
      avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N (padicRestrict p k N b η f)) ^
          (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
        (padicBilinearConst p k (k - 1) N b a *
          padicClassL2Norm p k N b η f ^
            ((((k - 1) * (k - 1 + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
          padicClassL2Norm p k N a ξ f ^
            (((k * (k + 1) - (k - 1) * (k - 1 + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ))) ^
          ((1 : ℝ) / (k : ℝ)) := by
  set q : ℕ := k * (k + 1)
  set ek1 : ℕ := (k - 1) * (k - 1 + 1)
  have hkpos : 0 < k := by omega
  have hqpos : 0 < q := Nat.mul_pos hkpos (Nat.succ_pos k)
  set α : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ)
  have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hkpos)
  have hα1 : α < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hkpos)).mpr (by exact_mod_cast (by omega : k - 1 < k))
  have h1α : 1 - α = (1 : ℝ) / (k : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    simp only [α, hk1]; field_simp [hk_ne]; ring
  have hek1_le : ek1 ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have hq2_le : 2 ≤ q := by change 2 ≤ k * (k + 1); nlinarith
  have hcomb1 : (1 - α) * ((q - ek1 : ℕ) : ℝ) = 2 := by
    rw [h1α, Nat.cast_sub hek1_le]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    simp only [ek1, q, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hk1]
    field_simp [hk_ne]; ring
  have hcomb2 : α * (q : ℝ) + (1 - α) * (ek1 : ℝ) = ((q - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hq2_le, Nat.cast_ofNat]
    have h1 := hcomb1
    rw [Nat.cast_sub hek1_le] at h1
    linarith
  have hterm : ∀ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (1 * (1 + 1)) *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - 1 * (1 + 1)) =
      (‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ q) ^ α *
      (‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ ek1 *
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (q - ek1)) ^ (1 - α) := by
    intro c
    set A := ‖padicExt p k N (padicRestrict p k N a ξ f) c‖
    set B := ‖padicExt p k N (padicRestrict p k N b η f) c‖
    have hA0 : 0 ≤ A := norm_nonneg _
    have hB0 : 0 ≤ B := norm_nonneg _
    rw [Real.mul_rpow (pow_nonneg hB0 _) (pow_nonneg hA0 _),
      ← Real.rpow_natCast B q, ← Real.rpow_natCast B ek1, ← Real.rpow_natCast A (q - ek1),
      ← Real.rpow_mul hB0, ← Real.rpow_mul hB0, ← Real.rpow_mul hA0]
    by_cases hA : A = 0
    · rw [hA]
      have hqek1_pos : 0 < q - ek1 :=
        Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (Nat.succ_pos k))
      have hexp : ((q - ek1 : ℕ) : ℝ) * (1 - α) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hqek1_pos.ne') (sub_ne_zero.mpr hα1.ne')
      rw [zero_pow (by decide), zero_mul, Real.zero_rpow hexp, mul_zero, mul_zero]
    · by_cases hB : B = 0
      · rw [hB]
        have hq2_pos : 0 < q - 2 := Nat.sub_pos_of_lt (by change 2 < k * (k + 1); nlinarith)
        have hek1_pos : 0 < ek1 := Nat.mul_pos (by omega) (by omega)
        have hexp : (ek1 : ℝ) * (1 - α) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hek1_pos.ne') (sub_ne_zero.mpr hα1.ne')
        rw [show 1 * (1 + 1) = 2 from rfl, zero_pow hq2_pos.ne', mul_zero,
          Real.zero_rpow hexp, zero_mul, mul_zero]
      · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
        have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
        calc A ^ (1 * (1 + 1)) * B ^ (q - 1 * (1 + 1))
            = A ^ (2 : ℝ) * B ^ ((q - 2 : ℕ) : ℝ) := by
              rw [show 1 * (1 + 1) = 2 from rfl, Real.rpow_two, Real.rpow_natCast]
          _ = A ^ (((q - ek1 : ℕ) : ℝ) * (1 - α)) *
              B ^ ((q : ℝ) * α + (ek1 : ℝ) * (1 - α)) := by
              congr 2 <;> linarith [hcomb1, hcomb2]
          _ = A ^ (((q - ek1 : ℕ) : ℝ) * (1 - α)) *
              (B ^ ((q : ℝ) * α) * B ^ ((ek1 : ℝ) * (1 - α))) := by
              rw [Real.rpow_add hBpos]
          _ = B ^ ((q : ℝ) * α) *
              (B ^ ((ek1 : ℝ) * (1 - α)) * A ^ (((q - ek1 : ℕ) : ℝ) * (1 - α))) := by ring
  change ((∑ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (1 * (1 + 1)) *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - 1 * (1 + 1))) / _) ^ (1 / (q : ℝ)) ≤ _
  simp_rw [hterm]
  have hhold := avg_holder_le hα0 hα1
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ q)
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ ek1 *
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (q - ek1))
    (fun _ ↦ pow_nonneg (norm_nonneg _) _)
    (fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)
        (Real.rpow_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
          (pow_nonneg (norm_nonneg _) _)) _)) (Nat.cast_nonneg _))
    hhold (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  set I1 := (∑ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ q) /
    (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)
  set I2 := (∑ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ ek1 *
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (q - ek1)) /
    (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)
  have hI1_0 : 0 ≤ I1 := div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    (Nat.cast_nonneg _)
  have hI2_0 : 0 ≤ I2 := div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  rw [Real.mul_rpow (Real.rpow_nonneg hI1_0 _) (Real.rpow_nonneg hI2_0 _),
    ← Real.rpow_mul hI1_0, ← Real.rpow_mul hI2_0,
    mul_comm α, mul_comm (1 - α),
    Real.rpow_mul hI1_0, Real.rpow_mul hI2_0] at hpow
  have hI1_eq : I1 ^ ((1 : ℝ) / (q : ℝ)) =
      avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N b η f)) := by
    rw [avgLpNorm_eq]
    congr 1
    simp only [I1]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  rw [hI1_eq] at hpow
  have hB2 := padicBilinear_le_padicBilinearConst p k (k - 1) N b a (by omega) (by omega)
    hb ha f η ξ hsep.symm
  have hstep : (I2 ^ (1 / (q : ℝ))) ^ (1 - α) ≤
      (padicBilinearConst p k (k - 1) N b a *
        padicClassL2Norm p k N b η f ^ ((ek1 : ℝ) / (q : ℝ)) *
        padicClassL2Norm p k N a ξ f ^ (((q - ek1 : ℕ) : ℝ) / (q : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) := by
    rw [h1α]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hI2_0 _) hB2 (by positivity)
  exact hpow.trans (mul_le_mul_of_nonneg_left hstep
    (Real.rpow_nonneg (avgLpNorm_nonneg _ _) _))

/-! ### Section 2: Parabolic Rescaling -/

/-- Frequency shift `ψ_ξ₀(w)` encoding the polynomial
`∑_{t=1}^k p^{(k - t) h} w_t (X - ξ₀)^t` minus its constant term. -/
private def parabolicShift (p k N h : ℕ) (ξ₀ : ZMod (p ^ h))
    (w : Fin k → ZMod (p ^ (k * (N - h)))) : Fin k → ZMod (p ^ (k * N)) :=
  fun j ↦ ∑ t : Fin k,
    if j.val ≤ t.val then
      ((p ^ ((k - (t.val + 1)) * h) : ℕ) : ZMod (p ^ (k * N))) *
      ((w t).val : ZMod (p ^ (k * N))) *
      ((Nat.choose (t.val + 1) (j.val + 1) : ℕ) : ZMod (p ^ (k * N))) *
      (-(ξ₀.val : ZMod (p ^ (k * N)))) ^ (t.val - j.val)
    else 0

/-- Constant term of the polynomial `∑_{t=1}^k p^{(k - t) h} w_t (X - ξ₀)^t`. -/
private def parabolicConst (p k N h : ℕ) (ξ₀ : ZMod (p ^ h))
    (w : Fin k → ZMod (p ^ (k * (N - h)))) : ZMod (p ^ (k * N)) :=
  ∑ t : Fin k,
    ((p ^ ((k - (t.val + 1)) * h) : ℕ) : ZMod (p ^ (k * N))) *
    ((w t).val : ZMod (p ^ (k * N))) *
    (-(ξ₀.val : ZMod (p ^ (k * N)))) ^ (t.val + 1)

/-- Rescaled pushforward of `f` twisted by frequency `c` along the residue class `ξ₀ mod p^h`. -/
private noncomputable def parabolicPush (p k N h : ℕ) [NeZero p] (ξ₀ : ZMod (p ^ h))
    (f : ZMod (p ^ (k * N)) → ℂ) (c : Fin k → ZMod (p ^ (k * N)))
    (m : ZMod (p ^ (k * (N - h)))) : ℂ :=
  ∑ n ∈ Finset.univ.filter (fun n : ZMod (p ^ (k * N)) ↦
      n.val % p ^ h = ξ₀.val % p ^ h ∧ ((n.val / p ^ h : ℕ) : ZMod (p ^ (k * (N - h)))) = m),
    f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ (j.val + 1))

private theorem parabolicShift_phase (p k N h : ℕ) [NeZero p] (hhN : h ≤ N)
    (ξ₀ : ZMod (p ^ h)) (w : Fin k → ZMod (p ^ (k * (N - h))))
    (n : ZMod (p ^ (k * N))) (hn : n.val % p ^ h = ξ₀.val % p ^ h) :
    zmodChar (p ^ (k * N)) (∑ j : Fin k, parabolicShift p k N h ξ₀ w j * n ^ (j.val + 1)) =
      zmodChar (p ^ (k * N)) (-parabolicConst p k N h ξ₀ w) *
      zmodChar (p ^ (k * (N - h)))
        (∑ t : Fin k, w t * ((n.val / p ^ h : ℕ) : ZMod (p ^ (k * (N - h)))) ^ (t.val + 1)) := by
  let R := ZMod (p ^ (k * N))
  let x₀ : R := (ξ₀.val : R)
  have hpoly :
      (∑ j : Fin k, parabolicShift p k N h ξ₀ w j * n ^ (j.val + 1)) +
        parabolicConst p k N h ξ₀ w =
      ∑ t : Fin k,
        ((p ^ ((k - (t.val + 1)) * h) : ℕ) : R) *
        ((w t).val : R) * (n - x₀) ^ (t.val + 1) := by
    simp only [parabolicShift, parabolicConst, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hbin : (n - x₀) ^ (t.val + 1) =
        (-x₀) ^ (t.val + 1) +
        ∑ j : Fin k, if j.val ≤ t.val then
          ((Nat.choose (t.val + 1) (j.val + 1) : ℕ) : R) *
            (-x₀) ^ (t.val - j.val) * n ^ (j.val + 1)
        else 0 := by
      have h1 : (n - x₀) ^ (t.val + 1) = (n + (-x₀)) ^ (t.val + 1) := by rw [sub_eq_add_neg]
      rw [h1, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ t.val then
        ((Nat.choose (t.val + 1) (i + 1) : ℕ) : R) * (-x₀) ^ (t.val - i) * n ^ (i + 1) else 0) k]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range k).filter (· ≤ t.val) = Finset.range (t.val + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : t.val + 1 - (i + 1) = t.val - i := by omega
      rw [hsub]; ring
    rw [hbin, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hdiff : n - x₀ = ((p ^ h : ℕ) : R) * ((n.val / p ^ h : ℕ) : R) := by
    have hξmod : ξ₀.val % p ^ h = ξ₀.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ₀)
    have hnat : n.val = ξ₀.val + p ^ h * (n.val / p ^ h) := by
      rw [← hξmod, ← hn, add_comm]
      exact (Nat.div_add_mod n.val (p ^ h)).symm
    have hcast : (n : R) = x₀ + ((p ^ h : ℕ) : R) * ((n.val / p ^ h : ℕ) : R) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val n, hnat]
      push_cast; rfl
    exact sub_eq_of_eq_add' hcast
  set S : ℕ := ∑ t : Fin k, (w t).val * (n.val / p ^ h) ^ (t.val + 1)
  have hpoly2 :
      (∑ j : Fin k, parabolicShift p k N h ξ₀ w j * n ^ (j.val + 1)) +
        parabolicConst p k N h ξ₀ w =
      ((p ^ (k * h) * S : ℕ) : R) := by
    rw [hpoly]
    simp only [S, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hdiff, mul_pow, Nat.cast_pow, ← pow_mul]
    have hexp : (k - (t.val + 1)) * h + h * (t.val + 1) = k * h := by
      have hle : t.val + 1 ≤ k := t.isLt
      calc (k - (t.val + 1)) * h + h * (t.val + 1)
          = (k - (t.val + 1) + (t.val + 1)) * h := by ring
        _ = k * h := by rw [Nat.sub_add_cancel hle]
    calc (p : R) ^ ((k - (t.val + 1)) * h) * ((w t).val : R) *
          ((p : R) ^ (h * (t.val + 1)) * ((n.val / p ^ h : ℕ) : R) ^ (t.val + 1))
        = (p : R) ^ ((k - (t.val + 1)) * h + h * (t.val + 1)) *
            ((w t).val : R) * ((n.val / p ^ h : ℕ) : R) ^ (t.val + 1) := by
          rw [pow_add]; ring
      _ = (p : R) ^ (k * h) * (((w t).val : R) * ((n.val / p ^ h : ℕ) : R) ^ (t.val + 1)) := by
          rw [hexp]; ring
  have harg : (∑ j : Fin k, parabolicShift p k N h ξ₀ w j * n ^ (j.val + 1)) =
      -parabolicConst p k N h ξ₀ w + ((p ^ (k * h) * S : ℕ) : R) := by
    rw [← hpoly2]; ring
  rw [harg, zmodChar_add]
  congr 1
  have hmul_eq : p ^ (k * h) * p ^ (k * (N - h)) = p ^ (k * N) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hhN]
  have hscale := zmodChar_mul_scale (Q₁ := p ^ (k * h)) (Q₂ := p ^ (k * (N - h))) S
  have hLHS_eq :
      zmodChar (p ^ (k * N)) ((p ^ (k * h) * S : ℕ) : ZMod (p ^ (k * N))) =
      zmodChar (p ^ (k * h) * p ^ (k * (N - h)))
        ((p ^ (k * h) * S : ℕ) : ZMod (p ^ (k * h) * p ^ (k * (N - h)))) := by
    rw [zmodChar_natCast, zmodChar_natCast, hmul_eq]
  rw [hLHS_eq, hscale]
  congr 1
  simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]

private theorem mod_pow_iff_div_mod (p h a x y : ℕ) (hp : 0 < p) (hha : h ≤ a) :
    x % p ^ a = y % p ^ a ↔
      x % p ^ h = y % p ^ h ∧ (x / p ^ h) % p ^ (a - h) = (y / p ^ h) % p ^ (a - h) := by
  have hpow : p ^ a = p ^ h * p ^ (a - h) := by rw [← pow_add, Nat.add_sub_cancel' hha]
  have hph : 0 < p ^ h := pow_pos hp h
  have hdecomp : ∀ z : ℕ, z % p ^ a = z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h)) := by
    intro z
    have hlt : z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h)) < p ^ a := by
      have h1 : z % p ^ h < p ^ h := Nat.mod_lt z hph
      have h2 : (z / p ^ h) % p ^ (a - h) < p ^ (a - h) := Nat.mod_lt _ (pow_pos hp (a - h))
      calc z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h))
          < p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h)) := Nat.add_lt_add_right h1 _
        _ = p ^ h * ((z / p ^ h) % p ^ (a - h) + 1) := by ring
        _ ≤ p ^ h * p ^ (a - h) := Nat.mul_le_mul_left _ h2
        _ = p ^ a := hpow.symm
    have hEq : z = p ^ a * ((z / p ^ h) / p ^ (a - h)) +
        (z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h))) := by
      have hz1 := Nat.div_add_mod z (p ^ h)
      have hz2 := Nat.div_add_mod (z / p ^ h) (p ^ (a - h))
      calc z = p ^ h * (z / p ^ h) + z % p ^ h := hz1.symm
        _ = p ^ h * (p ^ (a - h) * ((z / p ^ h) / p ^ (a - h)) +
              (z / p ^ h) % p ^ (a - h)) + z % p ^ h := by rw [hz2]
        _ = (p ^ h * p ^ (a - h)) * ((z / p ^ h) / p ^ (a - h)) +
              (z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h))) := by ring
        _ = p ^ a * ((z / p ^ h) / p ^ (a - h)) +
              (z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h))) := by rw [hpow]
    conv_lhs => rw [hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  constructor
  · intro heq
    have hdiv : p ^ h ∣ p ^ a := pow_dvd_pow p hha
    have h1 : x % p ^ h = y % p ^ h := by
      have := congrArg (· % p ^ h) heq
      simpa only [Nat.mod_mod_of_dvd _ hdiv] using this
    rw [hdecomp x, hdecomp y, h1] at heq
    have h2 : p ^ h * ((x / p ^ h) % p ^ (a - h)) = p ^ h * ((y / p ^ h) % p ^ (a - h)) :=
      Nat.add_left_cancel heq
    exact ⟨h1, Nat.eq_of_mul_eq_mul_left hph h2⟩
  · rintro ⟨h1, h2⟩
    rw [hdecomp x, hdecomp y, h1, h2]

private theorem norm_padicExt_parabolicShift (p k N h a : ℕ) [NeZero p]
    (hk : 1 ≤ k) (hha : h ≤ a) (haN : a ≤ N)
    (ξ₀ : ZMod (p ^ h)) (ξ : ZMod (p ^ a)) (hξ : ξ.val % p ^ h = ξ₀.val % p ^ h)
    (f : ZMod (p ^ (k * N)) → ℂ) (c : Fin k → ZMod (p ^ (k * N)))
    (w : Fin k → ZMod (p ^ (k * (N - h)))) :
    ‖padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N h ξ₀ w)‖ =
      ‖padicExt p k (N - h)
        (padicRestrict p k (N - h) (a - h) ((ξ.val / p ^ h : ℕ) : ZMod (p ^ (a - h)))
          (parabolicPush p k N h ξ₀ f c)) w‖ := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hhN : h ≤ N := hha.trans haN
  let ξ' : ZMod (p ^ (a - h)) := ((ξ.val / p ^ h : ℕ) : ZMod (p ^ (a - h)))
  have hdiv_ah : p ^ (a - h) ∣ p ^ (k * (N - h)) :=
    pow_dvd_pow p (le_trans (Nat.sub_le_sub_right haN h) (Nat.le_mul_of_pos_left _ hk))
  have hsum_eq :
      padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N h ξ₀ w) =
      zmodChar (p ^ (k * N)) (-parabolicConst p k N h ξ₀ w) *
        padicExt p k (N - h)
          (padicRestrict p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c)) w := by
    rw [padicExt_apply, padicExt_apply, Finset.mul_sum]
    simp_rw [padicRestrict_apply, parabolicPush, ite_mul, zero_mul, Finset.sum_mul]
    have hswap :
        ∑ m : ZMod (p ^ (k * (N - h))),
          zmodChar (p ^ (k * N)) (-parabolicConst p k N h ξ₀ w) *
          (if m.val % p ^ (a - h) = ξ'.val % p ^ (a - h) then
            ∑ n ∈ Finset.univ.filter (fun n : ZMod (p ^ (k * N)) ↦
                n.val % p ^ h = ξ₀.val % p ^ h ∧
                ((n.val / p ^ h : ℕ) : ZMod (p ^ (k * (N - h)))) = m),
              f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ (j.val + 1)) *
                zmodChar (p ^ (k * (N - h))) (∑ t : Fin k, w t * m ^ (t.val + 1))
          else 0) =
        ∑ n : ZMod (p ^ (k * N)),
          ∑ m : ZMod (p ^ (k * (N - h))),
            if n.val % p ^ h = ξ₀.val % p ^ h ∧
                ((n.val / p ^ h : ℕ) : ZMod (p ^ (k * (N - h)))) = m ∧
                m.val % p ^ (a - h) = ξ'.val % p ^ (a - h) then
              zmodChar (p ^ (k * N)) (-parabolicConst p k N h ξ₀ w) *
              (f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ (j.val + 1)) *
                zmodChar (p ^ (k * (N - h))) (∑ t : Fin k, w t * m ^ (t.val + 1)))
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter]
      by_cases hm : m.val % p ^ (a - h) = ξ'.val % p ^ (a - h)
      · simp only [hm, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : n.val % p ^ h = ξ₀.val % p ^ h ∧
            ((n.val / p ^ h : ℕ) : ZMod (p ^ (k * (N - h)))) = m
        · simp only [hn, and_self, ↓reduceIte]
        · simp only [hn, ↓reduceIte, mul_zero]
          symm
          rw [ite_eq_right_iff]
          exact fun h ↦ absurd ⟨h.1, h.2.1⟩ hn
      · simp only [hm, ↓reduceIte, mul_zero, and_false, Finset.sum_const_zero]
    rw [hswap]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let m₀ : ZMod (p ^ (k * (N - h))) := ((n.val / p ^ h : ℕ) : ZMod (p ^ (k * (N - h))))
    have hcond : n.val % p ^ a = ξ.val % p ^ a ↔
        n.val % p ^ h = ξ₀.val % p ^ h ∧ m₀.val % p ^ (a - h) = ξ'.val % p ^ (a - h) := by
      rw [mod_pow_iff_div_mod p h a n.val ξ.val hp hha, hξ]
      have hm₀ : m₀.val % p ^ (a - h) = (n.val / p ^ h) % p ^ (a - h) := by
        simp only [m₀, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdiv_ah]
      have hξ' : ξ'.val % p ^ (a - h) = (ξ.val / p ^ h) % p ^ (a - h) := by
        simp only [ξ', ZMod.val_natCast, Nat.mod_mod]
      rw [hm₀, hξ']
    rw [Finset.sum_eq_single m₀]
    · by_cases hna : n.val % p ^ a = ξ.val % p ^ a
      · have hpair := hcond.mp hna
        simp only [hna, hpair.1, hpair.2, m₀, and_true, ↓reduceIte]
        have hadd : (∑ j : Fin k, (c + parabolicShift p k N h ξ₀ w) j * n ^ (j.val + 1)) =
            (∑ j : Fin k, c j * n ^ (j.val + 1)) +
            (∑ j : Fin k, parabolicShift p k N h ξ₀ w j * n ^ (j.val + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [add_mul]
        rw [hadd, zmodChar_add, parabolicShift_phase p k N h hhN ξ₀ w n hpair.1]
        ring
      · have hnot : ¬(n.val % p ^ h = ξ₀.val % p ^ h ∧ m₀.val % p ^ (a - h) =
            ξ'.val % p ^ (a - h)) := fun hpair ↦ hna (hcond.mpr hpair)
        simp only [hna, ↓reduceIte]
        symm
        rw [ite_eq_right_iff]
        rintro ⟨h1, _, h3⟩
        exact absurd ⟨h1, h3⟩ hnot
    · intro m _ hne
      rw [ite_eq_right_iff]
      rintro ⟨_, hm, _⟩
      exact absurd hm.symm hne
    · intro h; exact absurd (Finset.mem_univ m₀) h
  rw [hsum_eq, norm_mul, norm_zmodChar, one_mul]

private theorem avg_parabolicPush_classL2_le (p k N h a : ℕ) [NeZero p]
    (hk : 1 ≤ k) (hha : h ≤ a) (haN : a ≤ N)
    (ξ₀ : ZMod (p ^ h)) (ξ : ZMod (p ^ a)) (hξ : ξ.val % p ^ h = ξ₀.val % p ^ h)
    (f : ZMod (p ^ (k * N)) → ℂ) :
    ((∑ c : Fin k → ZMod (p ^ (k * N)),
        padicClassL2Norm p k (N - h) (a - h) ((ξ.val / p ^ h : ℕ) : ZMod (p ^ (a - h)))
          (parabolicPush p k N h ξ₀ f c) ^ (k * (k + 1))) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
        ((1 : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤
      padicClassL2Norm p k N a ξ f := by
  set q : ℕ := k * (k + 1)
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hhN : h ≤ N := hha.trans haN
  have hqpos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hq_even : 2 ∣ q := Nat.even_mul_succ_self k |>.two_dvd
  have hq2_ge1 : (1 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by
    have : 1 ≤ q / 2 := by obtain ⟨m, hm⟩ := hq_even; omega
    exact_mod_cast this
  have hq2_eq : ((q / 2 : ℕ) : ℝ) = (q : ℝ) / 2 := by
    have : 2 * (q / 2) = q := Nat.mul_div_cancel' hq_even
    have hR : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast this
    linarith
  let ξ' : ZMod (p ^ (a - h)) := ((ξ.val / p ^ h : ℕ) : ZMod (p ^ (a - h)))
  let Sv : Finset (ZMod (p ^ (N - h))) :=
    Finset.univ.filter (fun v : ZMod (p ^ (N - h)) ↦ v.val % p ^ (a - h) = ξ'.val % p ^ (a - h))
  let A : ZMod (p ^ (N - h)) → (Fin k → ZMod (p ^ (k * N))) → ℝ := fun v c ↦
    avgLpNorm (q : ℝ)
      (padicExt p k (N - h) (padicRestrict p k (N - h) (N - h) v
        (parabolicPush p k N h ξ₀ f c))) ^ 2
  have hA0 : ∀ v c, 0 ≤ A v c := fun _ _ ↦ sq_nonneg _
  have hpow_eq : ∀ c,
      padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c) ^ q =
        (∑ v ∈ Sv, A v c) ^ ((q / 2 : ℕ) : ℝ) := by
    intro c
    rw [Real.rpow_natCast, ← padicClassL2Norm_sq, ← pow_mul, Nat.mul_div_cancel' hq_even]
  have hmink := avg_minkowski_le Sv hq2_ge1 A (fun v _ c ↦ hA0 v c)
  have hpowN : p ^ h * p ^ (N - h) = p ^ N := by rw [← pow_add, Nat.add_sub_cancel' hhN]
  have hlt_v : ∀ v : ZMod (p ^ (N - h)), ξ₀.val + p ^ h * v.val < p ^ N := fun v ↦
    calc ξ₀.val + p ^ h * v.val
        < p ^ h + p ^ h * v.val := Nat.add_lt_add_right (ZMod.val_lt ξ₀) _
      _ = p ^ h * (v.val + 1) := by ring
      _ ≤ p ^ h * p ^ (N - h) := Nat.mul_le_mul_left _ (ZMod.val_lt v)
      _ = p ^ N := hpowN
  have hlift : ∀ v ∈ Sv,
      ((∑ c : Fin k → ZMod (p ^ (k * N)), A v c ^ ((q / 2 : ℕ) : ℝ)) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
          ((1 : ℝ) / ((q / 2 : ℕ) : ℝ)) =
      avgLpNorm (q : ℝ) (padicExt p k N
        (padicRestrict p k N N ((ξ₀.val + p ^ h * v.val : ℕ) : ZMod (p ^ N)) f)) ^ 2 := by
    intro v _
    let u : ZMod (p ^ N) := ((ξ₀.val + p ^ h * v.val : ℕ) : ZMod (p ^ N))
    have hu_val : u.val = ξ₀.val + p ^ h * v.val := by
      simp only [u, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v v)]
    have hu_mod : u.val % p ^ h = ξ₀.val % p ^ h := by
      rw [hu_val, Nat.add_mul_mod_self_left]
    have hu_div : ((u.val / p ^ h : ℕ) : ZMod (p ^ (N - h))) = v := by
      apply ZMod.val_injective (p ^ (N - h))
      have hdiv_eq : u.val / p ^ h = v.val := by
        rw [hu_val, Nat.add_mul_div_left _ _ (pow_pos hp h),
          Nat.div_eq_of_lt (ZMod.val_lt ξ₀), zero_add]
      rw [ZMod.val_natCast, hdiv_eq, Nat.mod_eq_of_lt (ZMod.val_lt v)]
    have hAv : ∀ c,
        A v c ^ ((q / 2 : ℕ) : ℝ) =
        (∑ w : Fin k → ZMod (p ^ (k * (N - h))),
          ‖padicExt p k N (padicRestrict p k N N u f)
            (c + parabolicShift p k N h ξ₀ w)‖ ^ q) /
        (Fintype.card (Fin k → ZMod (p ^ (k * (N - h)))) : ℝ) := by
      intro c
      rw [Real.rpow_natCast, show A v c ^ (q / 2) =
        avgLpNorm (q : ℝ) (padicExt p k (N - h) (padicRestrict p k (N - h) (N - h) v
          (parabolicPush p k N h ξ₀ f c))) ^ q from by
        dsimp only [A]; rw [← pow_mul, Nat.mul_div_cancel' hq_even]]
      rw [avgLpNorm_pow_nat hqpos]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hn := norm_padicExt_parabolicShift p k N h N hk hhN le_rfl ξ₀ u hu_mod f c w
      rw [hu_div] at hn
      rw [hn]
    have havg_eq :
        (∑ c : Fin k → ZMod (p ^ (k * N)), A v c ^ ((q / 2 : ℕ) : ℝ)) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) =
        avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N N u f)) ^ q := by
      simp_rw [hAv, ← Finset.sum_div]
      rw [div_div, mul_comm (Fintype.card (Fin k → ZMod (p ^ (k * (N - h)))) : ℝ),
        Finset.sum_comm, ← div_div]
      have htrans : ∀ w : Fin k → ZMod (p ^ (k * (N - h))),
          (∑ c : Fin k → ZMod (p ^ (k * N)),
            ‖padicExt p k N (padicRestrict p k N N u f)
              (c + parabolicShift p k N h ξ₀ w)‖ ^ q) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) =
          avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N N u f)) ^ q := by
        intro w
        rw [avgLpNorm_pow_nat hqpos]
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight (parabolicShift p k N h ξ₀ w)) _ _ (fun _ ↦ rfl)
      rw [Finset.sum_div]
      simp_rw [htrans]
      have hcard_w : (Fintype.card (Fin k → ZMod (p ^ (k * (N - h)))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_w]
    rw [havg_eq, ← Real.rpow_natCast, ← Real.rpow_mul (avgLpNorm_nonneg _ _), hq2_eq]
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
    have hexp : (q : ℝ) * (1 / ((q : ℝ) / 2)) = 2 := by field_simp [hqne]
    rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsum_bij :
      ∑ v ∈ Sv, avgLpNorm (q : ℝ) (padicExt p k N
        (padicRestrict p k N N ((ξ₀.val + p ^ h * v.val : ℕ) : ZMod (p ^ N)) f)) ^ 2 =
      padicClassL2Norm p k N a ξ f ^ 2 := by
    rw [padicClassL2Norm_sq]
    refine Finset.sum_bij (fun (v : ZMod (p ^ (N - h))) _ ↦
        ((ξ₀.val + p ^ h * v.val : ℕ) : ZMod (p ^ N))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro v hv
      simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v v), mod_pow_iff_div_mod p h a _ _ hp hha, hξ,
        Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (pow_pos hp h),
        Nat.div_eq_of_lt (ZMod.val_lt ξ₀), zero_add]
      exact ⟨rfl, by simpa only [ξ', ZMod.val_natCast, Nat.mod_mod] using hv⟩
    · intro v₁ _ v₂ _ heq
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v v₁),
        Nat.mod_eq_of_lt (hlt_v v₂)] at hv
      exact ZMod.val_injective (p ^ (N - h))
        (Nat.eq_of_mul_eq_mul_left (pow_pos hp h) (Nat.add_left_cancel hv))
    · intro u hu
      simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hpair := (mod_pow_iff_div_mod p h a u.val ξ.val hp hha).mp hu
      have hdiv_lt : u.val / p ^ h < p ^ (N - h) := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp h), mul_comm, hpowN]
        exact ZMod.val_lt u
      refine ⟨((u.val / p ^ h : ℕ) : ZMod (p ^ (N - h))), ?_, ?_⟩
      · simp only [ξ', ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt, Nat.mod_mod]
        exact hpair.2
      · apply ZMod.val_injective (p ^ N)
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
        have hξmod : ξ₀.val % p ^ h = ξ₀.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ₀)
        have hrecon : ξ₀.val + p ^ h * (u.val / p ^ h) = u.val := by
          rw [← hξmod, ← hξ, ← hpair.1, add_comm]
          exact Nat.div_add_mod u.val (p ^ h)
        rw [hrecon, Nat.mod_eq_of_lt (ZMod.val_lt u)]
  have hsq_le :
      ((∑ c : Fin k → ZMod (p ^ (k * N)),
          padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c) ^ q) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
          ((1 : ℝ) / ((q / 2 : ℕ) : ℝ)) ≤
        padicClassL2Norm p k N a ξ f ^ 2 := by
    simp_rw [hpow_eq]
    calc ((∑ c, (∑ v ∈ Sv, A v c) ^ ((q / 2 : ℕ) : ℝ)) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
              ((1 : ℝ) / ((q / 2 : ℕ) : ℝ))
        ≤ ∑ v ∈ Sv, ((∑ c, A v c ^ ((q / 2 : ℕ) : ℝ)) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
              ((1 : ℝ) / ((q / 2 : ℕ) : ℝ)) := hmink
      _ = ∑ v ∈ Sv, avgLpNorm (q : ℝ) (padicExt p k N
            (padicRestrict p k N N ((ξ₀.val + p ^ h * v.val : ℕ) : ZMod (p ^ N)) f)) ^ 2 :=
          Finset.sum_congr rfl fun v hv ↦ hlift v hv
      _ = padicClassL2Norm p k N a ξ f ^ 2 := hsum_bij
  have hsqrt := Real.rpow_le_rpow
    (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _) (Nat.cast_nonneg _)) _)
    hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _) (Nat.cast_nonneg _)),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, hq2_eq] at hsqrt
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hexp : (1 : ℝ) / ((q : ℝ) / 2) * (1 / 2) = 1 / (q : ℝ) := by field_simp [hqne]
  rw [hexp] at hsqrt
  exact hsqrt

/-- Parabolic rescaling for the decoupling constant:
restricting `f` to any residue class `ξ mod p^a` rescales `D_k(p, N)` to `D_k(p, N - a)`. -/
theorem padicDecoupling_parabolic (p k N a : ℕ) [NeZero p] (hk : 1 ≤ k) (ha : a ≤ N)
    (ξ : ZMod (p ^ a)) (f : ZMod (p ^ (k * N)) → ℂ) :
    avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) ≤
      padicDecouplingConst p k (N - a) * padicClassL2Norm p k N a ξ f := by
  set q : ℕ := k * (k + 1)
  have hqpos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  let ξ' : ZMod (p ^ (a - a)) := ((ξ.val / p ^ a : ℕ) : ZMod (p ^ (a - a)))
  have hres_id : ∀ g : ZMod (p ^ (k * (N - a))) → ℂ,
      padicRestrict p k (N - a) (a - a) ξ' g = g := by
    intro g; ext n
    simp [padicRestrict_apply, Nat.mod_one]
  have hL2_eq : ∀ g : ZMod (p ^ (k * (N - a))) → ℂ,
      padicClassL2Norm p k (N - a) (a - a) ξ' g = padicFullL2Norm p k (N - a) g := by
    intro g
    rw [← padicFullL2Norm_restrict_eq p k (N - a) (a - a) hk (by omega) ξ' g, hres_id]
  have havg :
      avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) ^ q =
        (∑ c : Fin k → ZMod (p ^ (k * N)),
          avgLpNorm (q : ℝ) (padicExt p k (N - a) (parabolicPush p k N a ξ f c)) ^ q) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) := by
    have hstep : ∀ w : Fin k → ZMod (p ^ (k * (N - a))),
        avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) ^ q =
        (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N a ξ w)‖ ^ q) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) := by
      intro w
      rw [avgLpNorm_pow_nat hqpos]
      congr 1
      exact (Fintype.sum_equiv (Equiv.addRight (parabolicShift p k N a ξ w)) _ _ (fun _ ↦ rfl)).symm
    have hconst :
        avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) ^ q =
        (∑ w : Fin k → ZMod (p ^ (k * (N - a))),
          ((∑ c : Fin k → ZMod (p ^ (k * N)),
            ‖padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N a ξ w)‖ ^ q) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ))) /
        (Fintype.card (Fin k → ZMod (p ^ (k * (N - a)))) : ℝ) := by
      have hcard_w : (Fintype.card (Fin k → ZMod (p ^ (k * (N - a)))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp_rw [← hstep]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_w]
    rw [hconst, ← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (Fintype.card _ : ℝ),
      ← div_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [avgLpNorm_pow_nat hqpos]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hn := norm_padicExt_parabolicShift p k N a a hk le_rfl ha ξ ξ rfl f c w
    rw [hres_id] at hn
    rw [hn]
  have hpoint : ∀ c : Fin k → ZMod (p ^ (k * N)),
      avgLpNorm (q : ℝ) (padicExt p k (N - a) (parabolicPush p k N a ξ f c)) ^ q ≤
        padicDecouplingConst p k (N - a) ^ q *
          padicClassL2Norm p k (N - a) (a - a) ξ' (parabolicPush p k N a ξ f c) ^ q := by
    intro c
    rw [hL2_eq, ← mul_pow]
    exact pow_le_pow_left₀ (avgLpNorm_nonneg _ _)
      (avgLpNorm_padicExt_le p k (N - a) hk (parabolicPush p k N a ξ f c)) q
  have hle_q :
      avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) ^ q ≤
        padicDecouplingConst p k (N - a) ^ q *
          ((∑ c : Fin k → ZMod (p ^ (k * N)),
            padicClassL2Norm p k (N - a) (a - a) ξ' (parabolicPush p k N a ξ f c) ^ q) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) := by
    rw [havg, ← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hpoint c) (Nat.cast_nonneg _)
  have hroot := Real.rpow_le_rpow (pow_nonneg (avgLpNorm_nonneg _ _) _) hle_q
    (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  rw [← Real.rpow_natCast _ q, ← Real.rpow_mul (avgLpNorm_nonneg _ _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
    Real.mul_rpow (pow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _) (Nat.cast_nonneg _)),
    ← Real.rpow_natCast _ q, ← Real.rpow_mul (padicDecouplingConst_nonneg _ _ _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_left
    (avg_parabolicPush_classL2_le p k N a a hk le_rfl ha ξ ξ rfl f)
    (padicDecouplingConst_nonneg _ _ _))

/-- Parabolic upper bound on bilinear decoupling constants:
`B_r(a, b; N) ≤ D_k(N - a)^(e_r / q) * D_k(N - b)^((q - e_r) / q)`. -/
theorem padicBilinearConst_le_parabolic (p k r N a b : ℕ) [NeZero p]
    (hr1 : 1 ≤ r) (hrk : r < k) (ha : a ≤ N) (hb : b ≤ N) :
    padicBilinearConst p k r N a b ≤
      padicDecouplingConst p k (N - a) ^
          (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
      padicDecouplingConst p k (N - b) ^
          (((k * (k + 1) - r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) := by
  set q : ℕ := k * (k + 1)
  set er : ℕ := r * (r + 1)
  obtain ⟨hk, hqpos, her_pos, her_lt⟩ := bilinear_exponents_props hr1 hrk
  set θ : ℝ := (er : ℝ) / (q : ℝ)
  have hθ0 : 0 < θ := div_pos (Nat.cast_pos.mpr her_pos) (Nat.cast_pos.mpr hqpos)
  have hθ1 : θ < 1 := (div_lt_one (Nat.cast_pos.mpr hqpos)).mpr (Nat.cast_lt.mpr her_lt)
  have h1θ : 1 - θ = ((q - er : ℕ) : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub her_lt.le, sub_div, div_self (Nat.cast_ne_zero.mpr hqpos.ne')]
  apply padicBilinearConst_le_of_forall p k r N a b
    (mul_nonneg (Real.rpow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      (Real.rpow_nonneg (padicDecouplingConst_nonneg _ _ _) _))
  intro f ξ η _
  have hterm : ∀ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er) =
      (‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ q) ^ θ *
      (‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ q) ^ (1 - θ) := by
    intro c
    rw [← Real.rpow_natCast _ q, ← Real.rpow_natCast _ q,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      h1θ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      Real.rpow_natCast, Real.rpow_natCast]
  change ((∑ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) / _) ^ (1 / (q : ℝ)) ≤ _
  simp_rw [hterm]
  have hhold := avg_holder_le hθ0 hθ1
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ q)
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ q)
    (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)
        (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)) (Nat.cast_nonneg _))
    hhold (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  have havgA0 : 0 ≤ (∑ x, ‖padicExt p k N (padicRestrict p k N a ξ f) x‖ ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  have havgB0 : 0 ≤ (∑ x, ‖padicExt p k N (padicRestrict p k N b η f) x‖ ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  rw [Real.mul_rpow (Real.rpow_nonneg havgA0 _) (Real.rpow_nonneg havgB0 _),
    ← Real.rpow_mul havgA0, ← Real.rpow_mul havgB0,
    mul_comm θ, mul_comm (1 - θ),
    Real.rpow_mul havgA0, Real.rpow_mul havgB0] at hpow
  have hA : ((∑ c, ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^ (1 / (q : ℝ)) =
      avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) := by
    rw [avgLpNorm_eq]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  have hB : ((∑ c, ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^ (1 / (q : ℝ)) =
      avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N b η f)) := by
    rw [avgLpNorm_eq]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  rw [hA, hB] at hpow
  have hDa := padicDecoupling_parabolic p k N a hk ha ξ f
  have hDb := padicDecoupling_parabolic p k N b hk hb η f
  have h2 := mul_le_mul
    (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hDa hθ0.le)
    (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hDb (sub_nonneg.mpr hθ1.le))
    (Real.rpow_nonneg (avgLpNorm_nonneg _ _) _)
    (Real.rpow_nonneg (mul_nonneg (padicDecouplingConst_nonneg _ _ _)
      (padicClassL2Norm_nonneg _ _ _ _ _ _)) _)
  refine (hpow.trans h2).trans_eq ?_
  rw [Real.mul_rpow (padicDecouplingConst_nonneg _ _ _) (padicClassL2Norm_nonneg _ _ _ _ _ _),
    Real.mul_rpow (padicDecouplingConst_nonneg _ _ _) (padicClassL2Norm_nonneg _ _ _ _ _ _),
    h1θ]
  dsimp only [θ, er, q]
  ring

/-- Hölder interpolation at `r = 1` combined with parabolic rescaling on `η`:
`B_1(a, b; N) ≤ D_k(N - b)^((k - 1)/k) * B_{k - 1}(b, a; N)^(1/k)`. -/
theorem padicBilinearConst_one_holder (p k N a b : ℕ) [NeZero p]
    (hk2 : 2 ≤ k) (ha : a ≤ N) (hb : b ≤ N) :
    padicBilinearConst p k 1 N a b ≤
      padicDecouplingConst p k (N - b) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
      padicBilinearConst p k (k - 1) N b a ^ ((1 : ℝ) / (k : ℝ)) := by
  set q : ℕ := k * (k + 1)
  set ek1 : ℕ := (k - 1) * (k - 1 + 1)
  have hkpos : 0 < k := by omega
  have hqpos : 0 < q := Nat.mul_pos hkpos (Nat.succ_pos k)
  apply padicBilinearConst_le_of_forall p k 1 N a b
    (mul_nonneg (Real.rpow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      (Real.rpow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _))
  intro f ξ η hsep
  have haux := padicBilinear_one_holder_aux p k N a b hk2 ha hb f ξ η hsep
  have hpar := padicDecoupling_parabolic p k N b (by omega) hb η f
  have hstep := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hpar
      (div_nonneg (Nat.cast_nonneg (k - 1)) (Nat.cast_nonneg k)))
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg (padicBilinearConst_nonneg p k (k - 1) N b a)
      (Real.rpow_nonneg (padicClassL2Norm_nonneg p k N b η f) ((ek1 : ℝ) / (q : ℝ))))
      (Real.rpow_nonneg (padicClassL2Norm_nonneg p k N a ξ f) (((q - ek1 : ℕ) : ℝ) / (q : ℝ))))
      ((1 : ℝ) / (k : ℝ)))
  refine (haux.trans hstep).trans_eq ?_
  set Lξ := padicClassL2Norm p k N a ξ f
  set Lη := padicClassL2Norm p k N b η f
  have hLξ0 : 0 ≤ Lξ := padicClassL2Norm_nonneg _ _ _ _ _ _
  have hLη0 : 0 ≤ Lη := padicClassL2Norm_nonneg _ _ _ _ _ _
  rw [Real.mul_rpow (padicDecouplingConst_nonneg _ _ _) hLη0,
    Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLη0 _))
      (Real.rpow_nonneg hLξ0 _),
    Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLη0 _),
    ← Real.rpow_mul hLη0, ← Real.rpow_mul hLξ0]
  have hek1_le : ek1 ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have hq2_le : 2 ≤ q := by change 2 ≤ k * (k + 1); nlinarith
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have hexpξ : ((q - ek1 : ℕ) : ℝ) / (q : ℝ) * ((1 : ℝ) / (k : ℝ)) =
      ((1 * (1 + 1) : ℕ) : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub hek1_le]
    simp only [q, ek1, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hk1]
    field_simp [hkne]; ring
  have hexpη : ((k - 1 : ℕ) : ℝ) / (k : ℝ) +
      (ek1 : ℝ) / (q : ℝ) * ((1 : ℝ) / (k : ℝ)) =
      ((q - 1 * (1 + 1) : ℕ) : ℝ) / (q : ℝ) := by
    rw [show 1 * (1 + 1) = 2 from rfl, Nat.cast_sub hq2_le]
    simp only [q, ek1, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hk1]
    field_simp [hkne]; ring
  have hLη_comb : Lη ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
      Lη ^ ((ek1 : ℝ) / (q : ℝ) * ((1 : ℝ) / (k : ℝ))) =
      Lη ^ (((q - 1 * (1 + 1) : ℕ) : ℝ) / (q : ℝ)) := by
    by_cases h0 : Lη = 0
    · rw [h0]
      have h1 : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hkne
      have h2 : ((q - 1 * (1 + 1) : ℕ) : ℝ) / (q : ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr
          (Nat.sub_pos_of_lt (by change 2 < k * (k + 1); nlinarith)).ne') hqne
      rw [Real.zero_rpow h1, zero_mul, Real.zero_rpow h2]
    · rw [← Real.rpow_add (lt_of_le_of_ne hLη0 (Ne.symm h0)), hexpη]
  rw [hexpξ]
  calc
    padicDecouplingConst p k (N - b) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
        Lη ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
      (padicBilinearConst p k (k - 1) N b a ^ ((1 : ℝ) / (k : ℝ)) *
        Lη ^ ((ek1 : ℝ) / (q : ℝ) * ((1 : ℝ) / (k : ℝ))) *
        Lξ ^ (((1 * (1 + 1) : ℕ) : ℝ) / (q : ℝ)))
        = padicDecouplingConst p k (N - b) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
          padicBilinearConst p k (k - 1) N b a ^ ((1 : ℝ) / (k : ℝ)) *
          Lξ ^ (((1 * (1 + 1) : ℕ) : ℝ) / (q : ℝ)) *
          (Lη ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
            Lη ^ ((ek1 : ℝ) / (q : ℝ) * ((1 : ℝ) / (k : ℝ)))) := by ring
    _ = _ := by rw [hLη_comb]

/-- Parabolic rescaling for bilinear averages on residue classes that agree modulo `p^h`
and differ at `p`-adic digit `h`. -/
theorem padicBilinear_parabolic (p k r N h a b : ℕ) [NeZero p]
    (hr1 : 1 ≤ r) (hrk : r < k) (hha : h < a) (hhb : h < b) (haN : a ≤ N) (hbN : b ≤ N)
    (f : ZMod (p ^ (k * N)) → ℂ) (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b))
    (hagree : ξ.val % p ^ h = η.val % p ^ h)
    (hdiff : (ξ.val / p ^ h) % p ≠ (η.val / p ^ h) % p) :
    ((∑ c : Fin k → ZMod (p ^ (k * N)),
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (r * (r + 1)) *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (k * (k + 1) - r * (r + 1))) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
        ((1 : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤
      padicBilinearConst p k r (N - h) (a - h) (b - h) *
        padicClassL2Norm p k N a ξ f ^ (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
        padicClassL2Norm p k N b η f ^
          (((k * (k + 1) - r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) := by
  set q : ℕ := k * (k + 1)
  set er : ℕ := r * (r + 1)
  obtain ⟨hk, hqpos, her_pos, her_lt⟩ := bilinear_exponents_props hr1 hrk
  set θ : ℝ := (er : ℝ) / (q : ℝ)
  have hθ0 : 0 < θ := div_pos (Nat.cast_pos.mpr her_pos) (Nat.cast_pos.mpr hqpos)
  have hθ1 : θ < 1 := (div_lt_one (Nat.cast_pos.mpr hqpos)).mpr (Nat.cast_lt.mpr her_lt)
  have h1θ : 1 - θ = ((q - er : ℕ) : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub her_lt.le, sub_div, div_self (Nat.cast_ne_zero.mpr hqpos.ne')]
  let ξ₀ : ZMod (p ^ h) := (ξ.val : ZMod (p ^ h))
  have hξ₀_val : ξ₀.val = ξ.val % p ^ h := ZMod.val_natCast (n := p ^ h) ξ.val
  have hξ : ξ.val % p ^ h = ξ₀.val % p ^ h := by rw [hξ₀_val, Nat.mod_mod]
  have hη : η.val % p ^ h = ξ₀.val % p ^ h := hagree.symm.trans hξ
  let ξ' : ZMod (p ^ (a - h)) := ((ξ.val / p ^ h : ℕ) : ZMod (p ^ (a - h)))
  let η' : ZMod (p ^ (b - h)) := ((η.val / p ^ h : ℕ) : ZMod (p ^ (b - h)))
  have hsep' : ξ'.val % p ≠ η'.val % p := by
    have hda : p ∣ p ^ (a - h) := dvd_pow_self p (by omega)
    have hdb : p ∣ p ^ (b - h) := dvd_pow_self p (by omega)
    simp only [ξ', η', ZMod.val_natCast, Nat.mod_mod_of_dvd _ hda, Nat.mod_mod_of_dvd _ hdb]
    exact hdiff
  have havg :
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) =
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          ((∑ w : Fin k → ZMod (p ^ (k * (N - h))),
            ‖padicExt p k (N - h) (padicRestrict p k (N - h) (a - h) ξ'
              (parabolicPush p k N h ξ₀ f c)) w‖ ^ er *
            ‖padicExt p k (N - h) (padicRestrict p k (N - h) (b - h) η'
              (parabolicPush p k N h ξ₀ f c)) w‖ ^ (q - er)) /
          (Fintype.card (Fin k → ZMod (p ^ (k * (N - h)))) : ℝ))) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) := by
    have hshift : ∀ w : Fin k → ZMod (p ^ (k * (N - h))),
        (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) =
        ∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N h ξ₀ w)‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) (c + parabolicShift p k N h ξ₀ w)‖ ^
            (q - er) := fun w ↦
      (Fintype.sum_equiv (Equiv.addRight (parabolicShift p k N h ξ₀ w)) _ _ (fun _ ↦ rfl)).symm
    have hconst :
        (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) =
        (∑ w : Fin k → ZMod (p ^ (k * (N - h))),
          ((∑ c : Fin k → ZMod (p ^ (k * N)),
            ‖padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N h ξ₀ w)‖ ^ er *
            ‖padicExt p k N (padicRestrict p k N b η f) (c + parabolicShift p k N h ξ₀ w)‖ ^
              (q - er)) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ))) /
          (Fintype.card (Fin k → ZMod (p ^ (k * (N - h)))) : ℝ) := by
      have hcard_w : (Fintype.card (Fin k → ZMod (p ^ (k * (N - h)))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp_rw [← hshift]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_w]
    rw [hconst, ← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (Fintype.card _ : ℝ),
      ← div_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [norm_padicExt_parabolicShift p k N h a hk hha.le haN ξ₀ ξ hξ f c w,
      norm_padicExt_parabolicShift p k N h b hk hhb.le hbN ξ₀ η hη f c w]
  have hpoint : ∀ c : Fin k → ZMod (p ^ (k * N)),
      (∑ w : Fin k → ZMod (p ^ (k * (N - h))),
          ‖padicExt p k (N - h) (padicRestrict p k (N - h) (a - h) ξ'
            (parabolicPush p k N h ξ₀ f c)) w‖ ^ er *
          ‖padicExt p k (N - h) (padicRestrict p k (N - h) (b - h) η'
            (parabolicPush p k N h ξ₀ f c)) w‖ ^ (q - er)) /
        (Fintype.card (Fin k → ZMod (p ^ (k * (N - h)))) : ℝ) ≤
        padicBilinearConst p k r (N - h) (a - h) (b - h) ^ q *
          ((padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c) ^ q) ^ θ *
           (padicClassL2Norm p k (N - h) (b - h) η' (parabolicPush p k N h ξ₀ f c) ^ q) ^
             (1 - θ)) := by
    intro c
    have hbil := padicBilinear_le_padicBilinearConst p k r (N - h) (a - h) (b - h)
      hr1 hrk (Nat.sub_le_sub_right haN h) (Nat.sub_le_sub_right hbN h)
      (parabolicPush p k N h ξ₀ f c) ξ' η' hsep'
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
        (Nat.cast_nonneg _)) _) hbil (Nat.cast_nonneg q)
    rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
      Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      ← h1θ, mul_comm θ, mul_comm (1 - θ),
      Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, mul_assoc] at hpow
    exact hpow
  have hle_q :
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) ≤
        padicBilinearConst p k r (N - h) (a - h) (b - h) ^ q *
          (((∑ c : Fin k → ZMod (p ^ (k * N)),
              padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c) ^ q) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^ θ *
           ((∑ c : Fin k → ZMod (p ^ (k * N)),
              padicClassL2Norm p k (N - h) (b - h) η' (parabolicPush p k N h ξ₀ f c) ^ q) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^ (1 - θ)) := by
    rw [havg]
    calc _ ≤ (∑ c : Fin k → ZMod (p ^ (k * N)),
            padicBilinearConst p k r (N - h) (a - h) (b - h) ^ q *
              ((padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c) ^ q) ^ θ *
               (padicClassL2Norm p k (N - h) (b - h) η' (parabolicPush p k N h ξ₀ f c) ^ q) ^
                 (1 - θ))) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hpoint c) (Nat.cast_nonneg _)
      _ = padicBilinearConst p k r (N - h) (a - h) (b - h) ^ q *
            ((∑ c : Fin k → ZMod (p ^ (k * N)),
              (padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c) ^ q) ^ θ *
              (padicClassL2Norm p k (N - h) (b - h) η' (parabolicPush p k N h ξ₀ f c) ^ q) ^
                (1 - θ)) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (avg_holder_le hθ0 hθ1
            (fun c ↦ padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c) ^ q)
            (fun c ↦ padicClassL2Norm p k (N - h) (b - h) η' (parabolicPush p k N h ξ₀ f c) ^ q)
            (fun _ ↦ pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
            (fun _ ↦ pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
          (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
  have hroot := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _))
    hle_q (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  have hA0 : 0 ≤ (∑ c : Fin k → ZMod (p ^ (k * N)),
      padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c) ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
      (Nat.cast_nonneg _)
  have hB0 : 0 ≤ (∑ c : Fin k → ZMod (p ^ (k * N)),
      padicClassL2Norm p k (N - h) (b - h) η' (parabolicPush p k N h ξ₀ f c) ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
      (Nat.cast_nonneg _)
  rw [Real.mul_rpow (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
      (mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)),
    Real.mul_rpow (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _),
    ← Real.rpow_natCast _ q, ← Real.rpow_mul (padicBilinearConst_nonneg _ _ _ _ _ _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
    ← Real.rpow_mul hA0, ← Real.rpow_mul hB0, mul_comm θ, mul_comm (1 - θ),
    Real.rpow_mul hA0, Real.rpow_mul hB0] at hroot
  have hLA := avg_parabolicPush_classL2_le p k N h a hk hha.le haN ξ₀ ξ hξ f
  have hLB := avg_parabolicPush_classL2_le p k N h b hk hhb.le hbN ξ₀ η hη f
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul
      (Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hLA hθ0.le)
      (Real.rpow_le_rpow (Real.rpow_nonneg hB0 _) hLB (sub_nonneg.mpr hθ1.le))
      (Real.rpow_nonneg (Real.rpow_nonneg hB0 _) _)
      (Real.rpow_nonneg (padicClassL2Norm_nonneg p k N a ξ f) _))
    (padicBilinearConst_nonneg p k r (N - h) (a - h) (b - h))
  have h3 := hroot.trans h2
  rw [h1θ, ← mul_assoc] at h3
  exact h3

end MeasureTheory
