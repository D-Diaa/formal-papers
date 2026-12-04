module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.WeylOrthogonal
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.SmallTripling
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank
public import Mathlib.GroupTheory.IndexNormal

/-!
# Weakly Polynomial Unitary Groups and Normal Cyclic Quotients

Pure-proof under standard Lean axioms that weakly polynomial subgroups of `U(r)` are virtually
abelian (via grid
covering, tripling scales, Ruzsa covering, and Hermitian `A + i B` splitting), together with
the extraction of a normal finite-index subgroup `H₀ ◁ H` surjecting onto `Multiplicative ℤ`
with vertex stabilizer in the kernel.
-/

@[expose] public section

open Set Finset BigOperators Matrix
open scoped Pointwise Matrix

namespace SimpleGraph


/-! ### 3. Explicit Grid Covering and Weakly Polynomial Growth Utilities -/

section GridAndGrowthUtilities

/-- Explicit grid covering bound `(24 r + 1) ^ (2 r^2)` for `1/8`-nets in `U(r)`. -/
def unitaryGridBound (r : ℕ) : ℕ := (24 * r + 1) ^ (2 * r * r)

@[simp]
theorem unitaryGridBound_zero : unitaryGridBound 0 = 1 := by
  simp [unitaryGridBound]

private lemma unitary_entry_norm_le_one {r : ℕ} (U : unitary (Matrix (Fin r) (Fin r) ℂ))
    (i j : Fin r) : ‖(U : Matrix (Fin r) (Fin r) ℂ) i j‖ ≤ 1 := by
  have hcol : ∑ k : Fin r, ‖(U : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2 = 1 := by
    have h1 : ((star (U : Matrix (Fin r) (Fin r) ℂ) *
        (U : Matrix (Fin r) (Fin r) ℂ)) j j).re = 1 := by
      rw [Unitary.coe_star_mul_self]; simp
    rw [Matrix.mul_apply, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖(U : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2 =
      (star ((U : Matrix (Fin r) (Fin r) ℂ) k j) * (U : Matrix (Fin r) (Fin r) ℂ) k j).re
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖(U : Matrix (Fin r) (Fin r) ℂ) i j‖ ^ 2 ≤ 1 := by
    rw [← hcol]
    exact Finset.single_le_sum (f := fun k : Fin r ↦ ‖(U : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg ((U : Matrix (Fin r) (Fin r) ℂ) i j)]

/-- Any subset `B` of a group `Γ` with a unitary representation `ρ : Γ →* U(r)` can be covered
by at most `unitaryGridBound r` translates of `{h | ‖ρ h - 1‖_F < 1 / 8}`. -/
private lemma exists_unitary_grid_cover {r : ℕ} (hr : 1 ≤ r) {Γ : Type*} [Group Γ]
    (ρ : Γ →* unitary (Matrix (Fin r) (Fin r) ℂ)) (B : Set Γ) :
    ∃ Y : Set Γ, Y.Finite ∧ Y ⊆ B ∧ Y.ncard ≤ unitaryGridBound r ∧
      ∀ b ∈ B, ∃ y ∈ Y,
        frobNorm (((ρ (y⁻¹ * b) : unitary (Matrix (Fin r) (Fin r) ℂ)) :
          Matrix (Fin r) (Fin r) ℂ) - 1) < 1 / 8 := by
  classical
  let M : ℕ := 24 * r + 1
  have hM_pos : 0 < M := by omega
  let bin : ℝ → Fin M :=
    fun x ↦ ⟨min (M - 1) ⌊((x + 1) / 2) * (M : ℝ)⌋₊, by omega⟩
  have hbin_prop : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      ((bin x : ℕ) : ℝ) ≤ ((x + 1) / 2) * (M : ℝ) ∧
        ((x + 1) / 2) * (M : ℝ) ≤ ((bin x : ℕ) : ℝ) + 1 := by
    intro x hx1 hx2
    let t : ℝ := ((x + 1) / 2) * (M : ℝ)
    have ht0 : 0 ≤ t := mul_nonneg (by linarith) (Nat.cast_nonneg M)
    have htM : t ≤ (M : ℝ) := by
      have : (x + 1) / 2 ≤ 1 := by linarith
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      dsimp only [t]; nlinarith
    by_cases hlt : t < (M : ℝ)
    · have hfl : ⌊t⌋₊ ≤ M - 1 := by
        have hfl_lt : ⌊t⌋₊ < M := (Nat.floor_lt ht0).mpr hlt
        omega
      have hbe : (bin x : ℕ) = ⌊t⌋₊ := min_eq_right hfl
      rw [hbe]
      exact ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
    · have ht_eq : t = (M : ℝ) := le_antisymm htM (not_lt.mp hlt)
      have hfl : ⌊t⌋₊ = M := by rw [ht_eq, Nat.floor_natCast]
      have hbe : (bin x : ℕ) = M - 1 := by simp [bin, t, hfl]
      change ((bin x : ℕ) : ℝ) ≤ t ∧ t ≤ ((bin x : ℕ) : ℝ) + 1
      rw [hbe, ht_eq]
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        rw [Nat.cast_sub hM_pos]; simp
      constructor <;> linarith
  let grid : unitary (Matrix (Fin r) (Fin r) ℂ) → (Fin r → Fin r → Fin M × Fin M) :=
    fun U i j ↦ (bin ((U : Matrix (Fin r) (Fin r) ℂ) i j).re,
      bin ((U : Matrix (Fin r) (Fin r) ℂ) i j).im)
  have hgrid_close : ∀ U V : unitary (Matrix (Fin r) (Fin r) ℂ),
      grid U = grid V →
      frobNorm (((U⁻¹ * V : unitary (Matrix (Fin r) (Fin r) ℂ)) :
        Matrix (Fin r) (Fin r) ℂ) - 1) < 1 / 8 := by
    intro U V hEq
    have hsub_eq : frobNorm (((U⁻¹ * V : unitary (Matrix (Fin r) (Fin r) ℂ)) :
        Matrix (Fin r) (Fin r) ℂ) - 1) =
        frobNorm ((V : Matrix (Fin r) (Fin r) ℂ) - (U : Matrix (Fin r) (Fin r) ℂ)) := by
      have hmul : (U : Matrix (Fin r) (Fin r) ℂ) *
            (((U⁻¹ * V : unitary (Matrix (Fin r) (Fin r) ℂ)) :
              Matrix (Fin r) (Fin r) ℂ) - 1) =
          (V : Matrix (Fin r) (Fin r) ℂ) - (U : Matrix (Fin r) (Fin r) ℂ) := by
        rw [mul_sub, mul_one]
        have hUV : U * (U⁻¹ * V) = V := by group
        have hval : (U : Matrix (Fin r) (Fin r) ℂ) *
            ((U⁻¹ * V : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) =
            (V : Matrix (Fin r) (Fin r) ℂ) := congrArg Subtype.val hUV
        rw [hval]
      rw [← frobNorm_unitary_mul U, hmul]
    rw [hsub_eq]
    have hpair_diff : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
        bin x = bin y → |x - y| ≤ 2 / (M : ℝ) := by
      intro x y hx1 hx2 hy1 hy2 hxy
      obtain ⟨hxlo, hxhi⟩ := hbin_prop x hx1 hx2
      obtain ⟨hylo, hyhi⟩ := hbin_prop y hy1 hy2
      rw [hxy] at hxlo hxhi
      have h1 : |((x + 1) / 2) * (M : ℝ) - ((y + 1) / 2) * (M : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : ((x + 1) / 2) * (M : ℝ) - ((y + 1) / 2) * (M : ℝ) =
          ((x - y) / 2) * (M : ℝ) := by ring
      rw [h2, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ)),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [le_div_iff₀ hM_rpos]
      linarith
    have hentry_sq : ∀ i j : Fin r,
        ‖(V : Matrix (Fin r) (Fin r) ℂ) i j - (U : Matrix (Fin r) (Fin r) ℂ) i j‖ ^ 2 ≤
          8 / ((M : ℝ) ^ 2) := by
      intro i j
      have hpair : grid U i j = grid V i j := congrFun (congrFun hEq i) j
      have hre_eq : bin ((U : Matrix (Fin r) (Fin r) ℂ) i j).re =
          bin ((V : Matrix (Fin r) (Fin r) ℂ) i j).re := congrArg Prod.fst hpair
      have him_eq : bin ((U : Matrix (Fin r) (Fin r) ℂ) i j).im =
          bin ((V : Matrix (Fin r) (Fin r) ℂ) i j).im := congrArg Prod.snd hpair
      have hU1 := unitary_entry_norm_le_one U i j
      have hV1 := unitary_entry_norm_le_one V i j
      have hUre := abs_le.mp ((Complex.abs_re_le_norm _).trans hU1)
      have hVre := abs_le.mp ((Complex.abs_re_le_norm _).trans hV1)
      have hUim := abs_le.mp ((Complex.abs_im_le_norm _).trans hU1)
      have hVim := abs_le.mp ((Complex.abs_im_le_norm _).trans hV1)
      have hdre : |((V : Matrix (Fin r) (Fin r) ℂ) i j).re -
          ((U : Matrix (Fin r) (Fin r) ℂ) i j).re| ≤ 2 / (M : ℝ) :=
        hpair_diff _ _ hVre.1 hVre.2 hUre.1 hUre.2 hre_eq.symm
      have hdim : |((V : Matrix (Fin r) (Fin r) ℂ) i j).im -
          ((U : Matrix (Fin r) (Fin r) ℂ) i j).im| ≤ 2 / (M : ℝ) :=
        hpair_diff _ _ hVim.1 hVim.2 hUim.1 hUim.2 him_eq.symm
      have hsq_eq : ‖(V : Matrix (Fin r) (Fin r) ℂ) i j -
          (U : Matrix (Fin r) (Fin r) ℂ) i j‖ ^ 2 =
          (((V : Matrix (Fin r) (Fin r) ℂ) i j).re -
            ((U : Matrix (Fin r) (Fin r) ℂ) i j).re) ^ 2 +
          (((V : Matrix (Fin r) (Fin r) ℂ) i j).im -
            ((U : Matrix (Fin r) (Fin r) ℂ) i j).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [hsq_eq]
      have hsq1 : (((V : Matrix (Fin r) (Fin r) ℂ) i j).re -
          ((U : Matrix (Fin r) (Fin r) ℂ) i j).re) ^ 2 ≤ (2 / (M : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdre 2
      have hsq2 : (((V : Matrix (Fin r) (Fin r) ℂ) i j).im -
          ((U : Matrix (Fin r) (Fin r) ℂ) i j).im) ^ 2 ≤ (2 / (M : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdim 2
      have hcalc : (2 / (M : ℝ)) ^ 2 + (2 / (M : ℝ)) ^ 2 = 8 / ((M : ℝ) ^ 2) := by ring
      linarith
    have htot_sq : (frobNorm ((V : Matrix (Fin r) (Fin r) ℂ) -
        (U : Matrix (Fin r) (Fin r) ℂ))) ^ 2 < (1 / 8 : ℝ) ^ 2 := by
      rw [frobNorm_sq]
      have hsum_le : ∑ i : Fin r, ∑ j : Fin r,
          ‖((V : Matrix (Fin r) (Fin r) ℂ) - (U : Matrix (Fin r) (Fin r) ℂ)) i j‖ ^ 2 ≤
          ((r : ℝ) ^ 2) * (8 / ((M : ℝ) ^ 2)) := by
        calc ∑ i : Fin r, ∑ j : Fin r,
              ‖(V : Matrix (Fin r) (Fin r) ℂ) i j - (U : Matrix (Fin r) (Fin r) ℂ) i j‖ ^ 2
            ≤ ∑ _i : Fin r, ∑ _j : Fin r, (8 / ((M : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_sq i j
          _ = ((r : ℝ) ^ 2) * (8 / ((M : ℝ) ^ 2)) := by
              simp [sq, mul_assoc]
      have hMr : (24 * (r : ℝ)) < (M : ℝ) := by
        dsimp only [M]; push_cast; linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hstrict : ((r : ℝ) ^ 2) * (8 / ((M : ℝ) ^ 2)) < (1 / 8 : ℝ) ^ 2 := by
        rw [← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hM_rpos)]
        nlinarith
      exact hsum_le.trans_lt hstrict
    have hnn := frobNorm_nonneg ((V : Matrix (Fin r) (Fin r) ℂ) - (U : Matrix (Fin r) (Fin r) ℂ))
    nlinarith
  let C := Fin r → Fin r → Fin M × Fin M
  let img : Set C := (fun b ↦ grid (ρ b)) '' B
  let Y : Set Γ := Set.range (fun c : img ↦ c.2.choose)
  have hY_fin : Y.Finite := Set.finite_range _
  have hY_sub : Y ⊆ B := by
    rintro _ ⟨c, rfl⟩; exact c.2.choose_spec.1
  have hY_card : Y.ncard ≤ unitaryGridBound r := by
    have h1 : Y.ncard ≤ Fintype.card C := by
      have hle1 : Y.ncard ≤ Nat.card img := by
        dsimp only [Y]
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ])
      have hle2 : Nat.card img ≤ Fintype.card C := by
        rw [Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
        exact (Set.ncard_le_ncard (Set.subset_univ img) Set.finite_univ).trans
          (by rw [Set.ncard_univ])
      exact hle1.trans hle2
    have hcardC : Fintype.card C = unitaryGridBound r := by
      simp only [C, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finset.prod_const,
        Finset.card_univ, unitaryGridBound, M]
      rw [← pow_mul, ← sq, ← pow_mul, show 2 * (r * r) = 2 * r * r by ring]
    exact hcardC ▸ h1
  refine ⟨Y, hY_fin, hY_sub, hY_card, fun b hb ↦ ?_⟩
  let c : img := ⟨grid (ρ b), ⟨b, hb, rfl⟩⟩
  refine ⟨c.2.choose, ⟨c, rfl⟩, ?_⟩
  simpa [map_mul, map_inv] using hgrid_close (ρ c.2.choose) (ρ b) c.2.choose_spec.2

/-- Weakly polynomial growth yields arbitrarily large tripling scales `n` with
`|S^(3n)| ≤ 3^(d + 1) |S^n|`. -/
theorem exists_tripling_scale_of_hasWeaklyPolynomialGrowthSet {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsFiniteSymmGenSet S) (hweak : Group.HasWeaklyPolynomialGrowthSet S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ M₀ : ℕ, ∃ n : ℕ, M₀ ≤ n ∧ 1 ≤ n ∧
      ((S ^ (3 * n)).ncard : ℝ) ≤ K * ((S ^ n).ncard : ℝ) := by
  obtain ⟨C, hC, d, hd, u, hu_mono, hu_pos, hbound⟩ := hweak
  let K : ℝ := (3 : ℝ) ^ (d + 1)
  have hK_ge : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨K, hK_ge, fun M₀ ↦ ?_⟩
  by_contra! hcontra
  let k₀ : ℕ := M₀ + 1
  have hind : ∀ t : ℕ,
      K ^ t * ((S ^ (3 ^ k₀)).ncard : ℝ) ≤ ((S ^ (3 ^ (k₀ + t))).ncard : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hm0 : M₀ ≤ 3 ^ (k₀ + t) :=
        (Nat.le_succ M₀).trans ((Nat.lt_pow_self (by decide : 1 < 3)).le.trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k₀ t)))
      have hstep := (hcontra (3 ^ (k₀ + t)) hm0 (Nat.one_le_pow _ 3 (by decide))).le
      rw [← pow_succ' 3 (k₀ + t), add_assoc k₀ t 1] at hstep
      exact (by ring : K ^ (t + 1) * ((S ^ (3 ^ k₀)).ncard : ℝ) =
        K * (K ^ t * ((S ^ (3 ^ k₀)).ncard : ℝ))).le.trans
        ((mul_le_mul_of_nonneg_left ih (by positivity)).trans hstep)
  have h1S : (1 : ℝ) ≤ ((S ^ (3 ^ k₀)).ncard : ℝ) := by
    rw [← Group.cayleyGrowth_def]
    exact_mod_cast Group.one_le_cayleyGrowth hS.finite hS.one_mem (3 ^ k₀)
  obtain ⟨T, hT⟩ := exists_nat_gt (C * ((3 : ℝ) ^ (k₀ + 1)) ^ d)
  have hev := Filter.tendsto_atTop.mp hu_mono.tendsto_atTop (3 ^ (k₀ + T))
  obtain ⟨m, hm⟩ := hev.exists
  have hlog_ge : k₀ + T ≤ Nat.log 3 (u m) :=
    Nat.le_log_of_pow_le (by decide : 1 < 3) hm
  let t : ℕ := Nat.log 3 (u m) - k₀
  have ht_ge : T ≤ t := by omega
  have hum_pos : 1 ≤ u m := hu_pos.trans (hu_mono.monotone (Nat.zero_le m))
  have hpow_le : 3 ^ (k₀ + t) ≤ u m := by
    have : k₀ + t = Nat.log 3 (u m) := by omega
    rw [this]
    exact Nat.pow_log_le_self 3 (by omega)
  have hlt_pow : u m < 3 ^ (k₀ + t + 1) := by
    have : k₀ + t + 1 = Nat.log 3 (u m) + 1 := by omega
    rw [this]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) (u m)
  have hKeq : K ^ t = ((3 : ℝ) ^ d) ^ t * (3 : ℝ) ^ t := by
    dsimp only [K]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, mul_pow]
  have hlow : ((3 : ℝ) ^ d) ^ t * (3 : ℝ) ^ t ≤ ((S ^ (u m)).ncard : ℝ) := by
    have hmono : ((S ^ (3 ^ (k₀ + t))).ncard : ℝ) ≤ ((S ^ (u m)).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (Set.pow_subset_pow_right hS.one_mem hpow_le)
        (Group.cayleyBall_def S (u m) ▸ Group.finite_cayleyBall hS.finite (u m))
    calc ((3 : ℝ) ^ d) ^ t * (3 : ℝ) ^ t = K ^ t * 1 := by rw [hKeq, mul_one]
      _ ≤ K ^ t * ((S ^ (3 ^ k₀)).ncard : ℝ) := mul_le_mul_of_nonneg_left h1S (by positivity)
      _ ≤ ((S ^ (3 ^ (k₀ + t))).ncard : ℝ) := hind t
      _ ≤ ((S ^ (u m)).ncard : ℝ) := hmono
  have hupp : ((S ^ (u m)).ncard : ℝ) ≤
      (C * ((3 : ℝ) ^ (k₀ + 1)) ^ d) * ((3 : ℝ) ^ d) ^ t := by
    have hb := hbound m
    rw [Group.cayleyGrowth_def] at hb
    have hum_le : (u m : ℝ) ≤ (3 : ℝ) ^ (k₀ + t + 1) := by exact_mod_cast hlt_pow.le
    have hrpow : (u m : ℝ) ^ d ≤ ((3 : ℝ) ^ (k₀ + t + 1)) ^ d :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hum_le hd
    calc ((S ^ (u m)).ncard : ℝ) ≤ C * (u m : ℝ) ^ d := hb
      _ ≤ C * ((3 : ℝ) ^ (k₀ + t + 1)) ^ d := mul_le_mul_of_nonneg_left hrpow hC.le
      _ = (C * ((3 : ℝ) ^ (k₀ + 1)) ^ d) * ((3 : ℝ) ^ d) ^ t := by
        rw [show k₀ + t + 1 = (k₀ + 1) + t by omega, pow_add,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast ((3 : ℝ) ^ d) t, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (3 : ℝ) t, ← Real.rpow_mul (by positivity),
          mul_comm (t : ℝ) d, mul_assoc]
  have h3t_le : (3 : ℝ) ^ t ≤ C * ((3 : ℝ) ^ (k₀ + 1)) ^ d :=
    le_of_mul_le_mul_right (by linarith [hlow.trans hupp])
      (by positivity : (0 : ℝ) < ((3 : ℝ) ^ d) ^ t)
  have ht_lt : (t : ℝ) < (3 : ℝ) ^ t := by
    exact_mod_cast Nat.lt_pow_self (n := t) (by decide : 1 < 3)
  have hTt : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht_ge
  linarith

/-- Any finite-index subgroup of a group with weakly polynomial growth admits a finite symmetric
generating set with weakly polynomial growth. -/
theorem exists_weaklyPolynomial_of_finiteIndex {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsFiniteSymmGenSet S) (hweak : Group.HasWeaklyPolynomialGrowthSet S)
    (H : Subgroup Γ) [H.FiniteIndex] :
    ∃ S' : Set H, Group.IsFiniteSymmGenSet S' ∧ Group.HasWeaklyPolynomialGrowthSet S' := by
  classical
  have hΓ_fg : Group.FG Γ :=
    Group.fg_iff'.mpr ⟨hS.finite.toFinset.card, hS.finite.toFinset, rfl,
      by simpa [Set.Finite.coe_toFinset] using hS.closure_eq_top⟩
  have hH_fg : Group.FG H := Subgroup.fg_of_index_ne_zero H
  obtain ⟨_, T, -, hT⟩ := Group.fg_iff'.mp hH_fg
  let S' : Set H := insert 1 ((T : Set H) ∪ (T : Set H)⁻¹)
  have hS'_fin : S'.Finite :=
    ((Finset.finite_toSet T).union (Finset.finite_toSet T).inv).insert 1
  have hS'_one : (1 : H) ∈ S' := Set.mem_insert 1 _
  have hS'_symm : S'⁻¹ = S' := by
    ext x
    simp only [S', Set.mem_inv, Set.mem_insert_iff, Set.mem_union, inv_eq_one, inv_inv]
    tauto
  have hS'_gen : Subgroup.closure S' = ⊤ := by
    refine top_unique ?_
    rw [← hT]
    exact Subgroup.closure_mono fun x hx ↦ Set.mem_insert_of_mem _ (Or.inl hx)
  have hS'_set : Group.IsFiniteSymmGenSet S' := ⟨hS'_fin, hS'_one, hS'_symm, hS'_gen⟩
  have hrad : ∀ x ∈ S', ∃ L : ℕ, (x : Γ) ∈ S ^ L := fun x _ ↦ by
    obtain ⟨L, hL⟩ := hS.exists_mem_cayleyBall (x : Γ)
    exact ⟨L, Group.cayleyBall_def S L ▸ hL⟩
  choose len hlen using hrad
  let L : ℕ := max 1 (hS'_fin.toFinset.sup fun x ↦ if hx : x ∈ S' then len x hx else 0)
  have hL_pos : 1 ≤ L := le_max_left 1 _
  have hS'_sub : Subtype.val '' S' ⊆ S ^ L := by
    rintro _ ⟨x, hx, rfl⟩
    have hle : len x hx ≤ L := by
      have hsup := Finset.le_sup (f := fun y ↦ if hy : y ∈ S' then len y hy else 0)
        (hS'_fin.mem_toFinset.mpr hx)
      simp only [hx, ↓reduceDIte] at hsup
      exact hsup.trans (le_max_right _ _)
    exact Set.pow_subset_pow_right hS.one_mem hle (hlen x hx)
  have hpow_sub : ∀ m : ℕ, Subtype.val '' (S' ^ m) ⊆ S ^ (L * m) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, mul_zero, Set.image_one]
      exact subset_rfl
    | succ m ih =>
      rw [pow_succ, mul_add, mul_one, pow_add]
      rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : Γ), ih ⟨a, ha, rfl⟩, (b : Γ), hS'_sub ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨C, hC, d, hd, u, hu_mono, hu_pos, hbound⟩ := hweak
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hu_mono.tendsto_atTop L)
  let v : ℕ → ℕ := fun k ↦ u (k₀ + k * L) / L
  have hv_pos : 1 ≤ v 0 := by
    dsimp only [v]
    rw [zero_mul, add_zero]
    exact Nat.div_pos (hk₀ k₀ le_rfl) (by omega)
  have hu_step : ∀ a b : ℕ, u a + b ≤ u (a + b) := fun a b ↦ by
    induction b with
    | zero => simp
    | succ b ih =>
      have hlt : u (a + b) < u (a + (b + 1)) := hu_mono (by omega)
      omega
  have hv_mono : StrictMono v := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    dsimp only [v]
    have hge : u (k₀ + k * L) + L ≤ u (k₀ + (k + 1) * L) := by
      rw [add_mul, one_mul, ← add_assoc]
      exact hu_step (k₀ + k * L) L
    have hdiv : u (k₀ + k * L) / L + 1 ≤ (u (k₀ + k * L) + L) / L := by
      rw [Nat.add_div_right _ (by omega : 0 < L)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hdiv.trans (Nat.div_le_div_right hge))
  refine ⟨S', hS'_set, C * ((2 * (L : ℝ)) ^ d), by positivity, d, hd, v, hv_mono, hv_pos,
    fun k ↦ ?_⟩
  rw [Group.cayleyGrowth_def]
  have hcard_le : (S' ^ (v k)).ncard ≤ (S ^ (u (k₀ + k * L))).ncard := by
    have h1 : (S' ^ (v k)).ncard = (Subtype.val '' (S' ^ (v k))).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    rw [h1]
    have hmul_le : L * v k ≤ u (k₀ + k * L) := Nat.mul_div_le (u (k₀ + k * L)) L
    exact Set.ncard_le_ncard
      ((hpow_sub (v k)).trans (Set.pow_subset_pow_right hS.one_mem hmul_le))
      (Group.cayleyBall_def S (u (k₀ + k * L)) ▸ Group.finite_cayleyBall hS.finite (u (k₀ + k * L)))
  have hu_le : u (k₀ + k * L) ≤ 2 * L * v k := by
    have hdiv := Nat.div_add_mod (u (k₀ + k * L)) L
    have hmod := Nat.mod_lt (u (k₀ + k * L)) (by omega : 0 < L)
    have hvk : 1 ≤ v k := hv_pos.trans (hv_mono.monotone (Nat.zero_le k))
    dsimp only [v] at hvk ⊢
    nlinarith
  have hcast_le : ((S' ^ (v k)).ncard : ℝ) ≤ ((S ^ (u (k₀ + k * L))).ncard : ℝ) :=
    Nat.cast_le.mpr hcard_le
  have hb := hbound (k₀ + k * L)
  rw [Group.cayleyGrowth_def] at hb
  have hrpow : (u (k₀ + k * L) : ℝ) ^ d ≤ (2 * (L : ℝ)) ^ d * (v k : ℝ) ^ d := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hu_le) hd
  calc ((S' ^ (v k)).ncard : ℝ) ≤ ((S ^ (u (k₀ + k * L))).ncard : ℝ) := hcast_le
    _ ≤ C * (u (k₀ + k * L) : ℝ) ^ d := hb
    _ ≤ C * ((2 * (L : ℝ)) ^ d * (v k : ℝ) ^ d) := mul_le_mul_of_nonneg_left hrpow hC.le
    _ = C * (2 * (L : ℝ)) ^ d * (v k : ℝ) ^ d := by ring

/-- Any surjective homomorphic image of a group with weakly polynomial growth admits a finite
symmetric generating set with weakly polynomial growth. -/
theorem exists_weaklyPolynomial_of_surjective {Γ Q : Type*} [Group Γ] [Group Q] {S : Set Γ}
    (hS : Group.IsFiniteSymmGenSet S) (hweak : Group.HasWeaklyPolynomialGrowthSet S)
    {φ : Γ →* Q} (hsurj : Function.Surjective φ) :
    ∃ SQ : Set Q, Group.IsFiniteSymmGenSet SQ ∧ Group.HasWeaklyPolynomialGrowthSet SQ := by
  let SQ : Set Q := φ '' S
  have hSQ_fin : SQ.Finite := hS.finite.image φ
  have hSQ_one : (1 : Q) ∈ SQ := ⟨1, hS.one_mem, map_one φ⟩
  have hSQ_symm : SQ⁻¹ = SQ := by
    ext q
    simp only [SQ, Set.mem_inv, Set.mem_image]
    constructor
    · rintro ⟨g, hg, hgq⟩
      exact ⟨g⁻¹, hS.inv_eq_self ▸ Set.inv_mem_inv.mpr hg, by rw [map_inv, hgq, inv_inv]⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g⁻¹, hS.inv_eq_self ▸ Set.inv_mem_inv.mpr hg, map_inv φ g⟩
  have hSQ_gen : Subgroup.closure SQ = ⊤ := by
    rw [← MonoidHom.map_closure, hS.closure_eq_top, Subgroup.map_top_of_surjective φ hsurj]
  have hpow : ∀ n : ℕ, SQ ^ n = φ '' (S ^ n) := by
    intro n
    induction n with
    | zero =>
      ext q; simp only [pow_zero, Set.mem_one, Set.mem_image]
      constructor
      · rintro rfl; exact ⟨1, rfl, map_one φ⟩
      · rintro ⟨_, rfl, rfl⟩; exact map_one φ
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      ext q; simp only [Set.mem_mul, Set.mem_image, SQ]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul φ a b⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, (map_mul φ a b).symm⟩
  obtain ⟨C, hC, d, hd, u, hu_mono, hu_pos, hbound⟩ := hweak
  refine ⟨SQ, ⟨hSQ_fin, hSQ_one, hSQ_symm, hSQ_gen⟩,
    C, hC, d, hd, u, hu_mono, hu_pos, fun k ↦ ?_⟩
  rw [Group.cayleyGrowth_def, hpow (u k)]
  have hle : (φ '' (S ^ (u k))).ncard ≤ (S ^ (u k)).ncard :=
    Set.ncard_image_le (Group.cayleyBall_def S (u k) ▸ Group.finite_cayleyBall hS.finite (u k))
  exact (Nat.cast_le.mpr hle).trans (Group.cayleyGrowth_def S (u k) ▸ hbound k)

end GridAndGrowthUtilities

/-! ### 4. Weakly Polynomial Subgroups of `U(r)` are Virtually Abelian -/

section UnitaryVirtuallyAbelian

private lemma set_mul_inv_rev {Γ : Type*} [Group Γ] (A B : Set Γ) : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  ext x
  simp only [Set.mem_inv, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨b⁻¹, Set.inv_mem_inv.mpr hb, a⁻¹, Set.inv_mem_inv.mpr ha, ?_⟩
    rw [← _root_.mul_inv_rev, h, inv_inv]
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨a⁻¹, ha, b⁻¹, hb, (_root_.mul_inv_rev b a).symm⟩

/-- Centralizer of a non-central element of minimal Frobenius distance to `1` in `B^2` has finite
index in a weakly polynomial subgroup `Γ ≤ U(r)`. -/
private lemma exists_noncentral_finiteIndex_centralizer {r : ℕ} (hr : 1 ≤ r)
    {Γ : Type*} [Group Γ] {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S)
    (hweak : Group.HasWeaklyPolynomialGrowthSet S)
    (ρ : Γ →* unitary (Matrix (Fin r) (Fin r) ℂ)) (hρ : Function.Injective ρ)
    (hnonab : ¬ ∀ x y : Γ, x * y = y * x) :
    ∃ g₀ : Γ, g₀ ∉ Subgroup.center Γ ∧ (Subgroup.centralizer {g₀}).FiniteIndex := by
  classical
  obtain ⟨K, hK_ge, htri⟩ := exists_tripling_scale_of_hasWeaklyPolynomialGrowthSet hS hweak
  let M₀ : ℕ := unitaryGridBound r * Nat.ceil (K ^ 7) + 1
  obtain ⟨n, hnM₀, hn1, hS3n⟩ := htri M₀
  let B : Set Γ := S ^ n
  have hB_fin : B.Finite := by
    dsimp only [B]; rw [← Group.cayleyBall_def]; exact Group.finite_cayleyBall hS.finite n
  have hB_one : (1 : Γ) ∈ B := Set.one_mem_pow hS.one_mem
  have hB_symm : B⁻¹ = B := by
    have hpow_inv : ∀ m : ℕ, (S ^ m)⁻¹ = S ^ m := fun m ↦ by
      induction m with
      | zero => simp [pow_zero]
      | succ m ih =>
        calc (S ^ (m + 1))⁻¹ = (S ^ m * S)⁻¹ := by rw [pow_succ]
          _ = S⁻¹ * (S ^ m)⁻¹ := set_mul_inv_rev _ _
          _ = S * S ^ m := by rw [hS.inv_eq_self, ih]
          _ = S ^ (m + 1) := (pow_succ' S m).symm
    exact hpow_inv n
  have hB_pow : ∀ m : ℕ, B ^ m = S ^ (m * n) := fun m ↦ by
    dsimp only [B]; rw [← pow_mul, mul_comm]
  have hB3 : ((B ^ 3).ncard : ℝ) ≤ K * (B.ncard : ℝ) := by
    rw [hB_pow 3]; exact hS3n
  have hB9 : ((B ^ 9).ncard : ℝ) ≤ K ^ 7 * (B.ncard : ℝ) :=
    Group.ncard_pow_le_of_ncard_pow_three_le (by decide : 3 ≤ 9) hB_fin hB_symm hB3
  have hB2_fin : (B ^ 2).Finite := by
    rw [← Group.cayleyBall_def]; exact Group.finite_cayleyBall hB_fin 2
  have hB8_fin : (B ^ 8).Finite := by
    rw [← Group.cayleyBall_def]; exact Group.finite_cayleyBall hB_fin 8
  have hB9_fin : (B ^ 9).Finite := by
    rw [← Group.cayleyBall_def]; exact Group.finite_cayleyBall hB_fin 9
  have hex_nc : ∃ g ∈ B ^ 2, g ∉ Subgroup.center Γ := by
    by_contra! hall
    apply hnonab
    have hS_sub_B2 : S ⊆ B ^ 2 := by
      have h1 : S ⊆ B := by
        simpa [pow_one] using Set.pow_subset_pow_right hS.one_mem hn1
      exact h1.trans (Set.subset_pow hB_one (by decide : 2 ≠ 0))
    have hcenter_top : Subgroup.center Γ = ⊤ := by
      rw [← top_le_iff, ← hS.closure_eq_top, Subgroup.closure_le]
      exact fun s hs ↦ hall s (hS_sub_B2 hs)
    intro x y
    have hx : x ∈ Subgroup.center Γ := hcenter_top.symm ▸ trivial
    exact (Subgroup.mem_center_iff.mp hx y).symm
  let Anc : Finset Γ := hB2_fin.toFinset.filter (fun g ↦ g ∉ Subgroup.center Γ)
  have hAnc_ne : Anc.Nonempty := by
    obtain ⟨g, hgB2, hgnc⟩ := hex_nc
    exact ⟨g, Finset.mem_filter.mpr ⟨hB2_fin.mem_toFinset.mpr hgB2, hgnc⟩⟩
  let dist1 : Γ → ℝ := fun g ↦ frobNorm ((ρ g : Matrix (Fin r) (Fin r) ℂ) - 1)
  obtain ⟨g₀, hg₀_mem, hg₀_min⟩ := Finset.exists_min_image Anc dist1 hAnc_ne
  have hg₀_B2 : g₀ ∈ B ^ 2 := hB2_fin.mem_toFinset.mp (Finset.mem_filter.mp hg₀_mem).1
  have hg₀_nc : g₀ ∉ Subgroup.center Γ := (Finset.mem_filter.mp hg₀_mem).2
  let η₀ : ℝ := dist1 g₀
  have hη₀_pos : 0 < η₀ := by
    refine lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm fun h0 ↦ hg₀_nc ?_)
    have hρ1 : ρ g₀ = 1 := Subtype.ext (sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp h0))
    have hg₀1 : g₀ = 1 := hρ (hρ1.trans (map_one ρ).symm)
    rw [hg₀1]; exact one_mem _
  have hmin_center : ∀ x ∈ B ^ 2, dist1 x < η₀ → x ∈ Subgroup.center Γ := by
    intro x hxB2 hxlt
    by_contra hxnc
    have hxAnc : x ∈ Anc := Finset.mem_filter.mpr ⟨hB2_fin.mem_toFinset.mpr hxB2, hxnc⟩
    linarith [hg₀_min x hxAnc]
  let E : Set Γ := { x ∈ B ^ 8 | dist1 x < η₀ / 2 }
  have hE_fin : E.Finite := hB8_fin.subset fun _ hx ↦ hx.1
  let isPack : Finset Γ → Prop := fun W ↦
    (W : Set Γ) ⊆ E ∧
      ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ →
        Disjoint ((fun b ↦ w₁ * b) '' B) ((fun b ↦ w₂ * b) '' B)
  let packs : Finset (Finset Γ) := hE_fin.toFinset.powerset.filter isPack
  have hpacks_ne : packs.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact ⟨by simp, fun _ h ↦ by simp at h⟩
  obtain ⟨W, hW_mem, hW_max⟩ := Finset.exists_max_image packs Finset.card hpacks_ne
  have hW_pack : isPack W := (Finset.mem_filter.mp hW_mem).2
  have hW_subE : (W : Set Γ) ⊆ E := hW_pack.1
  have hW_card_le : W.card ≤ Nat.ceil (K ^ 7) := by
    have hbi_sub : (⋃ w ∈ (W : Set Γ), (fun b ↦ w * b) '' B) ⊆ B ^ 9 := by
      rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨hw, rfl⟩, b, hb, rfl⟩
      have hwB8 : w ∈ B ^ 8 := (hW_subE hw).1
      rw [show (9 : ℕ) = 8 + 1 by rfl, pow_add, pow_one]
      exact ⟨w, hwB8, b, hb, rfl⟩
    have hsum_eq : (⋃ w ∈ (W : Set Γ), (fun b ↦ w * b) '' B).ncard = W.card * B.ncard := by
      have haux : ∀ (F : Finset Γ),
          (∀ w₁ ∈ F, ∀ w₂ ∈ F, w₁ ≠ w₂ →
            Disjoint ((fun b ↦ w₁ * b) '' B) ((fun b ↦ w₂ * b) '' B)) →
          (⋃ w ∈ (F : Set Γ), (fun b ↦ w * b) '' B).ncard = F.card * B.ncard := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simp
        | @insert a F ha ih =>
          intro hdisj
          have hdisjF : ∀ w₁ ∈ F, ∀ w₂ ∈ F, w₁ ≠ w₂ →
              Disjoint ((fun b ↦ w₁ * b) '' B) ((fun b ↦ w₂ * b) '' B) := fun w₁ hw₁ w₂ hw₂ hne ↦
            hdisj w₁ (Finset.mem_insert_of_mem hw₁) w₂ (Finset.mem_insert_of_mem hw₂) hne
          have hdisj_a : Disjoint ((fun b ↦ a * b) '' B)
              (⋃ w ∈ (F : Set Γ), (fun b ↦ w * b) '' B) := by
            rw [Set.disjoint_iUnion₂_right]
            intro w hw
            exact hdisj a (Finset.mem_insert_self a F) w (Finset.mem_insert_of_mem hw)
              (fun h ↦ ha (h ▸ hw))
          have hfin_F : (⋃ w ∈ (F : Set Γ), (fun b ↦ w * b) '' B).Finite :=
            F.finite_toSet.biUnion fun _ _ ↦ hB_fin.image _
          rw [Finset.coe_insert, Set.biUnion_insert,
            Set.ncard_union_eq hdisj_a (hB_fin.image _) hfin_F,
            Set.ncard_image_of_injective B (mul_right_injective a), ih hdisjF,
            Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
      exact haux W hW_pack.2
    have hle_B9 : W.card * B.ncard ≤ (B ^ 9).ncard := by
      rw [← hsum_eq]; exact Set.ncard_le_ncard hbi_sub hB9_fin
    have hB_pos : (0 : ℝ) < (B.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hB_fin).mpr ⟨1, hB_one⟩
    have hW_real : (W.card : ℝ) ≤ K ^ 7 := by
      have h1 : (W.card : ℝ) * (B.ncard : ℝ) ≤ K ^ 7 * (B.ncard : ℝ) :=
        (by exact_mod_cast hle_B9 :
          (W.card : ℝ) * (B.ncard : ℝ) ≤ ((B ^ 9).ncard : ℝ)).trans hB9
      exact le_of_mul_le_mul_right h1 hB_pos
    exact Nat.cast_le.mp (hW_real.trans (Nat.le_ceil (K ^ 7)))
  have hW_cover : ∀ x ∈ E, ∃ w ∈ W, w⁻¹ * x ∈ Subgroup.center Γ := by
    intro x hxE
    by_cases hxW : x ∈ W
    · exact ⟨x, hxW, by simp⟩
    · have hex_inter :
          ∃ w ∈ W, ¬ Disjoint ((fun b ↦ x * b) '' B) ((fun b ↦ w * b) '' B) := by
        by_contra! hall_disj
        have hins_pack : isPack (insert x W) := by
          refine ⟨?_, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzW
            · exact hxE
            · exact hW_subE hzW
          · intro w₁ hw₁ w₂ hw₂ hne
            rcases Finset.mem_insert.mp hw₁ with rfl | hw₁W <;>
            rcases Finset.mem_insert.mp hw₂ with rfl | hw₂W
            · exact (hne rfl).elim
            · exact hall_disj w₂ hw₂W
            · exact (hall_disj w₁ hw₁W).symm
            · exact hW_pack.2 w₁ hw₁W w₂ hw₂W hne
        have hins_mem : insert x W ∈ packs := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hins_pack⟩
          intro z hz
          exact hE_fin.mem_toFinset.mpr (hins_pack.1 hz)
        have hle := hW_max (insert x W) hins_mem
        rw [Finset.card_insert_of_notMem hxW] at hle
        omega
      obtain ⟨w, hwW, hndisj⟩ := hex_inter
      rw [Set.not_disjoint_iff] at hndisj
      obtain ⟨_, ⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, hEq⟩⟩ := hndisj
      dsimp only at hEq
      have hwx_B2 : w⁻¹ * x ∈ B ^ 2 := by
        have heq : w⁻¹ * x = b₂ * b₁⁻¹ := by
          calc w⁻¹ * x = w⁻¹ * (x * b₁) * b₁⁻¹ := by group
            _ = w⁻¹ * (w * b₂) * b₁⁻¹ := by rw [← hEq]
            _ = b₂ * b₁⁻¹ := by group
        rw [heq, sq]
        exact ⟨b₂, hb₂, b₁⁻¹, hB_symm ▸ Set.inv_mem_inv.mpr hb₁, rfl⟩
      have hwx_dist : dist1 (w⁻¹ * x) < η₀ := by
        dsimp only [dist1]
        rw [map_mul, map_inv]
        have htri := frobNorm_unitary_mul_sub_one (ρ w)⁻¹ (ρ x)
        rw [frobNorm_unitary_inv_sub_one] at htri
        have hwE := (hW_subE hwW).2
        have hxE' := hxE.2
        dsimp only [dist1] at hwE hxE'
        linarith
      exact ⟨w, hwW, hmin_center (w⁻¹ * x) hwx_B2 hwx_dist⟩
  let Φ : Γ → Γ := fun h ↦ h * g₀ * h⁻¹ * g₀⁻¹
  have hΦ_E : ∀ h ∈ B ^ 2, dist1 h < 1 / 8 → Φ h ∈ E := by
    intro h hhB2 hhdist
    refine ⟨?_, ?_⟩
    · have hhinv : h⁻¹ ∈ B ^ 2 := by
        have hB2_symm : (B ^ 2)⁻¹ = B ^ 2 := by
          rw [sq, set_mul_inv_rev, hB_symm]
        exact hB2_symm ▸ Set.inv_mem_inv.mpr hhB2
      have hg₀inv : g₀⁻¹ ∈ B ^ 2 := by
        have hB2_symm : (B ^ 2)⁻¹ = B ^ 2 := by
          rw [sq, set_mul_inv_rev, hB_symm]
        exact hB2_symm ▸ Set.inv_mem_inv.mpr hg₀_B2
      have hpow8 : B ^ 8 = B ^ 2 * B ^ 2 * B ^ 2 * B ^ 2 := by
        simp only [← pow_add]
      rw [hpow8]
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hhB2 hg₀_B2) hhinv) hg₀inv
    · dsimp only [dist1, Φ]
      simp only [map_mul, map_inv]
      have hc := frobNorm_unitary_commutator_le (ρ h) (ρ g₀)
      dsimp only [dist1, η₀] at hhdist ⊢
      nlinarith
  have hΦ_fiber_cent : ∀ h₁ h₂ : Γ, dist1 h₁ < 1 / 8 → dist1 h₂ < 1 / 8 →
      ∀ w : Γ, w⁻¹ * Φ h₁ ∈ Subgroup.center Γ → w⁻¹ * Φ h₂ ∈ Subgroup.center Γ →
      h₂⁻¹ * h₁ ∈ Subgroup.centralizer {g₀} := by
    intro h₁ h₂ hh₁ hh₂ w hw₁ hw₂
    let c : Γ := (Φ h₂)⁻¹ * Φ h₁
    have hc_cent : c ∈ Subgroup.center Γ := by
      have heq : c = (w⁻¹ * Φ h₂)⁻¹ * (w⁻¹ * Φ h₁) := by dsimp only [c]; group
      rw [heq]
      exact mul_mem (inv_mem hw₂) hw₁
    let u : Γ := h₂⁻¹ * h₁
    have hu_conj : g₀ * u⁻¹ * g₀⁻¹ = u⁻¹ * c := by
      have h1 : Φ h₁ = Φ h₂ * c := by dsimp only [c]; group
      have hc_comm_g₀ : g₀⁻¹ * c * g₀ = c := by
        have := Subgroup.mem_center_iff.mp hc_cent g₀
        calc g₀⁻¹ * c * g₀ = g₀⁻¹ * (c * g₀) := by rw [mul_assoc]
          _ = g₀⁻¹ * (g₀ * c) := by rw [← this]
          _ = c := by group
      have hc_comm_h₂ : h₂⁻¹ * c * h₂ = c := by
        have := Subgroup.mem_center_iff.mp hc_cent h₂
        calc h₂⁻¹ * c * h₂ = h₂⁻¹ * (c * h₂) := by rw [mul_assoc]
          _ = h₂⁻¹ * (h₂ * c) := by rw [← this]
          _ = c := by group
      have h2 : h₁ * g₀ * h₁⁻¹ = h₂ * g₀ * h₂⁻¹ * c := by
        calc h₁ * g₀ * h₁⁻¹ = Φ h₁ * g₀ := by dsimp only [Φ]; group
          _ = Φ h₂ * c * g₀ := by rw [h1]
          _ = (h₂ * g₀ * h₂⁻¹) * (g₀⁻¹ * c * g₀) := by dsimp only [Φ]; group
          _ = h₂ * g₀ * h₂⁻¹ * c := by rw [hc_comm_g₀]
      have h3 : u * g₀ * u⁻¹ = g₀ * c := by
        calc u * g₀ * u⁻¹ = h₂⁻¹ * (h₁ * g₀ * h₁⁻¹) * h₂ := by dsimp only [u]; group
          _ = h₂⁻¹ * (h₂ * g₀ * h₂⁻¹ * c) * h₂ := by rw [h2]
          _ = g₀ * (h₂⁻¹ * c * h₂) := by group
          _ = g₀ * c := by rw [hc_comm_h₂]
      calc g₀ * u⁻¹ * g₀⁻¹ = u⁻¹ * (u * g₀ * u⁻¹) * g₀⁻¹ := by group
        _ = u⁻¹ * (g₀ * c) * g₀⁻¹ := by rw [h3]
        _ = u⁻¹ * (g₀ * c * g₀⁻¹) := by group
        _ = u⁻¹ * c := by
            have := Subgroup.mem_center_iff.mp hc_cent g₀⁻¹
            have hcg : g₀ * c * g₀⁻¹ = c := by
              calc g₀ * c * g₀⁻¹ = g₀ * (c * g₀⁻¹) := by rw [mul_assoc]
                _ = g₀ * (g₀⁻¹ * c) := by rw [← this]
                _ = c := by group
            rw [hcg]
    have hρc : ρ c = 1 := by
      refine unitary_commutator_eq_one_of_commute_of_frobNorm_lt
        (ρ u⁻¹) (ρ g₀) (ρ c) ?_ ?_ ?_
      · simpa [map_mul, map_inv] using congrArg ρ hu_conj
      · rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hc_cent g₀]
      · rw [map_inv, frobNorm_unitary_inv_sub_one]
        dsimp only [u]
        rw [map_mul, map_inv]
        have htri := frobNorm_unitary_mul_sub_one (ρ h₂)⁻¹ (ρ h₁)
        rw [frobNorm_unitary_inv_sub_one] at htri
        dsimp only [dist1] at hh₁ hh₂
        linarith
    have hc1 : c = 1 := hρ (hρc.trans (map_one ρ).symm)
    rw [hc1, mul_one] at hu_conj
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hgu : g₀ * u⁻¹ = u⁻¹ * g₀ := by
      calc g₀ * u⁻¹ = (g₀ * u⁻¹ * g₀⁻¹) * g₀ := by group
        _ = u⁻¹ * g₀ := by rw [hu_conj]
    calc g₀ * u = u * (u⁻¹ * g₀) * u := by group
      _ = u * (g₀ * u⁻¹) * u := by rw [← hgu]
      _ = u * g₀ := by group
  obtain ⟨Y, hY_fin, hY_sub, hY_card, hY_cov⟩ := exists_unitary_grid_cover hr ρ B
  let P : Γ × Γ → Set Γ := fun p ↦
    { b ∈ B | dist1 (p.1⁻¹ * b) < 1 / 8 ∧ p.2⁻¹ * Φ (p.1⁻¹ * b) ∈ Subgroup.center Γ }
  let active : Set (Γ × Γ) := { p ∈ Y ×ˢ (W : Set Γ) | (P p).Nonempty }
  have hact_fin : active.Finite := (hY_fin.prod W.finite_toSet).subset fun _ hp ↦ hp.1
  have : Finite active := hact_fin.to_subtype
  let Z : Set Γ := Set.range (fun p : active ↦ p.2.2.choose)
  have hZ_fin : Z.Finite := Set.finite_range _
  have hZ_card : Z.ncard ≤ n := by
    have h1 : Z.ncard ≤ active.ncard := by
      dsimp only [Z]
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans
        (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
    have h2 : active.ncard ≤ (Y ×ˢ (W : Set Γ)).ncard :=
      Set.ncard_le_ncard (fun _ hp ↦ hp.1) (hY_fin.prod W.finite_toSet)
    have h3 : (Y ×ˢ (W : Set Γ)).ncard = Y.ncard * W.card := by
      rw [Set.ncard_prod, Set.ncard_coe_finset]
    have h4 : Y.ncard * W.card ≤ unitaryGridBound r * Nat.ceil (K ^ 7) :=
      Nat.mul_le_mul hY_card hW_card_le
    omega
  have hB_cov : S ^ n ⊆ Z * (Subgroup.centralizer {g₀} : Set Γ) := by
    intro b hb
    obtain ⟨y, hyY, hyb⟩ := hY_cov b hb
    have hyb_B2 : y⁻¹ * b ∈ B ^ 2 := by
      rw [sq]
      exact ⟨y⁻¹, hB_symm ▸ Set.inv_mem_inv.mpr (hY_sub hyY), b, hb, rfl⟩
    have hΦ_in : Φ (y⁻¹ * b) ∈ E := hΦ_E (y⁻¹ * b) hyb_B2 hyb
    obtain ⟨w, hwW, hwc⟩ := hW_cover (Φ (y⁻¹ * b)) hΦ_in
    have hbP : b ∈ P (y, w) := ⟨hb, hyb, hwc⟩
    have hp_act : (y, w) ∈ active := ⟨⟨hyY, hwW⟩, ⟨b, hbP⟩⟩
    let p_sub : active := ⟨(y, w), hp_act⟩
    let z : Γ := p_sub.2.2.choose
    have hzP : z ∈ P (y, w) := p_sub.2.2.choose_spec
    have hzZ : z ∈ Z := ⟨p_sub, rfl⟩
    have hcent : (y⁻¹ * z)⁻¹ * (y⁻¹ * b) ∈ Subgroup.centralizer {g₀} :=
      hΦ_fiber_cent (y⁻¹ * b) (y⁻¹ * z) hbP.2.1 hzP.2.1 w hbP.2.2 hzP.2.2
    have hzb : z⁻¹ * b ∈ Subgroup.centralizer {g₀} := by
      simpa [_root_.mul_inv_rev, mul_assoc] using hcent
    exact ⟨z, hzZ, z⁻¹ * b, hzb, mul_inv_cancel_left z b⟩
  exact ⟨g₀, hg₀_nc, Group.finiteIndex_of_pow_subset_mul hS (Subgroup.centralizer {g₀}) hZ_fin
    hZ_card hB_cov⟩

/-- Hermitian splitting of a subgroup `C` commuting with a non-central unitary matrix `U ∈ U(r)`:
produces two unitary representations `ρ₁, ρ₂` of strictly smaller dimensions `r₁, r₂ < r` with
`ρ₁.ker ⊓ ρ₂.ker = ⊥`. -/
private lemma exists_unitary_block_split {r : ℕ} (hr : 1 ≤ r) {C : Type*} [Group C]
    (ρ : C →* unitary (Matrix (Fin r) (Fin r) ℂ)) (hρ : Function.Injective ρ)
    (U : unitary (Matrix (Fin r) (Fin r) ℂ))
    (hU_nonscalar :
      ∀ c : ℂ, (U : Matrix (Fin r) (Fin r) ℂ) ≠ c • (1 : Matrix (Fin r) (Fin r) ℂ))
    (hcomm : ∀ g : C, ρ g * U = U * ρ g) :
    ∃ (r₁ r₂ : ℕ) (ρ₁ : C →* unitary (Matrix (Fin r₁) (Fin r₁) ℂ))
      (ρ₂ : C →* unitary (Matrix (Fin r₂) (Fin r₂) ℂ)),
      r₁ < r ∧ r₂ < r ∧ ρ₁.ker ⊓ ρ₂.ker = ⊥ := by
  classical
  let Um : Matrix (Fin r) (Fin r) ℂ := U
  let A : Matrix (Fin r) (Fin r) ℂ := ((1 / 2 : ℂ) • (Um + Umᴴ))
  let B : Matrix (Fin r) (Fin r) ℂ := ((-Complex.I / 2 : ℂ) • (Um - Umᴴ))
  have hA_herm : A.IsHermitian := by
    change ((1 / 2 : ℂ) • (Um + Umᴴ))ᴴ = (1 / 2 : ℂ) • (Um + Umᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hstar, add_comm]
  have hB_herm : B.IsHermitian := by
    change ((-Complex.I / 2 : ℂ) • (Um - Umᴴ))ᴴ = (-Complex.I / 2 : ℂ) • (Um - Umᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hstar : star (-Complex.I / 2 : ℂ) = (Complex.I / 2 : ℂ) := by simp
    rw [hstar]
    ext i j; simp [sub_eq_add_neg]; ring
  have hU_eq : Um = A + Complex.I • B := by
    ext i j
    simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((Um i j - Umᴴ i j) / 2) * hI2
  have hex_H : ∃ H : Matrix (Fin r) (Fin r) ℂ, H.IsHermitian ∧
      (∀ c : ℂ, H ≠ c • (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
      ∀ g : C,
        (ρ g : Matrix (Fin r) (Fin r) ℂ) * H = H * (ρ g : Matrix (Fin r) (Fin r) ℂ) := by
    have hcomm_U : ∀ g : C,
        (ρ g : Matrix (Fin r) (Fin r) ℂ) * Um = Um * (ρ g : Matrix (Fin r) (Fin r) ℂ) := fun g ↦
      congrArg Subtype.val (hcomm g)
    have hcomm_Ustar : ∀ g : C,
        (ρ g : Matrix (Fin r) (Fin r) ℂ) * Umᴴ =
          Umᴴ * (ρ g : Matrix (Fin r) (Fin r) ℂ) := by
      intro g
      have h1 : (ρ g⁻¹ : Matrix (Fin r) (Fin r) ℂ) * Um =
          Um * (ρ g⁻¹ : Matrix (Fin r) (Fin r) ℂ) := hcomm_U g⁻¹
      have h2 := congrArg Matrix.conjTranspose h1
      simp only [Matrix.conjTranspose_mul] at h2
      have hstar_inv : (ρ g⁻¹ : Matrix (Fin r) (Fin r) ℂ)ᴴ =
          (ρ g : Matrix (Fin r) (Fin r) ℂ) := by
        rw [map_inv]
        change ((star (ρ g : Matrix (Fin r) (Fin r) ℂ))ᴴ) = (ρ g : Matrix (Fin r) (Fin r) ℂ)
        exact Matrix.conjTranspose_conjTranspose _
      rw [hstar_inv] at h2
      exact h2.symm
    have hcomm_A : ∀ g : C,
        (ρ g : Matrix (Fin r) (Fin r) ℂ) * A = A * (ρ g : Matrix (Fin r) (Fin r) ℂ) := fun g ↦ by
      dsimp only [A]
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hcomm_U g, hcomm_Ustar g]
    have hcomm_B : ∀ g : C,
        (ρ g : Matrix (Fin r) (Fin r) ℂ) * B = B * (ρ g : Matrix (Fin r) (Fin r) ℂ) := fun g ↦ by
      dsimp only [B]
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hcomm_U g, hcomm_Ustar g]
    by_cases hAsc : ∃ c : ℂ, A = c • (1 : Matrix (Fin r) (Fin r) ℂ)
    · rcases hAsc with ⟨cA, hcA⟩
      refine ⟨B, hB_herm, fun cB hcB ↦ ?_, hcomm_B⟩
      apply hU_nonscalar (cA + Complex.I * cB)
      change Um = (cA + Complex.I * cB) • (1 : Matrix (Fin r) (Fin r) ℂ)
      rw [hU_eq, hcA, hcB, smul_smul, ← add_smul]
    · push Not at hAsc
      exact ⟨A, hA_herm, hAsc, hcomm_A⟩
  obtain ⟨H, hH_herm, hH_nonscalar, hH_comm⟩ := hex_H
  let W : unitary (Matrix (Fin r) (Fin r) ℂ) := hH_herm.eigenvectorUnitary
  let ev : Fin r → ℝ := hH_herm.eigenvalues
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (Complex.ofReal ∘ ev)
  have hdiag :
      (star (W : Matrix (Fin r) (Fin r) ℂ)) * H * (W : Matrix (Fin r) (Fin r) ℂ) = D := by
    simpa [W, D, ev, Unitary.conjStarAlgAut_apply] using
      hH_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hev_nonconst : ∃ i₀ j₀ : Fin r, ev i₀ ≠ ev j₀ := by
    by_contra! hall
    let i₀ : Fin r := ⟨0, hr⟩
    apply hH_nonscalar (ev i₀ : ℂ)
    have hD_sc : D = (ev i₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D, hall i i₀]
      · simp [D, hij]
    have hWW :
        (W : Matrix (Fin r) (Fin r) ℂ) * star (W : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_mul_star_self W
    calc H = (W : Matrix (Fin r) (Fin r) ℂ) *
          ((star (W : Matrix (Fin r) (Fin r) ℂ)) * H * (W : Matrix (Fin r) (Fin r) ℂ)) *
          (star (W : Matrix (Fin r) (Fin r) ℂ)) := by
            simp only [Matrix.mul_assoc, hWW, Matrix.mul_one]
            rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
      _ = (W : Matrix (Fin r) (Fin r) ℂ) * D * (star (W : Matrix (Fin r) (Fin r) ℂ)) := by
            rw [hdiag]
      _ = (ev i₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
            rw [hD_sc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hWW]
  obtain ⟨i₀, j₀, hij₀⟩ := hev_nonconst
  let lam0 : ℝ := ev i₀
  let S₁ : Finset (Fin r) := Finset.univ.filter (fun i ↦ ev i = lam0)
  let S₂ : Finset (Fin r) := Finset.univ.filter (fun i ↦ ev i ≠ lam0)
  have hS₁_ne : S₁.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hS₂_ne : S₂.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hij₀.symm⟩⟩
  have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hS_union : S₁ ∪ S₂ = Finset.univ := by
    ext i; simp [S₁, S₂, em]
  have hcard_add : S₁.card + S₂.card = r := by
    rw [← Finset.card_union_of_disjoint hS_disj, hS_union, Finset.card_univ, Fintype.card_fin]
  have hr₁_lt : S₁.card < r := by
    have := Finset.card_pos.mpr hS₂_ne; omega
  have hr₂_lt : S₂.card < r := by
    have := Finset.card_pos.mpr hS₁_ne; omega
  let conjU : C →* unitary (Matrix (Fin r) (Fin r) ℂ) :=
    { toFun := fun g ↦ W⁻¹ * ρ g * W
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_assoc] }
  have hoff_zero : ∀ (g : C) (i j : Fin r),
      ((i ∈ S₁ ∧ j ∈ S₂) ∨ (i ∈ S₂ ∧ j ∈ S₁)) →
      (conjU g : Matrix (Fin r) (Fin r) ℂ) i j = 0 := by
    intro g i j hij
    have hcommD : (conjU g : Matrix (Fin r) (Fin r) ℂ) * D =
        D * (conjU g : Matrix (Fin r) (Fin r) ℂ) := by
      have hWg : (conjU g : Matrix (Fin r) (Fin r) ℂ) =
          (star (W : Matrix (Fin r) (Fin r) ℂ)) * (ρ g : Matrix (Fin r) (Fin r) ℂ) *
            (W : Matrix (Fin r) (Fin r) ℂ) := rfl
      rw [hWg, ← hdiag]
      have hWW : (W : Matrix (Fin r) (Fin r) ℂ) * (star (W : Matrix (Fin r) (Fin r) ℂ)) = 1 :=
        Unitary.coe_mul_star_self W
      calc (star (W : Matrix (Fin r) (Fin r) ℂ)) * (ρ g : Matrix (Fin r) (Fin r) ℂ) *
              (W : Matrix (Fin r) (Fin r) ℂ) *
              ((star (W : Matrix (Fin r) (Fin r) ℂ)) * H * (W : Matrix (Fin r) (Fin r) ℂ))
          = (star (W : Matrix (Fin r) (Fin r) ℂ)) * (ρ g : Matrix (Fin r) (Fin r) ℂ) *
              ((W : Matrix (Fin r) (Fin r) ℂ) * (star (W : Matrix (Fin r) (Fin r) ℂ))) *
              H * (W : Matrix (Fin r) (Fin r) ℂ) := by simp only [Matrix.mul_assoc]
        _ = (star (W : Matrix (Fin r) (Fin r) ℂ)) *
              ((ρ g : Matrix (Fin r) (Fin r) ℂ) * H) * (W : Matrix (Fin r) (Fin r) ℂ) := by
            rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (star (W : Matrix (Fin r) (Fin r) ℂ)) *
              (H * (ρ g : Matrix (Fin r) (Fin r) ℂ)) * (W : Matrix (Fin r) (Fin r) ℂ) := by
            rw [hH_comm g]
        _ = (star (W : Matrix (Fin r) (Fin r) ℂ)) * H *
              ((W : Matrix (Fin r) (Fin r) ℂ) * (star (W : Matrix (Fin r) (Fin r) ℂ))) *
              (ρ g : Matrix (Fin r) (Fin r) ℂ) * (W : Matrix (Fin r) (Fin r) ℂ) := by
            rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (star (W : Matrix (Fin r) (Fin r) ℂ)) * H * (W : Matrix (Fin r) (Fin r) ℂ) *
              ((star (W : Matrix (Fin r) (Fin r) ℂ)) * (ρ g : Matrix (Fin r) (Fin r) ℂ) *
              (W : Matrix (Fin r) (Fin r) ℂ)) := by simp only [Matrix.mul_assoc]
    have hentry := congrFun (congrFun hcommD i) j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply] at hentry
    have hne_ev : (ev i : ℂ) ≠ (ev j : ℂ) := by
      intro heq
      have hreal : ev i = ev j := Complex.ofReal_injective heq
      rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact (Finset.mem_filter.mp hj).2 (hreal.symm.trans (Finset.mem_filter.mp hi).2)
      · exact (Finset.mem_filter.mp hi).2 (hreal.trans (Finset.mem_filter.mp hj).2)
    have hmul0 : ((ev j : ℂ) - (ev i : ℂ)) * (conjU g : Matrix (Fin r) (Fin r) ℂ) i j = 0 := by
      linear_combination hentry
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne_ev.symm)
  let mkBlock : ∀ (T : Finset (Fin r)),
      (∀ (g : C) (i j : Fin r), (i ∈ T ∧ j ∉ T) ∨ (i ∉ T ∧ j ∈ T) →
        (conjU g : Matrix (Fin r) (Fin r) ℂ) i j = 0) →
      C →* unitary (Matrix (Fin T.card) (Fin T.card) ℂ) := fun T hTzero ↦
    let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let sub : C → Matrix (Fin T.card) (Fin T.card) ℂ :=
      fun g a b ↦ (conjU g : Matrix (Fin r) (Fin r) ℂ) (e a).1 (e b).1
    have hsub_mul : ∀ g₁ g₂ : C, sub (g₁ * g₂) = sub g₁ * sub g₂ := by
      intro g₁ g₂
      ext a b
      simp only [sub, map_mul, Submonoid.coe_mul, Matrix.mul_apply]
      have hsplit : ∑ k : Fin r,
            (conjU g₁ : Matrix (Fin r) (Fin r) ℂ) (e a).1 k *
            (conjU g₂ : Matrix (Fin r) (Fin r) ℂ) k (e b).1 =
          ∑ k ∈ T,
            (conjU g₁ : Matrix (Fin r) (Fin r) ℂ) (e a).1 k *
            (conjU g₂ : Matrix (Fin r) (Fin r) ℂ) k (e b).1 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ T) fun k _ hk ↦ ?_
        rw [hTzero g₁ (e a).1 k (Or.inl ⟨(e a).2, hk⟩), zero_mul]
      rw [hsplit, ← Finset.sum_coe_sort T]
      exact (Equiv.sum_comp e fun k : T ↦
        (conjU g₁ : Matrix (Fin r) (Fin r) ℂ) (e a).1 k.1 *
        (conjU g₂ : Matrix (Fin r) (Fin r) ℂ) k.1 (e b).1).symm
    have hsub_one : sub 1 = 1 := by
      ext a b
      simp only [sub, map_one, Submonoid.coe_one, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (e a).1 ≠ (e b).1 := fun h ↦ hab (e.injective (Subtype.ext h))
        simp [hab, hne]
    have hsub_star : ∀ g : C, star (sub g) = sub g⁻¹ := by
      intro g; ext a b
      simp only [sub, map_inv]
      rfl
    { toFun := fun g ↦ ⟨sub g, by
        rw [Unitary.mem_iff, hsub_star g, ← hsub_mul, ← hsub_mul, inv_mul_cancel, mul_inv_cancel]
        exact ⟨hsub_one, hsub_one⟩⟩
      map_one' := Subtype.ext hsub_one
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (hsub_mul g₁ g₂) }
  have hT₁ : ∀ (g : C) (i j : Fin r), (i ∈ S₁ ∧ j ∉ S₁) ∨ (i ∉ S₁ ∧ j ∈ S₁) →
      (conjU g : Matrix (Fin r) (Fin r) ℂ) i j = 0 := by
    intro g i j h
    have hiff : ∀ k : Fin r, k ∉ S₁ ↔ k ∈ S₂ := fun k ↦ by
      simp [S₁, S₂]
    exact hoff_zero g i j (by simpa [hiff] using h)
  have hT₂ : ∀ (g : C) (i j : Fin r), (i ∈ S₂ ∧ j ∉ S₂) ∨ (i ∉ S₂ ∧ j ∈ S₂) →
      (conjU g : Matrix (Fin r) (Fin r) ℂ) i j = 0 := by
    intro g i j h
    have hiff : ∀ k : Fin r, k ∉ S₂ ↔ k ∈ S₁ := fun k ↦ by
      simp [S₁, S₂]
    have h' : (i ∈ S₂ ∧ j ∈ S₁) ∨ (i ∈ S₁ ∧ j ∈ S₂) := by simpa [hiff] using h
    exact hoff_zero g i j h'.symm
  let ρ₁ := mkBlock S₁ hT₁
  let ρ₂ := mkBlock S₂ hT₂
  refine ⟨S₁.card, S₂.card, ρ₁, ρ₂, hr₁_lt, hr₂_lt, ?_⟩
  refine eq_bot_iff.mpr fun g hg ↦ ?_
  have hg₁ : ρ₁ g = 1 := hg.1
  have hg₂ : ρ₂ g = 1 := hg.2
  have hconj1 : conjU g = 1 := by
    refine Subtype.ext ?_
    ext i j
    let e₁ : Fin S₁.card ≃ S₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
    let e₂ : Fin S₂.card ≃ S₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm
    by_cases hi : i ∈ S₁ <;> by_cases hj : j ∈ S₁
    · have h1 := congrFun (congrFun (congrArg Subtype.val hg₁) (e₁.symm ⟨i, hi⟩)) (e₁.symm ⟨j, hj⟩)
      change (conjU g : Matrix (Fin r) (Fin r) ℂ) (e₁ (e₁.symm ⟨i, hi⟩)).1
          (e₁ (e₁.symm ⟨j, hj⟩)).1 =
        (1 : Matrix (Fin S₁.card) (Fin S₁.card) ℂ) (e₁.symm ⟨i, hi⟩) (e₁.symm ⟨j, hj⟩) at h1
      simp only [Equiv.apply_symm_apply, Matrix.one_apply] at h1
      rw [h1]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : e₁.symm ⟨i, hi⟩ ≠ e₁.symm ⟨j, hj⟩ := fun h ↦
          hij (congrArg Subtype.val (e₁.symm.injective h))
        simp [hij, hne]
    · have hj₂ : j ∈ S₂ := by simpa [S₁, S₂] using hj
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hoff_zero g i j (Or.inl ⟨hi, hj₂⟩), hne]
    · have hi₂ : i ∈ S₂ := by simpa [S₁, S₂] using hi
      have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simp [hoff_zero g i j (Or.inr ⟨hi₂, hj⟩), hne]
    · have hi₂ : i ∈ S₂ := by simpa [S₁, S₂] using hi
      have hj₂ : j ∈ S₂ := by simpa [S₁, S₂] using hj
      have h2 := congrFun (congrFun (congrArg Subtype.val hg₂)
        (e₂.symm ⟨i, hi₂⟩)) (e₂.symm ⟨j, hj₂⟩)
      change (conjU g : Matrix (Fin r) (Fin r) ℂ) (e₂ (e₂.symm ⟨i, hi₂⟩)).1
          (e₂ (e₂.symm ⟨j, hj₂⟩)).1 =
        (1 : Matrix (Fin S₂.card) (Fin S₂.card) ℂ) (e₂.symm ⟨i, hi₂⟩) (e₂.symm ⟨j, hj₂⟩) at h2
      simp only [Equiv.apply_symm_apply, Matrix.one_apply] at h2
      rw [h2]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : e₂.symm ⟨i, hi₂⟩ ≠ e₂.symm ⟨j, hj₂⟩ := fun h ↦
          hij (congrArg Subtype.val (e₂.symm.injective h))
        simp [hij, hne]
  have hρg1 : ρ g = 1 := by
    have : W * (W⁻¹ * ρ g * W) * W⁻¹ = W * 1 * W⁻¹ := congrArg (fun X ↦ W * X * W⁻¹) hconj1
    simpa [mul_assoc] using this
  exact hρ (hρg1.trans (map_one ρ).symm)

/-- **Virtual abelianity of weakly polynomial subgroups of `U(r)`**: any finitely generated `Γ`
with weakly polynomial growth admitting a faithful unitary representation `Γ →* U(r)` has a
finite-index abelian subgroup. -/
theorem isVirtuallyAbelian_of_unitary_weaklyPolynomial (r : ℕ) :
    ∀ {Γ : Type*} [Group Γ] {S : Set Γ},
      Group.IsFiniteSymmGenSet S → Group.HasWeaklyPolynomialGrowthSet S →
      ∀ (ρ : Γ →* unitary (Matrix (Fin r) (Fin r) ℂ)), Function.Injective ρ →
      ∃ A : Subgroup Γ, A.FiniteIndex ∧ ∀ a b : A, a * b = b * a := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro Γ _ S hS hweak ρ hρ
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨⊤, inferInstance, fun a b ↦ Subtype.ext ?_⟩
      exact hρ (Subtype.ext (Subsingleton.elim _ _))
    have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    by_cases hab : ∀ x y : Γ, x * y = y * x
    · exact ⟨⊤, inferInstance, fun a b ↦ Subtype.ext (hab a.1 b.1)⟩
    obtain ⟨g₀, hg₀_nc, hC_fi⟩ :=
      exists_noncentral_finiteIndex_centralizer hr hS hweak ρ hρ hab
    let C : Subgroup Γ := Subgroup.centralizer {g₀}
    have hU_nonsc : ∀ c : ℂ,
        (ρ g₀ : Matrix (Fin r) (Fin r) ℂ) ≠ c • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      intro c hc
      apply hg₀_nc
      rw [Subgroup.mem_center_iff]
      intro x
      apply hρ
      apply Subtype.ext
      simp only [map_mul, Submonoid.coe_mul, hc, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    have hC_comm : ∀ g : C, (ρ.comp C.subtype) g * ρ g₀ = ρ g₀ * (ρ.comp C.subtype) g := by
      intro g
      change ρ g.1 * ρ g₀ = ρ g₀ * ρ g.1
      rw [← map_mul, ← map_mul]
      congr 1
      exact (Subgroup.mem_centralizer_iff.mp g.2 g₀ rfl).symm
    obtain ⟨r₁, r₂, ρ₁, ρ₂, hr₁_lt, hr₂_lt, hker_bot⟩ :=
      exists_unitary_block_split hr (ρ.comp C.subtype)
        (hρ.comp Subtype.val_injective) (ρ g₀) hU_nonsc hC_comm
    obtain ⟨SC, hSC, hC_weak⟩ := exists_weaklyPolynomial_of_finiteIndex hS hweak C
    let Q₁ := C ⧸ ρ₁.ker
    let Q₂ := C ⧸ ρ₂.ker
    let q₁ : Q₁ →* unitary (Matrix (Fin r₁) (Fin r₁) ℂ) :=
      QuotientGroup.lift ρ₁.ker ρ₁ fun _ hx ↦ hx
    let q₂ : Q₂ →* unitary (Matrix (Fin r₂) (Fin r₂) ℂ) :=
      QuotientGroup.lift ρ₂.ker ρ₂ fun _ hx ↦ hx
    have hq₁_inj : Function.Injective q₁ := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      rw [QuotientGroup.eq]
      change ρ₁ (a⁻¹ * b) = 1
      simp only [map_mul, map_inv]
      exact inv_mul_eq_one.mpr hxy
    have hq₂_inj : Function.Injective q₂ := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      rw [QuotientGroup.eq]
      change ρ₂ (a⁻¹ * b) = 1
      simp only [map_mul, map_inv]
      exact inv_mul_eq_one.mpr hxy
    obtain ⟨SQ₁, hSQ₁, hQ₁_weak⟩ :=
      exists_weaklyPolynomial_of_surjective hSC hC_weak (QuotientGroup.mk'_surjective ρ₁.ker)
    obtain ⟨SQ₂, hSQ₂, hQ₂_weak⟩ :=
      exists_weaklyPolynomial_of_surjective hSC hC_weak (QuotientGroup.mk'_surjective ρ₂.ker)
    obtain ⟨A₁, hA₁_fi, hA₁_ab⟩ := ih r₁ hr₁_lt hSQ₁ hQ₁_weak q₁ hq₁_inj
    obtain ⟨A₂, hA₂_fi, hA₂_ab⟩ := ih r₂ hr₂_lt hSQ₂ hQ₂_weak q₂ hq₂_inj
    let B₁ : Subgroup C := A₁.comap (QuotientGroup.mk' ρ₁.ker)
    let B₂ : Subgroup C := A₂.comap (QuotientGroup.mk' ρ₂.ker)
    have hB₁_fi : B₁.FiniteIndex := inferInstance
    have hB₂_fi : B₂.FiniteIndex := inferInstance
    let AC : Subgroup C := B₁ ⊓ B₂
    have hAC_fi : AC.FiniteIndex := inferInstance
    have hAC_ab : ∀ a b : AC, a * b = b * a := by
      intro a b
      refine Subtype.ext ?_
      have hcomm1 : (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) ∈ ρ₁.ker := by
        have ha1 : QuotientGroup.mk' ρ₁.ker a.1 ∈ A₁ := a.2.1
        have hb1 : QuotientGroup.mk' ρ₁.ker b.1 ∈ A₁ := b.2.1
        have heq := congrArg (Subtype.val : A₁ → Q₁) (hA₁_ab ⟨_, ha1⟩ ⟨_, hb1⟩)
        simp only [Subgroup.coe_mul] at heq
        rw [← map_mul, ← map_mul] at heq
        have h1 : QuotientGroup.mk' ρ₁.ker (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) = 1 := by
          simp only [map_mul, map_inv]
          rw [← map_mul, heq, map_mul]
          group
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hcomm2 : (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) ∈ ρ₂.ker := by
        have ha2 : QuotientGroup.mk' ρ₂.ker a.1 ∈ A₂ := a.2.2
        have hb2 : QuotientGroup.mk' ρ₂.ker b.1 ∈ A₂ := b.2.2
        have heq := congrArg (Subtype.val : A₂ → Q₂) (hA₂_ab ⟨_, ha2⟩ ⟨_, hb2⟩)
        simp only [Subgroup.coe_mul] at heq
        rw [← map_mul, ← map_mul] at heq
        have h2 : QuotientGroup.mk' ρ₂.ker (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) = 1 := by
          simp only [map_mul, map_inv]
          rw [← map_mul, heq, map_mul]
          group
        exact (QuotientGroup.eq_one_iff _).mp h2
      have hbot : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = 1 := by
        have hmem : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ ρ₁.ker ⊓ ρ₂.ker := ⟨hcomm1, hcomm2⟩
        rw [hker_bot] at hmem
        exact Subgroup.mem_bot.mp hmem
      calc a.1 * b.1 = (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) * (b.1 * a.1) := by group
        _ = b.1 * a.1 := by rw [hbot, one_mul]
    let A : Subgroup Γ := AC.map C.subtype
    have hA_fi : A.FiniteIndex := by
      have hle : A ≤ C := by
        rintro _ ⟨x, -, rfl⟩; exact x.2
      have hrel : A.relIndex C = AC.index := by
        rw [Subgroup.relIndex, Subgroup.subgroupOf,
          Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
      have hmul : A.relIndex C * C.index = A.index := Subgroup.relIndex_mul_index hle
      refine ⟨?_⟩
      rw [← hmul, hrel]
      exact mul_ne_zero AC.index_ne_zero C.index_ne_zero
    refine ⟨A, hA_fi, fun a b ↦ Subtype.ext ?_⟩
    rcases a.2 with ⟨x, hx, hxa⟩
    rcases b.2 with ⟨y, hy, hyb⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hxa, ← hyb]
    exact congrArg (fun z : AC ↦ (z.1 : Γ)) (hAC_ab ⟨x, hx⟩ ⟨y, hy⟩)

end UnitaryVirtuallyAbelian

/-! ### 5. Harmonic Maximum Principle and Normal Finite-Index Surjection onto `ℤ` -/

section NormalSurjectionToInt

variable {V : Type*} {G : SimpleGraph V}

/-- Discrete harmonic maximum principle: a harmonic function on a connected locally finite graph
that attains a global maximum is constant. -/
private lemma isHarmonic_const_of_isMax [G.LocallyFinite] (hconn : G.Connected)
    {f : V → ℝ} (hf : IsHarmonic G f) {v₀ : V} (hmax : ∀ x : V, f x ≤ f v₀) :
    ∀ x : V, f x = f v₀ := by
  have hstep : ∀ u w : V, f u = f v₀ → G.Adj u w → f w = f v₀ := by
    intro u w hu hadj
    have hsum : ∑ y ∈ G.neighborFinset u, (f v₀ - f y) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
        ← hu, hf u, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.mpr (hmax y)).mp hsum w
      ((mem_neighborFinset G u w).mpr hadj)
    linarith
  have hwalk : ∀ {a b : V}, G.Walk a b → f a = f v₀ → f b = f v₀ := by
    intro a b p
    induction p with
    | nil => exact fun h ↦ h
    | @cons u w z hadj _ ih => exact fun hu ↦ ih (hstep u w hu hadj)
  intro x
  exact hwalk (hconn v₀ x).some rfl

/-- Surjection from any infinite finitely generated abelian group onto `Multiplicative ℤ`. -/
private lemma exists_surj_int_of_infinite_fg_comm (Q : Type*) [CommGroup Q] [Group.FG Q]
    [Infinite Q] : ∃ π : Q →* Multiplicative ℤ, Function.Surjective π := by
  have hrk_ne : PaperLib.Group.mulTorsionFreeRank Q ≠ 0 := fun h0 ↦
    (not_finite_iff_infinite.mpr inferInstance)
      ((PaperLib.Group.finite_iff_mulTorsionFreeRank_eq_zero Q).mpr h0)
  have hrk_pos : 0 < PaperLib.Group.mulTorsionFreeRank Q := Nat.pos_of_ne_zero hrk_ne
  obtain ⟨T, _, _, ⟨e⟩⟩ := PaperLib.Group.exists_mulEquiv_pi_int_prod_finite Q
  let proj :
      (Fin (PaperLib.Group.mulTorsionFreeRank Q) → Multiplicative ℤ) × T →* Multiplicative ℤ :=
    (Pi.evalMonoidHom (fun _ : Fin (PaperLib.Group.mulTorsionFreeRank Q) ↦ Multiplicative ℤ)
      ⟨0, hrk_pos⟩).comp (MonoidHom.fst _ _)
  refine ⟨proj.comp e.toMonoidHom, fun z ↦ ?_⟩
  let v : Fin (PaperLib.Group.mulTorsionFreeRank Q) → Multiplicative ℤ := fun _ ↦ z
  refine ⟨e.symm (v, 1), ?_⟩
  simp [proj, v]

/-- **Main linear-representation descent engine**: for every infinite connected locally finite
graph `G` with weakly polynomial volume growth and vertex-transitive `H ≤ (G ≃g G)`, there exists
a normal finite-index subgroup `H₀ ◁ H` and a surjective homomorphism `ψ : H₀ →* Multiplicative ℤ`
whose kernel contains `stabilizer H x₀ ∩ H₀`. -/
theorem exists_normal_finiteIndex_surj_int [Infinite V] [G.LocallyFinite]
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hweak : G.HasWeaklyPolynomialVolumeGrowth) (x₀ : V) :
    ∃ (H₀ : Subgroup H), H₀.Normal ∧ H₀.FiniteIndex ∧
      ∃ ψ : H₀ →* Multiplicative ℤ, Function.Surjective ψ ∧
        (MulAction.stabilizer H x₀).subgroupOf H₀ ≤ ψ.ker := by
  classical
  have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  obtain ⟨r, N, ρM, -, hN_nn, hN_z, hN_add, hN_smul, hN_pres, hkerM, hstabM⟩ :=
    exists_matrix_rep_of_weaklyPolynomial hconn hpre hweak x₀
  obtain ⟨ρU, hkerU⟩ :=
    exists_unitary_conj_of_norm_preserving N hN_nn hN_z hN_add hN_smul ρM hN_pres
  have hker_eq : ρU.ker = (rho G H).ker := hkerU.trans hkerM
  have hstabU : (ρU '' (MulAction.stabilizer H x₀ : Set H)).Finite := by
    let St : Set H := MulAction.stabilizer H x₀
    let imgM := ρM '' St
    have hfac : ∀ h₁ h₂ : H, ρM h₁ = ρM h₂ → ρU h₁ = ρU h₂ := fun h₁ h₂ hEq ↦ by
      have hmem : h₁⁻¹ * h₂ ∈ ρM.ker := by simp [MonoidHom.mem_ker, hEq]
      rw [← hkerU] at hmem
      have h1 : (ρU h₁)⁻¹ * ρU h₂ = 1 := by simpa [MonoidHom.mem_ker] using hmem
      exact inv_mul_eq_one.mp h1
    have hsub : ρU '' St ⊆ Set.range (fun y : imgM ↦ ρU y.2.choose) := by
      rintro _ ⟨h, hh, rfl⟩
      have hy : ρM h ∈ imgM := ⟨h, hh, rfl⟩
      exact ⟨⟨ρM h, hy⟩, hfac _ h hy.choose_spec.2⟩
    have : Finite imgM := hstabM.to_subtype
    exact (Set.finite_range _).subset hsub
  obtain ⟨SΓ, hSΓ, hΓ_weak⟩ :=
    exists_isFiniteSymmGenSet_weaklyPolynomial_of_finite_stabilizer_image
      hΔ hconn hpre hweak x₀ ρU hstabU
  obtain ⟨A, hA_fi, hA_ab⟩ :=
    isVirtuallyAbelian_of_unitary_weaklyPolynomial r hSΓ hΓ_weak ρU.range.subtype
      Subtype.val_injective
  let H₁ : Subgroup H := A.comap ρU.rangeRestrict
  have hH₁_fi : H₁.FiniteIndex := inferInstance
  let H₀ : Subgroup H := H₁.normalCore
  have hH₀_norm : H₀.Normal := H₁.normalCore_normal
  have hH₀_fi : H₀.FiniteIndex := by
    refine ⟨fun h0 ↦ ?_⟩
    have hdvd := H₁.index_normalCore_dvd_factorial_index
    rw [h0] at hdvd
    exact (Nat.factorial_ne_zero H₁.index) (zero_dvd_iff.mp hdvd)
  let φ₀ : H₀ →* ρU.range := ρU.rangeRestrict.comp H₀.subtype
  let Q : Subgroup ρU.range := φ₀.range
  have hQ_le_A : Q ≤ A := by
    rintro _ ⟨h, rfl⟩
    exact H₁.normalCore_le h.2
  have hQ_ab : ∀ x y : Q, x * y = y * x := fun x y ↦
    Subtype.ext (congrArg (Subtype.val : A → ρU.range)
      (hA_ab ⟨x.1, hQ_le_A x.2⟩ ⟨y.1, hQ_le_A y.2⟩))
  let commQ : CommGroup Q :=
    { (inferInstance : Group Q) with mul_comm := hQ_ab }
  have hQ_fi : Q.FiniteIndex := by
    have : Finite (H ⧸ H₀) := Subgroup.finite_quotient_of_finiteIndex
    let f : H ⧸ H₀ → ρU.range ⧸ Q :=
      fun q ↦ QuotientGroup.mk (ρU.rangeRestrict (Quotient.out q))
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨h, rfl⟩ := ρU.rangeRestrict_surjective y
      refine ⟨QuotientGroup.mk h, ?_⟩
      dsimp only [f]
      rw [QuotientGroup.eq]
      have hrel : (Quotient.out (QuotientGroup.mk h : H ⧸ H₀))⁻¹ * h ∈ H₀ :=
        QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk h : H ⧸ H₀))
      exact ⟨⟨_, hrel⟩, by simp [φ₀]⟩
    have : Finite (ρU.range ⧸ Q) := Finite.of_surjective f hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hΓ_fg : Group.FG ρU.range :=
    Group.fg_iff'.mpr ⟨hSΓ.finite.toFinset.card, hSΓ.finite.toFinset, rfl,
      by simpa [Set.Finite.coe_toFinset] using hSΓ.closure_eq_top⟩
  have hQ_fg : Group.FG Q := Subgroup.fg_of_index_ne_zero Q
  by_cases hQ_inf : Infinite Q
  · obtain ⟨π, hπ_surj⟩ := @exists_surj_int_of_infinite_fg_comm Q commQ hQ_fg hQ_inf
    let ψ : H₀ →* Multiplicative ℤ := π.comp φ₀.rangeRestrict
    refine ⟨H₀, hH₀_norm, hH₀_fi, ψ, hπ_surj.comp φ₀.rangeRestrict_surjective, fun s hs ↦ ?_⟩
    rw [MonoidHom.mem_ker]
    have hpow_sub : Set.range (fun n : ℕ ↦ ρU (s.1 ^ n)) ⊆
        ρU '' (MulAction.stabilizer H x₀ : Set H) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨s.1 ^ n, pow_mem hs n, rfl⟩
    have hrange_fin : (Set.range (fun n : ℕ ↦ ρU (s.1 ^ n))).Finite := hstabU.subset hpow_sub
    have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ ρU (s.1 ^ n)) := fun hinj ↦
      (Set.infinite_univ.image (hinj.injOn)).not_finite (by simpa using hrange_fin)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨n₁, n₂, hEq, hne⟩ := hnotinj
    have hex_pow : ∃ k : ℕ, 0 < k ∧ ρU (s.1 ^ k) = 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨n₂ - n₁, by omega, ?_⟩
        rw [map_pow, map_pow] at hEq
        rw [map_pow]
        have : (ρU s.1) ^ (n₂ - n₁) * (ρU s.1) ^ n₁ = (ρU s.1) ^ n₁ := by
          rw [← pow_add, Nat.sub_add_cancel hlt.le, hEq]
        exact mul_right_cancel (this.trans (one_mul _).symm)
      · refine ⟨n₁ - n₂, by omega, ?_⟩
        rw [map_pow, map_pow] at hEq
        rw [map_pow]
        have : (ρU s.1) ^ (n₁ - n₂) * (ρU s.1) ^ n₂ = (ρU s.1) ^ n₂ := by
          rw [← pow_add, Nat.sub_add_cancel hgt.le, ← hEq]
        exact mul_right_cancel (this.trans (one_mul _).symm)
    obtain ⟨k, hk_pos, hsk⟩ := hex_pow
    have hφsk : φ₀.rangeRestrict (s ^ k) = 1 := by
      apply Subtype.ext; apply Subtype.ext
      simpa [φ₀] using hsk
    have hψk : (ψ s) ^ k = 1 := by
      rw [← map_pow]
      dsimp only [ψ]
      rw [MonoidHom.comp_apply, hφsk, map_one]
    have hadd : k • Multiplicative.toAdd (ψ s) = 0 := by
      simpa using congrArg Multiplicative.toAdd hψk
    have hzero : Multiplicative.toAdd (ψ s) = 0 := by
      rw [nsmul_eq_mul] at hadd
      exact (mul_eq_zero.mp hadd).resolve_left (Nat.cast_ne_zero.mpr hk_pos.ne')
    exact Multiplicative.toAdd.injective (hzero.trans (toAdd_one).symm)
  · have hQ_fin : Finite Q := not_infinite_iff_finite.mp hQ_inf
    let H₂ : Subgroup H := H₀ ⊓ (rho G H).ker
    have hH₂_norm : H₂.Normal := Subgroup.normal_inf_normal H₀ (rho G H).ker
    have hH₂_fi : H₂.FiniteIndex := by
      have hker_sub : φ₀.ker = H₂.subgroupOf H₀ := by
        ext h
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, H₂, Subgroup.mem_inf, h.2, true_and,
          ← hker_eq, φ₀, MonoidHom.comp_apply, Subgroup.coe_subtype]
        exact ⟨fun h1 ↦ congrArg Subtype.val h1, fun h1 ↦ Subtype.ext h1⟩
      have hker_fi : (H₂.subgroupOf H₀).FiniteIndex := by
        rw [← hker_sub]
        have heq := QuotientGroup.quotientKerEquivRange φ₀
        have : Finite (H₀ ⧸ φ₀.ker) := Finite.of_equiv Q heq.toEquiv.symm
        exact Subgroup.finiteIndex_of_finite_quotient
      have hmul : H₂.relIndex H₀ * H₀.index = H₂.index := Subgroup.relIndex_mul_index inf_le_left
      refine ⟨?_⟩
      rw [← hmul]
      exact mul_ne_zero hker_fi.index_ne_zero hH₀_fi.index_ne_zero
    obtain ⟨f₀, x₁, x₂, hf₀_ne⟩ :=
      exists_nonconst_lipschitzHarmonic_of_weaklyPolynomial hconn hpre hweak
    have hconst_diff : ∀ h : H₂, ∀ x : V,
        f₀.1 (h.1⁻¹ • x) - f₀.1 x = f₀.1 (h.1⁻¹ • x₀) - f₀.1 x₀ := by
      intro h x
      have hker : rho G H h.1 = 1 := MonoidHom.mem_ker.mp h.2.2
      have hq : Submodule.Quotient.mk (tildeRho G H h.1 f₀) =
          (Submodule.Quotient.mk f₀ : HarmonicQuot G) := by
        rw [← rho_mk, hker]; rfl
      have hsub : tildeRho G H h.1 f₀ - f₀ ∈ constHarmonicSubmodule G :=
        (Submodule.Quotient.mk_eq_zero _).mp (by rw [Submodule.Quotient.mk_sub, hq, sub_self])
      rcases hsub with ⟨c, hc⟩
      exact (hc x).trans (hc x₀).symm
    let φ : H₂ →* Multiplicative ℝ :=
      { toFun := fun h ↦ Multiplicative.ofAdd (f₀.1 (h.1⁻¹ • x₀) - f₀.1 x₀)
        map_one' := by simp
        map_mul' := fun g h ↦ by
          change Multiplicative.ofAdd (f₀.1 ((g.1 * h.1)⁻¹ • x₀) - f₀.1 x₀) =
            Multiplicative.ofAdd
              ((f₀.1 (g.1⁻¹ • x₀) - f₀.1 x₀) + (f₀.1 (h.1⁻¹ • x₀) - f₀.1 x₀))
          congr 1
          rw [_root_.mul_inv_rev, mul_smul]
          have hc := hconst_diff h (g.1⁻¹ • x₀)
          linarith }
    have hker_st : (MulAction.stabilizer H x₀).subgroupOf H₂ ≤ φ.ker := by
      intro s hs
      have hfix : s.1⁻¹ • x₀ = x₀ := inv_smul_eq_iff.mpr hs.symm
      change Multiplicative.ofAdd (f₀.1 (s.1⁻¹ • x₀) - f₀.1 x₀) = Multiplicative.ofAdd 0
      rw [hfix, sub_self]
    have hφ_fg : Group.FG φ.range :=
      fg_range_of_finiteIndex_ker_stabilizer hΔ hconn hpre x₀ φ hker_st
    have hφ_nontriv : ∃ y : φ.range, y ≠ 1 := by
      by_contra! hall1
      have hH₂_inv : ∀ h : H₂, ∀ x : V, f₀.1 (h.1⁻¹ • x) = f₀.1 x := by
        intro h x
        have h0 : φ h = 1 := congrArg Subtype.val (hall1 ⟨φ h, ⟨h, rfl⟩⟩)
        have hadd0 : f₀.1 (h.1⁻¹ • x₀) - f₀.1 x₀ = 0 := Multiplicative.ofAdd.injective h0
        linarith [hconst_diff h x]
      have : Finite (H ⧸ H₂) := Subgroup.finite_quotient_of_finiteIndex
      let vals : Set ℝ := Set.range (fun q : H ⧸ H₂ ↦ f₀.1 (Quotient.out q • x₀))
      have hvals_fin : vals.Finite := Set.finite_range _
      have hrange_sub : Set.range f₀.1 ⊆ vals := by
        rintro _ ⟨x, rfl⟩
        obtain ⟨h, rfl⟩ := hpre.exists_smul_eq x₀ x
        let q : H ⧸ H₂ := QuotientGroup.mk h
        let r_rep : H := Quotient.out q
        have hrel : r_rep⁻¹ * h ∈ H₂ := QuotientGroup.eq.mp (Quotient.out_eq q)
        have hnorm : h * r_rep⁻¹ ∈ H₂ := by
          have := hH₂_norm.conj_mem (r_rep⁻¹ * h) hrel r_rep
          simpa [mul_assoc] using this
        refine ⟨q, ?_⟩
        change f₀.1 (r_rep • x₀) = f₀.1 (h • x₀)
        have hact : (⟨h * r_rep⁻¹, hnorm⟩ : H₂).1⁻¹ • (h • x₀) = r_rep • x₀ := by
          change (h * r_rep⁻¹)⁻¹ • (h • x₀) = r_rep • x₀
          rw [_root_.mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
        rw [← hact]
        exact hH₂_inv ⟨h * r_rep⁻¹, hnorm⟩ (h • x₀)
      have hrange_fin : (Set.range f₀.1).Finite := hvals_fin.subset hrange_sub
      have hrange_ne : hrange_fin.toFinset.Nonempty :=
        ⟨f₀.1 x₀, hrange_fin.mem_toFinset.mpr ⟨x₀, rfl⟩⟩
      obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image hrange_fin.toFinset id hrange_ne
      obtain ⟨v₀, hv₀⟩ := hrange_fin.mem_toFinset.mp hM_mem
      have hmax : ∀ x : V, f₀.1 x ≤ f₀.1 v₀ := fun x ↦ by
        rw [hv₀]
        exact hM_max (f₀.1 x) (hrange_fin.mem_toFinset.mpr ⟨x, rfl⟩)
      have hconst := isHarmonic_const_of_isMax hconn f₀.2.1 hmax
      exact hf₀_ne ((hconst x₁).trans (hconst x₂).symm)
    obtain ⟨y, hy_ne⟩ := hφ_nontriv
    have hφ_inf : Infinite φ.range := by
      refine Infinite.of_injective (fun n : ℕ ↦ y ^ n) fun n₁ n₂ hEq ↦ ?_
      have hy_r : Multiplicative.toAdd y.1 ≠ 0 := fun h0 ↦
        hy_ne (Subtype.ext (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)))
      have hadd := congrArg (fun z : φ.range ↦ Multiplicative.toAdd z.1) hEq
      simp only [Subgroup.coe_pow, toAdd_pow, nsmul_eq_mul] at hadd
      exact Nat.cast_injective (mul_right_cancel₀ hy_r hadd)
    obtain ⟨π, hπ_surj⟩ := exists_surj_int_of_infinite_fg_comm φ.range
    let ψ : H₂ →* Multiplicative ℤ := π.comp φ.rangeRestrict
    refine ⟨H₂, hH₂_norm, hH₂_fi, ψ, hπ_surj.comp φ.rangeRestrict_surjective, fun s hs ↦ ?_⟩
    have hsφ : s ∈ φ.ker := hker_st hs
    rw [MonoidHom.mem_ker] at hsφ ⊢
    have h1 : φ.rangeRestrict s = 1 := Subtype.ext hsφ
    dsimp only [ψ]
    rw [MonoidHom.comp_apply, h1, map_one]

end NormalSurjectionToInt

end SimpleGraph
