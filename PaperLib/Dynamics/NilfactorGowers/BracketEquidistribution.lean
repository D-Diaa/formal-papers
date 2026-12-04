module

public import PaperLib.Dynamics.NilfactorGowers.BracketKernel

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative Bracket-Polynomial Equidistribution Dichotomy

Under standard Lean axioms, quantitative dichotomy for bracket-linear polynomial phases
$Q(h) + \sum_{r=0}^{m-1} w_r \{h \alpha_r\} \pmod 1$ small on a dense subset
$S \subseteq [1, H]$. This is the core Diophantine engine driving Case 2 (non-abelian commutator
bracket terms) in the Green–Tao nilmanifold equidistribution induction.

## Main declarations

* `AddCircle.bracket_poly_dichotomy`: quantitative dichotomy showing that if
  $\|Q(h) + \sum_r w_r \{h \alpha_r\}\|_{\mathbb{R}/\mathbb{Z}} \le \varepsilon$ on a subset
  $S \subseteq [1, H]$ of density $\rho$, then either there is a nontrivial bounded integer
  relation $k \in \mathbb{Z}^m \setminus \{0\}$ with
  $H \|k \cdot \alpha\|_{\mathbb{R}/\mathbb{Z}}$ bounded polynomially in $W/\rho$, or there
  is a bounded positive integer $q$ with
  $\|q w_r\|_{\mathbb{R}/\mathbb{Z}} \le (W/\rho)^C \varepsilon$ for all $r$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators

namespace AddCircle

/-! ### Section 3: Main Bracket-Polynomial Dichotomy -/

private lemma natCast_le_pow_two_of_ge_two {R : ℝ} (hR : 2 ≤ R) (n : ℕ) : (n : ℝ) ≤ R ^ n :=
  (by exact_mod_cast Nat.lt_two_pow_self.le : (n : ℝ) ≤ (2 : ℝ) ^ n).trans
    (pow_le_pow_left₀ (by norm_num) hR n)

private lemma norm_addCircle_le_half (x : AddCircle (1 : ℝ)) : ‖x‖ ≤ 1 / 2 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [AddCircle.norm_eq]; simp only [inv_one, one_mul, mul_one]; exact abs_sub_round a

private lemma exists_real_norm_eq (z : AddCircle (1 : ℝ)) :
    ∃ b : ℝ, ((b : ℝ) : AddCircle (1 : ℝ)) = z ∧ |b| = ‖z‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [norm_addCircle_eq_min_fract]
  by_cases h : Int.fract x ≤ 1 / 2
  · refine ⟨Int.fract x, ?_, ?_⟩
    · rw [QuotientAddGroup.eq_iff_sub_mem]
      refine ⟨-⌊x⌋, ?_⟩
      simp only [Int.fract, zsmul_eq_mul, Int.cast_neg, mul_one]; ring
    · rw [abs_of_nonneg (Int.fract_nonneg x), min_eq_left (by linarith)]
  · push Not at h
    refine ⟨Int.fract x - 1, ?_, ?_⟩
    · rw [QuotientAddGroup.eq_iff_sub_mem]
      refine ⟨-(⌊x⌋ + 1), ?_⟩
      simp only [Int.fract, zsmul_eq_mul, Int.cast_neg, Int.cast_add, Int.cast_one, mul_one]
      ring
    · have hlt : Int.fract x - 1 < 0 := by linarith [Int.fract_lt_one x]
      rw [abs_of_neg hlt, min_eq_right (by linarith)]; ring

private lemma bracket_real_step5_bad {m C_sm E_sub E_sm C₅ H M_sub H' h_base : ℕ}
    (hm : 1 ≤ m) (hH'_ge1 : 1 ≤ H')
    (hE_sm : E_sm = E_sub + 1 + (4 * m + 1) * C_sm) (hE_sm_le : E_sm ≤ C₅)
    {ρ₁ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ ≤ 1)
    (hM_sub_le : (M_sub : ℝ) ≤ (2 / ρ₁) ^ E_sub)
    (hH_le_2MH' : (H : ℝ) ≤ 2 * (M_sub : ℝ) * (H' : ℝ))
    (α : Fin m → ℝ) (S₂ : Finset ℕ) (hS₂_sub : S₂ ⊆ Finset.Icc 1 H')
    (hS₂_card : (ρ₁ / 2) * (H' : ℝ) ≤ (S₂.card : ℝ))
    (hgood : ((S₂.filter fun t ↦ ∀ r : Fin m,
        2 * (ρ₁ / (128 * (m : ℝ))) ≤
          ‖(((h_base + t : ℕ) : ℝ) * α r : AddCircle (1 : ℝ))‖).card : ℝ) <
      (ρ₁ / 4) * (H' : ℝ))
    (hsmall : ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ 1 → ∀ (H' : ℕ), 1 ≤ H' → ∀ (h₀ : ℤ) (α₀ : ℝ),
      let η := ρ' / 32
      ρ' * (H' : ℝ) ≤ ((Finset.Icc 1 H').filter fun t : ℕ ↦
        ‖(((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀ : AddCircle (1 : ℝ))‖ < 2 * η).card →
      ∃ k₀ : ℤ, k₀ ≠ 0 ∧ ((k₀).natAbs : ℝ) ≤ (2 / ρ') ^ C_sm ∧
        (H' : ℝ) * ‖((k₀ : ℝ) * α₀ : AddCircle (1 : ℝ))‖ ≤ (2 / ρ') ^ C_sm) :
    ∃ l : Fin m → ℤ, l ≠ 0 ∧
      (∀ r : Fin m, ((l r).natAbs : ℝ) ≤ (2 / ρ₁) ^ C₅) ∧
      (H : ℝ) * ‖((∑ r : Fin m, (l r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖ ≤
        (2 / ρ₁) ^ C₅ := by
  classical
  set R₁ : ℝ := 2 / ρ₁
  have hR₁2 : 2 ≤ R₁ := (le_div_iff₀ hρ₁0).mpr (by linarith)
  have hR₁_pos : 0 < R₁ := by linarith
  set η₂ : ℝ := ρ₁ / (128 * (m : ℝ))
  set S₂_good : Finset ℕ := S₂.filter fun t ↦
    ∀ r : Fin m, 2 * η₂ ≤ ‖(((h_base + t : ℕ) : ℝ) * α r : AddCircle (1 : ℝ))‖
  have hbad_card : (ρ₁ / 4) * (H' : ℝ) ≤ ((S₂ \ S₂_good).card : ℝ) := by
    have hadd : (S₂ \ S₂_good).card + S₂_good.card = S₂.card :=
      Finset.card_sdiff_add_card_eq_card (s := S₂_good) (t := S₂) (Finset.filter_subset _ S₂)
    have hadd_R : ((S₂ \ S₂_good).card : ℝ) + (S₂_good.card : ℝ) = (S₂.card : ℝ) := by
      exact_mod_cast hadd
    linarith
  let badR : Fin m → Finset ℕ := fun r ↦ (Finset.Icc 1 H').filter fun t ↦
    ‖((((h_base : ℤ) + (t : ℤ) : ℤ) : ℝ) * α r : AddCircle (1 : ℝ))‖ < 2 * η₂
  have hcov : S₂ \ S₂_good ⊆ (Finset.univ : Finset (Fin m)).biUnion badR := by
    intro t ht
    obtain ⟨ht2, htng⟩ := Finset.mem_sdiff.mp ht
    have htI : t ∈ Finset.Icc 1 H' := hS₂_sub ht2
    have hnot : ¬ ∀ r : Fin m,
        2 * η₂ ≤ ‖(((h_base + t : ℕ) : ℝ) * α r : AddCircle (1 : ℝ))‖ :=
      fun h ↦ htng (Finset.mem_filter.mpr ⟨ht2, h⟩)
    push Not at hnot
    obtain ⟨r, hr⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨htI, ?_⟩⟩
    simpa [Nat.cast_add] using hr
  have hex_r₁ :
      ∃ r₁ : Fin m, (ρ₁ / (4 * (m : ℝ))) * (H' : ℝ) ≤ ((badR r₁).card : ℝ) := by
    by_contra hall; push Not at hall
    have hsum_lt : (∑ r : Fin m, ((badR r).card : ℝ)) < (ρ₁ / 4) * (H' : ℝ) := by
      have hm_pos : (0 : ℝ) < m := by positivity
      calc ∑ r : Fin m, ((badR r).card : ℝ)
        _ < ∑ _r : Fin m, ((ρ₁ / (4 * (m : ℝ))) * (H' : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun r _ ↦ hall r)
        _ = (m : ℝ) * ((ρ₁ / (4 * (m : ℝ))) * (H' : ℝ)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = (ρ₁ / 4) * (H' : ℝ) := by field_simp [hm_pos.ne']
    have hle_sum : ((S₂ \ S₂_good).card : ℝ) ≤ ∑ r : Fin m, ((badR r).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    linarith
  obtain ⟨r₁, hr₁⟩ := hex_r₁
  set ρ' : ℝ := ρ₁ / (4 * (m : ℝ))
  have hρ'0 : 0 < ρ' := by positivity
  have hρ'1 : ρ' ≤ 1 := by
    dsimp only [ρ']; rw [div_le_one (by positivity)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hη₂_eq : η₂ = ρ' / 32 := by dsimp only [η₂, ρ']; ring
  dsimp only [badR] at hr₁
  rw [hη₂_eq] at hr₁
  obtain ⟨k₀, hk₀_ne, hk₀_bd, hk₀_sm⟩ :=
    hsmall ρ' hρ'0 hρ'1 H' hH'_ge1 (h_base : ℤ) (α r₁) hr₁
  have h2ρ' : 2 / ρ' ≤ R₁ ^ (4 * m + 1) := by
    have h1 : 2 / ρ' = ((4 * m : ℕ) : ℝ) * R₁ := by
      dsimp only [ρ', R₁]; push_cast; field_simp [hρ₁0.ne']
    rw [h1]
    calc ((4 * m : ℕ) : ℝ) * R₁ ≤ R₁ ^ (4 * m) * R₁ :=
          mul_le_mul_of_nonneg_right (natCast_le_pow_two_of_ge_two hR₁2 _) hR₁_pos.le
      _ = R₁ ^ (4 * m + 1) := (pow_succ _ _).symm
  have hpow_sm : (2 / ρ') ^ C_sm ≤ R₁ ^ ((4 * m + 1) * C_sm) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2ρ' C_sm
  refine ⟨Pi.single (M := fun _ : Fin m ↦ ℤ) r₁ k₀, ?_, fun r ↦ ?_, ?_⟩
  · intro h0; exact hk₀_ne (by simpa using congrFun h0 r₁)
  · by_cases hr : r = r₁
    · subst hr; simp only [Pi.single_eq_same]
      exact (hk₀_bd.trans hpow_sm).trans (pow_le_pow_right₀ (by linarith) (by omega))
    · simp only [Pi.single_eq_of_ne hr, Int.natAbs_zero, Nat.cast_zero]; positivity
  · have hsum : ∑ r : Fin m,
        ((Pi.single (M := fun _ : Fin m ↦ ℤ) r₁ k₀ r : ℤ) : ℝ) * α r =
        (k₀ : ℝ) * α r₁ := by
      rw [Finset.sum_eq_single r₁]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hsum]
    calc (H : ℝ) * ‖((k₀ : ℝ) * α r₁ : AddCircle (1 : ℝ))‖
      _ ≤ (2 * (M_sub : ℝ) * (H' : ℝ)) * ‖((k₀ : ℝ) * α r₁ : AddCircle (1 : ℝ))‖ :=
          mul_le_mul_of_nonneg_right hH_le_2MH' (norm_nonneg _)
      _ = 2 * (M_sub : ℝ) * ((H' : ℝ) * ‖((k₀ : ℝ) * α r₁ : AddCircle (1 : ℝ))‖) := by ring
      _ ≤ R₁ * R₁ ^ E_sub * R₁ ^ ((4 * m + 1) * C_sm) :=
          mul_le_mul (mul_le_mul hR₁2 hM_sub_le (by positivity) (by positivity))
            (hk₀_sm.trans hpow_sm) (by positivity) (by positivity)
      _ = R₁ ^ E_sm := by
          rw [mul_comm R₁ (R₁ ^ E_sub), ← pow_succ, ← pow_add]
          congr 1; omega
      _ ≤ R₁ ^ C₅ := pow_le_pow_right₀ (by linarith) hE_sm_le

/-- Real-valued Step 5 of the bracket-polynomial dichotomy: if a real degree-$\le s$ polynomial $P$
satisfies $|P(h) + \sum_r u_r \{h \alpha_r\}| \le \rho_1 / 128$ on $S_1 \subseteq [1, H]$ of density
$\rho_1$, with $|u_r| \le 1$ and $|u_{r_0}| = 1$, then there is a nontrivial bounded integer
relation on $\alpha$. -/
private lemma bracket_real_step5 {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ∃ C₅ : ℕ, 1 ≤ C₅ ∧
      ∀ (ρ₁ : ℝ), 0 < ρ₁ → ρ₁ ≤ 1 → ∀ (H : ℕ), 1 ≤ H →
      ∀ (α u : Fin m → ℝ), (∀ r, |u r| ≤ 1) → (∃ r₀ : Fin m, |u r₀| = 1) →
      ∀ (P : Polynomial ℝ), P.natDegree ≤ s →
      ∀ (S₁ : Finset ℕ), S₁ ⊆ Finset.Icc 1 H → ρ₁ * (H : ℝ) ≤ (S₁.card : ℝ) →
      (∀ h ∈ S₁, |P.eval (h : ℝ) + ∑ r : Fin m, u r * Int.fract ((h : ℝ) * α r)| ≤ ρ₁ / 128) →
      ∃ l : Fin m → ℤ, l ≠ 0 ∧
        (∀ r : Fin m, ((l r).natAbs : ℝ) ≤ (2 / ρ₁) ^ C₅) ∧
        (H : ℝ) * ‖((∑ r : Fin m, (l r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖ ≤ (2 / ρ₁) ^ C₅ := by
  classical
  obtain ⟨C_sm, _, hsmall⟩ := bracket_small_coord_dichotomy
  obtain ⟨C_m, _, htorus⟩ := torus_coord_dichotomy (s := 1) (d := m) le_rfl hm
  set E_κ : ℕ := 4 * (s + 1) + 1
  set E_lag : ℕ := (s + 1) * s * (m + 1) + s * E_κ
  set E_sub : ℕ := 67 + E_lag
  set E_min : ℕ := max (4 * (s + 1) + 1) (E_sub + 2)
  set E_sm : ℕ := (4 * m + 1) * C_sm + E_sub + 1
  set E_L : ℕ := 256 * m + 33 + 1
  set E_δ : ℕ := 16 + E_L + 2
  set E_tor : ℕ := C_m * E_δ + E_sub + 1
  set C₅ : ℕ := max (max E_min E_sm) E_tor
  refine ⟨C₅, by dsimp only [C₅, E_min, E_sub]; omega,
    fun ρ₁ hρ₁0 hρ₁1 H hH α u hu1 ⟨r₀, hr₀⟩ P hPdeg S₁ hS₁_sub hS₁_card hS₁_err ↦ ?_⟩
  set R₁ : ℝ := 2 / ρ₁
  have hR₁2 : 2 ≤ R₁ := (le_div_iff₀ hρ₁0).mpr (by linarith)
  have hR₁_pos : 0 < R₁ := by linarith
  have hP_bdd (h : ℕ) (hh : h ∈ S₁) : |P.eval (h : ℝ)| ≤ (m : ℝ) + 1 := by
    have hsum : |∑ r : Fin m, u r * Int.fract ((h : ℝ) * α r)| ≤ (m : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin m, |u r * Int.fract ((h : ℝ) * α r)|
        _ ≤ ∑ _r : Fin m, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul, abs_of_nonneg (Int.fract_nonneg ((h : ℝ) * α r))]
            exact (mul_le_mul (hu1 r) (Int.fract_lt_one _).le
              (Int.fract_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = (m : ℝ) := by simp [Finset.sum_const]
    have herr := hS₁_err h hh
    have htri : |P.eval (h : ℝ)| ≤
        |P.eval (h : ℝ) + ∑ r : Fin m, u r * Int.fract ((h : ℝ) * α r)| +
          |∑ r : Fin m, u r * Int.fract ((h : ℝ) * α r)| := by
      simpa only [add_sub_cancel_right] using
        abs_sub (P.eval (h : ℝ) + ∑ r : Fin m, u r * Int.fract ((h : ℝ) * α r))
          (∑ r : Fin m, u r * Int.fract ((h : ℝ) * α r))
    linarith
  set κ : ℝ := ρ₁ / (8 * ((s : ℝ) + 1))
  have hκ0 : 0 < κ := by positivity
  set C_lag : ℝ := ((s + 1 : ℝ) * (s : ℝ) * ((m : ℝ) + 1)) / κ ^ s
  have hC_lag0 : 0 ≤ C_lag := by positivity
  set M_sub : ℕ := Nat.ceil (128 * C_lag / ρ₁) + 1
  have hM_sub_pos : 1 ≤ M_sub := by omega
  set H_min : ℝ := max (8 * ((s : ℝ) + 1) / ρ₁) (4 * (M_sub : ℝ) / ρ₁)
  have hκ_inv_le : κ⁻¹ ≤ R₁ ^ E_κ := by
    have h1 : κ⁻¹ = ((4 * (s + 1) : ℕ) : ℝ) * R₁ := by
      dsimp only [κ, R₁]; push_cast; field_simp [hρ₁0.ne']; ring
    rw [h1]
    calc ((4 * (s + 1) : ℕ) : ℝ) * R₁ ≤ R₁ ^ (4 * (s + 1)) * R₁ :=
          mul_le_mul_of_nonneg_right (natCast_le_pow_two_of_ge_two hR₁2 _) hR₁_pos.le
      _ = R₁ ^ E_κ := (pow_succ _ _).symm
  have hC_lag_le : C_lag ≤ R₁ ^ E_lag := by
    have h1 : C_lag = (((s + 1) * s * (m + 1) : ℕ) : ℝ) * (κ⁻¹) ^ s := by
      dsimp only [C_lag]; push_cast; rw [inv_pow, div_eq_mul_inv]
    rw [h1]
    calc (((s + 1) * s * (m + 1) : ℕ) : ℝ) * (κ⁻¹) ^ s
      _ ≤ R₁ ^ ((s + 1) * s * (m + 1)) * (R₁ ^ E_κ) ^ s :=
          mul_le_mul (natCast_le_pow_two_of_ge_two hR₁2 _)
            (pow_le_pow_left₀ (by positivity) hκ_inv_le s) (by positivity) (by positivity)
      _ = R₁ ^ E_lag := by rw [← pow_mul, mul_comm E_κ s, ← pow_add]
  have hM_sub_le : (M_sub : ℝ) ≤ R₁ ^ E_sub := by
    have hceil : (M_sub : ℝ) ≤ 128 * C_lag / ρ₁ + 2 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 128 * C_lag / ρ₁ by positivity)
      dsimp only [M_sub]; push_cast; linarith
    have h1 : 128 * C_lag / ρ₁ + 2 = 64 * R₁ * C_lag + 2 := by
      dsimp only [R₁]; field_simp [hρ₁0.ne']; ring
    have h2 : 64 * R₁ * C_lag + 2 ≤ 66 * R₁ * R₁ ^ E_lag := by
      have hge1 : 1 ≤ R₁ * R₁ ^ E_lag := one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by linarith))
      nlinarith
    have h66 : (66 : ℝ) ≤ R₁ ^ 66 := natCast_le_pow_two_of_ge_two hR₁2 66
    calc (M_sub : ℝ) ≤ 66 * R₁ * R₁ ^ E_lag := by linarith
      _ ≤ R₁ ^ 66 * R₁ * R₁ ^ E_lag := by gcongr
      _ = R₁ ^ E_sub := by rw [← pow_succ, ← pow_add]
  have hH_min_le : H_min ≤ R₁ ^ E_min := by
    refine max_le ?_ ?_
    · have h1 : 8 * ((s : ℝ) + 1) / ρ₁ = ((4 * (s + 1) : ℕ) : ℝ) * R₁ := by
        dsimp only [R₁]; push_cast; field_simp [hρ₁0.ne']; ring
      rw [h1]
      calc ((4 * (s + 1) : ℕ) : ℝ) * R₁ ≤ R₁ ^ (4 * (s + 1)) * R₁ :=
            mul_le_mul_of_nonneg_right (natCast_le_pow_two_of_ge_two hR₁2 _) hR₁_pos.le
        _ = R₁ ^ (4 * (s + 1) + 1) := (pow_succ _ _).symm
        _ ≤ R₁ ^ E_min := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
    · have h1 : 4 * (M_sub : ℝ) / ρ₁ = 2 * R₁ * (M_sub : ℝ) := by
        dsimp only [R₁]; field_simp [hρ₁0.ne']; ring
      rw [h1]
      calc 2 * R₁ * (M_sub : ℝ) ≤ R₁ * R₁ * R₁ ^ E_sub := by gcongr
        _ = R₁ ^ (E_sub + 2) := by rw [← pow_two, mul_comm (R₁ ^ 2), ← pow_add]
        _ ≤ R₁ ^ E_min := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  by_cases hH_small : (H : ℝ) < H_min
  · refine ⟨Pi.single (M := fun _ : Fin m ↦ ℤ) ⟨0, hm⟩ (1 : ℤ), ?_, fun r ↦ ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨0, hm⟩
      simp at this
    · by_cases hr : r = ⟨0, hm⟩
      · subst hr; simp only [Pi.single_eq_same, Int.natAbs_one, Nat.cast_one]
        exact one_le_pow₀ (by linarith)
      · simp only [Pi.single_eq_of_ne hr, Int.natAbs_zero, Nat.cast_zero]; positivity
    · have hsum : ∑ r : Fin m,
          ((Pi.single (M := fun _ : Fin m ↦ ℤ) ⟨0, hm⟩ (1 : ℤ) r : ℤ) : ℝ) * α r =
          α ⟨0, hm⟩ := by
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum]
      have hnorm1 : ‖(α ⟨0, hm⟩ : AddCircle (1 : ℝ))‖ ≤ 1 := by
        have := norm_addCircle_le_half (α ⟨0, hm⟩ : AddCircle (1 : ℝ))
        linarith
      calc (H : ℝ) * ‖(α ⟨0, hm⟩ : AddCircle (1 : ℝ))‖ ≤ (H : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hnorm1 (by positivity)
        _ = (H : ℝ) := mul_one _
        _ ≤ H_min := hH_small.le
        _ ≤ R₁ ^ E_min := hH_min_le
        _ ≤ R₁ ^ C₅ := pow_le_pow_right₀ (by linarith)
            (le_trans (le_max_left _ _) (le_max_left _ _))
  · push Not at hH_small
    have hH_ge_s : 8 * ((s : ℝ) + 1) / ρ₁ ≤ (H : ℝ) := (le_max_left _ _).trans hH_small
    have hH_ge_M : 4 * (M_sub : ℝ) / ρ₁ ≤ (H : ℝ) := (le_max_right _ _).trans hH_small
    have hH_pos : (0 : ℝ) < H := by positivity
    set Δ : ℕ := Nat.floor (ρ₁ * (H : ℝ) / (4 * ((s : ℝ) + 1)))
    have hΔ_ge2 : 2 ≤ Δ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (by positivity)]
      push_cast
      have h8 := (div_le_iff₀ hρ₁0).mp hH_ge_s
      rw [mul_comm (H : ℝ) ρ₁] at h8
      linarith
    have hΔ_le : (Δ : ℝ) ≤ ρ₁ * (H : ℝ) / (4 * ((s : ℝ) + 1)) := Nat.floor_le (by positivity)
    have hΔ_ge : κ * (H : ℝ) ≤ (Δ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (ρ₁ * (H : ℝ) / (4 * ((s : ℝ) + 1)))
      have h2le : (2 : ℝ) ≤ ρ₁ * (H : ℝ) / (4 * ((s : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        have h8 := (div_le_iff₀ hρ₁0).mp hH_ge_s
        rw [mul_comm (H : ℝ) ρ₁] at h8
        linarith
      have hhalf : κ * (H : ℝ) = (ρ₁ * (H : ℝ) / (4 * ((s : ℝ) + 1))) / 2 := by
        dsimp only [κ]; field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)]; ring
      linarith
    have hcard_sep : s * (2 * Δ + 1) < S₁.card := by
      have hlt_R : ((s * (2 * Δ + 1) : ℕ) : ℝ) < (S₁.card : ℝ) := by
        have h3Δ : (2 * Δ + 1 : ℝ) ≤ 3 * (Δ : ℝ) := by
          have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ_ge2
          linarith
        have h1 : (s : ℝ) * (3 * (Δ : ℝ)) ≤ (3 / 4) * ρ₁ * (H : ℝ) := by
          calc (s : ℝ) * (3 * (Δ : ℝ))
            _ ≤ (s : ℝ) * (3 * (ρ₁ * (H : ℝ) / (4 * ((s : ℝ) + 1)))) := by gcongr
            _ = (3 / 4) * ρ₁ * (H : ℝ) * ((s : ℝ) / ((s : ℝ) + 1)) := by
                field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)]
            _ ≤ (3 / 4) * ρ₁ * (H : ℝ) * 1 := by
                gcongr; rw [div_le_one (by positivity)]; linarith
            _ = (3 / 4) * ρ₁ * (H : ℝ) := mul_one _
        push_cast
        have hpos : 0 < ρ₁ * (H : ℝ) := by positivity
        nlinarith
      exact_mod_cast hlt_R
    obtain ⟨x_pt, hx_S₁, hx_sep⟩ := exists_well_separated_finset hcard_sep
    have hP_lip (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ (H : ℝ)) (hb : 0 ≤ b ∧ b ≤ (H : ℝ)) :
        |P.eval a - P.eval b| ≤ (C_lag / (H : ℝ)) * |a - b| := by
      have h1 := abs_poly_sub_le_of_well_separated hs hPdeg hH_pos hκ0 (by positivity)
        (x := fun i ↦ (x_pt i : ℝ))
        (fun i ↦ by
          have hm' := Finset.mem_Icc.mp (hS₁_sub (hx_S₁ i))
          exact ⟨by positivity, by exact_mod_cast hm'.2⟩)
        (fun i j hij ↦ hΔ_ge.trans (hx_sep i j hij))
        (fun i ↦ hP_bdd (x_pt i) (hx_S₁ i)) ha hb
      refine h1.trans_eq ?_
      dsimp only [C_lag]; ring
    set H' : ℕ := H / M_sub
    have h4M_le_H : 4 * (M_sub : ℝ) ≤ ρ₁ * (H : ℝ) := by
      rw [mul_comm ρ₁ (H : ℝ)]; exact (div_le_iff₀ hρ₁0).mp hH_ge_M
    have hH'_ge1 : 1 ≤ H' := by
      have hMleH : M_sub ≤ H := by
        have : (M_sub : ℝ) ≤ (H : ℝ) := by nlinarith
        exact_mod_cast this
      exact Nat.div_pos hMleH hM_sub_pos
    have hH_le_2MH' : (H : ℝ) ≤ 2 * (M_sub : ℝ) * (H' : ℝ) := by
      have hdiv : M_sub * H' + H % M_sub = H := Nat.div_add_mod H M_sub
      have hmod : H % M_sub < M_sub := Nat.mod_lt H hM_sub_pos
      have h1 : M_sub ≤ M_sub * H' := Nat.le_mul_of_pos_right M_sub hH'_ge1
      have hnat : H ≤ 2 * M_sub * H' := by
        calc H = M_sub * H' + H % M_sub := hdiv.symm
          _ ≤ M_sub * H' + M_sub := Nat.add_le_add_left hmod.le _
          _ ≤ M_sub * H' + M_sub * H' := Nat.add_le_add_left h1 _
          _ = 2 * M_sub * H' := by ring
      exact_mod_cast hnat
    have hMH'_le_H : M_sub * H' ≤ H := Nat.mul_div_le H M_sub
    let B : ℕ → Finset ℕ := fun j ↦ Finset.Icc (j * H' + 1) ((j + 1) * H')
    have hblocks_eq : (Finset.range M_sub).biUnion B = Finset.Icc 1 (M_sub * H') := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, B]
      constructor
      · rintro ⟨j, hj, h1, h2⟩
        have : (j + 1) * H' ≤ M_sub * H' := Nat.mul_le_mul_right H' hj
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨(n - 1) / H', ?_, ?_, ?_⟩
        · exact (Nat.div_lt_iff_lt_mul hH'_ge1).mpr (by omega)
        · have hle : (n - 1) / H' * H' ≤ n - 1 := by
            rw [mul_comm]; exact Nat.mul_div_le (n - 1) H'
          omega
        · have hdiv := Nat.div_add_mod (n - 1) H'
          have hmod := Nat.mod_lt (n - 1) hH'_ge1
          rw [Nat.add_mul, one_mul, mul_comm ((n - 1) / H') H']; omega
    have hblocks_disj : Set.PairwiseDisjoint (Finset.range M_sub : Set ℕ) B := by
      intro i _ j _ hij
      change Disjoint (B i) (B j)
      rw [Finset.disjoint_left]
      intro n hni hnj
      simp only [B, Finset.mem_Icc] at hni hnj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (i + 1) * H' ≤ j * H' := Nat.mul_le_mul_right H' hlt
        omega
      · have : (j + 1) * H' ≤ i * H' := Nat.mul_le_mul_right H' hgt
        omega
    have hS₁_head : (3 / 4) * ρ₁ * (H : ℝ) ≤ ((S₁ ∩ Finset.Icc 1 (M_sub * H')).card : ℝ) := by
      have hsub : S₁ ⊆ (S₁ ∩ Finset.Icc 1 (M_sub * H')) ∪ Finset.Icc (M_sub * H' + 1) H := by
        intro n hn
        have hnI := Finset.mem_Icc.mp (hS₁_sub hn)
        by_cases hle : n ≤ M_sub * H'
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hn, Finset.mem_Icc.mpr ⟨hnI.1, hle⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hnI.2⟩)
      have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have htail : (Finset.Icc (M_sub * H' + 1) H).card ≤ M_sub := by
        rw [Nat.card_Icc]
        have hdiv : M_sub * H' + H % M_sub = H := Nat.div_add_mod H M_sub
        have hmod := Nat.mod_lt H hM_sub_pos
        omega
      have hcard_R : (S₁.card : ℝ) ≤ ((S₁ ∩ Finset.Icc 1 (M_sub * H')).card : ℝ) + (M_sub : ℝ) := by
        exact_mod_cast hcard_le.trans (Nat.add_le_add_left htail _)
      linarith
    have hsum_blocks : ∑ j ∈ Finset.range M_sub, (S₁ ∩ B j).card =
        (S₁ ∩ Finset.Icc 1 (M_sub * H')).card := by
      rw [← hblocks_eq, Finset.inter_biUnion, Finset.card_biUnion]
      intro i hi j hj hij
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (hblocks_disj hi hj hij)
    have hex_j₀ : ∃ j₀ ∈ Finset.range M_sub,
        (ρ₁ / 2) * (H' : ℝ) ≤ ((S₁ ∩ B j₀).card : ℝ) := by
      by_contra hall; push Not at hall
      have hsum_lt : (∑ j ∈ Finset.range M_sub, ((S₁ ∩ B j).card : ℝ)) <
          (M_sub : ℝ) * ((ρ₁ / 2) * (H' : ℝ)) := by
        calc ∑ j ∈ Finset.range M_sub, ((S₁ ∩ B j).card : ℝ)
          _ < ∑ _j ∈ Finset.range M_sub, ((ρ₁ / 2) * (H' : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hM_sub_pos⟩ hall
          _ = (M_sub : ℝ) * ((ρ₁ / 2) * (H' : ℝ)) := by simp [Finset.sum_const]
      have hsum_eq : (∑ j ∈ Finset.range M_sub, ((S₁ ∩ B j).card : ℝ)) =
          ((S₁ ∩ Finset.Icc 1 (M_sub * H')).card : ℝ) := by exact_mod_cast hsum_blocks
      have hMH'_R : (M_sub : ℝ) * (H' : ℝ) ≤ (H : ℝ) := by exact_mod_cast hMH'_le_H
      nlinarith
    obtain ⟨j₀, hj₀_mem, hj₀_card⟩ := hex_j₀
    set h_base : ℕ := j₀ * H'
    set S₂ : Finset ℕ := (Finset.Icc 1 H').filter fun t ↦ h_base + t ∈ S₁
    have hS₂_card : (ρ₁ / 2) * (H' : ℝ) ≤ (S₂.card : ℝ) := by
      have hbij : S₂.card = (S₁ ∩ B j₀).card := by
        refine Finset.card_bij (fun t _ ↦ h_base + t) (fun t ht ↦ ?_)
          (fun _ _ _ _ h ↦ Nat.add_left_cancel h) (fun n hn ↦ ?_)
        · obtain ⟨htI, htS⟩ := Finset.mem_filter.mp ht
          have htI' := Finset.mem_Icc.mp htI
          refine Finset.mem_inter.mpr ⟨htS, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
          rw [Nat.add_mul, one_mul]; omega
        · obtain ⟨hnS, hnB⟩ := Finset.mem_inter.mp hn
          have hnB' := Finset.mem_Icc.mp hnB
          rw [Nat.add_mul, one_mul] at hnB'
          refine ⟨n - h_base, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
            by omega⟩
          rwa [Nat.add_sub_cancel' (by omega)]
      rw [hbij]; exact hj₀_card
    set c_I : ℝ := P.eval ((h_base + 1 : ℕ) : ℝ)
    have hS₂_err (t : ℕ) (ht : t ∈ S₂) :
        ‖((c_I + ∑ r : Fin m, u r * Int.fract (((h_base + t : ℕ) : ℝ) * α r) : ℝ) :
          AddCircle (1 : ℝ))‖ ≤ ρ₁ / 64 := by
      obtain ⟨htI, htS⟩ := Finset.mem_filter.mp ht
      have htI' := Finset.mem_Icc.mp htI
      have hht_H : h_base + t ≤ H := (Finset.mem_Icc.mp (hS₁_sub htS)).2
      have hbase1_H : h_base + 1 ≤ H := by omega
      have hdiff_t : |((h_base + t : ℕ) : ℝ) - ((h_base + 1 : ℕ) : ℝ)| ≤ (H' : ℝ) := by
        have hge : ((h_base + 1 : ℕ) : ℝ) ≤ ((h_base + t : ℕ) : ℝ) := by
          exact_mod_cast (by omega : h_base + 1 ≤ h_base + t)
        rw [abs_of_nonneg (by linarith)]
        have : ((h_base + t : ℕ) : ℝ) - ((h_base + 1 : ℕ) : ℝ) = ((t - 1 : ℕ) : ℝ) := by
          push_cast [Nat.cast_sub htI'.1]; ring
        rw [this]; exact_mod_cast (by omega : t - 1 ≤ H')
      have hP_var : |P.eval ((h_base + t : ℕ) : ℝ) - c_I| ≤ ρ₁ / 128 := by
        refine (hP_lip _ _ ⟨by positivity, by exact_mod_cast hht_H⟩
          ⟨by positivity, by exact_mod_cast hbase1_H⟩).trans ?_
        have hH'_le : (H' : ℝ) ≤ (H : ℝ) / (M_sub : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast (show H' * M_sub ≤ H by rw [mul_comm]; exact hMH'_le_H)
        have hM_ge : 128 * C_lag / ρ₁ ≤ (M_sub : ℝ) := by
          have := Nat.le_ceil (128 * C_lag / ρ₁)
          dsimp only [M_sub]; push_cast; linarith
        calc (C_lag / (H : ℝ)) * |((h_base + t : ℕ) : ℝ) - ((h_base + 1 : ℕ) : ℝ)|
          _ ≤ (C_lag / (H : ℝ)) * ((H : ℝ) / (M_sub : ℝ)) :=
              mul_le_mul_of_nonneg_left (hdiff_t.trans hH'_le) (by positivity)
          _ = C_lag / (M_sub : ℝ) := by field_simp [hH_pos.ne']
          _ ≤ ρ₁ / 128 := by
              rw [div_le_iff₀ (by positivity)]
              have := (div_le_iff₀ hρ₁0).mp hM_ge
              linarith
      refine (norm_addCircle_le_abs _).trans ?_
      have hsplit : c_I + ∑ r : Fin m, u r * Int.fract (((h_base + t : ℕ) : ℝ) * α r) =
          (P.eval ((h_base + t : ℕ) : ℝ) +
            ∑ r : Fin m, u r * Int.fract (((h_base + t : ℕ) : ℝ) * α r)) -
          (P.eval ((h_base + t : ℕ) : ℝ) - c_I) := by ring
      rw [hsplit]
      have herr := hS₁_err (h_base + t) htS
      exact (abs_sub _ _).trans (by linarith)
    set η₂ : ℝ := ρ₁ / (128 * (m : ℝ))
    set S₂_good : Finset ℕ := S₂.filter fun t ↦
      ∀ r : Fin m, 2 * η₂ ≤ ‖(((h_base + t : ℕ) : ℝ) * α r : AddCircle (1 : ℝ))‖
    by_cases hgood : (S₂_good.card : ℝ) < (ρ₁ / 4) * (H' : ℝ)
    · exact bracket_real_step5_bad (E_sm := E_sm) hm hH'_ge1 (by dsimp only [E_sm]; omega)
        (le_trans (le_max_right E_min E_sm) (le_max_left _ _)) hρ₁0 hρ₁1 hM_sub_le hH_le_2MH'
        α S₂ (Finset.filter_subset _ _) hS₂_card hgood hsmall
    · push Not at hgood
      exact bracket_real_step5_torus hm hH'_ge1 rfl rfl rfl (le_max_right _ _) hρ₁0 hρ₁1
        hM_sub_le hH_le_2MH' α u hu1 hr₀ c_I S₂_good
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hgood
        (fun t ht ↦ (Finset.mem_filter.mp ht).2)
        (fun t ht ↦ hS₂_err t (Finset.mem_filter.mp ht).1) htorus

private lemma bracket_dichotomy_step45 {s m C₅ E_M1 E_ρ1 E_v E_s5 C H q : ℕ}
    (hm : 1 ≤ m) (hH : 1 ≤ H) (hq1 : 1 ≤ q)
    (hE_ρ1 : E_ρ1 = 2 * (s + 2 + 2 * m) + E_M1 + 6)
    (hE_v : E_v = 128 + E_ρ1 + E_M1)
    (hE_s5 : E_s5 = C₅ * E_ρ1)
    (hC_M1 : E_M1 ≤ C) (hC_v : E_v ≤ C) (hC_s5 : E_s5 ≤ C)
    {ρ ε W : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε) (hW : 1 ≤ W)
    (α w : Fin m → ℝ) (hw : ∀ r, |w r| ≤ W)
    (Q_fn : ℤ → ℝ) (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 H)
    (hS_card : ρ * (H : ℝ) ≤ (S.card : ℝ))
    (hS_err : ∀ h ∈ S, ‖((Q_fn (h : ℤ) + ∑ r : Fin m, w r * Int.fract ((h : ℝ) * α r) : ℝ) :
      AddCircle (1 : ℝ))‖ ≤ ε)
    (k : Fin m → ℤ) (R_poly : Polynomial ℝ) (hR_deg : R_poly.natDegree ≤ s)
    (hq_le_M1 : (q : ℝ) ≤ (2 * W / ρ) ^ E_M1)
    (hk_le_M1 : ∀ r : Fin m, ((k r).natAbs : ℝ) ≤ (2 * W / ρ) ^ E_M1)
    (hR_mk : ∀ n : ℤ, ((R_poly.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      (((n : ℝ) * ∑ r : Fin m, (k r : ℝ) * α r + (q : ℝ) * Q_fn n : ℝ) : AddCircle (1 : ℝ)))
    (hR_bdd : ∀ h ∈ Finset.Icc 1 H, |R_poly.eval (h : ℝ)| ≤ (s + 1 : ℝ) * (2 * W / ρ) ^ E_M1)
    (hstep5 : ∀ (ρ₁ : ℝ), 0 < ρ₁ → ρ₁ ≤ 1 → ∀ (H' : ℕ), 1 ≤ H' →
      ∀ (α' u : Fin m → ℝ), (∀ r, |u r| ≤ 1) → (∃ r₀ : Fin m, |u r₀| = 1) →
      ∀ (P : Polynomial ℝ), P.natDegree ≤ s →
      ∀ (S₁ : Finset ℕ), S₁ ⊆ Finset.Icc 1 H' → ρ₁ * (H' : ℝ) ≤ (S₁.card : ℝ) →
      (∀ h ∈ S₁, |P.eval (h : ℝ) + ∑ r : Fin m, u r * Int.fract ((h : ℝ) * α' r)| ≤ ρ₁ / 128) →
      ∃ l : Fin m → ℤ, l ≠ 0 ∧ (∀ r : Fin m, ((l r).natAbs : ℝ) ≤ (2 / ρ₁) ^ C₅) ∧
        (H' : ℝ) * ‖((∑ r : Fin m, (l r : ℝ) * α' r : ℝ) : AddCircle (1 : ℝ))‖ ≤
          (2 / ρ₁) ^ C₅) :
    (∃ l : Fin m → ℤ, l ≠ 0 ∧
      (∀ r : Fin m, ((l r).natAbs : ℝ) ≤ (2 * W / ρ) ^ C) ∧
      (H : ℝ) * ‖((∑ r : Fin m, (l r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖ ≤
        (2 * W / ρ) ^ C) ∨
    (∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ (2 * W / ρ) ^ C ∧
      ∀ r : Fin m, ‖(((q' : ℝ) * w r : ℝ) : AddCircle (1 : ℝ))‖ ≤ (2 * W / ρ) ^ C * ε) := by
  classical
  set R : ℝ := 2 * W / ρ
  have hR2 : 2 ≤ R := by dsimp only [R]; rw [le_div_iff₀ hρ0]; nlinarith
  have hR_pos : 0 < R := by linarith
  set M₁ : ℝ := R ^ E_M1
  have hM₁_ge1 : 1 ≤ M₁ := one_le_pow₀ (by linarith)
  let v : Fin m → ℝ := fun r ↦ (q : ℝ) * w r - (k r : ℝ)
  have hv_bdd (r : Fin m) : |v r| ≤ 2 * M₁ * W := by
    have hk_abs : |(k r : ℝ)| ≤ M₁ := by
      have h := hk_le_M1 r
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact h
    calc |v r| ≤ |(q : ℝ) * w r| + |(k r : ℝ)| := abs_sub _ _
      _ = (q : ℝ) * |w r| + |(k r : ℝ)| := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ M₁ * W + M₁ := add_le_add
          (mul_le_mul hq_le_M1 (hw r) (abs_nonneg _) (by positivity)) hk_abs
      _ ≤ 2 * M₁ * W := by nlinarith
  let Z : ℕ → ℝ := fun h ↦ R_poly.eval (h : ℝ) + ∑ r : Fin m, v r * Int.fract ((h : ℝ) * α r)
  have hZ_norm (h : ℕ) (hh : h ∈ S) : ‖(Z h : AddCircle (1 : ℝ))‖ ≤ M₁ * ε := by
    have hmod : (Z h : AddCircle (1 : ℝ)) =
        q • (((Q_fn (h : ℤ) + ∑ r : Fin m, w r * Int.fract ((h : ℝ) * α r) : ℝ)) :
          AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_iff_sub_mem]
      have hdiff_ac : ((R_poly.eval ((h : ℤ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
          ((((h : ℤ) : ℝ) * ∑ r : Fin m, (k r : ℝ) * α r + (q : ℝ) * Q_fn (h : ℤ) : ℝ) :
            AddCircle (1 : ℝ)) := hR_mk (h : ℤ)
      rw [QuotientAddGroup.eq_iff_sub_mem] at hdiff_ac
      obtain ⟨m₁, hm₁⟩ := hdiff_ac
      refine ⟨m₁ + ∑ r : Fin m, k r * ⌊(h : ℝ) * α r⌋, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_add, Int.cast_sum, Int.cast_mul] at hm₁ ⊢
      dsimp only [Z, v]
      have hsum_eq : ∑ r : Fin m, ((q : ℝ) * w r - (k r : ℝ)) * Int.fract ((h : ℝ) * α r) -
            (q : ℝ) * ∑ r : Fin m, w r * Int.fract ((h : ℝ) * α r) =
          -∑ r : Fin m, (k r : ℝ) * Int.fract ((h : ℝ) * α r) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hfl_eq : (h : ℝ) * ∑ r : Fin m, (k r : ℝ) * α r -
            ∑ r : Fin m, (k r : ℝ) * Int.fract ((h : ℝ) * α r) =
          ∑ r : Fin m, (k r : ℝ) * (⌊(h : ℝ) * α r⌋ : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Int.fract]; ring
      have hm₁' : (m₁ : ℝ) = R_poly.eval (h : ℝ) -
          ((h : ℝ) * ∑ r : Fin m, (k r : ℝ) * α r + (q : ℝ) * Q_fn (h : ℤ)) := by
        simpa only [Int.cast_natCast] using hm₁
      linarith
    rw [hmod]
    exact norm_nsmul_le.trans
      (mul_le_mul hq_le_M1 (hS_err h hh) (norm_nonneg _) (by positivity))
  have hZ_bdd (h : ℕ) (hh : h ∈ S) : |Z h| ≤ ((s + 1 + 2 * m : ℕ) : ℝ) * M₁ * W := by
    have h1 := hR_bdd h (hS_sub hh)
    have h1' : (s + 1 : ℝ) * M₁ ≤ (s + 1 : ℝ) * M₁ * W :=
      le_mul_of_one_le_right (by positivity) hW
    have h2 : |∑ r : Fin m, v r * Int.fract ((h : ℝ) * α r)| ≤ (m : ℝ) * (2 * M₁ * W) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin m, |v r * Int.fract ((h : ℝ) * α r)|
        _ ≤ ∑ _r : Fin m, (2 * M₁ * W) := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul, abs_of_nonneg (Int.fract_nonneg ((h : ℝ) * α r))]
            exact (mul_le_mul (hv_bdd r) (Int.fract_lt_one _).le (Int.fract_nonneg _)
              (by positivity)).trans_eq (mul_one _)
        _ = (m : ℝ) * (2 * M₁ * W) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    push_cast; linarith
  set B_int : ℕ := Nat.ceil (((s + 2 + 2 * m : ℕ) : ℝ) * M₁ * W)
  have hround_mem (h : ℕ) (hh : h ∈ S) :
      round (Z h) ∈ Finset.Icc (-(B_int : ℤ)) (B_int : ℤ) := by
    rw [Finset.mem_Icc]
    have hr_le : |(round (Z h) : ℝ)| ≤ (B_int : ℝ) := by
      have hdist := abs_sub_round (Z h)
      have h1 : |(round (Z h) : ℝ)| ≤ |Z h| + 1 / 2 := by
        have : (round (Z h) : ℝ) = Z h - (Z h - (round (Z h) : ℝ)) := by ring
        rw [this]; exact (abs_sub _ _).trans (by linarith)
      have h2 : |Z h| + 1 / 2 ≤ ((s + 2 + 2 * m : ℕ) : ℝ) * M₁ * W := by
        have := hZ_bdd h hh
        push_cast at this ⊢; nlinarith
      exact h1.trans (h2.trans (Nat.le_ceil _))
    have hcast : -(B_int : ℝ) ≤ (round (Z h) : ℝ) ∧ (round (Z h) : ℝ) ≤ (B_int : ℝ) :=
      abs_le.mp hr_le
    exact ⟨by exact_mod_cast hcast.1, by exact_mod_cast hcast.2⟩
  set ρ₁ : ℝ := ρ / (2 * (B_int : ℝ) + 1)
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₁1 : ρ₁ ≤ 1 := by dsimp only [ρ₁]; rw [div_le_one (by positivity)]; linarith
  have hex_n₀ : ∃ n₀ ∈ Finset.Icc (-(B_int : ℤ)) (B_int : ℤ),
      ρ₁ * (H : ℝ) ≤ ((S.filter fun h ↦ round (Z h) = n₀).card : ℝ) := by
    by_contra hall; push Not at hall
    have hcard_Icc : (Finset.Icc (-(B_int : ℤ)) (B_int : ℤ)).card = 2 * B_int + 1 := by
      rw [Int.card_Icc]; omega
    have hcov : S = (Finset.Icc (-(B_int : ℤ)) (B_int : ℤ)).biUnion
        (fun n₀ ↦ S.filter fun h ↦ round (Z h) = n₀) := by
      ext h; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hh ↦ ⟨round (Z h), hround_mem h hh, hh, rfl⟩, fun ⟨_, _, hh, _⟩ ↦ hh⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (-(B_int : ℤ)) (B_int : ℤ) : Set ℤ)
        (fun n₀ ↦ S.filter fun h ↦ round (Z h) = n₀) := by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro h ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    have hsum_eq : (S.card : ℝ) = ∑ n₀ ∈ Finset.Icc (-(B_int : ℤ)) (B_int : ℤ),
        ((S.filter fun h ↦ round (Z h) = n₀).card : ℝ) := by
      have := congrArg Finset.card hcov
      rw [Finset.card_biUnion hdisj] at this
      exact_mod_cast this
    have hsum_lt : ∑ n₀ ∈ Finset.Icc (-(B_int : ℤ)) (B_int : ℤ),
        ((S.filter fun h ↦ round (Z h) = n₀).card : ℝ) <
        (2 * (B_int : ℝ) + 1) * (ρ₁ * (H : ℝ)) := by
      calc ∑ n₀ ∈ Finset.Icc (-(B_int : ℤ)) (B_int : ℤ),
            ((S.filter fun h ↦ round (Z h) = n₀).card : ℝ)
        _ < ∑ _n₀ ∈ Finset.Icc (-(B_int : ℤ)) (B_int : ℤ), (ρ₁ * (H : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ hall
        _ = (2 * (B_int : ℝ) + 1) * (ρ₁ * (H : ℝ)) := by
            rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul]; push_cast; ring
    have hprod_eq : (2 * (B_int : ℝ) + 1) * (ρ₁ * (H : ℝ)) = ρ * (H : ℝ) := by
      dsimp only [ρ₁]; field_simp [(by positivity : 2 * (B_int : ℝ) + 1 ≠ 0)]
    linarith
  obtain ⟨n₀, _, hn₀_card⟩ := hex_n₀
  set S₁ : Finset ℕ := S.filter fun h ↦ round (Z h) = n₀
  have hS₁_real (h : ℕ) (hh : h ∈ S₁) :
      |(R_poly.eval (h : ℝ) - (n₀ : ℝ)) +
        ∑ r : Fin m, v r * Int.fract ((h : ℝ) * α r)| ≤ M₁ * ε := by
    obtain ⟨hhS, hreq⟩ := Finset.mem_filter.mp hh
    have heq : (R_poly.eval (h : ℝ) - (n₀ : ℝ)) +
        ∑ r : Fin m, v r * Int.fract ((h : ℝ) * α r) = Z h - (round (Z h) : ℝ) := by
      rw [hreq]; dsimp only [Z]; ring
    rw [heq]
    have hnorm_eq : |Z h - (round (Z h) : ℝ)| = ‖(Z h : AddCircle (1 : ℝ))‖ := by
      rw [AddCircle.norm_eq]; simp
    rw [hnorm_eq]; exact hZ_norm h hhS
  have h2ρ₁ : 2 / ρ₁ ≤ R ^ E_ρ1 := by
    have hB_le : (B_int : ℝ) ≤ ((s + 2 + 2 * m : ℕ) : ℝ) * M₁ * W + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2B1 : 2 * (B_int : ℝ) + 1 ≤ ((2 * (s + 2 + 2 * m) : ℕ) : ℝ) * M₁ * R + 3 := by
      have hW_le_R : W ≤ R := by dsimp only [R]; rw [le_div_iff₀ hρ0]; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hW_le_R
        (show 0 ≤ ((s + 2 + 2 * m : ℕ) : ℝ) * M₁ by positivity)
      push_cast at hB_le hmul ⊢; linarith
    have h1 : 2 / ρ₁ = (2 / ρ) * (2 * (B_int : ℝ) + 1) := by
      dsimp only [ρ₁]; field_simp [hρ0.ne']
    have h2ρ_le_R : 2 / ρ ≤ R := by dsimp only [R]; gcongr; linarith
    have h3le : (3 : ℝ) ≤ R ^ 2 := by nlinarith
    have h2B1_le : 2 * (B_int : ℝ) + 1 ≤ R ^ (2 * (s + 2 + 2 * m) + E_M1 + 5) := by
      have hcoef := natCast_le_pow_two_of_ge_two hR2 (2 * (s + 2 + 2 * m))
      have hmain : ((2 * (s + 2 + 2 * m) : ℕ) : ℝ) * M₁ * R ≤
          R ^ (2 * (s + 2 + 2 * m) + E_M1 + 1) := by
        calc ((2 * (s + 2 + 2 * m) : ℕ) : ℝ) * M₁ * R
          _ ≤ R ^ (2 * (s + 2 + 2 * m)) * R ^ E_M1 * R := by gcongr
          _ = R ^ (2 * (s + 2 + 2 * m) + E_M1 + 1) := by rw [← pow_add, ← pow_succ]
      have hsum_le : R ^ (2 * (s + 2 + 2 * m) + E_M1 + 1) + 3 ≤
          2 * R ^ (2 * (s + 2 + 2 * m) + E_M1 + 2) := by
        have hge1 : R ^ 2 ≤ R ^ (2 * (s + 2 + 2 * m) + E_M1 + 2) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hge2 : R ^ (2 * (s + 2 + 2 * m) + E_M1 + 1) ≤
            R ^ (2 * (s + 2 + 2 * m) + E_M1 + 2) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      calc 2 * (B_int : ℝ) + 1
        _ ≤ 2 * R ^ (2 * (s + 2 + 2 * m) + E_M1 + 2) := by linarith
        _ ≤ R * R ^ (2 * (s + 2 + 2 * m) + E_M1 + 2) := by gcongr
        _ = R ^ (2 * (s + 2 + 2 * m) + E_M1 + 3) := by rw [mul_comm R, ← pow_succ]
        _ ≤ R ^ (2 * (s + 2 + 2 * m) + E_M1 + 5) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    rw [h1]
    calc (2 / ρ) * (2 * (B_int : ℝ) + 1) ≤ R * R ^ (2 * (s + 2 + 2 * m) + E_M1 + 5) :=
          mul_le_mul h2ρ_le_R h2B1_le (by positivity) hR_pos.le
      _ = R ^ E_ρ1 := by rw [mul_comm R, ← pow_succ, hE_ρ1]
  set v_max : ℝ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun r : Fin m ↦ |v r|)
  by_cases hv_small : v_max ≤ (128 / ρ₁) * M₁ * ε
  · refine Or.inr ⟨q, hq1, hq_le_M1.trans (pow_le_pow_right₀ (by linarith) hC_M1), fun r ↦ ?_⟩
    have hnorm_v : ‖(((q : ℝ) * w r : ℝ) : AddCircle (1 : ℝ))‖ ≤ |v r| := by
      have heq : (((q : ℝ) * w r : ℝ) : AddCircle (1 : ℝ)) = (v r : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq_iff_sub_mem]
        refine ⟨k r, ?_⟩; dsimp only [v]; simp [zsmul_eq_mul]
      rw [heq]; exact norm_addCircle_le_abs _
    have hv_le : |v r| ≤ v_max :=
      Finset.le_sup' (f := fun r : Fin m ↦ |v r|) (Finset.mem_univ r)
    have h128 : (128 / ρ₁) * M₁ ≤ R ^ C := by
      have h64 : (64 : ℝ) ≤ R ^ 128 := by
        calc (64 : ℝ) ≤ (2 : ℝ) ^ 128 := by norm_num
          _ ≤ R ^ 128 := pow_le_pow_left₀ (by norm_num) hR2 128
      have h1 : 128 / ρ₁ = 64 * (2 / ρ₁) := by ring
      rw [h1]
      calc 64 * (2 / ρ₁) * M₁ ≤ R ^ 128 * R ^ E_ρ1 * R ^ E_M1 := by gcongr
        _ = R ^ E_v := by rw [← pow_add, ← pow_add, hE_v]
        _ ≤ R ^ C := pow_le_pow_right₀ (by linarith) hC_v
    calc ‖(((q : ℝ) * w r : ℝ) : AddCircle (1 : ℝ))‖ ≤ v_max := hnorm_v.trans hv_le
      _ ≤ (128 / ρ₁) * M₁ * ε := hv_small
      _ ≤ R ^ C * ε := mul_le_mul_of_nonneg_right h128 hε0.le
  · push Not at hv_small
    have hv_pos : 0 < v_max := lt_of_le_of_lt (by positivity) hv_small
    obtain ⟨r₀, _, hr₀_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun r : Fin m ↦ |v r|)
    let u : Fin m → ℝ := fun r ↦ v r / v_max
    have hu1 (r : Fin m) : |u r| ≤ 1 := by
      dsimp only [u]; rw [abs_div, abs_of_pos hv_pos, div_le_one hv_pos]
      exact Finset.le_sup' (f := fun r : Fin m ↦ |v r|) (Finset.mem_univ r)
    have hu_r0 : |u r₀| = 1 := by
      dsimp only [u]; rw [abs_div, abs_of_pos hv_pos, ← hr₀_eq, div_self hv_pos.ne']
    let P_star : Polynomial ℝ := Polynomial.C v_max⁻¹ * (R_poly - Polynomial.C (n₀ : ℝ))
    have hP_deg : P_star.natDegree ≤ s := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp [hR_deg]
    have hP_err (h : ℕ) (hh : h ∈ S₁) :
        |P_star.eval (h : ℝ) + ∑ r : Fin m, u r * Int.fract ((h : ℝ) * α r)| ≤ ρ₁ / 128 := by
      have heq : P_star.eval (h : ℝ) + ∑ r : Fin m, u r * Int.fract ((h : ℝ) * α r) =
          ((R_poly.eval (h : ℝ) - (n₀ : ℝ)) +
            ∑ r : Fin m, v r * Int.fract ((h : ℝ) * α r)) / v_max := by
        simp only [P_star, u, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          div_eq_mul_inv, Finset.sum_mul, add_mul]
        rw [mul_comm v_max⁻¹]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [heq, abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]
      have h1 := hS₁_real h hh
      have h2 : M₁ * ε < (ρ₁ / 128) * v_max := by
        have := mul_lt_mul_of_pos_left hv_small (show 0 < ρ₁ / 128 by positivity)
        have hsimp : (ρ₁ / 128) * ((128 / ρ₁) * M₁ * ε) = M₁ * ε := by
          field_simp [hρ₁0.ne']
        linarith
      linarith
    obtain ⟨l, hl_ne, hl_bd, hl_sm⟩ := hstep5 ρ₁ hρ₁0 hρ₁1 H hH α u hu1 ⟨r₀, hu_r0⟩
      P_star hP_deg S₁ ((Finset.filter_subset _ _).trans hS_sub) hn₀_card hP_err
    have hpow5 : (2 / ρ₁) ^ C₅ ≤ R ^ C := by
      calc (2 / ρ₁) ^ C₅ ≤ (R ^ E_ρ1) ^ C₅ := pow_le_pow_left₀ (by positivity) h2ρ₁ C₅
        _ = R ^ E_s5 := by rw [← pow_mul, mul_comm E_ρ1 C₅, hE_s5]
        _ ≤ R ^ C := pow_le_pow_right₀ (by linarith) hC_s5
    exact Or.inl ⟨l, hl_ne, fun r ↦ (hl_bd r).trans hpow5, hl_sm.trans hpow5⟩

/-- **Quantitative Bracket-Polynomial Equidistribution Dichotomy**: if
$\|Q(h) + \sum_{r=0}^{m-1} w_r \{h \alpha_r\}\|_{\mathbb{R}/\mathbb{Z}} \le \varepsilon$ on a subset
$S \subseteq [1, H]$ of density $\rho$ for a degree-$s$ polynomial $Q$ and weights $|w_r| \le W$,
then there exists $C = C(s, m) \ge 1$ such that either:
1. there is a nonzero integer relation $k \in \mathbb{Z}^m$ with $|k_r| \le (2 W / \rho)^C$ and
   $H \|k \cdot \alpha\|_{\mathbb{R}/\mathbb{Z}} \le (2 W / \rho)^C$; or
2. there is a positive integer $1 \le q \le (2 W / \rho)^C$ with
   $\|q w_r\|_{\mathbb{R}/\mathbb{Z}} \le (2 W / \rho)^C \varepsilon$ for all $r$. -/
theorem bracket_poly_dichotomy {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (H : ℕ), 1 ≤ H → ∀ (ρ ε W : ℝ), 0 < ρ → ρ ≤ 1 → 0 < ε → 1 ≤ W →
      ∀ (α w : Fin m → ℝ) (γ : ℕ → ℝ), (∀ r, |w r| ≤ W) →
      ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 H → ρ * (H : ℝ) ≤ (S.card : ℝ) →
      (∀ h ∈ S, ‖((∑ j ∈ Finset.range (s + 1), ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * γ j +
          ∑ r : Fin m, w r * Int.fract ((h : ℝ) * α r) : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε) →
      (∃ k : Fin m → ℤ, k ≠ 0 ∧
        (∀ r : Fin m, ((k r).natAbs : ℝ) ≤ (2 * W / ρ) ^ C) ∧
        (H : ℝ) * ‖((∑ r : Fin m, (k r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖ ≤
          (2 * W / ρ) ^ C) ∨
      (∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (2 * W / ρ) ^ C ∧
        ∀ r : Fin m, ‖(((q : ℝ) * w r : ℝ) : AddCircle (1 : ℝ))‖ ≤ (2 * W / ρ) ^ C * ε) := by
  classical
  obtain ⟨C_sm, _, hsmall⟩ := bracket_small_coord_dichotomy
  obtain ⟨C_tor, hC_tor1, htorus⟩ := torus_coord_dichotomy (s := s) (d := m + 1) hs (by omega)
  obtain ⟨C₅, _, hstep5⟩ := bracket_real_step5 hs hm
  set E_sm : ℕ := (2 * m + 1) * C_sm
  set E_L : ℕ := 128 * m + 18
  set E_δ : ℕ := 16 + E_L + 2
  set E_M1 : ℕ := C_tor * E_δ
  set E_ρ1 : ℕ := 2 * (s + 2 + 2 * m) + E_M1 + 6
  set E_v : ℕ := 128 + E_ρ1 + E_M1
  set E_s5 : ℕ := C₅ * E_ρ1
  set C : ℕ := max (max (max 16 E_sm) (max E_M1 E_v)) E_s5
  refine ⟨C, by dsimp only [C]; omega,
    fun H hH ρ ε W hρ0 hρ1 hε0 hW α w γ hw S hS_sub hS_card hS_err ↦ ?_⟩
  set R : ℝ := 2 * W / ρ
  have hR2 : 2 ≤ R := by
    dsimp only [R]; rw [le_div_iff₀ hρ0]; nlinarith
  have hR_pos : 0 < R := by linarith
  have hH_pos : (0 : ℝ) < H := by positivity
  by_cases hε_big : ρ / 32 < ε
  · refine Or.inr ⟨1, le_rfl, by rw [Nat.cast_one]; exact one_le_pow₀ (by linarith), fun r ↦ ?_⟩
    rw [Nat.cast_one, one_mul]
    have hnorm1 : ‖(w r : AddCircle (1 : ℝ))‖ ≤ 1 := by
      have := norm_addCircle_le_half (w r : AddCircle (1 : ℝ))
      linarith
    have h16 : (16 : ℝ) ≤ R ^ 15 := by
      calc (16 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
        _ ≤ R ^ 15 := pow_le_pow_left₀ (by norm_num) hR2 15
    have h32ρ : 32 / ρ ≤ R ^ C := by
      have h1 : 32 / ρ ≤ 16 * R := by
        dsimp only [R]; rw [div_le_iff₀ hρ0]
        have : 16 * (2 * W / ρ) * ρ = 32 * W := by field_simp [hρ0.ne']; ring
        linarith
      calc 32 / ρ ≤ 16 * R := h1
        _ ≤ R ^ 15 * R := mul_le_mul_of_nonneg_right h16 hR_pos.le
        _ = R ^ 16 := (pow_succ _ _).symm
        _ ≤ R ^ C := pow_le_pow_right₀ (by linarith)
            (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    calc ‖(w r : AddCircle (1 : ℝ))‖ ≤ 1 := hnorm1
      _ ≤ (32 / ρ) * ε := by rw [div_mul_eq_mul_div, one_le_div hρ0]; linarith
      _ ≤ R ^ C * ε := mul_le_mul_of_nonneg_right h32ρ hε0.le
  · push Not at hε_big
    set τ : ℝ := ρ / 16
    set η : ℝ := ρ / (64 * (m : ℝ))
    have hτ0 : 0 < τ := by positivity
    have hτ4 : τ ≤ 1 / 4 := by dsimp only [τ]; linarith
    have hη0 : 0 < η := by positivity
    set S_good : Finset ℕ := S.filter fun h ↦
      ∀ r : Fin m, 2 * η ≤ ‖((h : ℝ) * α r : AddCircle (1 : ℝ))‖
    by_cases hgood : (S_good.card : ℝ) < (ρ / 2) * (H : ℝ)
    · have hbad_card : (ρ / 2) * (H : ℝ) ≤ ((S \ S_good).card : ℝ) := by
        have hadd : ((S \ S_good).card : ℝ) + (S_good.card : ℝ) = (S.card : ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
        linarith
      let badR : Fin m → Finset ℕ := fun r ↦ (Finset.Icc 1 H).filter fun h ↦
        ‖((((0 : ℤ) + (h : ℤ) : ℤ) : ℝ) * α r : AddCircle (1 : ℝ))‖ < 2 * η
      have hcov : S \ S_good ⊆ (Finset.univ : Finset (Fin m)).biUnion badR := by
        intro h hh
        obtain ⟨hhS, hhng⟩ := Finset.mem_sdiff.mp hh
        have hnot : ¬ ∀ r : Fin m, 2 * η ≤ ‖((h : ℝ) * α r : AddCircle (1 : ℝ))‖ :=
          fun hf ↦ hhng (Finset.mem_filter.mpr ⟨hhS, hf⟩)
        push Not at hnot
        obtain ⟨r, hr⟩ := hnot
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_filter.mpr ⟨hS_sub hhS, ?_⟩⟩
        simpa using hr
      have hex_r₁ : ∃ r₁ : Fin m, (ρ / (2 * (m : ℝ))) * (H : ℝ) ≤ ((badR r₁).card : ℝ) := by
        by_contra hall; push Not at hall
        have hm_pos : (0 : ℝ) < m := by positivity
        have hsum_lt : (∑ r : Fin m, ((badR r).card : ℝ)) < (ρ / 2) * (H : ℝ) := by
          calc ∑ r : Fin m, ((badR r).card : ℝ)
            _ < ∑ _r : Fin m, ((ρ / (2 * (m : ℝ))) * (H : ℝ)) :=
                Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun r _ ↦ hall r)
            _ = (m : ℝ) * ((ρ / (2 * (m : ℝ))) * (H : ℝ)) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            _ = (ρ / 2) * (H : ℝ) := by field_simp [hm_pos.ne']
        have hle_sum : ((S \ S_good).card : ℝ) ≤ ∑ r : Fin m, ((badR r).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        linarith
      obtain ⟨r₁, hr₁⟩ := hex_r₁
      set ρ' : ℝ := ρ / (2 * (m : ℝ))
      have hρ'0 : 0 < ρ' := by positivity
      have hρ'1 : ρ' ≤ 1 := by
        dsimp only [ρ']; rw [div_le_one (by positivity)]
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      have hη_eq : η = ρ' / 32 := by dsimp only [η, ρ']; ring
      dsimp only [badR] at hr₁
      rw [hη_eq] at hr₁
      obtain ⟨k₀, hk₀_ne, hk₀_bd, hk₀_sm⟩ := hsmall ρ' hρ'0 hρ'1 H hH 0 (α r₁) hr₁
      have h2ρ' : 2 / ρ' ≤ R ^ (2 * m + 1) := by
        have h1 : 2 / ρ' ≤ ((2 * m : ℕ) : ℝ) * R := by
          dsimp only [ρ', R]; push_cast
          have h2 : 2 / (ρ / (2 * (m : ℝ))) = 2 * (m : ℝ) * (2 / ρ) := by
            field_simp [hρ0.ne']
          rw [h2]; gcongr; linarith
        calc 2 / ρ' ≤ ((2 * m : ℕ) : ℝ) * R := h1
          _ ≤ R ^ (2 * m) * R := mul_le_mul_of_nonneg_right
              (natCast_le_pow_two_of_ge_two hR2 _) hR_pos.le
          _ = R ^ (2 * m + 1) := (pow_succ _ _).symm
      have hpow_sm : (2 / ρ') ^ C_sm ≤ R ^ C := by
        calc (2 / ρ') ^ C_sm ≤ (R ^ (2 * m + 1)) ^ C_sm :=
              pow_le_pow_left₀ (by positivity) h2ρ' C_sm
          _ = R ^ E_sm := (pow_mul _ _ _).symm
          _ ≤ R ^ C := pow_le_pow_right₀ (by linarith)
              (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
      refine Or.inl ⟨Pi.single (M := fun _ : Fin m ↦ ℤ) r₁ k₀,
        fun h0 ↦ hk₀_ne (by simpa using congrFun h0 r₁), fun r ↦ ?_, ?_⟩
      · by_cases hr : r = r₁
        · subst hr; simp only [Pi.single_eq_same]; exact hk₀_bd.trans hpow_sm
        · simp only [Pi.single_eq_of_ne hr, Int.natAbs_zero, Nat.cast_zero]; positivity
      · have hsum : ∑ r : Fin m,
            ((Pi.single (M := fun _ : Fin m ↦ ℤ) r₁ k₀ r : ℤ) : ℝ) * α r = (k₀ : ℝ) * α r₁ := by
          rw [Finset.sum_eq_single r₁]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [hsum]; exact hk₀_sm.trans hpow_sm
    · push Not at hgood
      let g₀ : (Fin (m + 1) → ℝ) → ℂ := fun z ↦
        (bracketTestFunc m η τ w (z (Fin.last m)) (fun r ↦ z r.castSucc) : ℂ)
      set L₀ : ℝ := 2 / η + W / τ
      have hL₀0 : 0 ≤ L₀ := by positivity
      have hg₀_cont : Continuous g₀ :=
        Complex.continuous_ofReal.comp (continuous_bracketTestFunc_joint hη0 hτ0 w)
      have hg₀_per (z : Fin (m + 1) → ℝ) (k : Fin (m + 1) → ℤ) :
          g₀ (fun r ↦ z r + (k r : ℝ)) = g₀ z := by
        simp only [g₀, bracketTestFunc_def, torusCutoff_add_int, Int.fract_add_intCast]
        congr 2
        have : z (Fin.last m) + (k (Fin.last m) : ℝ) + ∑ r : Fin m, w r * Int.fract (z r.castSucc) =
            (z (Fin.last m) + ∑ r : Fin m, w r * Int.fract (z r.castSucc)) +
              (k (Fin.last m) : ℝ) := by ring
        rw [this, torusTent_add_int]
      have hg₀_bdd (z : Fin (m + 1) → ℝ) : ‖g₀ z‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bracketTestFunc_nonneg _ _ _ _ _ _)]
        exact bracketTestFunc_le_one hτ0 w _ _
      have hg₀_lip (z z' : Fin (m + 1) → ℝ) :
          ‖g₀ z - g₀ z'‖ ≤ L₀ * ∑ i : Fin (m + 1), ‖((z i - z' i : ℝ) : AddCircle (1 : ℝ))‖ := by
        simp only [g₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine (abs_bracketTestFunc_sub_le hη0 hτ0 hW hw _ _ _ _).trans_eq ?_
        congr 1; rw [Fin.sum_univ_castSucc, add_comm]
      let a₀ : Fin (m + 1) → ℕ → ℝ := fun i j ↦
        Fin.lastCases (γ j) (fun r ↦ if j = 1 then α r else 0) i
      let Q_fn : ℤ → ℝ := fun n ↦
        ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * γ j
      have hp₀_cast (n : ℤ) (r : Fin m) :
          (∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a₀ r.castSucc j) =
            (n : ℝ) * α r := by
        simp only [a₀, Fin.lastCases_castSucc]
        rw [Finset.sum_eq_single 1]
        · simp
        · intro j _ hj1; simp [hj1]
        · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
      have hp₀_last (n : ℤ) :
          (∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a₀ (Fin.last m) j) =
            Q_fn n := by
        simp only [a₀, Fin.lastCases_last, Q_fn]
      have havg_ge : ρ / 4 ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
          bracketTestFunc m η τ w (Q_fn (h : ℤ)) (fun r ↦ (h : ℝ) * α r) := by
        have hsum : (S_good.card : ℝ) * (1 / 2) ≤ ∑ h ∈ Finset.Icc 1 H,
            bracketTestFunc m η τ w (Q_fn (h : ℤ)) (fun r ↦ (h : ℝ) * α r) := by
          calc (S_good.card : ℝ) * (1 / 2) = ∑ _h ∈ S_good, (1 / 2 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ h ∈ S_good, bracketTestFunc m η τ w (Q_fn (h : ℤ)) (fun r ↦ (h : ℝ) * α r) := by
                refine Finset.sum_le_sum fun h hh ↦ ?_
                obtain ⟨hhS, hfar⟩ := Finset.mem_filter.mp hh
                simp only [bracketTestFunc_def]
                rw [Finset.prod_eq_one fun r _ ↦ torusCutoff_eq_one hη0 (hfar r), one_mul]
                exact torusTent_ge_half hτ0 ((hS_err h hhS).trans (by dsimp only [τ]; linarith))
            _ ≤ ∑ h ∈ Finset.Icc 1 H,
                  bracketTestFunc m η τ w (Q_fn (h : ℤ)) (fun r ↦ (h : ℝ) * α r) :=
                Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hS_sub)
                  fun _ _ _ ↦ bracketTestFunc_nonneg _ _ _ _ _ _
        calc ρ / 4 = (H : ℝ)⁻¹ * (((ρ / 2) * (H : ℝ)) * (1 / 2)) := by field_simp [hH_pos.ne']; ring
          _ ≤ (H : ℝ)⁻¹ * ((S_good.card : ℝ) * (1 / 2)) := by gcongr
          _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
                bracketTestFunc m η τ w (Q_fn (h : ℤ)) (fun r ↦ (h : ℝ) * α r) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
      have hint_le : ∫ z, bracketTestFunc m η τ w (z (Fin.last m)) (fun r ↦ z r.castSucc)
          ∂unitCubeMeasure (m + 1) ≤ ρ / 8 :=
        (integral_bracketTestFunc_joint_le hη0 hτ0 hτ4 w).trans_eq (by dsimp only [τ]; ring)
      set δ₀ : ℝ := ρ / (16 * (1 + L₀))
      have hδ₀0 : 0 < δ₀ := by positivity
      have hδ₀1 : δ₀ ≤ 1 := by dsimp only [δ₀]; rw [div_le_one (by positivity)]; nlinarith
      have hfail : δ₀ * (1 + L₀) <
          ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
              g₀ (fun i ↦ ∑ j ∈ Finset.range (s + 1), ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * a₀ i j) -
            ∫ z, g₀ z ∂unitCubeMeasure (m + 1)‖ := by
        have hint_real : Integrable (fun z : Fin (m + 1) → ℝ ↦
            bracketTestFunc m η τ w (z (Fin.last m)) (fun r ↦ z r.castSucc))
            (unitCubeMeasure (m + 1)) := by
          refine Integrable.of_bound
            (continuous_bracketTestFunc_joint hη0 hτ0 w).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (bracketTestFunc_nonneg _ _ _ _ _ _)]
          exact bracketTestFunc_le_one hτ0 w _ _
        have hI : ∫ z, g₀ z ∂unitCubeMeasure (m + 1) =
            ((∫ z, bracketTestFunc m η τ w (z (Fin.last m)) (fun r ↦ z r.castSucc)
              ∂unitCubeMeasure (m + 1) : ℝ) : ℂ) := by
          simpa [g₀] using Complex.ofRealCLM.integral_comp_comm hint_real
        have hre_eq : (H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
              g₀ (fun i ↦ ∑ j ∈ Finset.range (s + 1), ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * a₀ i j) -
              ∫ z, g₀ z ∂unitCubeMeasure (m + 1) =
            (((H : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
                bracketTestFunc m η τ w (Q_fn (h : ℤ)) (fun r ↦ (h : ℝ) * α r) -
              ∫ z, bracketTestFunc m η τ w (z (Fin.last m)) (fun r ↦ z r.castSucc)
                ∂unitCubeMeasure (m + 1) : ℝ) : ℂ) := by
          rw [hI]
          simp only [g₀, hp₀_last, hp₀_cast, Int.cast_natCast, Complex.ofReal_sub,
            Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
        rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
        have hgap : ρ / 8 ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
            bracketTestFunc m η τ w (Q_fn (h : ℤ)) (fun r ↦ (h : ℝ) * α r) -
            ∫ z, bracketTestFunc m η τ w (z (Fin.last m)) (fun r ↦ z r.castSucc)
              ∂unitCubeMeasure (m + 1) := by linarith
        have hδL : δ₀ * (1 + L₀) = ρ / 16 := by
          dsimp only [δ₀]; field_simp [(by positivity : 1 + L₀ ≠ 0)]
        rw [hδL]; exact lt_of_lt_of_le (by linarith) (hgap.trans (le_abs_self _))
      obtain ⟨K, hK_ne, hK_bd, hK_sm⟩ := htorus δ₀ hδ₀0 hδ₀1 H hH a₀ g₀ 1 L₀
        zero_le_one hL₀0 hg₀_cont hg₀_per hg₀_bdd hg₀_lip hfail
      have h1L₀ : 1 + L₀ ≤ R ^ E_L := by
        have h1 : 1 + L₀ ≤ ((128 * m + 17 : ℕ) : ℝ) * R := by
          have hL_eq : 1 + L₀ = 1 + 128 * (m : ℝ) / ρ + 16 * W / ρ := by
            dsimp only [L₀, η, τ]; field_simp [hρ0.ne']; ring
          rw [hL_eq]; dsimp only [R]; push_cast
          have h1R : 1 ≤ 2 * W / ρ := by rw [le_div_iff₀ hρ0]; nlinarith
          have h2 : 128 * (m : ℝ) / ρ ≤ 64 * (m : ℝ) * (2 * W / ρ) := by
            rw [div_le_iff₀ hρ0]
            have : 64 * (m : ℝ) * (2 * W / ρ) * ρ = 128 * (m : ℝ) * W := by
              field_simp [hρ0.ne']; ring
            nlinarith
          have h3 : 16 * W / ρ = 8 * (2 * W / ρ) := by ring
          nlinarith
        calc 1 + L₀ ≤ ((128 * m + 17 : ℕ) : ℝ) * R := h1
          _ ≤ R ^ (128 * m + 17) * R :=
              mul_le_mul_of_nonneg_right (natCast_le_pow_two_of_ge_two hR2 _) hR_pos.le
          _ = R ^ E_L := (pow_succ _ _).symm
      have h2δ₀ : 2 / δ₀ ≤ R ^ E_δ := by
        have h1 : 2 / δ₀ ≤ 16 * R * (1 + L₀) := by
          have h2 : 2 / δ₀ = 32 / ρ * (1 + L₀) := by
            dsimp only [δ₀]; field_simp [hρ0.ne']; ring
          rw [h2]; dsimp only [R]
          have : 32 / ρ ≤ 16 * (2 * W / ρ) := by
            rw [div_le_iff₀ hρ0]
            have : 16 * (2 * W / ρ) * ρ = 32 * W := by field_simp [hρ0.ne']; ring
            nlinarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h16 : (16 : ℝ) ≤ R ^ 16 := by
          calc (16 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
            _ ≤ R ^ 16 := pow_le_pow_left₀ (by norm_num) hR2 16
        calc 2 / δ₀ ≤ 16 * R * (1 + L₀) := h1
          _ ≤ R ^ 16 * R * R ^ E_L := by gcongr
          _ = R ^ (16 + 1 + E_L) := by rw [← pow_succ, ← pow_add]
          _ ≤ R ^ E_δ := pow_le_pow_right₀ (by linarith) (by dsimp only [E_δ]; omega)
      set M₁ : ℝ := R ^ E_M1
      have hM₁_ge2 : 2 ≤ M₁ := by
        have hE1 : 1 ≤ E_M1 := Nat.mul_pos hC_tor1 (by dsimp only [E_δ]; omega)
        calc (2 : ℝ) ≤ R := hR2
          _ = R ^ 1 := (pow_one R).symm
          _ ≤ R ^ E_M1 := pow_le_pow_right₀ (by linarith) hE1
      have hpow_M1 : (2 / δ₀) ^ C_tor ≤ M₁ := by
        dsimp only [M₁, E_M1]; rw [mul_comm C_tor E_δ, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h2δ₀ C_tor
      have hK_sm_eq (n : ℤ) :
          (∑ i : Fin (m + 1), (K i : ℝ) *
            ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a₀ i j) =
          (n : ℝ) * (∑ r : Fin m, (K r.castSucc : ℝ) * α r) + (K (Fin.last m) : ℝ) * Q_fn n := by
        rw [Fin.sum_univ_castSucc, hp₀_last]
        simp_rw [hp₀_cast, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
      by_cases hKy0 : K (Fin.last m) = 0
      · let k : Fin m → ℤ := fun r ↦ K r.castSucc
        have hk_ne : k ≠ 0 := by
          intro h0; apply hK_ne; ext i
          refine Fin.lastCases hKy0 (fun r ↦ congrFun h0 r) i
        have hsm1 : (H : ℝ) * ‖((∑ r : Fin m, (k r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖ ≤ M₁ := by
          have h1le := (smoothnessNorm_le_iff (by positivity)).mp (hK_sm.trans hpow_M1) 1
            (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩)
          have hdiff : iterFwdDiff 1 (fun n : ℤ ↦ ((∑ i : Fin (m + 1), (K i : ℝ) *
                ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a₀ i j : ℝ) :
                AddCircle (1 : ℝ))) 0 =
              ((∑ r : Fin m, (k r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ)) := by
            rw [iterFwdDiff_succ, iterFwdDiff_zero, iterFwdDiff_zero, hK_sm_eq, hK_sm_eq, hKy0]
            simp [k]
          simpa only [pow_one, hdiff] using h1le
        refine Or.inl ⟨k, hk_ne, fun r ↦ ((hK_bd r.castSucc).trans hpow_M1).trans
          (pow_le_pow_right₀ (by linarith)
            (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))),
          hsm1.trans (pow_le_pow_right₀ (by linarith)
            (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)))⟩
      · set sgn : ℤ := if 0 < K (Fin.last m) then 1 else -1
        let k : Fin m → ℤ := fun r ↦ sgn * K r.castSucc
        set q : ℕ := (K (Fin.last m)).natAbs
        have hq1 : 1 ≤ q := Int.natAbs_pos.mpr hKy0
        have hq_eq : (q : ℤ) = sgn * K (Fin.last m) := by
          dsimp only [q, sgn]
          split_ifs with hpos
          · simp [Int.natAbs_of_nonneg hpos.le]
          · push Not at hpos
            have hneg : K (Fin.last m) < 0 := lt_of_le_of_ne hpos hKy0
            omega
        have hq_le_M1 : (q : ℝ) ≤ M₁ := (hK_bd (Fin.last m)).trans hpow_M1
        have hk_le_M1 (r : Fin m) : ((k r).natAbs : ℝ) ≤ M₁ := by
          have hna : (k r).natAbs = (K r.castSucc).natAbs := by
            dsimp only [k, sgn]; split_ifs <;> simp
          rw [hna]; exact (hK_bd r.castSucc).trans hpow_M1
        let f_ac : ℤ → AddCircle (1 : ℝ) := fun n ↦
          (((n : ℝ) * (∑ r : Fin m, (k r : ℝ) * α r) + (q : ℝ) * Q_fn n : ℝ) : AddCircle (1 : ℝ))
        have hf_sm : smoothnessNorm s H f_ac ≤ M₁ := by
          have hf_eq : f_ac = fun n ↦ sgn • ((∑ i : Fin (m + 1), (K i : ℝ) *
              ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a₀ i j : ℝ) :
              AddCircle (1 : ℝ)) := funext fun n ↦ by
            rw [hK_sm_eq, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
            dsimp only [f_ac]
            congr 1
            have hqR : (q : ℝ) = (sgn : ℝ) * (K (Fin.last m) : ℝ) := by exact_mod_cast hq_eq
            rw [hqR, mul_add]
            congr 1
            · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [k]; push_cast; ring
            · ring
          rw [hf_eq]
          have hsgn_eq : smoothnessNorm s H (fun n ↦ sgn • ((∑ i : Fin (m + 1), (K i : ℝ) *
                ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a₀ i j : ℝ) :
                AddCircle (1 : ℝ))) =
              smoothnessNorm s H (fun n ↦ ((∑ i : Fin (m + 1), (K i : ℝ) *
                ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a₀ i j : ℝ) :
                AddCircle (1 : ℝ))) := by
            dsimp only [sgn]
            split_ifs
            · simp only [one_zsmul]
            · simp only [neg_smul, one_zsmul]
              exact smoothnessNorm_neg s H _
          rw [hsgn_eq]; exact hK_sm.trans hpow_M1
        let β : ℕ → AddCircle (1 : ℝ) := fun j ↦
          if j = 1 then ((∑ r : Fin m, (k r : ℝ) * α r + (q : ℝ) * γ 1 : ℝ) : AddCircle (1 : ℝ))
          else (((q : ℝ) * γ j : ℝ) : AddCircle (1 : ℝ))
        have hf_binom (n : ℤ) : f_ac n = binomPoly s β n := by
          rw [binomPoly_def]
          have h1 : ∑ j ∈ Finset.range (s + 1), Ring.choose n j • β j =
              ((∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) *
                (if j = 1 then ∑ r : Fin m, (k r : ℝ) * α r + (q : ℝ) * γ 1
                 else (q : ℝ) * γ j) : ℝ) : AddCircle (1 : ℝ)) := by
            rw [QuotientAddGroup.mk_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [β]
            split_ifs <;> rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
          rw [h1]
          have hsplit : ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) *
                (if j = 1 then ∑ r : Fin m, (k r : ℝ) * α r + (q : ℝ) * γ 1
                 else (q : ℝ) * γ j) =
              (∑ j ∈ Finset.range (s + 1),
                if j = 1 then ((Ring.choose n j : ℤ) : ℝ) * ∑ r : Fin m, (k r : ℝ) * α r else 0) +
              (q : ℝ) * Q_fn n := by
            dsimp only [Q_fn]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj
            · subst hj; ring
            · ring
          rw [hsplit]
          have h1term : (∑ j ∈ Finset.range (s + 1),
              if j = 1 then ((Ring.choose n j : ℤ) : ℝ) * ∑ r : Fin m, (k r : ℝ) * α r else 0) =
              (n : ℝ) * ∑ r : Fin m, (k r : ℝ) * α r := by
            rw [Finset.sum_ite_eq' (Finset.range (s + 1)) 1]
            simp [Finset.mem_range.mpr (by omega : 1 < s + 1)]
          rw [h1term]
        choose b hb_mk hb_norm using fun j ↦ exists_real_norm_eq (β j)
        let R_poly : Polynomial ℝ := realBinomPoly s b
        have hR_mk (n : ℤ) : ((R_poly.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = f_ac n := by
          rw [hf_binom n, binomPoly_def, eval_realBinomPoly_int, QuotientAddGroup.mk_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hb_mk j, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
        have hR_bdd (h : ℕ) (hh : h ∈ Finset.Icc 1 H) :
            |R_poly.eval (h : ℝ)| ≤ (s + 1 : ℝ) * M₁ := by
          have hh' := Finset.mem_Icc.mp hh
          rw [show (h : ℝ) = ((h : ℤ) : ℝ) from rfl, eval_realBinomPoly_int]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Finset.range (s + 1), |((Ring.choose (h : ℤ) j : ℤ) : ℝ) * b j|
            _ ≤ ∑ _j ∈ Finset.range (s + 1), M₁ := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [abs_mul, hb_norm j]
                by_cases hj0 : j = 0
                · subst hj0; simp only [Ring.choose_zero_right, Int.cast_one, abs_one, one_mul]
                  have := norm_addCircle_le_half (β 0)
                  linarith
                · have hj_mem : j ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, hjs⟩
                  have hβj : (H : ℝ) ^ j * ‖β j‖ ≤ M₁ := by
                    have h1 := (smoothnessNorm_le_iff (by positivity)).mp hf_sm j hj_mem
                    have h2 : iterFwdDiff j f_ac 0 = β j := by
                      have heq : f_ac = binomPoly s β := funext hf_binom
                      rw [heq, iterFwdDiff_binomPoly_zero hjs β]
                    rw [← h2]; exact h1
                  have hch_le : |((Ring.choose (h : ℤ) j : ℤ) : ℝ)| ≤ (H : ℝ) ^ j := by
                    have hch_nat : Ring.choose (h : ℤ) j = (Nat.choose h j : ℤ) :=
                      Ring.choose_natCast h j
                    rw [hch_nat, Int.cast_natCast, abs_of_nonneg (by positivity)]
                    have h1 : (Nat.choose h j : ℝ) ≤ (h : ℝ) ^ j := by
                      have hnat : Nat.choose h j ≤ h ^ j :=
                        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)).trans
                          ((Nat.descFactorial_eq_factorial_mul_choose h j).symm.le.trans
                            (Nat.descFactorial_le_pow h j))
                      exact_mod_cast hnat
                    exact h1.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh'.2) j)
                  calc |((Ring.choose (h : ℤ) j : ℤ) : ℝ)| * ‖β j‖
                    _ ≤ (H : ℝ) ^ j * ‖β j‖ := mul_le_mul_of_nonneg_right hch_le (norm_nonneg _)
                    _ ≤ M₁ := hβj
            _ = (s + 1 : ℝ) * M₁ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        exact bracket_dichotomy_step45 hm hH hq1 rfl rfl rfl
          (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
          (le_max_right _ _) hρ0 hρ1 hε0 hW α w hw Q_fn S hS_sub hS_card hS_err k R_poly
          (natDegree_realBinomPoly_le s b) hq_le_M1 hk_le_M1 hR_mk hR_bdd hstep5

end AddCircle
