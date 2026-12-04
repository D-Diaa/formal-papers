module

public import PaperLib.NumberTheory.Sieve.BombieriVinogradov

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import PaperLib.NumberTheory.Sieve.MultiplicativeLargeSieve
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Barban–Davenport–Halberstam Theorem for Chebyshev Functions

This module proves the unconditional Barban–Davenport–Halberstam mean-square prime distribution
theorems in arithmetic progressions under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), extending `BombieriVinogradov` and `MultiplicativeLargeSieve`:

- **Character-orthogonality Parseval identity (`Chebyshev.psiIntMod_parseval_units`)**: exact
  evaluation of $\sum_{\gcd(a, q) = 1} (\psi(x; q, a) - x / \varphi(q))^2$ in terms of
  Dirichlet character sums `Chebyshev.psiTwist`.
- **Barban–Davenport–Halberstam theorems
  (`Chebyshev.exists_barban_davenport_halberstam_psiIntMod`,
  `Chebyshev.exists_barban_davenport_halberstam_thetaIntMod`)**: mean-square bounds over all
  moduli $1 \le q \le Q \le x$ with error $O_A(Q x \log x + x^2 (\log x)^{-A})$, together
  with quotient-form corollaries and positive evaluation witnesses at $x = 3$ and $Q = 1, 2$.

## Main declarations

- `Chebyshev.psiIntMod_parseval_units`: character-orthogonality Parseval identity on `(ZMod q)ˣ`.
- `Chebyshev.exists_barban_davenport_halberstam_psiIntMod`,
  `Chebyshev.exists_barban_davenport_halberstam_psiIntMod_div`: Barban–Davenport–Halberstam
  mean-square equidistribution for $\psi(x; q, a)$ over $1 \le Q \le x$.
- `Chebyshev.exists_barban_davenport_halberstam_thetaIntMod`,
  `Chebyshev.exists_barban_davenport_halberstam_thetaIntMod_div`: Barban–Davenport–Halberstam
  mean-square equidistribution for $\vartheta(x; q, a)$ over $1 \le Q \le x$.
- `Chebyshev.barban_davenport_halberstam_psiIntMod_pos_witness`,
  `Chebyshev.barban_davenport_halberstam_thetaIntMod_pos_witness`: positive evaluation witnesses
  at $x = 3$ and $Q = 1, 2$.
-/

public section

open Finset
open scoped DirichletCharacter

private lemma sum_Ioc_int_eq_nat {γ : Type*} [AddCommMonoid γ] (A B : ℕ) (g : ℕ → γ)
    (gZ : ℤ → γ) (hg : ∀ n ∈ Finset.Ioc A (A + B), gZ (n : ℤ) = g n) :
    (∑ n ∈ Finset.Ioc (A : ℤ) ((A : ℤ) + (B : ℕ)), gZ n) = ∑ n ∈ Finset.Ioc A (A + B), g n :=
  Finset.sum_bij (fun n _ ↦ n.toNat)
    (fun _ hn ↦ by rcases mem_Ioc.mp hn with ⟨_, _⟩; exact mem_Ioc.mpr ⟨by omega, by omega⟩)
    (fun _ h₁ _ h₂ _ ↦ by have := (mem_Ioc.mp h₁).1; have := (mem_Ioc.mp h₂).1; omega)
    (fun m hm ↦ by
      rcases mem_Ioc.mp hm with ⟨_, _⟩
      exact ⟨(m : ℤ), mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun n hn ↦ by
      have := mem_Ioc.mp hn
      have heq := hg n.toNat (mem_Ioc.mpr ⟨by omega, by omega⟩)
      rwa [Int.toNat_of_nonneg (by omega)] at heq)

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have h3 : Real.exp 1 ≤ x := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3

private lemma exists_rpow_log_le_mul_rpow (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ C ≥ (1 : ℝ), ∀ x : ℝ, 3 ≤ x → (Real.log x) ^ K ≤ C * x ^ δ := by
  obtain ⟨X₀, _, hle⟩ := Real.exists_threshold_rpow_log_le K δ hδ
  refine ⟨max 1 ((Real.log X₀) ^ K), le_max_left 1 _, fun x hx ↦ ?_⟩
  have hx1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
  by_cases hbig : X₀ ≤ x
  · exact (hle x hbig).trans <| le_mul_of_one_le_left (by positivity) (le_max_left 1 _)
  · exact ((Real.rpow_le_rpow (Real.log_pos (by linarith)).le
      (Real.log_le_log (by linarith) (not_le.mp hbig).le) hK).trans
      (le_max_right 1 _)).trans (le_mul_of_one_le_right (by positivity) hx1)

/-! ### Barban–Davenport–Halberstam Theorem for $\psi(x; q, a)$ and $\vartheta(x; q, a)$ -/

namespace Chebyshev

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ ↦ hf b]

private lemma sum_coprime_Icc_eq_sum_units {q : ℕ} [NeZero q] (hq : 1 ≤ q) (f : ℕ → ℝ)
    (hf : ∀ a b : ℕ, (a : ZMod q) = (b : ZMod q) → f a = f b) :
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q), f a =
      ∑ u : (ZMod q)ˣ, f (u : ZMod q).val := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hfilt : (Finset.Icc 1 1).filter (fun a ↦ Nat.Coprime a 1) = {1} := by decide
    have hu : (Finset.univ : Finset (ZMod 1)ˣ) = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun u _ ↦ Subsingleton.elim u 1⟩
    rw [hfilt, hu, Finset.sum_singleton, Finset.sum_singleton]
    exact hf 1 ((1 : (ZMod 1)ˣ) : ZMod 1).val (Subsingleton.elim _ _)
  · have hlt {a : ℕ} (ha : a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q)) : a < q :=
      lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
        fun h ↦ hq2.ne' <| (Nat.coprime_self q).mp (h ▸ (Finset.mem_filter.mp ha).2)
    refine Finset.sum_bij (fun a ha ↦ IsUnit.unit ((ZMod.isUnit_iff_coprime a q).mpr
        (Finset.mem_filter.mp ha).2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [← ZMod.val_natCast_of_lt (hlt ha₁), ← ZMod.val_natCast_of_lt (hlt ha₂),
        show (a₁ : ZMod q) = (a₂ : ZMod q) by simpa using congrArg Units.val heq]
    · intro u _
      have hcop : Nat.Coprime (u : ZMod q).val q :=
        (ZMod.isUnit_iff_coprime _ q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      refine ⟨(u : ZMod q).val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hcop; omega,
          (ZMod.val_lt _).le⟩, hcop⟩, by ext; simp⟩
    · intro a ha; simp [IsUnit.unit_spec, ZMod.val_natCast_of_lt (hlt ha)]

private lemma sum_units_dirichletChar_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ u : (ZMod q)ˣ, χ (u : ZMod q)) = if χ.conductor = 1 then (q.totient : ℂ) else 0 := by
  split_ifs with h1
  · have hχ1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
    subst hχ1; simp [MulChar.one_apply, Units.isUnit, ZMod.card_units_eq_totient]
  · obtain ⟨u₀, hu₀⟩ : ∃ u₀ : (ZMod q)ˣ, χ (u₀ : ZMod q) ≠ 1 := by
      by_contra h_all; push Not at h_all
      exact h1 <| DirichletCharacter.eq_one_iff_conductor_eq_one.mp
        (MulChar.ext fun x ↦ by simpa using h_all x)
    refine eq_zero_of_mul_eq_self_left hu₀ ?_
    rw [Finset.mul_sum]
    simp_rw [show ∀ u : (ZMod q)ˣ, χ (u₀ : ZMod q) * χ (u : ZMod q) =
      χ ((u₀ * u : (ZMod q)ˣ) : ZMod q) from fun u ↦ by rw [Units.val_mul, map_mul]]
    exact Fintype.sum_bijective (fun u ↦ u₀ * u) (Group.mulLeft_bijective u₀) _ _ fun _ ↦ rfl

/-- Exact character-orthogonality Parseval identity on coprime residue classes modulo $q \ge 1$:
$\sum_{\substack{a = 1 \\ \gcd(a, q) = 1}}^q \bigl(\psi(x; q, a) - x / \varphi(q)\bigr)^2 =
\varphi(q)^{-1}
\bigl(|\psi(x, \chi_0) - x|^2 + \sum_{\chi \neq \chi_0} |\psi(x, \chi)|^2\bigr)$. -/
theorem psiIntMod_parseval_units (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        (psiIntMod x q a - x / (q.totient : ℝ)) ^ 2 =
      (q.totient : ℝ)⁻¹ *
        (‖psiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ^ 2 +
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ ↦ χ.conductor ≠ 1),
            ‖psiTwist χ x‖ ^ 2) := by
  classical
  have : NeZero q := ⟨by omega⟩
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [sum_coprime_Icc_eq_sum_units hq (fun a ↦ (psiIntMod x q a - x / (q.totient : ℝ)) ^ 2)
    (fun a b hab ↦ by simp only [psiIntMod_eq_psiMod, Int.cast_natCast, hab])]
  let c : DirichletCharacter ℂ q → ℂ :=
    fun χ ↦ psiTwist χ x - if χ.conductor = 1 then (x : ℂ) else 0
  have hu_eq (u : (ZMod q)ˣ) : (psiIntMod x q (u : ZMod q).val - x / (q.totient : ℝ)) ^ 2 =
      (q.totient : ℝ)⁻¹ ^ 2 *
        ‖∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * c χ‖ ^ 2 := by
    have hdiff : ((psiIntMod x q (u : ZMod q).val - x / (q.totient : ℝ) : ℝ) : ℂ) =
        (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * c χ := by
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, psiIntMod_eq_psiMod,
        Int.cast_natCast, ZMod.natCast_zmod_val,
        psiMod_eq_inv_totient_mul_sum_psiTwist u.isUnit x]
      have h1 : (∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) *
          (if χ.conductor = 1 then (x : ℂ) else 0)) = (x : ℂ) := by
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
        · simp [MulChar.one_apply u.isUnit, DirichletCharacter.conductor_one]
        · intro χ _ hne; simp [mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hne]
        · intro hmem; simp at hmem
      simp_rw [c, mul_sub, Finset.sum_sub_distrib, h1, mul_sub]
      have hqt0 : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
      congr 1; field_simp [hqt0]
    have hnorm := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) hdiff
    rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, mul_pow, norm_inv,
      Complex.norm_natCast] at hnorm
  simp_rw [hu_eq, ← Finset.mul_sum]
  have hunit_norm (χ : DirichletCharacter ℂ q) {y : ZMod q} (hy : IsUnit y) : ‖χ y‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod q)ˣ) (by
      rw [← map_pow, ← hy.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
        Units.val_one, map_one]) Fintype.card_ne_zero
  have hstar_eq_inv (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
      star (χ (u : ZMod q)) = χ⁻¹ (u : ZMod q) := by
    have hne : χ (u : ZMod q) ≠ 0 :=
      fun h0 ↦ zero_ne_one <| by have h := hunit_norm χ u.isUnit; rwa [h0, norm_zero] at h
    exact mul_right_cancel₀ hne <| by
      rw [Complex.star_def, Complex.conj_mul', hunit_norm χ u.isUnit,
        ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]; norm_num
  have hparsevalC : (∑ u : (ZMod q)ˣ,
        ((‖∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * c χ‖ ^ 2 : ℝ) : ℂ)) =
      (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, ((‖c χ‖ ^ 2 : ℝ) : ℂ) := by
    have hexp (u : (ZMod q)ˣ) :
        ((‖∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * c χ‖ ^ 2 : ℝ) : ℂ) =
          ∑ χ₁ : DirichletCharacter ℂ q, ∑ χ₂ : DirichletCharacter ℂ q,
            (c χ₁ * star (c χ₂)) * ((χ₁⁻¹ * χ₂) (u : ZMod q)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ₁ _ ↦ Finset.sum_congr rfl fun χ₂ _ ↦ ?_
      rw [star_mul, star_star, hstar_eq_inv, MulChar.mul_apply]; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hswap : (∑ χ₁ : DirichletCharacter ℂ q, ∑ u : (ZMod q)ˣ, ∑ χ₂ : DirichletCharacter ℂ q,
          (c χ₁ * star (c χ₂)) * (χ₁⁻¹ * χ₂) (u : ZMod q)) =
        ∑ χ₁ : DirichletCharacter ℂ q, ∑ χ₂ : DirichletCharacter ℂ q,
          (c χ₁ * star (c χ₂)) * (if (χ₁⁻¹ * χ₂).conductor = 1 then (q.totient : ℂ) else 0) :=
      Finset.sum_congr rfl fun χ₁ _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun χ₂ _ ↦ by rw [← Finset.mul_sum, sum_units_dirichletChar_eq]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
    have h_eq_iff (χ₂ : DirichletCharacter ℂ q) : (χ₁⁻¹ * χ₂).conductor = 1 ↔ χ₂ = χ₁ :=
      DirichletCharacter.eq_one_iff_conductor_eq_one.symm.trans
        ⟨fun h ↦ by calc χ₂ = χ₁ * (χ₁⁻¹ * χ₂) := by group
          _ = χ₁ := by rw [h, mul_one], fun h ↦ h ▸ inv_mul_cancel χ₁⟩
    simp_rw [h_eq_iff]
    rw [Finset.sum_eq_single χ₁ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ by simp at h)]
    simp [Complex.mul_conj', mul_comm]
  have hparsevalR :
      (∑ u : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * c χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2 := by exact_mod_cast hparsevalC
  have hsplit : (∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2) =
      ‖psiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ^ 2 +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
          ‖psiTwist χ x‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
    have h1 : ‖c 1‖ ^ 2 = ‖psiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ^ 2 := by
      simp [c, DirichletCharacter.conductor_one]
    have hrest : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖c χ‖ ^ 2) =
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
          ‖psiTwist χ x‖ ^ 2 := by
      rw [show Finset.univ.erase (1 : DirichletCharacter ℂ q) =
          (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1) by
        ext χ; simp [DirichletCharacter.eq_one_iff_conductor_eq_one]]
      exact Finset.sum_congr rfl fun χ hχ ↦ by simp [c, (Finset.mem_filter.mp hχ).2]
    rw [h1, hrest]
  rw [hparsevalR, hsplit]; field_simp [htot_pos.ne']

private lemma norm_psiTwist_one_sub_psi_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 2 ≤ x)
    (hqx : (q : ℝ) ≤ x) :
    ‖psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)‖ ≤ 2 * (Real.log x) ^ 2 := by
  rcases eq_or_lt_of_le hq with rfl | _
  · rw [psiTwist_modOne, sub_self, norm_zero]; positivity
  let N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have heq : psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ) =
      - ∑ n ∈ (Finset.Ioc 0 N).filter (fun n ↦ ¬ n.Coprime q),
          (ArithmeticFunction.vonMangoldt n : ℂ) := by
    rw [psiTwist_def, Chebyshev.psi, Complex.ofReal_sum, Finset.sum_filter,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : n.Coprime q
    · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
    · simp [hcop, MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
  rw [heq, norm_neg, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
  have hsub : (Finset.Ioc 0 N).filter
        (fun n ↦ ¬ n.Coprime q ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
      q.primeFactors.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop, hΛ⟩
    obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ :=
      (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hp_dvd : p ∣ q :=
      by_contra fun hnd ↦ hncop ((hp_pr.coprime_iff_not_dvd.mpr hnd).pow_left k)
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hnI).1,
        (Finset.mem_Ioc.mp hnI).2⟩, dvd_pow_self p hk_pos.ne'⟩⟩
  have hcard_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
    have hpow : 2 ^ q.primeFactors.card ≤ q := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod
            (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ q.primeFactors.card : ℕ))
      (Nat.cast_le.mpr hpow)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9]
  have hlogN_le : Real.log N ≤ Real.log x :=
    Real.log_le_log (Nat.cast_pos.mpr hN1) (Nat.floor_le (by linarith))
  have hlogq_le : Real.log q ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hq) hqx
  calc ∑ n ∈ (Finset.Ioc 0 N).filter (fun n ↦ ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ (Finset.Ioc 0 N).filter
          (fun n ↦ ¬ n.Coprime q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0 <;> simp [hΛ]
    _ ≤ ∑ n ∈ q.primeFactors.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)),
          ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ p ∈ q.primeFactors, ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n),
          ArithmeticFunction.vonMangoldt n :=
        sum_biUnion_le_sum _ _ _ fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N := Finset.sum_le_sum fun p hp ↦
        sum_Icc_vonMangoldt_dvd_prime_le_log (Nat.prime_of_mem_primeFactors hp) N
    _ ≤ (2 * Real.log q) * Real.log x := by
        simpa using mul_le_mul hcard_le hlogN_le (Real.log_natCast_nonneg N) (by positivity)
    _ ≤ 2 * (Real.log x) ^ 2 := by rw [sq]; nlinarith [Real.log_nonneg (by linarith : 1 ≤ x)]

private lemma sum_inv_totient_mul_prim_sq_le (x Q : ℝ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
          ‖psiTwist χ.primitiveCharacter x‖ ^ 2 ≤
      ∑ d ∈ Finset.Icc 2 ⌊Q⌋₊,
        (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ *
          ∑ φ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, ‖psiTwist φ x‖ ^ 2 := by
  classical
  let S (d : ℕ) : ℝ :=
    ∑ φ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
      ‖psiTwist φ x‖ ^ 2
  have hS_nn (d : ℕ) : 0 ≤ S d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpt (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊Q⌋₊) :
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
          ‖psiTwist χ.primitiveCharacter x‖ ^ 2) ≤ ∑ d ∈ q.divisors.filter (2 ≤ ·), S d := by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hnq : NeZero q := ⟨by omega⟩
    let fib (d : ℕ) : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (·.conductor = d)
    have hcov : (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1) ⊆
        (q.divisors.filter (2 ≤ ·)).biUnion fib := fun χ hχ ↦ by
      have := χ.conductor_ne_zero; have := (Finset.mem_filter.mp hχ).2
      exact Finset.mem_biUnion.mpr ⟨χ.conductor,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hdisj : ((q.divisors.filter (2 ≤ ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint fib :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun χ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ sq_nonneg _).trans ?_
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_mem := Finset.mem_filter.mp hd
    have hnd : NeZero d := ⟨by have := hd_mem.2; omega⟩
    let lift (χ : DirichletCharacter ℂ q) (h : χ.conductor = d) : DirichletCharacter ℂ d :=
      DirichletCharacter.changeLevel (dvd_of_eq h) χ.primitiveCharacter
    let g (χ : DirichletCharacter ℂ q) : DirichletCharacter ℂ d :=
      if h : χ.conductor = d then lift χ h else 1
    have hg_inj : Set.InjOn g (fib d) := fun χ₁ h₁ χ₂ h₂ heq ↦ by
      have h1c := (Finset.mem_filter.mp h₁).2; have h2c := (Finset.mem_filter.mp h₂).2
      dsimp [g] at heq; simp only [h1c, h2c, ↓reduceDIte] at heq
      have h_app :=
        congr_arg (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors hd_mem.1)) heq
      dsimp only [lift] at h_app
      rwa [← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans,
        DirichletCharacter.changeLevel_primitiveCharacter,
        DirichletCharacter.changeLevel_primitiveCharacter] at h_app
    have hg_sub : (fib d).image g ⊆ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive := fun _ hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨χ, hχ, rfl⟩
      have hc := (Finset.mem_filter.mp hχ).2
      dsimp [g]; simp only [hc, ↓reduceDIte]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_changeLevel]
      exact ((DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive).trans hc
    have hpsi_eq (χ : DirichletCharacter ℂ q) (hc : χ.conductor = d) :
        psiTwist (lift χ hc) x = psiTwist χ.primitiveCharacter x := by
      have hnc : NeZero χ.conductor := ⟨by omega⟩
      rw [psiTwist_def, psiTwist_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
      by_cases hcop : IsCoprime (n : ℤ) (d : ℤ)
      · rw [← Int.cast_natCast n,
          DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_of_eq hc) hcop, Int.cast_natCast]
      · have hcop' : ¬ IsCoprime (n : ℤ) (χ.conductor : ℤ) := by rwa [hc]
        rw [← Int.cast_natCast n,
          (DirichletCharacter.apply_eq_zero_iff (lift χ hc) (n : ℤ)).mpr hcop,
          ← Int.cast_natCast n,
          (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (n : ℤ)).mpr hcop']
    calc ∑ χ ∈ fib d, ‖psiTwist χ.primitiveCharacter x‖ ^ 2
        = ∑ χ ∈ fib d, ‖psiTwist (g χ) x‖ ^ 2 := Finset.sum_congr rfl fun χ hχ ↦ by
          have hc := (Finset.mem_filter.mp hχ).2
          dsimp [g]; simp only [hc, ↓reduceDIte, hpsi_eq χ hc]
      _ = ∑ χ ∈ (fib d).image g, ‖psiTwist χ x‖ ^ 2 :=
          (Finset.sum_image (f := fun χ' ↦ ‖psiTwist χ' x‖ ^ 2)
            fun χ₁ h₁ χ₂ h₂ h ↦ hg_inj h₁ h₂ h).symm
      _ ≤ S d := Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun _ _ _ ↦ sq_nonneg _
  let F : ℕ → ℕ → ℝ := fun d k ↦ if 2 ≤ d then ((d * k).totient : ℝ)⁻¹ * S d else 0
  have heq : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.filter (2 ≤ ·), S d) =
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ d ∈ q.divisors, F d (q / d) :=
    Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      dsimp [F]; split_ifs
      · rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      · simp
  refine ((Finset.sum_le_sum fun q hq ↦
    mul_le_mul_of_nonneg_left (hpt q hq) (by positivity)).trans_eq heq).trans ?_
  rw [Nat.sum_Icc_sum_divisors ⌊Q⌋₊ F]
  have hQfl : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hQ)
  have hsplit : Finset.Icc 1 ⌊Q⌋₊ = insert 1 (Finset.Icc 2 ⌊Q⌋₊) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp),
    Finset.sum_eq_zero (s := Finset.Icc 1 (⌊Q⌋₊ / 1)) fun k _ ↦ by simp [F], zero_add]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  calc ∑ k ∈ Finset.Icc 1 (⌊Q⌋₊ / d), F d k
      ≤ ∑ k ∈ Finset.Icc 1 (⌊Q⌋₊ / d), (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ * S d :=
        Finset.sum_le_sum fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          dsimp [F]; rw [ite_eq_left hd2]
          have hpos : 0 < ((d.totient * k.totient : ℕ) : ℝ) := Nat.cast_pos.mpr
            (Nat.mul_pos (Nat.totient_pos.mpr (by omega)) (Nat.totient_pos.mpr hk1))
          have hinv : ((d * k).totient : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ := by
            rw [← mul_inv, ← Nat.cast_mul]
            exact inv_anti₀ hpos (Nat.cast_le.mpr (Nat.totient_super_multiplicative d k))
          exact mul_le_mul_of_nonneg_right hinv (hS_nn d)
    _ = (∑ k ∈ Finset.Icc 1 (⌊Q⌋₊ / d), (k.totient : ℝ)⁻¹) * (d.totient : ℝ)⁻¹ * S d := by
        rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.sum_Icc_inv_totient_le (⌊Q⌋₊ / d)) (by positivity)) (hS_nn d)

private lemma sum_Ioc_vonMangoldt_sq_le_pnt :
    ∃ C_pnt > (0 : ℝ), ∀ x : ℝ, 3 ≤ x →
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) ^ 2 ≤
        (1 + C_pnt) * x * Real.log x := by
  obtain ⟨C_pnt, hC_pnt, hPNT⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 1
  refine ⟨C_pnt, hC_pnt, fun x hx ↦ ?_⟩
  have hlogx1 := one_le_log_of_three_le hx
  have hpsi_le : Chebyshev.psi x ≤ (1 + C_pnt) * x := by
    have h1 := hPNT x hx; rw [Real.rpow_one] at h1
    linarith [(abs_le.mp (h1.trans (div_le_self (by positivity) hlogx1))).2]
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) ^ 2
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log x * ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum fun n hn ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1)
              ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith)))))
            ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log x * Chebyshev.psi x := by rw [← Finset.mul_sum, Chebyshev.psi]
    _ ≤ Real.log x * ((1 + C_pnt) * x) := mul_le_mul_of_nonneg_left hpsi_le (by linarith)
    _ = (1 + C_pnt) * x * Real.log x := by ring

private lemma dyadic_inv_pow_sum_le (n : ℕ) :
    ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
  have heq : ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j)⁻¹ = 2 - 2 * ((2 : ℝ) ^ n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]; linarith [show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ n)⁻¹ by positivity]

private lemma dyadic_weighted_sum_le (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 2) / (2 : ℝ) ^ j ≤ 6 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have heq : ∀ m : ℕ, 1 ≤ m →
      ∑ j ∈ Finset.range m, ((j : ℝ) + 2) / (2 : ℝ) ^ j =
        6 - ((m : ℝ) + 3) / (2 : ℝ) ^ (m - 1) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_range_succ, ih]
      rcases m with _ | m; · omega
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring
  rw [heq n hn]; linarith [show (0 : ℝ) ≤ ((n : ℝ) + 3) / (2 : ℝ) ^ (n - 1) by positivity]

private lemma bdh_principal_and_defect_le (A : ℝ) (hA : 0 < A) :
    ∃ C_pd > (0 : ℝ), ∀ x Q : ℝ, 3 ≤ x → 1 ≤ Q → Q ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
        ‖psiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ^ 2) +
      2 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
          ‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ ^ 2) ≤
      C_pd * (Q * x * Real.log x + x ^ 2 * (Real.log x) ^ (-A)) := by
  classical
  obtain ⟨C_pnt, _, hPNT⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error (A / 2 + 2)
  obtain ⟨C_sm5, _, hsm5⟩ := exists_rpow_log_le_mul_rpow (A + 5) 2 (by positivity) (by norm_num)
  obtain ⟨C_sm3, _, hsm3⟩ := exists_rpow_log_le_mul_rpow 3 1 (by norm_num) (by norm_num)
  refine ⟨192 * C_sm5 + 48 * C_pnt ^ 2 + 16 * C_sm3 + 1, by positivity, fun x Q hx hQ1 hQx ↦ ?_⟩
  have hlogx1 := one_le_log_of_three_le hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hQfl : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hQ1)
  have htot_sum : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) ≤ 24 * Real.log x := by
    have := Real.log_le_log (Nat.cast_pos.mpr hQfl) ((Nat.floor_le (by linarith)).trans hQx)
    linarith [Nat.sum_Icc_inv_totient_le ⌊Q⌋₊]
  have hlog5 : (Real.log x) ^ 5 ≤ C_sm5 * x ^ 2 * (Real.log x) ^ (-A) := by
    rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
    calc (Real.log x) ^ 5 * (Real.log x) ^ A = (Real.log x) ^ (A + 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hlogx_pos]; congr 1; ring
      _ ≤ C_sm5 * x ^ 2 := by simpa [Real.rpow_two] using hsm5 x hx
  have hprinc : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
        ‖psiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ^ 2) ≤
      (192 * C_sm5 + 48 * C_pnt ^ 2) * (x ^ 2 * (Real.log x) ^ (-A)) := by
    have hpnt_sq : |Chebyshev.psi x - x| ^ 2 ≤ C_pnt ^ 2 * x ^ 2 / (Real.log x) ^ (A + 4) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hPNT x hx) 2
      have heq : (C_pnt * x / (Real.log x) ^ (A / 2 + 2)) ^ 2 =
          C_pnt ^ 2 * x ^ 2 / (Real.log x) ^ (A + 4) := by
        rw [div_pow, mul_pow, sq ((Real.log x) ^ (A / 2 + 2)), ← Real.rpow_add hlogx_pos]
        congr 2; ring
      rwa [heq] at h1
    have hpt (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊Q⌋₊) :
        ‖psiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ^ 2 ≤
          8 * (Real.log x) ^ 4 + 2 * (C_pnt ^ 2 * x ^ 2 / (Real.log x) ^ (A + 4)) := by
      have h1 := norm_psiTwist_one_sub_psi_le (Finset.mem_Icc.mp hq).1 (by linarith)
        (((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans
          (Nat.floor_le (by linarith))).trans hQx)
      have h2 : ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ = |Chebyshev.psi x - x| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htri : ‖psiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ≤
          2 * (Real.log x) ^ 2 + |Chebyshev.psi x - x| := by
        calc ‖psiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖
            = ‖(psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)) +
                ((Chebyshev.psi x : ℂ) - (x : ℂ))‖ := by ring_nf
          _ ≤ _ := (norm_add_le _ _).trans (by linarith [h1, h2])
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (2 * (Real.log x) ^ 2 - |Chebyshev.psi x - x|)]
    have hdiv_rpow : Real.log x / (Real.log x) ^ (A + 4) ≤ (Real.log x) ^ (-A) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith : A + 1 ≤ A + 4)
      have h2 : (Real.log x) ^ (-A) = Real.log x / (Real.log x) ^ (A + 1) := by
        rw [Real.rpow_add hlogx_pos, Real.rpow_one, Real.rpow_neg hlogx_pos.le]
        field_simp [hlogx_pos.ne']
      rw [h2]; exact div_le_div_of_nonneg_left hlogx_pos.le (Real.rpow_pos_of_pos hlogx_pos _) h1
    calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ * ‖psiTwist 1 x - (x : ℂ)‖ ^ 2
        ≤ (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) *
            (8 * (Real.log x) ^ 4 + 2 * (C_pnt ^ 2 * x ^ 2 / (Real.log x) ^ (A + 4))) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun q hq ↦ by gcongr; exact hpt q hq
      _ ≤ (24 * Real.log x) *
            (8 * (Real.log x) ^ 4 + 2 * (C_pnt ^ 2 * x ^ 2 / (Real.log x) ^ (A + 4))) := by gcongr
      _ = 192 * (Real.log x) ^ 5 +
            48 * C_pnt ^ 2 * x ^ 2 * (Real.log x / (Real.log x) ^ (A + 4)) := by ring
      _ ≤ 192 * (C_sm5 * x ^ 2 * (Real.log x) ^ (-A)) +
            48 * C_pnt ^ 2 * x ^ 2 * (Real.log x) ^ (-A) := by gcongr
      _ = (192 * C_sm5 + 48 * C_pnt ^ 2) * (x ^ 2 * (Real.log x) ^ (-A)) := by ring
  have hdefect : 2 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
          ‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ ^ 2) ≤
      16 * C_sm3 * (Q * x * Real.log x) := by
    have hpt (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊Q⌋₊) :
        (q.totient : ℝ)⁻¹ *
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ ↦ χ.conductor ≠ 1),
            ‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ ^ 2) ≤ 4 * (Real.log x) ^ 4 := by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hnq : NeZero q := ⟨by omega⟩
      have hlogq : Real.log q ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hq1)
        (((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans
          (Nat.floor_le (by linarith))).trans hQx)
      have hcard : ((Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q ↦ χ.conductor ≠ 1)).card : ℝ) ≤ q.totient := by
        have h1 := Finset.card_le_univ
          (Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.conductor ≠ 1))
        rw [Fintype.card_eq_nat_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h1
        exact_mod_cast h1
      have hnorm_le (χ : DirichletCharacter ℂ q) :
          ‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ ^ 2 ≤ 4 * (Real.log x) ^ 4 := by
        have h1 : ‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ ≤ 2 * (Real.log x) ^ 2 :=
          (norm_psiTwist_sub_primitiveCharacter_le χ (by linarith)).trans
            (by rw [sq]; nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hq1)])
        linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
          show (2 * (Real.log x) ^ 2) ^ 2 = 4 * (Real.log x) ^ 4 by ring]
      calc (q.totient : ℝ)⁻¹ * ∑ χ ∈ _, ‖_‖ ^ 2
          ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * (4 * (Real.log x) ^ 4)) := by
            gcongr
            exact (Finset.sum_le_sum fun χ _ ↦ hnorm_le χ).trans
              (by rw [Finset.sum_const, nsmul_eq_mul]; gcongr)
        _ = 4 * (Real.log x) ^ 4 := by
            have hqne : (q.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)).ne'
            rw [← mul_assoc, inv_mul_cancel₀ hqne, one_mul]
    have hlog3 : (Real.log x) ^ 3 ≤ C_sm3 * x := by simpa using hsm3 x hx
    calc 2 * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ * _
        ≤ 2 * ∑ _q ∈ Finset.Icc 1 ⌊Q⌋₊, 4 * (Real.log x) ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
      _ = 8 * (⌊Q⌋₊ : ℝ) * ((Real.log x) ^ 3 * Real.log x) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 8 * Q * (C_sm3 * x * Real.log x) := by gcongr; exact Nat.floor_le (by linarith)
      _ ≤ 16 * C_sm3 * (Q * x * Real.log x) := by
          have : 0 ≤ C_sm3 * (Q * x * Real.log x) := by positivity
          linarith
  have htQ : 0 ≤ Q * x * Real.log x := by positivity
  have htX : 0 ≤ x ^ 2 * (Real.log x) ^ (-A) := by positivity
  exact (add_le_add hprinc hdefect).trans (by
    nlinarith [mul_nonneg (show 0 ≤ 192 * C_sm5 + 48 * C_pnt ^ 2 by positivity) htQ,
      mul_nonneg (show 0 ≤ 16 * C_sm3 by positivity) htX])

private lemma bdh_large_conductor_sum_le (A C_l2 : ℝ) (_ : 0 < C_l2)
    (hL2 : ∀ x : ℝ, 3 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) ^ 2 ≤
      (1 + C_l2) * x * Real.log x) :
    ∀ x Q : ℝ, 3 ≤ x → 1 ≤ Q → Q ≤ x →
      2 * (∑ d ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ (Real.log x) ^ (A + 4) < (d : ℝ)),
          (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ *
            ∑ φ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ‖psiTwist φ x‖ ^ 2) ≤
        2 * (96 * (1 + C_l2) + 288 * (1 + C_l2)) *
          (Q * x * Real.log x + x ^ 2 * (Real.log x) ^ (-A)) := by
  intro x Q hx hQ1 hQx
  let R₀ : ℝ := (Real.log x) ^ (A + 4)
  have hx_pos : 0 < x := by linarith
  have hlogx1 := one_le_log_of_three_le hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos hlogx_pos _
  have hQfl : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hQ1)
  let S (d : ℕ) : ℝ :=
    ∑ φ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
      ‖psiTwist φ x‖ ^ 2
  let L_top : ℕ := Nat.log 2 ⌊Q⌋₊
  let dyadSet := (Finset.range (L_top + 1)).filter (fun k : ℕ ↦ R₀ / 2 < ((2 : ℝ) ^ k))
  let blk (k : ℕ) : Finset ℕ :=
    (Finset.Ioc (2 ^ k) (min ⌊Q⌋₊ (2 ^ (k + 1)))).filter (fun d : ℕ ↦ R₀ < (d : ℝ))
  have hcov_lg : (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ R₀ < (d : ℝ)) ⊆
      dyadSet.biUnion blk := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hI, hdR⟩; rcases Finset.mem_Icc.mp hI with ⟨hd2, hdQ⟩
    let k : ℕ := Nat.log 2 (d - 1)
    have hk_lo : 2 ^ k ≤ d - 1 := Nat.pow_log_le_self 2 (by omega)
    have hk_hi : d - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d - 1)
    have hk_top : k ≤ L_top := Nat.log_mono_right (by omega)
    have hk_R₀ : R₀ / 2 < ((2 : ℝ) ^ k) := by
      have hpow : (d : ℝ) ≤ (2 ^ (k + 1) : ℕ) := by exact_mod_cast (by omega : d ≤ 2 ^ (k + 1))
      push_cast at hpow; linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_R₀⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_min hdQ (by omega)⟩, hdR⟩⟩
  have hblk_bd (k : ℕ) (hk : k ∈ dyadSet) :
      ∑ d ∈ blk k, (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d ≤
        12 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * ((2 : ℝ) ^ k)⁻¹ *
          ((x + 4 * ((2 : ℝ) ^ k) ^ 2) * ((1 + C_l2) * x * Real.log x)) := by
    have hk_le_L : k ≤ L_top :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have h2k_le_Qfl : 2 ^ k ≤ ⌊Q⌋₊ :=
      (Nat.pow_le_pow_right (by decide) hk_le_L).trans (Nat.pow_log_le_self 2 (by omega))
    let R_k : ℕ := min ⌊Q⌋₊ (2 ^ (k + 1))
    have hR_k1 : 1 ≤ R_k := le_min hQfl (Nat.one_le_pow _ _ (by decide))
    have hNfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hlhs_ls : (∑ d ∈ blk k, (d.totient : ℝ)⁻¹ * S d) ≤
        ((2 : ℝ) ^ k)⁻¹ * (∑ d ∈ Finset.Icc 1 R_k, ((d : ℝ) / d.totient) * S d) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun d hd ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd ↦ Finset.mem_Icc.mpr ⟨(Nat.one_le_pow _ _ (by decide)).trans
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1.le,
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).2⟩) fun _ _ _ ↦ by positivity)
      have h2k_lt_d : ((2 : ℝ) ^ k) < (d : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
      have hd_pos : (0 : ℝ) < d := lt_of_le_of_lt (by positivity) h2k_lt_d
      calc (d.totient : ℝ)⁻¹ * S d = (d : ℝ)⁻¹ * (((d : ℝ) / d.totient) * S d) := by
            field_simp [hd_pos.ne']
        _ ≤ ((2 : ℝ) ^ k)⁻¹ * (((d : ℝ) / d.totient) * S d) := by gcongr
    have hS_mls : (∑ d ∈ Finset.Icc 1 R_k, ((d : ℝ) / d.totient) * S d) ≤
        (x + 4 * ((2 : ℝ) ^ k) ^ 2) * ((1 + C_l2) * x * Real.log x) := by
      have hmls := LargeSieve.montgomery_vaughan_multiplicative_large_sieve hR_k1
        (fun n : ℤ ↦ (ArithmeticFunction.vonMangoldt n.toNat : ℂ)) ((0 : ℕ) : ℤ) hNfl1
      have hsum_psi (d : ℕ) (χ : DirichletCharacter ℂ d) :
          (∑ n ∈ Finset.Ioc ((0 : ℕ) : ℤ) (((0 : ℕ) : ℤ) + (⌊x⌋₊ : ℕ)),
            (ArithmeticFunction.vonMangoldt n.toNat : ℂ) * χ n) = psiTwist χ x := by
        rw [sum_Ioc_int_eq_nat 0 ⌊x⌋₊ (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
          (fun n ↦ (ArithmeticFunction.vonMangoldt n.toNat : ℂ) * χ n)
          fun n _ ↦ by rw [Int.toNat_natCast, Int.cast_natCast], zero_add, psiTwist_def]
      have hsum_c :
          (∑ n ∈ Finset.Ioc ((0 : ℕ) : ℤ) (((0 : ℕ) : ℤ) + (⌊x⌋₊ : ℕ)),
            ‖(ArithmeticFunction.vonMangoldt n.toNat : ℂ)‖ ^ 2) =
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
        have h := sum_Ioc_int_eq_nat 0 ⌊x⌋₊ (fun n ↦ (ArithmeticFunction.vonMangoldt n) ^ 2)
          (fun n ↦ ‖(ArithmeticFunction.vonMangoldt n.toNat : ℂ)‖ ^ 2)
          fun n _ ↦ by rw [Int.toNat_natCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rwa [zero_add] at h
      have hR_le : (R_k : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
        have h1 : (R_k : ℝ) ≤ (2 ^ (k + 1) : ℕ) := Nat.cast_le.mpr (min_le_right _ _)
        push_cast at h1; linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
      have hsq : (R_k : ℝ) ^ 2 ≤ 4 * ((2 : ℝ) ^ k) ^ 2 := by
        linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2,
          show (2 * (2 : ℝ) ^ k) ^ 2 = 4 * ((2 : ℝ) ^ k) ^ 2 by ring]
      rw [hsum_c] at hmls
      have hmls' : (∑ d ∈ Finset.Icc 1 R_k, ((d : ℝ) / d.totient) * S d) ≤
          ((⌊x⌋₊ : ℝ) - 1 + (R_k : ℝ) ^ 2) *
            ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
        refine (Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun χ _ ↦ by rw [hsum_psi d χ]) (by positivity)).trans hmls
      exact hmls'.trans (mul_le_mul (by linarith [Nat.floor_le hx_pos.le]) (hL2 x hx)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have hq2k : 1 ≤ Q / (2 : ℝ) ^ k := (one_le_div (by positivity)).mpr <|
      (by exact_mod_cast h2k_le_Qfl : (2 : ℝ) ^ k ≤ ⌊Q⌋₊).trans (Nat.floor_le (by linarith))
    have hlog_nn : 0 ≤ Real.log (Q / (2 : ℝ) ^ k) := Real.log_nonneg hq2k
    have hlog_fac (d : ℕ) (hd : d ∈ blk k) :
        12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1) ≤ 12 * (Real.log (Q / (2 : ℝ) ^ k) + 1) := by
      have hdI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1
      rcases Nat.eq_zero_or_pos (⌊Q⌋₊ / d) with h0 | hpos
      · simp only [h0, Nat.cast_zero, Real.log_zero, zero_add]; linarith
      · have hdiv_le : ((⌊Q⌋₊ / d : ℕ) : ℝ) ≤ Q / (2 : ℝ) ^ k :=
          Nat.cast_div_le.trans (div_le_div₀ (by linarith) (Nat.floor_le (by linarith))
            (by positivity) (by exact_mod_cast hdI.1.le))
        linarith [Real.log_le_log (Nat.cast_pos.mpr hpos) hdiv_le]
    calc ∑ d ∈ blk k, (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d
        ≤ (12 * (Real.log (Q / (2 : ℝ) ^ k) + 1)) * ∑ d ∈ blk k, (d.totient : ℝ)⁻¹ * S d := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun d hd ↦ by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hlog_fac d hd) (by positivity)
      _ ≤ (12 * (Real.log (Q / (2 : ℝ) ^ k) + 1)) * (((2 : ℝ) ^ k)⁻¹ *
            ((x + 4 * ((2 : ℝ) ^ k) ^ 2) * ((1 + C_l2) * x * Real.log x))) := by
          gcongr; exact hlhs_ls.trans (by gcongr)
      _ = _ := by ring
  have hsplit_dyad :
      (∑ k ∈ dyadSet, 12 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * ((2 : ℝ) ^ k)⁻¹ *
          ((x + 4 * ((2 : ℝ) ^ k) ^ 2) * ((1 + C_l2) * x * Real.log x))) =
        (∑ k ∈ dyadSet, 12 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * ((2 : ℝ) ^ k)⁻¹ *
            (x * ((1 + C_l2) * x * Real.log x))) +
        (∑ k ∈ dyadSet, 48 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * (2 : ℝ) ^ k *
            ((1 + C_l2) * x * Real.log x)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]; ring
  have hdyad1 :
      (∑ k ∈ dyadSet, 12 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * ((2 : ℝ) ^ k)⁻¹ *
          (x * ((1 + C_l2) * x * Real.log x))) ≤
        96 * (1 + C_l2) * (x ^ 2 * (Real.log x) ^ (-A)) := by
    let k₀ : ℕ := if R₀ / 2 < 1 then 0 else Nat.log 2 ⌊R₀ / 2⌋₊ + 1
    have hk₀_ge : R₀ / 2 ≤ (2 : ℝ) ^ k₀ := by
      dsimp [k₀]; split_ifs with hlt
      · simpa using hlt.le
      · have h3 : (⌊R₀ / 2⌋₊ : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊R₀ / 2⌋₊ + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊R₀ / 2⌋₊
        push_cast at h3; linarith [Nat.lt_floor_add_one (R₀ / 2)]
    have hk_ge_k₀ (k : ℕ) (hk : k ∈ dyadSet) : k₀ ≤ k := by
      have hkR := (Finset.mem_filter.mp hk).2
      dsimp [k₀]; split_ifs with hlt
      · exact Nat.zero_le k
      · have hge1 : 1 ≤ ⌊R₀ / 2⌋₊ :=
          Nat.le_floor (by simpa only [Nat.cast_one] using not_lt.mp hlt)
        have hlt2 : ⌊R₀ / 2⌋₊ < 2 ^ k := by
          exact_mod_cast (Nat.floor_le (by positivity)).trans_lt hkR
        by_contra hlt_k; push Not at hlt_k
        exact absurd hlt2 (not_lt.mpr ((Nat.pow_le_pow_right (by decide)
          (Nat.le_of_lt_succ hlt_k)).trans (Nat.pow_log_le_self 2 (by omega : ⌊R₀ / 2⌋₊ ≠ 0))))
    have hterm1 : (∑ k ∈ dyadSet, 12 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * ((2 : ℝ) ^ k)⁻¹ *
          (x * ((1 + C_l2) * x * Real.log x))) ≤
        (24 * Real.log x) * (x * ((1 + C_l2) * x * Real.log x)) *
          ∑ k ∈ dyadSet, ((2 : ℝ) ^ k)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hQ2k : Q / (2 : ℝ) ^ k ≤ x :=
        (div_le_self (by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hQx
      have h12 : 12 * (Real.log (Q / (2 : ℝ) ^ k) + 1) ≤ 24 * Real.log x := by
        linarith [Real.log_le_log (div_pos (by linarith) (by positivity)) hQ2k]
      calc 12 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * ((2 : ℝ) ^ k)⁻¹ *
            (x * ((1 + C_l2) * x * Real.log x))
          ≤ (24 * Real.log x) * ((2 : ℝ) ^ k)⁻¹ * (x * ((1 + C_l2) * x * Real.log x)) := by
            gcongr
        _ = _ := by ring
    have hgeom : (∑ k ∈ dyadSet, ((2 : ℝ) ^ k)⁻¹) ≤ 4 / R₀ := by
      have hsub : dyadSet ⊆ (Finset.range (L_top + 1)).image (fun j ↦ k₀ + j) := fun k hk ↦
        Finset.mem_image.mpr ⟨k - k₀, Finset.mem_range.mpr (by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have := hk_ge_k₀ k hk; omega), by have := hk_ge_k₀ k hk; omega⟩
      have hinv2 : ((2 : ℝ) ^ k₀)⁻¹ ≤ 2 / R₀ := by
        rw [inv_eq_one_div, show (2 : ℝ) / R₀ = 1 / (R₀ / 2) by ring]
        exact one_div_le_one_div_of_le (by positivity) hk₀_ge
      calc ∑ k ∈ dyadSet, ((2 : ℝ) ^ k)⁻¹
          ≤ ∑ j ∈ Finset.range (L_top + 1), ((2 : ℝ) ^ (k₀ + j))⁻¹ :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
              (Finset.sum_image fun _ _ _ _ heq ↦ by omega)
        _ = ((2 : ℝ) ^ k₀)⁻¹ * ∑ j ∈ Finset.range (L_top + 1), ((2 : ℝ) ^ j)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, mul_inv]
        _ ≤ (2 / R₀) * 2 :=
            mul_le_mul hinv2 (dyadic_inv_pow_sum_le _) (by positivity) (by positivity)
        _ = 4 / R₀ := by ring
    have hrpow_bd : (Real.log x) ^ 2 / R₀ ≤ (Real.log x) ^ (-A) := by
      dsimp [R₀]
      have h1 := Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith : A + 2 ≤ A + 4)
      have h2 : (Real.log x) ^ (-A) = (Real.log x) ^ 2 / (Real.log x) ^ (A + 2) := by
        rw [Real.rpow_add hlogx_pos, Real.rpow_two, Real.rpow_neg hlogx_pos.le]
        field_simp [hlogx_pos.ne']
      rw [h2]; exact div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hlogx_pos _) h1
    exact hterm1.trans ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans <|
      (show (24 * Real.log x) * (x * ((1 + C_l2) * x * Real.log x)) * (4 / R₀) =
          96 * (1 + C_l2) * x ^ 2 * ((Real.log x) ^ 2 / R₀) by ring).symm ▸
        (mul_le_mul_of_nonneg_left hrpow_bd (by positivity)).trans_eq (by ring))
  have hdyad2 :
      (∑ k ∈ dyadSet, 48 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * (2 : ℝ) ^ k *
          ((1 + C_l2) * x * Real.log x)) ≤
        288 * (1 + C_l2) * (Q * x * Real.log x) := by
    have hlog_sum : (∑ k ∈ dyadSet, (Real.log (Q / (2 : ℝ) ^ k) + 1) * (2 : ℝ) ^ k) ≤ 6 * Q := by
      calc ∑ k ∈ dyadSet, (Real.log (Q / (2 : ℝ) ^ k) + 1) * (2 : ℝ) ^ k
          ≤ ∑ k ∈ Finset.range (L_top + 1),
              max 0 ((Real.log (Q / (2 : ℝ) ^ k) + 1) * (2 : ℝ) ^ k) :=
            (Finset.sum_le_sum fun k _ ↦ le_max_right _ _).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ le_max_left _ _)
        _ ≤ ∑ k ∈ Finset.range (L_top + 1),
              ((((L_top - k : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (L_top - k)) * Q := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ L_top := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            let j : ℕ := L_top - k
            have h2L_le_Q : (2 : ℝ) ^ L_top ≤ Q :=
              (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊Q⌋₊ ≠ 0) :
                (2 : ℝ) ^ L_top ≤ ⌊Q⌋₊).trans (Nat.floor_le (by linarith))
            have hQ_lt_2L1 : Q < (2 : ℝ) ^ (L_top + 1) := by
              have h3 : (⌊Q⌋₊ : ℝ) + 1 ≤ ((2 ^ (L_top + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊Q⌋₊
              push_cast at h3; linarith [Nat.lt_floor_add_one Q]
            have h2k_bd : (2 : ℝ) ^ k ≤ Q / (2 : ℝ) ^ j := by
              rw [le_div_iff₀ (by positivity), ← pow_add, Nat.add_sub_of_le hk_le]; exact h2L_le_Q
            have hQ2k_bd : Q / (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (j + 1) := by
              rw [div_le_iff₀ (by positivity), ← pow_add, show j + 1 + k = L_top + 1 by omega]
              exact hQ_lt_2L1.le
            have hlog_Q2k : Real.log (Q / (2 : ℝ) ^ k) + 1 ≤ (j : ℝ) + 2 := by
              have h1 := Real.log_le_log (div_pos (by linarith) (by positivity)) hQ2k_bd
              rw [Real.log_pow] at h1; push_cast at h1
              linarith [mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
                (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)]
            have hlog_nn : 0 ≤ Real.log (Q / (2 : ℝ) ^ k) + 1 := by
              have hq1 : 1 ≤ Q / (2 : ℝ) ^ k := (one_le_div (by positivity)).mpr <|
                h2k_bd.trans (div_le_self (by linarith) (one_le_pow₀ (by norm_num)))
              linarith [Real.log_nonneg hq1]
            exact max_le (by positivity) <|
              (mul_le_mul hlog_Q2k h2k_bd (by positivity) (by positivity)).trans_eq (by ring)
        _ = (∑ j ∈ Finset.range (L_top + 1), ((j : ℝ) + 2) / (2 : ℝ) ^ j) * Q := by
            rw [← Finset.sum_mul, ← Finset.sum_range_reflect
              (fun j ↦ ((j : ℝ) + 2) / (2 : ℝ) ^ j) (L_top + 1)]
            congr 1
        _ ≤ 6 * Q := mul_le_mul_of_nonneg_right (dyadic_weighted_sum_le _) (by linarith)
    calc ∑ k ∈ dyadSet,
          48 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * (2 : ℝ) ^ k * ((1 + C_l2) * x * Real.log x)
        = 48 * ((1 + C_l2) * x * Real.log x) *
            ∑ k ∈ dyadSet, (Real.log (Q / (2 : ℝ) ^ k) + 1) * (2 : ℝ) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ 48 * ((1 + C_l2) * x * Real.log x) * (6 * Q) := by gcongr
      _ = 288 * (1 + C_l2) * (Q * x * Real.log x) := by ring
  calc 2 * ∑ d ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ R₀ < (d : ℝ)),
        (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d
      ≤ 2 * ∑ k ∈ dyadSet, ∑ d ∈ blk k,
          (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hcov_lg
          fun _ _ _ ↦ by positivity).trans
          (sum_biUnion_le_sum _ _ _ fun _ ↦ by positivity)) (by norm_num)
    _ ≤ 2 * ∑ k ∈ dyadSet, 12 * (Real.log (Q / (2 : ℝ) ^ k) + 1) * ((2 : ℝ) ^ k)⁻¹ *
          ((x + 4 * ((2 : ℝ) ^ k) ^ 2) * ((1 + C_l2) * x * Real.log x)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblk_bd) (by norm_num)
    _ ≤ 2 * (96 * (1 + C_l2) * (x ^ 2 * (Real.log x) ^ (-A)) +
          288 * (1 + C_l2) * (Q * x * Real.log x)) :=
        mul_le_mul_of_nonneg_left (hsplit_dyad ▸ add_le_add hdyad1 hdyad2) (by norm_num)
    _ ≤ 2 * (96 * (1 + C_l2) + 288 * (1 + C_l2)) *
          (Q * x * Real.log x + x ^ 2 * (Real.log x) ^ (-A)) := by
        have h1 : 0 ≤ Q * x * Real.log x := by positivity
        have h2 : 0 ≤ x ^ 2 * (Real.log x) ^ (-A) := by positivity
        nlinarith

/-- **Barban–Davenport–Halberstam theorem for $\psi(x; q, a)$**: for every $A > 0$, there exists
$C > 0$ such that for all $x \ge 3$ and $1 \le Q \le x$,
$\sum_{q \le Q} \sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}}
\bigl(\psi(x; q, a) - x / \varphi(q)\bigr)^2 \le C \bigl(Q x \log x + x^2 (\log x)^{-A}\bigr)$. -/
theorem exists_barban_davenport_halberstam_psiIntMod (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x Q : ℝ, 3 ≤ x → 1 ≤ Q → Q ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
            (psiIntMod x q a - x / (q.totient : ℝ)) ^ 2 ≤
        C * (Q * x * Real.log x + x ^ 2 * (Real.log x) ^ (-A)) := by
  classical
  obtain ⟨C_pd, _, hPD⟩ := bdh_principal_and_defect_le A hA
  obtain ⟨C_l2, hC_l2, hL2⟩ := sum_Ioc_vonMangoldt_sq_le_pnt
  obtain ⟨C_sw, c_sw, _, _, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound (A + 4) (by positivity)
  obtain ⟨K_sw, _, hK_sw_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le
      (2 * c_sw) (2 * A + 5) (by positivity)
  let C_sm : ℝ := 48 * C_sw ^ 2 * K_sw
  let C_lg : ℝ := 2 * (96 * (1 + C_l2) + 288 * (1 + C_l2))
  refine ⟨C_pd + C_sm + C_lg + 1, by positivity, fun x Q hx hQ1 hQx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hparseval : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          (psiIntMod x q a - x / (q.totient : ℝ)) ^ 2) =
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
        ‖psiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ^ 2) +
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
          ‖psiTwist χ x‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q hq ↦ by
      rw [psiIntMod_parseval_units x (Finset.mem_Icc.mp hq).1, mul_add]
  have hnonprinc_split :
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
            ‖psiTwist χ x‖ ^ 2) ≤
        2 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
            ‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ ^ 2) +
        2 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
            ‖psiTwist χ.primitiveCharacter x‖ ^ 2) := by
    have hq_le (q : ℕ) :
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
            ‖psiTwist χ x‖ ^ 2 ≤
          2 * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ ↦ χ.conductor ≠ 1), ‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ ^ 2 +
            2 * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ ↦ χ.conductor ≠ 1), ‖psiTwist χ.primitiveCharacter x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      have htri : ‖psiTwist χ x‖ ≤ ‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ +
          ‖psiTwist χ.primitiveCharacter x‖ := by
        calc ‖psiTwist χ x‖ = ‖(psiTwist χ x - psiTwist χ.primitiveCharacter x) +
              psiTwist χ.primitiveCharacter x‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ -
        ‖psiTwist χ.primitiveCharacter x‖)]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have h := mul_le_mul_of_nonneg_left (hq_le q) (by positivity : (0 : ℝ) ≤ (q.totient : ℝ)⁻¹)
    linarith
  let R₀ : ℝ := (Real.log x) ^ (A + 4)
  let S (d : ℕ) : ℝ :=
    ∑ φ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
      ‖psiTwist φ x‖ ^ 2
  have hsmall_d :
      2 * (∑ d ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ R₀),
          (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d) ≤
        C_sm * (x ^ 2 * (Real.log x) ^ (-A)) := by
    have hpt (d : ℕ) (hd : d ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ R₀)) :
        (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d ≤
          (24 * Real.log x) *
            (C_sw ^ 2 * x ^ 2 * Real.exp (-2 * c_sw * Real.sqrt (Real.log x))) := by
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hnd : NeZero d := ⟨by omega⟩
      have hlog_fac : 12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1) ≤ 24 * Real.log x := by
        have hq_le : ((⌊Q⌋₊ / d : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans ((Nat.floor_le (by linarith)).trans hQx)
        have hlog_d : Real.log (⌊Q⌋₊ / d : ℕ) ≤ Real.log x := by
          rcases Nat.eq_zero_or_pos (⌊Q⌋₊ / d) with h0 | hp
          · simp [h0]; linarith
          · exact Real.log_le_log (Nat.cast_pos.mpr hp) hq_le
        linarith [one_le_log_of_three_le hx]
      have hS_bd : S d ≤ C_sw ^ 2 * x ^ 2 * Real.exp (-2 * c_sw * Real.sqrt (Real.log x)) *
          (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive).card : ℝ) := by
        calc S d ≤ ∑ _φ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
              (C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x))) ^ 2 :=
            Finset.sum_le_sum fun φ hφ ↦ by
              have hne1 : φ ≠ 1 := fun h1 ↦ by
                have hc := (DirichletCharacter.isPrimitive_def φ).mp (Finset.mem_filter.mp hφ).2
                rw [h1, DirichletCharacter.conductor_one] at hc; omega
              exact pow_le_pow_left₀ (norm_nonneg _)
                (hSW x hx d (Finset.mem_filter.mp hd).2 φ hne1) 2
          _ = C_sw ^ 2 * x ^ 2 * Real.exp (-2 * c_sw * Real.sqrt (Real.log x)) * _ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_pow, ← Real.exp_nat_mul]
              have hexp : ((2 : ℕ) : ℝ) * (-c_sw * Real.sqrt (Real.log x)) =
                  -2 * c_sw * Real.sqrt (Real.log x) := by push_cast; ring
              rw [hexp]; ring
      have htot_S : (d.totient : ℝ)⁻¹ * S d ≤
          C_sw ^ 2 * x ^ 2 * Real.exp (-2 * c_sw * Real.sqrt (Real.log x)) := by
        calc (d.totient : ℝ)⁻¹ * S d
            ≤ (d.totient : ℝ)⁻¹ *
                (C_sw ^ 2 * x ^ 2 * Real.exp (-2 * c_sw * Real.sqrt (Real.log x)) *
                  (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                    DirichletCharacter.IsPrimitive).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hS_bd (by positivity)
          _ = ((d.totient : ℝ)⁻¹ * (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive).card : ℝ)) *
                (C_sw ^ 2 * x ^ 2 * Real.exp (-2 * c_sw * Real.sqrt (Real.log x))) := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right
              (inv_totient_mul_card_primitive_le_one (by omega)) (by positivity)
          _ = _ := one_mul _
      rw [mul_assoc]; exact mul_le_mul hlog_fac htot_S (by positivity) (by positivity)
    have hcard_sm :
        (((Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ R₀)).card : ℝ) ≤ R₀ := by
      have hsub : (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ R₀) ⊆
          Finset.Icc 1 ⌊R₀⌋₊ := fun d hd ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega,
          Nat.le_floor (Finset.mem_filter.mp hd).2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq
        (by rw [Nat.card_Icc]; omega))).trans (Nat.floor_le (Real.rpow_pos_of_pos hlogx_pos _).le)
    have hpow : R₀ * Real.log x = (Real.log x) ^ (-A) * (Real.log x) ^ (2 * A + 5) := by
      dsimp [R₀]; rw [← Real.rpow_add hlogx_pos, ← Real.rpow_add_one hlogx_pos.ne']; congr 1; ring
    have h1 : 2 * ∑ d ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ R₀),
          (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d ≤
        48 * R₀ * (Real.log x *
          (C_sw ^ 2 * x ^ 2 * Real.exp (-2 * c_sw * Real.sqrt (Real.log x)))) := by
      have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num : (0 : ℝ) ≤ 2)
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      have hnn : 0 ≤ Real.log x *
          (C_sw ^ 2 * x ^ 2 * Real.exp (-2 * c_sw * Real.sqrt (Real.log x))) := by positivity
      have hc := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard_sm (by norm_num : (0 : ℝ) ≤ 48)) hnn
      linarith
    calc 2 * ∑ d ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ R₀), _
        ≤ 48 * C_sw ^ 2 * (x ^ 2 * (Real.log x) ^ (-A)) *
            ((Real.log x) ^ (2 * A + 5) * Real.exp (-(2 * c_sw) * Real.sqrt (Real.log x))) :=
          h1.trans_eq <| by
            calc 48 * R₀ * (Real.log x * (C_sw ^ 2 * x ^ 2 *
                    Real.exp (-2 * c_sw * Real.sqrt (Real.log x))))
                = 48 * (R₀ * Real.log x) * (C_sw ^ 2 * x ^ 2 *
                    Real.exp (-2 * c_sw * Real.sqrt (Real.log x))) := by ring
              _ = _ := by rw [hpow]; ring
      _ ≤ C_sm * (x ^ 2 * (Real.log x) ^ (-A)) :=
          (mul_le_mul_of_nonneg_left (hK_sw_bd x hx) (by positivity)).trans_eq
            (by dsimp [C_sm]; ring)
  have hlarge_d := bdh_large_conductor_sum_le A C_l2 hC_l2 hL2 x Q hx hQ1 hQx
  have hsplit_R₀ :
      (∑ d ∈ Finset.Icc 2 ⌊Q⌋₊, (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d) =
        (∑ d ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ R₀),
          (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d) +
        (∑ d ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun d : ℕ ↦ R₀ < (d : ℝ)),
          (12 * (Real.log (⌊Q⌋₊ / d : ℕ) + 1)) * (d.totient : ℝ)⁻¹ * S d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 ⌊Q⌋₊) (fun d : ℕ ↦ (d : ℝ) ≤ R₀)]
    congr 2; ext d; simp [not_le]
  have hprim : 2 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≠ 1),
          ‖psiTwist χ.primitiveCharacter x‖ ^ 2) ≤
      (C_sm + C_lg) * (Q * x * Real.log x + x ^ 2 * (Real.log x) ^ (-A)) := by
    have h1 := (mul_le_mul_of_nonneg_left (sum_inv_totient_mul_prim_sq_le x Q hQ1)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by rw [hsplit_R₀, mul_add])
    have hq_nn : 0 ≤ Q * x * Real.log x := by positivity
    exact h1.trans ((add_le_add hsmall_d hlarge_d).trans
      (by nlinarith [mul_nonneg (show 0 ≤ C_sm by positivity) hq_nn]))
  have hpd := hPD x Q hx hQ1 hQx
  have htot_nonneg : 0 ≤ Q * x * Real.log x + x ^ 2 * (Real.log x) ^ (-A) := by positivity
  rw [hparseval]; linarith

/-- Quotient-log-power form of `Chebyshev.exists_barban_davenport_halberstam_psiIntMod`:
for every $A > 0$, there exists $C > 0$ such that for all $x \ge 3$ and $1 \le Q \le x$,
$\sum_{q \le Q} \sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}}
\bigl(\psi(x; q, a) - x / \varphi(q)\bigr)^2 \le
C \bigl(Q x \log x + x^2 / (\log x)^A\bigr)$. -/
theorem exists_barban_davenport_halberstam_psiIntMod_div (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x Q : ℝ, 3 ≤ x → 1 ≤ Q → Q ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
            (psiIntMod x q a - x / (q.totient : ℝ)) ^ 2 ≤
        C * (Q * x * Real.log x + x ^ 2 / (Real.log x) ^ A) := by
  obtain ⟨C, hC, hbd⟩ := exists_barban_davenport_halberstam_psiIntMod A hA
  refine ⟨C, hC, fun x Q hx hQ1 hQx ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log x := (Real.log_pos (by linarith)).le
  simpa only [div_eq_mul_inv, ← Real.rpow_neg hlog_nn] using hbd x Q hx hQ1 hQx

/-- **Barban–Davenport–Halberstam theorem for $\vartheta(x; q, a)$**: for every $A > 0$, there
exists $C > 0$ such that for all $x \ge 3$ and $1 \le Q \le x$,
$\sum_{q \le Q} \sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}}
\bigl(\vartheta(x; q, a) - x / \varphi(q)\bigr)^2 \le
C \bigl(Q x \log x + x^2 (\log x)^{-A}\bigr)$. -/
theorem exists_barban_davenport_halberstam_thetaIntMod (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x Q : ℝ, 3 ≤ x → 1 ≤ Q → Q ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
            (thetaIntMod x q a - x / (q.totient : ℝ)) ^ 2 ≤
        C * (Q * x * Real.log x + x ^ 2 * (Real.log x) ^ (-A)) := by
  obtain ⟨C_psi, _, hBDH_psi⟩ := exists_barban_davenport_halberstam_psiIntMod A hA
  obtain ⟨C_l2, _, hL2⟩ := sum_Ioc_vonMangoldt_sq_le_pnt
  obtain ⟨C_sm, _, hsm_bd⟩ :=
    exists_rpow_log_le_mul_rpow (A + 2) (1 / 2) (by positivity) (by norm_num)
  let K_div : ℝ := Nat.divisorRpowBoundConst (1 / 2)
  have hK_div_pos : 0 < K_div := Nat.divisorRpowBoundConst_pos (by norm_num)
  let C : ℝ := 2 * C_psi + 2 * (1 + C_l2) + 8 * K_div * C_sm + 1
  refine ⟨C, by positivity, fun x Q hx hQ1 hQx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsplit : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        (thetaIntMod x q a - x / (q.totient : ℝ)) ^ 2) ≤
      2 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        (psiIntMod x q a - x / (q.totient : ℝ)) ^ 2) +
      2 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        (psiIntMod x q a - thetaIntMod x q a) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have heq : thetaIntMod x q a - x / (q.totient : ℝ) =
        (psiIntMod x q a - x / (q.totient : ℝ)) - (psiIntMod x q a - thetaIntMod x q a) := by ring
    rw [heq]; nlinarith [sq_nonneg (psiIntMod x q a - x / (q.totient : ℝ) +
      (psiIntMod x q a - thetaIntMod x q a))]
  let P := (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ ¬ n.Prime)
  have hdelta_eq (q a : ℕ) : psiIntMod x q a - thetaIntMod x q a =
      ∑ n ∈ P, if (n : ℤ) ≡ (a : ℤ) [ZMOD q] then ArithmeticFunction.vonMangoldt n else 0 := by
    rw [psiIntMod_def, thetaIntMod_def, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hmod : (n : ℤ) ≡ (a : ℤ) [ZMOD q]
    · by_cases hp : n.Prime <;> simp [hmod, hp, ArithmeticFunction.vonMangoldt_apply_prime]
    · simp [hmod]
  have hq_sq (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊Q⌋₊) :
      (∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        (psiIntMod x q a - thetaIntMod x q a) ^ 2) ≤
      ∑ m ∈ P, ∑ n ∈ P, if (m : ℤ) ≡ (n : ℤ) [ZMOD q] then
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n else 0 := by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hexpand (a : ℕ) (_ : a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q)) :
        (psiIntMod x q a - thetaIntMod x q a) ^ 2 = ∑ m ∈ P, ∑ n ∈ P,
          if (m : ℤ) ≡ (a : ℤ) [ZMOD q] ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD q] then
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n else 0 := by
      rw [hdelta_eq, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hm : (m : ℤ) ≡ (a : ℤ) [ZMOD q] <;> by_cases hn : (n : ℤ) ≡ (a : ℤ) [ZMOD q] <;>
        simp [hm, hn]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun n _ ↦ ?_
    by_cases hmn : (m : ℤ) ≡ (n : ℤ) [ZMOD q]
    · rw [ite_eq_left hmn]
      let S_a : Finset ℕ := ((Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q)).filter
        (fun a ↦ (m : ℤ) ≡ (a : ℤ) [ZMOD q] ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD q])
      have hcard_le : S_a.card ≤ 1 := Finset.card_le_one.mpr fun a₁ h₁ a₂ h₂ ↦ by
        rcases Finset.mem_filter.mp h₁ with ⟨ha₁I, ha₁m, _⟩
        rcases Finset.mem_filter.mp h₂ with ⟨ha₂I, ha₂m, _⟩
        rcases eq_or_lt_of_le hq1 with rfl | hq2
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁I).1
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂I).1; omega
        · have h12 : (a₁ : ZMod q) = (a₂ : ZMod q) := by
            have hmod : (a₁ : ℤ) ≡ (a₂ : ℤ) [ZMOD q] := ha₁m.symm.trans ha₂m
            rw [← ZMod.intCast_eq_intCast_iff] at hmod; exact_mod_cast hmod
          have hlt (a : ℕ) (ha : a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q)) : a < q :=
            lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
              fun h ↦ hq2.ne' <| (Nat.coprime_self q).mp (h ▸ (Finset.mem_filter.mp ha).2)
          rw [← ZMod.val_natCast_of_lt (hlt a₁ ha₁I), ← ZMod.val_natCast_of_lt (hlt a₂ ha₂I), h12]
      have hsum_eq : (∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
            if (m : ℤ) ≡ (a : ℤ) [ZMOD q] ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD q] then
              ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n else 0) =
          (S_a.card : ℝ) *
            (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      exact mul_le_of_le_one_left (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        ArithmeticFunction.vonMangoldt_nonneg) (by exact_mod_cast hcard_le)
    · rw [ite_eq_right hmn]
      exact le_of_eq (Finset.sum_eq_zero fun a _ ↦ by
        split_ifs with ha
        · exact absurd (ha.1.trans ha.2.symm) hmn
        · rfl)
  have hdiag_off :
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ m ∈ P, ∑ n ∈ P, if (m : ℤ) ≡ (n : ℤ) [ZMOD q] then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n else 0) =
        (∑ _q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ m ∈ P, (ArithmeticFunction.vonMangoldt m) ^ 2) +
        (∑ m ∈ P, ∑ n ∈ P.filter (· ≠ m),
          ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ ↦ (m : ℤ) ≡ (n : ℤ) [ZMOD q])).card *
            (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n)) := by
    have hsplit_mn (q : ℕ) : (∑ m ∈ P, ∑ n ∈ P, if (m : ℤ) ≡ (n : ℤ) [ZMOD q] then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n else 0) =
        (∑ m ∈ P, (ArithmeticFunction.vonMangoldt m) ^ 2) +
        (∑ m ∈ P, ∑ n ∈ P.filter (· ≠ m), if (m : ℤ) ≡ (n : ℤ) [ZMOD q] then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← Finset.add_sum_erase P _ hm, ite_eq_left Int.ModEq.rfl, sq]
      congr 1; exact Finset.sum_congr (by ext n; simp [Finset.mem_erase, and_comm]) fun _ _ ↦ rfl
    simp_rw [hsplit_mn, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hdiag_le : (∑ _q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ m ∈ P, (ArithmeticFunction.vonMangoldt m) ^ 2) ≤
      (1 + C_l2) * (Q * x * Real.log x) := by
    have hinner := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun n : ℕ ↦ ¬ n.Prime) (Finset.Ioc 0 ⌊x⌋₊))
      fun _ _ _ ↦ sq_nonneg _).trans (hL2 x hx)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc (⌊Q⌋₊ : ℝ) * ∑ m ∈ P, (ArithmeticFunction.vonMangoldt m) ^ 2
        ≤ Q * ((1 + C_l2) * x * Real.log x) := mul_le_mul (Nat.floor_le (by linarith)) hinner
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith)
      _ = (1 + C_l2) * (Q * x * Real.log x) := by ring
  have hoff_le : (∑ m ∈ P, ∑ n ∈ P.filter (· ≠ m),
        ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ ↦ (m : ℤ) ≡ (n : ℤ) [ZMOD q])).card *
          (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n)) ≤
      4 * K_div * C_sm * (x ^ 2 * (Real.log x) ^ (-A)) := by
    have hcard_q (m n : ℕ) (hm : m ∈ P) (hn : n ∈ P.filter (· ≠ m)) :
        (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ ↦ (m : ℤ) ≡ (n : ℤ) [ZMOD q])).card : ℝ) ≤
          K_div * Real.sqrt x := by
      have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      have hnI := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      let d : ℕ := Int.natAbs ((m : ℤ) - n)
      have hd1 : 1 ≤ d := Int.natAbs_pos.mpr
        (sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_filter.mp hn).2.symm))
      have hdx : (d : ℝ) ≤ x :=
        (Nat.cast_le.mpr (by omega : d ≤ ⌊x⌋₊)).trans (Nat.floor_le (by linarith))
      have hsub_dvd :
          (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ ↦ (m : ℤ) ≡ (n : ℤ) [ZMOD q]) ⊆ d.divisors :=
        fun q hq ↦ Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp
          (Int.modEq_iff_dvd.mp (Finset.mem_filter.mp hq).2.symm), by omega⟩
      have hdiv_le : (d.divisors.card : ℝ) ≤ K_div * Real.sqrt d := by
        simpa [K_div, Real.sqrt_eq_rpow] using
          Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2) d
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_dvd)).trans
        (hdiv_le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdx) hK_div_pos.le))
    have hP_sum : ∑ m ∈ P, ArithmeticFunction.vonMangoldt m ≤ 2 * Real.sqrt x * Real.log x := by
      rw [← psi_sub_theta_eq_sum_not_prime x]; exact psi_sub_theta_le (by linarith)
    have hlog2_bd : (Real.log x) ^ 2 ≤ C_sm * Real.sqrt x * (Real.log x) ^ (-A) := by
      rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
      calc (Real.log x) ^ 2 * (Real.log x) ^ A = (Real.log x) ^ (A + 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hlogx_pos]; congr 1; ring
        _ ≤ C_sm * x ^ (1 / 2 : ℝ) := hsm_bd x hx
        _ = C_sm * Real.sqrt x := by rw [Real.sqrt_eq_rpow]
    calc ∑ m ∈ P, ∑ n ∈ P.filter (· ≠ m), _
        ≤ ∑ m ∈ P, ∑ n ∈ P, (K_div * Real.sqrt x) *
            (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) :=
          (Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right
            (hcard_q m n hm hn) (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            ArithmeticFunction.vonMangoldt_nonneg)).trans (Finset.sum_le_sum fun m _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P) fun _ _ _ ↦
                mul_nonneg (by positivity) (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
                  ArithmeticFunction.vonMangoldt_nonneg))
      _ = (K_div * Real.sqrt x) * (∑ m ∈ P, ArithmeticFunction.vonMangoldt m) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ (K_div * Real.sqrt x) * (2 * Real.sqrt x * Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) hP_sum 2)
            (by positivity)
      _ = 4 * K_div * x * Real.sqrt x * (Real.log x) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hx_pos.le]; ring
      _ ≤ 4 * K_div * x * Real.sqrt x * (C_sm * Real.sqrt x * (Real.log x) ^ (-A)) := by gcongr
      _ = 4 * K_div * C_sm * (x ^ 2 * (Real.log x) ^ (-A)) := by
          calc 4 * K_div * x * Real.sqrt x * (C_sm * Real.sqrt x * (Real.log x) ^ (-A))
              = 4 * K_div * C_sm * (x * (Real.sqrt x * Real.sqrt x) * (Real.log x) ^ (-A)) := by
                ring
            _ = _ := by rw [Real.mul_self_sqrt hx_pos.le]; ring
  have hdiff_sum := (Finset.sum_le_sum hq_sq).trans (hdiag_off ▸ add_le_add hdiag_le hoff_le)
  have hbdh_psi_le := hBDH_psi x Q hx hQ1 hQx
  let tQ : ℝ := Q * x * Real.log x
  let tX : ℝ := x ^ 2 * (Real.log x) ^ (-A)
  have htQ : 0 ≤ tQ := by positivity
  have htX : 0 ≤ tX := by positivity
  refine hsplit.trans ?_
  calc 2 * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          (psiIntMod x q a - x / (q.totient : ℝ)) ^ 2 +
        2 * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          (psiIntMod x q a - thetaIntMod x q a) ^ 2
      ≤ 2 * (C_psi * (tQ + tX)) + 2 * ((1 + C_l2) * tQ + 4 * K_div * C_sm * tX) := by gcongr
    _ ≤ C * (tQ + tX) := by
        dsimp [C]
        nlinarith [mul_nonneg (show 0 ≤ 2 * (1 + C_l2) by positivity) htX,
          mul_nonneg (show 0 ≤ 8 * K_div * C_sm by positivity) htQ]

/-- Quotient-log-power form of `Chebyshev.exists_barban_davenport_halberstam_thetaIntMod`:
for every $A > 0$, there exists $C > 0$ such that for all $x \ge 3$ and $1 \le Q \le x$,
$\sum_{q \le Q} \sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}}
\bigl(\vartheta(x; q, a) - x / \varphi(q)\bigr)^2 \le
C \bigl(Q x \log x + x^2 / (\log x)^A\bigr)$. -/
theorem exists_barban_davenport_halberstam_thetaIntMod_div (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x Q : ℝ, 3 ≤ x → 1 ≤ Q → Q ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
            (thetaIntMod x q a - x / (q.totient : ℝ)) ^ 2 ≤
        C * (Q * x * Real.log x + x ^ 2 / (Real.log x) ^ A) := by
  obtain ⟨C, hC, hbd⟩ := exists_barban_davenport_halberstam_thetaIntMod A hA
  refine ⟨C, hC, fun x Q hx hQ1 hQx ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log x := (Real.log_pos (by linarith)).le
  simpa only [div_eq_mul_inv, ← Real.rpow_neg hlog_nn] using hbd x Q hx hQ1 hQx

private lemma three_one_one_bdh_lt_three :
    psiIntMod 3 1 1 = Real.log 2 + Real.log 3 ∧
      thetaIntMod 3 1 1 = Real.log 2 + Real.log 3 ∧ Real.log 2 + Real.log 3 < 3 := by
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hfilt1 : (Finset.Ioc 0 3).filter (fun n : ℕ ↦ (n : ℤ) ≡ (1 : ℤ) [ZMOD ↑(1 : ℕ)]) =
      {1, 2, 3} := by decide
  have hfilt2 : (Finset.Ioc 0 3).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (1 : ℤ) [ZMOD ↑(1 : ℕ)]) = {2, 3} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [psiIntMod_def, hfl, hfilt1]
    simp [Finset.sum_insert, Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3)]
  · rw [thetaIntMod_def, hfl, hfilt2]; simp [Finset.sum_insert, Finset.sum_singleton]
  · rw [← Real.log_mul (by norm_num) (by norm_num), show (2 : ℝ) * 3 = 6 by norm_num]
    have h1 : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
    rw [← Real.exp_nat_mul] at h1
    have h6 : (6 : ℝ) < Real.exp 3 := by norm_num at h1 ⊢; linarith
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h6

private lemma bdh_pos_witness_of_eval {f : ℝ → ℕ → ℤ → ℝ}
    (hf : f 3 1 1 = Real.log 2 + Real.log 3) (hlt : Real.log 2 + Real.log 3 < 3) :
    0 < (∑ q ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          (f 3 q a - 3 / (q.totient : ℝ)) ^ 2) ∧
      0 < (∑ q ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          (f 3 q a - 3 / (q.totient : ℝ)) ^ 2) := by
  have hterm_pos : 0 < (f 3 1 1 - 3 / ((1 : ℕ).totient : ℝ)) ^ 2 := by
    rw [hf, Nat.totient_one, Nat.cast_one, div_one]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
  have hf1 : (Finset.Icc 1 1).filter (fun a ↦ Nat.Coprime a 1) = {1} := by decide
  have hQ1 : 0 < ∑ q ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        (f 3 q a - 3 / (q.totient : ℝ)) ^ 2 := by
    rw [show ⌊(1 : ℝ)⌋₊ = 1 by norm_num, Finset.Icc_self, Finset.sum_singleton, hf1,
      Finset.sum_singleton]; exact hterm_pos
  have hQ2 : 0 < ∑ q ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        (f 3 q a - 3 / (q.totient : ℝ)) ^ 2 := by
    rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    exact hQ1.trans_le (by
      rw [show ⌊(1 : ℝ)⌋₊ = 1 by norm_num, Finset.Icc_self, Finset.sum_singleton]
      exact Finset.single_le_sum (f := fun q ↦ ∑ a ∈ (Finset.Icc 1 q).filter
          (fun a ↦ Nat.Coprime a q), (f 3 q a - 3 / (q.totient : ℝ)) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by decide : (1 : ℕ) ∈ Finset.Icc 1 2))
  exact ⟨hQ1, hQ2⟩

/-- Non-vacuous positive evaluation witness for
`Chebyshev.exists_barban_davenport_halberstam_psiIntMod` at $x = 3$ and $Q = 1, 2$. -/
theorem barban_davenport_halberstam_psiIntMod_pos_witness :
    0 < (∑ q ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          (psiIntMod 3 q a - 3 / (q.totient : ℝ)) ^ 2) ∧
      0 < (∑ q ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          (psiIntMod 3 q a - 3 / (q.totient : ℝ)) ^ 2) :=
  bdh_pos_witness_of_eval three_one_one_bdh_lt_three.1 three_one_one_bdh_lt_three.2.2

/-- Non-vacuous positive evaluation witness for
`Chebyshev.exists_barban_davenport_halberstam_thetaIntMod` at $x = 3$ and $Q = 1, 2$. -/
theorem barban_davenport_halberstam_thetaIntMod_pos_witness :
    0 < (∑ q ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          (thetaIntMod 3 q a - 3 / (q.totient : ℝ)) ^ 2) ∧
      0 < (∑ q ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          (thetaIntMod 3 q a - 3 / (q.totient : ℝ)) ^ 2) :=
  bdh_pos_witness_of_eval three_one_one_bdh_lt_three.2.1 three_one_one_bdh_lt_three.2.2

end Chebyshev
