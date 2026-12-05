module

public import PaperLib.NumberTheory.Discrepancy.Basic
public import PaperLib.NumberTheory.Discrepancy.CosecantDedekind
public import PaperLib.NumberTheory.Discrepancy.FourierRKHS

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Planar Rational Lattices and Symmetrized Lattices

Exact closed-form $L_2$ star, extreme, and periodic discrepancy formulas for the planar rational
lattice $\mathcal{L}(p, q) = \{(h / q, \{h p / q\}) : 0 \le h < q\}$ and its Davenport
symmetrization $\widetilde{\mathcal{L}}(p, q) = \mathcal{L}(p, q) \sqcup \mathcal{L}(-p, q)$ in
$[0, 1)^2$, together with a uniform perturbation bound for squared $L_2$ star discrepancy.

## Main declarations

* `planarRationalLattice`, `planarRationalLattice_def`, `planarRationalLattice_zero`,
  `planarRationalLattice_one`, `planarRationalLattice_mem_unitCube`,
  `injective_planarRationalLattice`, `planarRationalLattice_add_mul`, `planarRationalLattice_congr`:
  $\mathcal{L}(p, q) \subset [0, 1)^2$, injectivity, and congruence invariance modulo $q$.
* `symmPlanarRationalLattice`, `symmPlanarRationalLattice_def`, `symmPlanarRationalLattice_add_mul`,
  `symmPlanarRationalLattice_mem_unitCube`, `symmPlanarRationalLattice_congr`:
  the symmetrized lattice $\widetilde{\mathcal{L}}(p, q)$.
* `l2PeriodicDiscrepancySq_planarRationalLattice`, `l2ExtremeDiscrepancySq_planarRationalLattice`,
  `l2PeriodicDiscrepancySq_planarRationalLattice_eq_four_mul_extreme`,
  `l2StarDiscrepancySq_planarRationalLattice`,
  `l2StarDiscrepancySq_planarRationalLattice_eq_cosecant`: exact $L_2$ formulas for
  $\mathcal{L}(p, q)$.
* `l2PeriodicDiscrepancySq_symmPlanarRationalLattice`,
  `l2ExtremeDiscrepancySq_symmPlanarRationalLattice`,
  `l2StarDiscrepancySq_symmPlanarRationalLattice`: exact $L_2$ discrepancy formulas for
  $\widetilde{\mathcal{L}}(p, q)$.
* `abs_l2StarDiscrepancySq_sub_le`: explicit Lipschitz bound for `l2StarDiscrepancySq`.
-/

@[expose] public section

open MeasureTheory Set Finset
open PaperLib.MeasureTheory
open scoped BigOperators Real

namespace NumberTheory.Discrepancy

/-! ### 1. Planar Rational Lattices and Symmetrized Lattices -/

/-- The planar rational lattice
$\mathcal{L}(p, q) = \bigl((k / q, \{k p / q\}) : 0 \le k < q\bigr)$ in $\mathbb{R}^2$. -/
noncomputable def planarRationalLattice (p : ℤ) (q : ℕ) : Fin q → Fin 2 → ℝ :=
  fun k i ↦ if i = 0 then (k.val : ℝ) / (q : ℝ) else Int.fract ((k.val : ℝ) * (p : ℝ) / (q : ℝ))

/-- Definitional unfolding of `planarRationalLattice`. -/
theorem planarRationalLattice_def (p : ℤ) (q : ℕ) :
    planarRationalLattice p q =
      fun k i ↦ if i = 0 then (k.val : ℝ) / (q : ℝ)
        else Int.fract ((k.val : ℝ) * (p : ℝ) / (q : ℝ)) := rfl

@[simp, grind =] theorem planarRationalLattice_zero (p : ℤ) (q : ℕ) (k : Fin q) :
    planarRationalLattice p q k 0 = (k.val : ℝ) / (q : ℝ) := rfl

@[simp, grind =] theorem planarRationalLattice_one (p : ℤ) (q : ℕ) (k : Fin q) :
    planarRationalLattice p q k 1 = Int.fract ((k.val : ℝ) * (p : ℝ) / (q : ℝ)) := rfl

/-- Every point of `planarRationalLattice p q` lies in $[0, 1)^2$ whenever $q > 0$. -/
theorem planarRationalLattice_mem_unitCube {p : ℤ} {q : ℕ} (hq : 0 < q) (k : Fin q) :
    planarRationalLattice p q k ∈ unitCube 2 := by
  refine mem_unitCube.mpr fun i ↦ ?_; fin_cases i
  · exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_lt_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_lt.mpr k.isLt)⟩
  · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- For $q > 0$, `planarRationalLattice p q` is injective (all $q$ lattice points are distinct). -/
theorem injective_planarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q) :
    Function.Injective (planarRationalLattice p q) := fun _ _ hkl ↦
  Fin.ext <| Nat.cast_injective <|
    (div_left_inj₀ (Nat.cast_ne_zero.mpr hq.ne')).mp (congr_fun hkl 0)

/-- Adding a multiple of $q$ to $p$ leaves `planarRationalLattice p q` unchanged. -/
@[simp, grind =] theorem planarRationalLattice_add_mul (p m : ℤ) (q : ℕ) :
    planarRationalLattice (p + m * (q : ℤ)) q = planarRationalLattice p q := by
  ext k i; fin_cases i
  · simp
  · rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp only [Fin.mk_one, planarRationalLattice_one]
      rw [show (k.val : ℝ) * ((p + m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) =
        (k.val : ℝ) * (p : ℝ) / (q : ℝ) + ((k.val : ℤ) * m : ℤ) by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hq], Int.fract_add_intCast]

/-- Congruence invariance of `planarRationalLattice` modulo $q$. -/
theorem planarRationalLattice_congr {p₁ p₂ : ℤ} {q : ℕ} (h : p₁ ≡ p₂ [ZMOD (q : ℤ)]) :
    planarRationalLattice p₁ q = planarRationalLattice p₂ q := by
  obtain ⟨m, hm⟩ := h.symm.dvd
  rw [show p₁ = p₂ + m * (q : ℤ) by linarith, planarRationalLattice_add_mul]

/-- The symmetrized rational lattice
$\widetilde{\mathcal{L}}(p, q) = \mathcal{L}(p, q) \sqcup \mathcal{L}(-p, q)$ of $2q$ points in
$\mathbb{R}^2$, indexed by `Fin (2 * q)`. -/
noncomputable def symmPlanarRationalLattice (p : ℤ) (q : ℕ) : Fin (2 * q) → Fin 2 → ℝ :=
  fun k ↦ if h : k.val < q then planarRationalLattice p q ⟨k.val, h⟩
    else planarRationalLattice (-p) q ⟨k.val - q, by omega⟩

/-- Definitional unfolding of `symmPlanarRationalLattice`. -/
theorem symmPlanarRationalLattice_def (p : ℤ) (q : ℕ) :
    symmPlanarRationalLattice p q =
      fun k ↦ if h : k.val < q then planarRationalLattice p q ⟨k.val, h⟩
        else planarRationalLattice (-p) q ⟨k.val - q, by omega⟩ := rfl

/-- Every point of `symmPlanarRationalLattice p q` lies in $[0, 1)^2$ whenever $q > 0$. -/
theorem symmPlanarRationalLattice_mem_unitCube {p : ℤ} {q : ℕ} (hq : 0 < q) (k : Fin (2 * q)) :
    symmPlanarRationalLattice p q k ∈ unitCube 2 := by
  rw [symmPlanarRationalLattice_def]; dsimp only
  split_ifs <;> exact planarRationalLattice_mem_unitCube hq _

/-- Adding a multiple of $q$ to $p$ leaves `symmPlanarRationalLattice p q` unchanged. -/
@[simp, grind =] theorem symmPlanarRationalLattice_add_mul (p m : ℤ) (q : ℕ) :
    symmPlanarRationalLattice (p + m * (q : ℤ)) q = symmPlanarRationalLattice p q := by
  ext k i; simp only [symmPlanarRationalLattice_def]; split_ifs
  · rw [planarRationalLattice_add_mul]
  · rw [show -(p + m * (q : ℤ)) = -p + (-m) * (q : ℤ) by ring, planarRationalLattice_add_mul]

/-- Congruence invariance of `symmPlanarRationalLattice` modulo $q$. -/
theorem symmPlanarRationalLattice_congr {p₁ p₂ : ℤ} {q : ℕ} (h : p₁ ≡ p₂ [ZMOD (q : ℤ)]) :
    symmPlanarRationalLattice p₁ q = symmPlanarRationalLattice p₂ q := by
  obtain ⟨m, hm⟩ := h.symm.dvd
  rw [show p₁ = p₂ + m * (q : ℤ) by linarith, symmPlanarRationalLattice_add_mul]

private lemma sum_symmPlanarRationalLattice {α : Type*} [AddCommMonoid α]
    (p : ℤ) (q : ℕ) (f : (Fin 2 → ℝ) → α) :
    ∑ k : Fin (2 * q), f (symmPlanarRationalLattice p q k) =
      (∑ k : Fin q, f (planarRationalLattice p q k)) +
        ∑ k : Fin q, f (planarRationalLattice (-p) q k) := by
  rw [← Equiv.sum_comp (finCongr (two_mul q)).symm, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [symmPlanarRationalLattice_def, k.isLt]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [symmPlanarRationalLattice_def]

/-! ### 2. 1D and 2D Fourier--Warnock Identities -/

section FourierWarnock

private abbrev NZ := {k : ℤ // k ≠ 0}

private noncomputable def exp2pi (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma norm_exp2pi (x : ℝ) : ‖exp2pi x‖ = 1 := by
  rw [exp2pi, show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_one_sub_exp2pi (x : ℝ) : ‖(1 : ℂ) - exp2pi x‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_one, norm_exp2pi]; norm_num)

private lemma exp2pi_zero : exp2pi 0 = 1 := by simp [exp2pi]

private lemma exp2pi_add (x y : ℝ) : exp2pi (x + y) = exp2pi x * exp2pi y := by
  rw [exp2pi, exp2pi, exp2pi, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp2pi_int (m : ℤ) : exp2pi (m : ℝ) = 1 := by
  rw [exp2pi, show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
    (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

private lemma exp2pi_add_int (x : ℝ) (m : ℤ) : exp2pi (x + (m : ℝ)) = exp2pi x := by
  rw [exp2pi_add, exp2pi_int, mul_one]

private lemma conj_exp2pi (x : ℝ) : starRingEnd ℂ (exp2pi x) = exp2pi (-x) := by
  rw [exp2pi, exp2pi, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring

private lemma hasSum_prod_norm {ι κ R : Type*} [NormedCommRing R] [CompleteSpace R]
    {f : ι → R} {g : κ → R} {sf sg : R} (hf : HasSum f sf) (hg : HasSum g sg)
    (hfn : Summable fun i ↦ ‖f i‖) (hgn : Summable fun j ↦ ‖g j‖) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (sf * sg) := by
  have h := tsum_mul_tsum_of_summable_norm hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at h; rw [h]; exact (summable_mul_of_summable_norm hfn hgn).hasSum

private lemma hasSum_prod_nonneg {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {sf sg : ℝ}
    (hf : HasSum f sf) (hg : HasSum g sg) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (sf * sg) :=
  hasSum_prod_norm hf hg (hf.summable.congr fun i ↦ (Real.norm_of_nonneg (hf0 i)).symm)
    (hg.summable.congr fun j ↦ (Real.norm_of_nonneg (hg0 j)).symm)

private lemma hasSum_fourier_bernoulli2 {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : NZ ↦ ((1 / (2 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2) : ℝ) : ℂ) *
        exp2pi ((k.1 : ℝ) * u)) (((u ^ 2 - |u| + 1 / 6 : ℝ) : ℂ)) := by
  have hcore {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      HasSum (fun k : NZ ↦ ((1 / (2 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2) : ℝ) : ℂ) *
          exp2pi ((k.1 : ℝ) * x)) (((x ^ 2 - x + 1 / 6 : ℝ) : ℂ)) := by
    have hB := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) le_rfl hx).mul_left
      ((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ)
    rw [show ((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
        (-(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ) *
          (bernoulliFun 2 x : ℂ)) = ((x ^ 2 - x + 1 / 6 : ℝ) : ℂ) by
      rw [bernoulliFun_two]; push_cast; rw [mul_pow, mul_pow, Complex.I_sq]
      norm_num [Nat.factorial]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring] at hB
    refine ((hasSum_subtype_iff_of_support_subset
      (s := {k : ℤ | k ≠ 0}) fun k hk h0 ↦ hk (by simp [h0])).mpr hB).congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, fourier_coe_apply, Complex.ofReal_one, div_one, exp2pi]
    rw [show Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℝ) * x : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (x : ℂ)) by congr 1; push_cast; ring]
    push_cast; ring
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]; exact hcore ⟨hu0, hu.2⟩
  · have h := hcore (x := u + 1) ⟨by linarith [hu.1], by linarith⟩
    rw [show (((u + 1) ^ 2 - (u + 1) + 1 / 6 : ℝ) : ℂ) = ((u ^ 2 - |u| + 1 / 6 : ℝ) : ℂ) by
      rw [abs_of_nonpos hu0]; push_cast; ring] at h
    exact h.congr_fun fun k ↦ congrArg _ (by rw [mul_add, mul_one, exp2pi_add_int _ k.1])

private lemma hasSum_one_div_two_pi_sq_int_ne_zero :
    HasSum (fun k : NZ ↦ (1 : ℝ) / (2 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2)) (1 / 6) :=
  Complex.hasSum_ofReal.mp <| by
    simpa [exp2pi_zero] using hasSum_fourier_bernoulli2 (u := 0) ⟨by norm_num, by norm_num⟩

private lemma hasSum_inv_sq_int_ne_zero :
    HasSum (fun k : NZ ↦ (1 : ℝ) / (k.1 : ℝ) ^ 2) (Real.pi ^ 2 / 3) := by
  convert hasSum_one_div_two_pi_sq_int_ne_zero.mul_left (2 * Real.pi ^ 2) using 1
  · ext k; field_simp [pow_ne_zero 2 Real.pi_ne_zero]
  · ring

private lemma summable_norm_fourier_bdd {g : NZ → ℂ} {C : ℝ} (hg : ∀ k, ‖g k‖ ≤ C) :
    Summable fun k : NZ ↦ ‖((1 / (2 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2) : ℝ) : ℂ) * g k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hasSum_inv_sq_int_ne_zero.summable.mul_left (C / (2 * Real.pi ^ 2)))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hg k) (by positivity)).trans_eq (by ring)

private lemma hasSum_fourier_one_sub {s x : ℝ} (hs : s = 1 ∨ s = -1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : NZ ↦ ((1 / (2 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2) : ℝ) : ℂ) *
        (1 - exp2pi (s * (k.1 : ℝ) * x))) (((x * (1 - x) : ℝ) : ℂ)) := by
  have h2 := hasSum_fourier_bernoulli2 (u := s * x) (by
    rcases hs with rfl | rfl <;> constructor <;> linarith [hx.1, hx.2])
  rw [show (s * x) ^ 2 - |s * x| + 1 / 6 = x ^ 2 - x + 1 / 6 by
    rcases hs with rfl | rfl <;> simp [abs_of_nonneg hx.1]] at h2
  convert (Complex.hasSum_ofReal.mpr hasSum_one_div_two_pi_sq_int_ne_zero).sub
    (h2.congr_fun fun k ↦ congrArg _ (congrArg exp2pi
      (show s * (k.1 : ℝ) * x = (k.1 : ℝ) * (s * x) by ring))) using 1
  · ext k; ring
  · push_cast; ring

private lemma hasSum_fourier_min_sub_mul {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : NZ ↦ ((1 / (2 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2) : ℝ) : ℂ) *
        ((1 - exp2pi (-(k.1 : ℝ) * x)) * (1 - exp2pi ((k.1 : ℝ) * y))))
      (((2 * (min x y - x * y) : ℝ) : ℂ)) := by
  have hx1 := by simpa only [neg_one_mul] using hasSum_fourier_one_sub (Or.inr rfl) hx
  have hy1 := by simpa only [one_mul] using hasSum_fourier_one_sub (Or.inl rfl) hy
  have hdiff : HasSum (fun k : NZ ↦ ((1 / (2 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2) : ℝ) : ℂ) *
      (1 - exp2pi ((k.1 : ℝ) * (y - x)))) ((((|y - x| - (y - x) ^ 2 : ℝ)) : ℂ)) := by
    convert (Complex.hasSum_ofReal.mpr hasSum_one_div_two_pi_sq_int_ne_zero).sub
      (hasSum_fourier_bernoulli2 (u := y - x)
        ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩) using 1
    · ext k; ring
    · push_cast; ring
  convert (hx1.add hy1).sub hdiff using 1
  · ext k; rw [show exp2pi ((k.1 : ℝ) * (y - x)) =
      exp2pi (-(k.1 : ℝ) * x) * exp2pi ((k.1 : ℝ) * y) by rw [← exp2pi_add]; congr 1; ring]; ring
  · rw [show 2 * (min x y - x * y) = x * (1 - x) + y * (1 - y) - (|y - x| - (y - x) ^ 2) by
      rcases le_total x y with hxy | hxy <;>
        [rw [min_eq_left hxy, abs_of_nonneg (sub_nonneg.mpr hxy)];
         rw [min_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]] <;> ring]; push_cast; ring

private lemma norm_sub_ofReal_sq (a : ℂ) (c : ℝ) :
    ((‖a - (c : ℂ)‖ ^ 2 : ℝ) : ℂ) = (a - (c : ℂ)) * (starRingEnd ℂ a - (c : ℂ)) := by
  rw [Complex.ofReal_pow, show starRingEnd ℂ a - (c : ℂ) = starRingEnd ℂ (a - (c : ℂ)) by
    simp [map_sub, Complex.conj_ofReal]]
  exact (Complex.mul_conj' (a - (c : ℂ))).symm

private lemma hasSum_weighted_boundary_fourier {N : ℕ} (w x : Fin N → ℝ)
    (hx : ∀ h, x h ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    HasSum (fun k : NZ ↦ (1 / (4 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2)) *
        ‖(∑ h : Fin N, (w h : ℂ) * (1 - exp2pi (-(k.1 : ℝ) * x h))) - (c : ℂ)‖ ^ 2)
      (c ^ 2 / 12 - c * ∑ h : Fin N, w h * (x h * (1 - x h)) +
        ∑ h : Fin N, ∑ l : Fin N, w h * w l * (min (x h) (x l) - x h * x l)) := by
  apply Complex.hasSum_ofReal.mp
  let W (k : NZ) : ℂ := ((1 / (4 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2) : ℝ) : ℂ)
  let G (s : ℝ) (k : NZ) : ℂ := ∑ h : Fin N, (w h : ℂ) * (1 - exp2pi (s * (k.1 : ℝ) * x h))
  have hconst : HasSum (fun k ↦ W k * ((c : ℂ) * (c : ℂ))) (((c ^ 2 / 12 : ℝ) : ℂ)) := by
    convert (Complex.hasSum_ofReal.mpr hasSum_one_div_two_pi_sq_int_ne_zero).mul_left
      (((c ^ 2 / 2 : ℝ) : ℂ)) using 1
    · ext k; dsimp only [W]; push_cast; ring
    · push_cast; ring
  have hlin (s : ℝ) (hs : s = 1 ∨ s = -1) : HasSum (fun k ↦ W k * ((c : ℂ) * G s k))
      (((c / 2 * ∑ h : Fin N, w h * (x h * (1 - x h)) : ℝ) : ℂ)) := by
    convert hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun h _ ↦
      ((hasSum_fourier_one_sub hs (hx h)).mul_left ((w h : ℂ) * (c : ℂ) / 2)) using 1
    · ext k; simp only [W, G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    · push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpair : HasSum (fun k ↦ W k * (G (-1) k * G 1 k))
      (((∑ h : Fin N, ∑ l : Fin N, w h * w l * (min (x h) (x l) - x h * x l) : ℝ) : ℂ)) := by
    convert hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun h _ ↦
      hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun l _ ↦
        ((hasSum_fourier_min_sub_mul (hx h) (hx l)).mul_left ((w h : ℂ) * (w l : ℂ) / 2)) using 1
    · ext k; dsimp only [W, G]; simp only [one_mul, neg_one_mul]
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    · push_cast; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  convert ((hconst.sub (hlin (-1) (Or.inr rfl))).sub (hlin 1 (Or.inl rfl))).add hpair using 1
  · ext k
    have hconj : starRingEnd ℂ (G (-1) k) = G 1 k := by
      simp only [G, map_sum, map_mul, Complex.conj_ofReal, map_sub, map_one, conj_exp2pi,
        one_mul, neg_mul, neg_neg]
    have hsq := norm_sub_ofReal_sq (G (-1) k) c; rw [hconj] at hsq
    rw [Complex.ofReal_mul, show (∑ h : Fin N, (w h : ℂ) * (1 - exp2pi (-(k.1 : ℝ) * x h))) =
      G (-1) k by simp [G], hsq]; dsimp only [W]; ring
  · push_cast; ring

private noncomputable def latticeExpSum {N : ℕ} (P : Fin N → Fin 2 → ℝ) (k₁ k₂ : ℤ) : ℂ :=
  ∑ h : Fin N, exp2pi (-((k₁ : ℝ) * P h 0 + (k₂ : ℝ) * P h 1))

private lemma l2ExtremeDiscrepancySq_two_eq_tsum {N : ℕ} {P : Fin N → Fin 2 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 2) :
    l2ExtremeDiscrepancySq P =
      (1 / (16 * Real.pi ^ 4)) * ∑' k : NZ × NZ, (1 / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2)) *
        ‖latticeExpSum P k.1.1 k.2.1 - latticeExpSum P k.1.1 0 - latticeExpSum P 0 k.2.1‖ ^ 2 := by
  have hx (h : Fin N) (i : Fin 2) : P h i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mem_unitCube.mp (hP h) i).1, (mem_unitCube.mp (hP h) i).2.le⟩
  let W (k : NZ × NZ) : ℂ :=
    ((1 / (16 * Real.pi ^ 4 * (k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2) : ℝ) : ℂ)
  let G (s : ℝ) (k : NZ × NZ) : ℂ :=
    ∑ h : Fin N, (1 - exp2pi (s * (k.1.1 : ℝ) * P h 0)) * (1 - exp2pi (s * (k.2.1 : ℝ) * P h 1))
  have hconst : HasSum (fun k ↦ W k * ((N : ℂ) * (N : ℂ))) ((((N : ℝ) ^ 2 / 144 : ℝ) : ℂ)) := by
    convert (Complex.hasSum_ofReal.mpr (hasSum_prod_nonneg hasSum_one_div_two_pi_sq_int_ne_zero
      hasSum_one_div_two_pi_sq_int_ne_zero (fun _ ↦ by positivity)
      (fun _ ↦ by positivity))).mul_left (((N : ℂ) * (N : ℂ)) / 4) using 1
    · ext k; dsimp only [W]; push_cast; ring
    · push_cast; ring
  have hlin (s : ℝ) (hs : s = 1 ∨ s = -1) : HasSum (fun k ↦ W k * ((N : ℂ) * G s k))
      ((((N : ℝ) / 4 * ∑ h : Fin N, (P h 0 * (1 - P h 0)) * (P h 1 * (1 - P h 1)) : ℝ) : ℂ)) := by
    convert hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun h _ ↦
      (hasSum_prod_norm (hasSum_fourier_one_sub hs (hx h 0)) (hasSum_fourier_one_sub hs (hx h 1))
        (summable_norm_fourier_bdd fun _ ↦ norm_one_sub_exp2pi _)
        (summable_norm_fourier_bdd fun _ ↦ norm_one_sub_exp2pi _)).mul_left ((N : ℂ) / 4) using 1
    · ext k; simp only [W, G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    · push_cast; rw [Finset.mul_sum]
  have hpair : HasSum (fun k ↦ W k * (G (-1) k * G 1 k))
      (((∑ h : Fin N, ∑ l : Fin N, (min (P h 0) (P l 0) - P h 0 * P l 0) *
          (min (P h 1) (P l 1) - P h 1 * P l 1) : ℝ) : ℂ)) := by
    have hbd (x y : ℝ) (k : NZ) :
        ‖(1 - exp2pi (-(k.1 : ℝ) * x)) * (1 - exp2pi ((k.1 : ℝ) * y))‖ ≤ 4 := by
      rw [norm_mul]; exact (mul_le_mul (norm_one_sub_exp2pi _) (norm_one_sub_exp2pi _)
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
    convert hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun h _ ↦
      hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun l _ ↦
        (hasSum_prod_norm (hasSum_fourier_min_sub_mul (hx h 0) (hx l 0))
          (hasSum_fourier_min_sub_mul (hx h 1) (hx l 1))
          (summable_norm_fourier_bdd (hbd (P h 0) (P l 0)))
          (summable_norm_fourier_bdd (hbd (P h 1) (P l 1)))).mul_left (1 / 4 : ℂ) using 1
    · ext k; dsimp only [W, G]; simp only [one_mul, neg_one_mul]
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    · push_cast; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hall : HasSum (fun k : NZ × NZ ↦
      (1 / (16 * Real.pi ^ 4 * (k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2)) *
        ‖latticeExpSum P k.1.1 k.2.1 - latticeExpSum P k.1.1 0 - latticeExpSum P 0 k.2.1‖ ^ 2)
      ((N : ℝ) ^ 2 / 144 - (N : ℝ) / 2 *
          ∑ h : Fin N, (P h 0 * (1 - P h 0)) * (P h 1 * (1 - P h 1)) +
        ∑ h : Fin N, ∑ l : Fin N,
          (min (P h 0) (P l 0) - P h 0 * P l 0) * (min (P h 1) (P l 1) - P h 1 * P l 1)) := by
    apply Complex.hasSum_ofReal.mp
    convert ((hconst.sub (hlin (-1) (Or.inr rfl))).sub (hlin 1 (Or.inl rfl))).add hpair using 1
    · ext k
      have ha_eq : G (-1) k - (N : ℂ) =
          latticeExpSum P k.1.1 k.2.1 - latticeExpSum P k.1.1 0 - latticeExpSum P 0 k.2.1 := by
        simp only [G, latticeExpSum, neg_one_mul, Int.cast_zero, zero_mul, add_zero, zero_add]
        have hexp (h : Fin N) :
            (1 - exp2pi (-(k.1.1 : ℝ) * P h 0)) * (1 - exp2pi (-(k.2.1 : ℝ) * P h 1)) =
              1 - exp2pi (-((k.1.1 : ℝ) * P h 0)) - exp2pi (-((k.2.1 : ℝ) * P h 1)) +
                exp2pi (-((k.1.1 : ℝ) * P h 0 + (k.2.1 : ℝ) * P h 1)) := by
          rw [neg_mul, neg_mul, show -((k.1.1 : ℝ) * P h 0 + (k.2.1 : ℝ) * P h 1) =
            -((k.1.1 : ℝ) * P h 0) + -((k.2.1 : ℝ) * P h 1) by ring, exp2pi_add]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
      have hconj : starRingEnd ℂ (G (-1) k) = G 1 k := by
        simp only [G, map_sum, map_mul, map_sub, map_one, conj_exp2pi, one_mul, neg_mul, neg_neg]
      have hsq := norm_sub_ofReal_sq (G (-1) k) (N : ℝ)
      rw [hconj, Complex.ofReal_natCast] at hsq
      rw [← ha_eq, Complex.ofReal_mul, hsq]; dsimp only [W]; ring
    · push_cast; ring
  rw [l2ExtremeDiscrepancySq_eq_warnock hP]; simp only [Fin.prod_univ_two]
  rw [show (N : ℝ) ^ 2 / (12 : ℝ) ^ 2 = (N : ℝ) ^ 2 / 144 by ring,
    show 2 * (N : ℝ) / (2 : ℝ) ^ 2 = (N : ℝ) / 2 by ring, ← hall.tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

private lemma l2StarDiscrepancySq_sub_extreme_two {N : ℕ} {P : Fin N → Fin 2 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 2) :
    l2StarDiscrepancySq P - l2ExtremeDiscrepancySq P =
      (∑ h : Fin N, (1 - P h 0) * (1 - P h 1) - (N : ℝ) / 4) ^ 2 +
        (∑' k₁ : NZ, (1 / (4 * Real.pi ^ 2 * (k₁.1 : ℝ) ^ 2)) *
          ‖(∑ h : Fin N, ((1 - P h 1 : ℝ) : ℂ) * (1 - exp2pi (-(k₁.1 : ℝ) * P h 0))) -
            (((N : ℝ) / 2 : ℝ) : ℂ)‖ ^ 2) +
        (∑' k₂ : NZ, (1 / (4 * Real.pi ^ 2 * (k₂.1 : ℝ) ^ 2)) *
          ‖(∑ h : Fin N, ((1 - P h 0 : ℝ) : ℂ) * (1 - exp2pi (-(k₂.1 : ℝ) * P h 1))) -
            (((N : ℝ) / 2 : ℝ) : ℂ)‖ ^ 2) := by
  have hx (i : Fin 2) (h : Fin N) : P h i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mem_unitCube.mp (hP h) i).1, (mem_unitCube.mp (hP h) i).2.le⟩
  rw [(hasSum_weighted_boundary_fourier (fun h ↦ 1 - P h 1) (fun h ↦ P h 0) (hx 0)
        ((N : ℝ) / 2)).tsum_eq,
      (hasSum_weighted_boundary_fourier (fun h ↦ 1 - P h 0) (fun h ↦ P h 1) (hx 1)
        ((N : ℝ) / 2)).tsum_eq,
      l2StarDiscrepancySq_eq_warnock hP, l2ExtremeDiscrepancySq_eq_warnock hP]
  simp only [Fin.prod_univ_two]
  let a (h : Fin N) : ℝ := 1 - P h 0; let b (h : Fin N) : ℝ := 1 - P h 1
  let g (h l : Fin N) (i : Fin 2) : ℝ := min (P h i) (P l i) - P h i * P l i
  have hsq : (∑ h : Fin N, a h * b h - (N : ℝ) / 4) ^ 2 = (N : ℝ) ^ 2 / 16 -
      (N : ℝ) / 2 * ∑ h : Fin N, a h * b h +
        ∑ h : Fin N, ∑ l : Fin N, (a h * b h) * (a l * b l) := by
    rw [sub_sq, sq, Finset.sum_mul, Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]; ring
  have hlin : ∑ h : Fin N, (1 - P h 0 ^ 2) * (1 - P h 1 ^ 2) -
      ∑ h : Fin N, P h 0 * a h * (P h 1 * b h) = ∑ h : Fin N, a h * b h +
        ∑ h : Fin N, b h * (P h 0 * a h) + ∑ h : Fin N, a h * (P h 1 * b h) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [a, b]; ring
  have hpair : ∑ h : Fin N, ∑ l : Fin N, (1 - max (P h 0) (P l 0)) * (1 - max (P h 1) (P l 1)) -
      ∑ h : Fin N, ∑ l : Fin N, g h l 0 * g h l 1 =
      ∑ h : Fin N, ∑ l : Fin N, (a h * b h) * (a l * b l) +
        ∑ h : Fin N, ∑ l : Fin N, b h * b l * g h l 0 +
        ∑ h : Fin N, ∑ l : Fin N, a h * a l * g h l 1 := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hm (u v : ℝ) : 1 - max u v = (1 - u) * (1 - v) + (min u v - u * v) := by
      rcases le_total u v with h | h <;> [rw [max_eq_right h, min_eq_left h];
        rw [max_eq_left h, min_eq_right h]] <;> ring
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      dsimp only [a, b, g]; rw [hm (P h 0) (P l 0), hm (P h 1) (P l 1)]; ring
  dsimp only [a, b, g] at hsq hlin hpair
  rw [hsq]; linear_combination -((N : ℝ) / 2) * hlin + hpair

end FourierWarnock

/-! ### 3. Exponential Sums and Congruence-Lattice Summations -/

section LatticeExpSums

private lemma exp2pi_eq_one_iff (x : ℝ) : exp2pi x = 1 ↔ ∃ n : ℤ, x = (n : ℝ) := by
  rw [exp2pi, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, by exact_mod_cast (mul_left_cancel₀
      (show (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 by simp [Real.pi_ne_zero, Complex.I_ne_zero])
      (by linear_combination hn) : (x : ℂ) = (n : ℂ))⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, by rw [hn]; push_cast; ring⟩⟩

private lemma sum_exp2pi_div_eq_ite {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ h : Fin q, exp2pi ((a : ℝ) * (h.val : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let ζ : ℂ := exp2pi ((a : ℝ) / (q : ℝ))
  have hpow (h : ℕ) : exp2pi ((a : ℝ) * (h : ℝ) / (q : ℝ)) = ζ ^ h := by
    dsimp only [ζ]; rw [exp2pi, exp2pi, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun h : ℕ ↦ exp2pi ((a : ℝ) * (h : ℝ) / (q : ℝ))) q,
    Finset.sum_congr rfl fun h _ ↦ hpow h]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [show ((q : ℤ) * m : ℤ) / (q : ℝ) = (m : ℝ) by push_cast; field_simp [hqR], exp2pi_int]
    simp [hζ1]
  · have hζne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨n, hn⟩ := (exp2pi_eq_one_iff _).mp h1
      have : a = n * (q : ℤ) := by exact_mod_cast (div_eq_iff hqR).mp hn
      exact hdvd ⟨n, by linarith⟩
    have hmul := geom_sum_mul ζ q
    rw [show ζ ^ q = 1 by rw [← hpow q, mul_div_cancel_right₀ _ hqR]; exact exp2pi_int a,
      sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζne)

private lemma expSum_planarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q) (k₁ k₂ : ℤ) :
    latticeExpSum (planarRationalLattice p q) k₁ k₂ =
      if (q : ℤ) ∣ (k₁ + k₂ * p) then (q : ℂ) else 0 := by
  rw [latticeExpSum]
  have hterm (h : Fin q) : exp2pi (-((k₁ : ℝ) * planarRationalLattice p q h 0 +
      (k₂ : ℝ) * planarRationalLattice p q h 1)) =
      exp2pi (((-(k₁ + k₂ * p) : ℤ) : ℝ) * (h.val : ℝ) / (q : ℝ)) := by
    simp only [planarRationalLattice_zero, planarRationalLattice_one, Int.fract]
    rw [show -((k₁ : ℝ) * ((h.val : ℝ) / (q : ℝ)) + (k₂ : ℝ) * ((h.val : ℝ) * (p : ℝ) / (q : ℝ) -
        (⌊(h.val : ℝ) * (p : ℝ) / (q : ℝ)⌋ : ℤ))) =
        ((-(k₁ + k₂ * p) : ℤ) : ℝ) * (h.val : ℝ) / (q : ℝ) +
          ((k₂ * ⌊(h.val : ℝ) * (p : ℝ) / (q : ℝ)⌋ : ℤ) : ℝ) by push_cast; ring, exp2pi_add_int]
  simp_rw [hterm, sum_exp2pi_div_eq_ite hq, dvd_neg]

private lemma expSum_symmPlanarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q) (k₁ k₂ : ℤ) :
    latticeExpSum (symmPlanarRationalLattice p q) k₁ k₂ =
      (if (q : ℤ) ∣ (k₁ + k₂ * p) then (q : ℂ) else 0) +
        (if (q : ℤ) ∣ (k₁ - k₂ * p) then (q : ℂ) else 0) := by
  have h : latticeExpSum (symmPlanarRationalLattice p q) k₁ k₂ =
      latticeExpSum (planarRationalLattice p q) k₁ k₂ +
        latticeExpSum (planarRationalLattice (-p) q) k₁ k₂ :=
    sum_symmPlanarRationalLattice p q (fun x ↦ exp2pi (-((k₁ : ℝ) * x 0 + (k₂ : ℝ) * x 1)))
  rw [h, expSum_planarRationalLattice hq, expSum_planarRationalLattice hq,
    show k₁ + k₂ * (-p) = k₁ - k₂ * p by ring]

private lemma norm_exp_sum_eq_norm_latticeExpSum {N : ℕ} (P : Fin N → Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin 2, (k i : ℝ) * P h i))‖ = ‖latticeExpSum P (k 0) (k 1)‖ := by
  rw [← Complex.norm_conj, latticeExpSum, map_sum]; congr 1
  exact Finset.sum_congr rfl fun h _ ↦ by
    change starRingEnd ℂ (exp2pi (∑ i : Fin 2, (k i : ℝ) * P h i)) = _
    rw [conj_exp2pi, Fin.sum_univ_two]

private lemma hasSum_ite_dvd_inv_sq {q : ℕ} (hq : 0 < q) :
    HasSum (fun k : NZ ↦ if (q : ℤ) ∣ k.1 then (1 : ℝ) / (k.1 : ℝ) ^ 2 else 0)
      (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2)) := by
  have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  let f (k : NZ) : ℝ := if (q : ℤ) ∣ k.1 then (1 : ℝ) / (k.1 : ℝ) ^ 2 else 0
  let emb : NZ → NZ := fun m ↦ ⟨m.1 * (q : ℤ), mul_ne_zero m.2 hqZ⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext <| mul_right_cancel₀ hqZ (congrArg Subtype.val h)
  rw [← hasSum_subtype_iff_of_support_subset (s := Set.range emb) fun k hk ↦ by
    by_cases hd : (q : ℤ) ∣ k.1
    · obtain ⟨m, hm⟩ := hd
      exact ⟨⟨m, fun h0 ↦ k.2 (by rw [hm, h0, mul_zero])⟩, Subtype.ext (by dsimp [emb]; linarith)⟩
    · exact absurd (by simp [hd]) hk]
  have hcomp : HasSum (f ∘ emb) (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2)) := by
    convert hasSum_inv_sq_int_ne_zero.mul_left (1 / (q : ℝ) ^ 2) using 1
    · ext m; simp only [Function.comp_apply, f, emb, dvd_mul_left, ↓reduceIte, Int.cast_mul,
        Int.cast_natCast, mul_pow]; field_simp [Nat.cast_ne_zero.mpr hq.ne']
    · ring
  exact (Equiv.ofInjective emb hinj).hasSum_iff.mp hcomp

private lemma hasSum_ite_not_dvd_inv_sq {q : ℕ} (hq : 0 < q) :
    HasSum (fun k : NZ ↦ if ¬ ((q : ℤ) ∣ k.1) then (1 : ℝ) / (k.1 : ℝ) ^ 2 else 0)
      (Real.pi ^ 2 / 3 * (1 - 1 / (q : ℝ) ^ 2)) := by
  convert hasSum_inv_sq_int_ne_zero.sub (hasSum_ite_dvd_inv_sq hq) using 1
  · ext k; by_cases hd : (q : ℤ) ∣ k.1 <;> simp [hd]
  · ring

private lemma hasSum_ite_not_dvd_mul_inv_sq {q : ℕ} (hq : 0 < q) (g : ℤ → ℝ)
    (hg : ∀ k m : ℤ, g (k + m * (q : ℤ)) = g k) (hnn : ∀ k, 0 ≤ g k) :
    HasSum (fun k : NZ ↦ if ¬ ((q : ℤ) ∣ k.1) then g k.1 / (k.1 : ℝ) ^ 2 else 0)
      ((Real.pi ^ 2 / (q : ℝ) ^ 2) *
        ∑ r ∈ Finset.Ico 1 q, g (r : ℤ) / Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let S : Set NZ := {k | ¬ ((q : ℤ) ∣ k.1)}
  let f (k : NZ) : ℝ := if ¬ ((q : ℤ) ∣ k.1) then g k.1 / (k.1 : ℝ) ^ 2 else 0
  rw [← hasSum_subtype_iff_of_support_subset (s := S) (fun k hk hd ↦ hk (by simp [hd]))]
  let e : ({r : ℕ // r ∈ Finset.Ico 1 q} × ℤ) ≃ S :=
    { toFun := fun ⟨⟨r, hr⟩, m⟩ ↦
        have hndvd : ¬ ((q : ℤ) ∣ ((r : ℤ) + m * (q : ℤ))) := fun hd ↦ by
          have hr' := Finset.mem_Ico.mp hr
          have := Nat.le_of_dvd hr'.1 (Int.ofNat_dvd.mp
            ((dvd_add_left (dvd_mul_left (q : ℤ) m)).mp hd)); omega
        ⟨⟨(r : ℤ) + m * (q : ℤ), fun h0 ↦ hndvd (by rw [h0]; exact dvd_zero _)⟩, hndvd⟩
      invFun := fun ⟨⟨k, _⟩, hndvd⟩ ↦
        ⟨⟨(k % (q : ℤ)).toNat, Finset.mem_Ico.mpr <| by
            have := Int.emod_nonneg k hqZ.ne'; have := Int.emod_lt_of_pos k hqZ
            have : k % (q : ℤ) ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0); omega⟩,
          k / (q : ℤ)⟩
      left_inv := fun ⟨⟨r, hr⟩, m⟩ ↦ by
        have hr' := Finset.mem_Ico.mp hr; ext <;> dsimp only
        · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr'.2),
            Int.toNat_natCast]
        · rw [Int.add_mul_ediv_right _ _ hqZ.ne',
            Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hr'.2), zero_add]
      right_inv := fun ⟨⟨k, _⟩, _⟩ ↦ Subtype.ext <| Subtype.ext <| by
        dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg k hqZ.ne')]
        linarith [Int.mul_ediv_add_emod k (q : ℤ)] }
  refine (e.hasSum_iff (f := f ∘ Subtype.val)).mp ?_
  have hinner (r : {r : ℕ // r ∈ Finset.Ico 1 q}) : HasSum (fun m : ℤ ↦ f (e (r, m)).1)
      ((Real.pi ^ 2 / (q : ℝ) ^ 2) *
        (g (r.1 : ℤ) / Real.sin (Real.pi * (r.1 : ℝ) / (q : ℝ)) ^ 2)) := by
    have hr' := Finset.mem_Ico.mp r.2
    convert (hasSum_int_one_div_add_sq (x := (r.1 : ℝ) / (q : ℝ)) fun k hk ↦ by
      have hZ : (r.1 : ℤ) = k * (q : ℤ) := by exact_mod_cast (div_eq_iff hqR).mp hk
      have := Nat.le_of_dvd hr'.1 (Int.ofNat_dvd.mp (⟨k, by linarith⟩ : (q : ℤ) ∣ (r.1 : ℤ)))
      omega).mul_left (g (r.1 : ℤ) / (q : ℝ) ^ 2) using 1
    · ext m; dsimp only [f]
      rw [ite_eq_left (show ¬ ((q : ℤ) ∣ (e (r, m)).1.1) from (e (r, m)).2)]
      dsimp only [e, Equiv.coe_fn_mk]; rw [hg (r.1 : ℤ) m]; push_cast
      rw [show (r.1 : ℝ) + (m : ℝ) * (q : ℝ) = (q : ℝ) * ((r.1 : ℝ) / (q : ℝ) + (m : ℝ)) by
        field_simp [hqR], mul_pow]; field_simp [hqR]
    · rw [show Real.pi * ((r.1 : ℝ) / (q : ℝ)) = Real.pi * (r.1 : ℝ) / (q : ℝ) by ring]; ring
  let F : (Σ _ : {r : ℕ // r ∈ Finset.Ico 1 q}, ℤ) → ℝ := fun x ↦ f (e (x.1, x.2)).1
  have hsig : Summable F := (summable_sigma_of_nonneg fun x ↦ by
    dsimp only [F, f]; split_ifs; exacts [le_rfl, div_nonneg (hnn _) (sq_nonneg _)]).mpr
      ⟨fun r ↦ (hinner r).summable, (hasSum_fintype _).summable⟩
  refine ((Equiv.sigmaEquivProd {r : ℕ // r ∈ Finset.Ico 1 q} ℤ).hasSum_iff
    (f := fun x ↦ f (e x).1)).mp ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort (Finset.Ico 1 q) fun r : ℕ ↦
    (Real.pi ^ 2 / (q : ℝ) ^ 2) * (g (r : ℤ) / Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2),
    ← (hsig.hasSum.sigma hinner).unique (hasSum_fintype _)]
  exact hsig.hasSum

private lemma sum_Ico_one_div_sin_sq {q : ℕ} (hq : 0 < q) :
    ∑ r ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2 =
      ((q : ℝ) ^ 2 - 1) / 3 := by
  have h1 := (hasSum_ite_not_dvd_mul_inv_sq hq (fun _ ↦ 1) (fun _ _ ↦ rfl)
    (fun _ ↦ zero_le_one)).unique (hasSum_ite_not_dvd_inv_sq hq)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  exact mul_left_cancel₀ (div_ne_zero hpi (pow_ne_zero 2 hqR)) (by rw [h1]; field_simp [hqR, hpi])

private lemma hasSum_nonMult_pair_inv_sq {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    HasSum (fun k : NZ × NZ ↦
        if ¬ ((q : ℤ) ∣ k.1.1) ∧ ¬ ((q : ℤ) ∣ k.2.1) ∧ (q : ℤ) ∣ (k.1.1 + k.2.1 * p) then
          (1 : ℝ) / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2) else 0)
      ((Real.pi ^ 4 / (q : ℝ) ^ 4) * cosecantSqLatticeSum p q) := by
  let S : Set (NZ × NZ) :=
    {k | ¬ ((q : ℤ) ∣ k.1.1) ∧ ¬ ((q : ℤ) ∣ k.2.1) ∧ (q : ℤ) ∣ (k.1.1 + k.2.1 * p)}
  rw [← hasSum_subtype_iff_of_support_subset (s := S)
    (fun k hk ↦ by by_contra h; exact hk (ite_eq_right h))]
  let e : nonMultCongruenceLattice p q ≃ S :=
    { toFun := fun ⟨⟨k₁, k₂⟩, hk⟩ ↦ ⟨(⟨k₁, hk.1⟩, ⟨k₂, hk.2.1⟩), ⟨hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2⟩⟩
      invFun := fun ⟨⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩, h⟩ ↦ ⟨(k₁, k₂), ⟨hk₁, hk₂, h.1, h.2.1, h.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl }
  have hL := (summable_nonMultCongruenceLattice_inv_sq hq hcop).hasSum
  rw [tsum_nonMultCongruenceLattice_inv_sq hq hcop] at hL
  exact e.hasSum_iff.mp (hL.congr_fun fun k ↦ by
    dsimp [e]; rw [ite_eq_left ⟨k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2⟩])

private lemma hasSum_nonMult_overlap_inv_sq {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    HasSum (fun k : NZ × NZ ↦
        if ¬ ((q : ℤ) ∣ k.1.1) ∧ ¬ ((q : ℤ) ∣ k.2.1) ∧
            (q : ℤ) ∣ (k.1.1 + k.2.1 * p) ∧ (q : ℤ) ∣ (k.1.1 - k.2.1 * p) then
          (1 : ℝ) / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2) else 0)
      (if Even q then Real.pi ^ 4 / (q : ℝ) ^ 4 else 0) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  split_ifs with heven
  · obtain ⟨d, rfl⟩ := heven
    let Q : ℤ := ((d + d : ℕ) : ℤ)
    have hd : 0 < d := by omega
    have hqZ : Q ≠ 0 := by omega
    have hp_odd : ¬ ((2 : ℤ) ∣ p) := fun h2 ↦ by
      have := Int.isUnit_iff.mp (hcop.isUnit_of_dvd' h2 ⟨(d : ℤ), by push_cast; ring⟩); omega
    let S : Set (NZ × NZ) :=
      {k | ¬ (Q ∣ k.1.1) ∧ ¬ (Q ∣ k.2.1) ∧ (Q ∣ (k.1.1 + k.2.1 * p)) ∧ (Q ∣ (k.1.1 - k.2.1 * p))}
    rw [← hasSum_subtype_iff_of_support_subset (s := S)
      (fun k hk ↦ by by_contra h; exact hk (ite_eq_right h))]
    have hhalf_eq (z : ℤ) : (¬ (Q ∣ z) ∧ Q ∣ (2 * z)) ↔ ∃ m : ℤ, z = (d : ℤ) + m * Q := by
      constructor
      · rintro ⟨hnd, ⟨t, ht⟩⟩
        have hz : z = (d : ℤ) * t := by dsimp [Q] at ht; linarith
        have : ¬ ((2 : ℤ) ∣ t) := fun ⟨u, hu⟩ ↦ hnd ⟨u, by dsimp [Q]; rw [hz, hu]; ring⟩
        have ht2 : t = 2 * ((t - 1) / 2) + 1 := by omega
        exact ⟨(t - 1) / 2, by dsimp [Q]; linear_combination hz + (d : ℤ) * ht2⟩
      · rintro ⟨m, rfl⟩
        refine ⟨fun ⟨t, ht⟩ ↦ ?_, ⟨2 * m + 1, by dsimp [Q]; ring⟩⟩
        dsimp [Q] at ht
        have : 2 * (t - m) - 1 = 0 := (mul_eq_zero.mp (by linarith :
          (d : ℤ) * (2 * (t - m) - 1) = 0)).resolve_left (by omega); omega
    let e : (ℤ × ℤ) ≃ S :=
      { toFun := fun ⟨m₁, m₂⟩ ↦
          have h1 := (hhalf_eq ((d : ℤ) + m₁ * Q)).mpr ⟨m₁, rfl⟩
          have h2 := (hhalf_eq ((d : ℤ) + m₂ * Q)).mpr ⟨m₂, rfl⟩
          ⟨(⟨_, fun h0 ↦ h1.1 (by rw [h0]; exact dvd_zero _)⟩,
            ⟨_, fun h0 ↦ h2.1 (by rw [h0]; exact dvd_zero _)⟩),
            ⟨h1.1, h2.1,
              (by obtain ⟨u, hu⟩ : (2 : ℤ) ∣ (1 + p) := by omega
                  exact ⟨u + m₁ + m₂ * p, by push_cast [Q]; linear_combination (d : ℤ) * hu⟩),
              (by obtain ⟨u, hu⟩ : (2 : ℤ) ∣ (1 - p) := by omega
                  exact ⟨u + m₁ - m₂ * p, by push_cast [Q]; linear_combination (d : ℤ) * hu⟩)⟩⟩
        invFun := fun ⟨⟨⟨k₁, _⟩, ⟨k₂, _⟩⟩, _⟩ ↦ ((k₁ - (d : ℤ)) / Q, (k₂ - (d : ℤ)) / Q)
        left_inv := fun ⟨_, _⟩ ↦ by
          ext <;> dsimp only <;> rw [add_sub_cancel_left, Int.mul_ediv_cancel _ hqZ]
        right_inv := fun ⟨⟨⟨k₁, _⟩, ⟨k₂, _⟩⟩, hP⟩ ↦ by
          obtain ⟨a, ha⟩ := hP.2.2.1; obtain ⟨b, hb⟩ := hP.2.2.2
          obtain ⟨m₁, hm₁⟩ := (hhalf_eq k₁).mp ⟨hP.1, ⟨a + b, by linarith⟩⟩
          obtain ⟨m₂, hm₂⟩ := (hhalf_eq k₂).mp ⟨hP.2.1,
            hcop.symm.dvd_of_dvd_mul_right ⟨a - b, by linarith⟩⟩
          apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;>
            simp only [hm₁, hm₂, add_sub_cancel_left, Int.mul_ediv_cancel _ hqZ] }
    have h1 := hasSum_int_one_div_add_sq (x := (1 / 2 : ℝ)) fun k hk ↦ by
      have hk2 : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
      omega
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow,
      div_one] at h1
    refine e.hasSum_iff.mp ?_
    convert (hasSum_prod_nonneg h1 h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
      (1 / ((d + d : ℕ) : ℝ) ^ 4) using 1
    · ext ⟨m₁, m₂⟩; dsimp only [Function.comp_apply]
      change (if (e (m₁, m₂)).1 ∈ S then _ else _) = _; rw [ite_eq_left (e (m₁, m₂)).2]
      dsimp only [e, Q, Equiv.coe_fn_mk]
      have hfac (m : ℤ) : (((d : ℤ) + m * ((d + d : ℕ) : ℤ) : ℤ) : ℝ) =
          ((d + d : ℕ) : ℝ) * ((1 / 2 : ℝ) + (m : ℝ)) := by push_cast; ring
      rw [hfac m₁, hfac m₂]; field_simp [hqR]
    · ring
  · convert hasSum_zero using 1; ext k; rw [ite_eq_right]
    rintro ⟨hnd1, _, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have hcop2 : IsCoprime (q : ℤ) 2 := by
      have hodd : ¬ ((2 : ℤ) ∣ (q : ℤ)) := fun ⟨d, hd⟩ ↦ heven ⟨d.toNat, by omega⟩
      exact_mod_cast (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h ↦ hodd (Int.ofNat_dvd.mpr h))).symm.isCoprime
    exact hnd1 (hcop2.dvd_of_dvd_mul_left ⟨a + b, by linarith⟩)

private lemma hasSum_symm_nonMult_inv_sq {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    HasSum (fun k : NZ × NZ ↦
        if ¬ ((q : ℤ) ∣ k.1.1) ∧ ¬ ((q : ℤ) ∣ k.2.1) then
          (1 / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2)) *
            ‖(if (q : ℤ) ∣ (k.1.1 + k.2.1 * p) then (q : ℂ) else 0) +
              (if (q : ℤ) ∣ (k.1.1 - k.2.1 * p) then (q : ℂ) else 0)‖ ^ 2 else 0)
      ((2 * Real.pi ^ 4 / (q : ℝ) ^ 2) * cosecantSqLatticeSum p q +
        if Even q then 2 * Real.pi ^ 4 / (q : ℝ) ^ 2 else 0) := by
  convert (((hasSum_nonMult_pair_inv_sq hq hcop).mul_left ((q : ℝ) ^ 2)).add
    ((hasSum_nonMult_pair_inv_sq hq hcop.neg_left).mul_left ((q : ℝ) ^ 2))).add
      ((hasSum_nonMult_overlap_inv_sq hq hcop).mul_left (2 * (q : ℝ) ^ 2)) using 1
  · ext k; rw [show k.1.1 + k.2.1 * (-p) = k.1.1 - k.2.1 * p by ring]
    by_cases h1 : (q : ℤ) ∣ k.1.1 <;> by_cases h2 : (q : ℤ) ∣ k.2.1 <;>
      try (simp [h1, h2]; done)
    by_cases hp1 : (q : ℤ) ∣ (k.1.1 + k.2.1 * p) <;>
      by_cases hp2 : (q : ℤ) ∣ (k.1.1 - k.2.1 * p) <;>
      simp [h1, h2, hp1, hp2, ← two_mul] <;> ring
  · rw [cosecantSqLatticeSum_neg_left]
    split_ifs <;> field_simp [Nat.cast_ne_zero.mpr hq.ne'] <;> ring

private lemma hasSum_dvd_and_dvd_inv_sq {q : ℕ} (hq : 0 < q) :
    HasSum (fun k : NZ × NZ ↦ (if (q : ℤ) ∣ k.1.1 then (1 : ℝ) / (k.1.1 : ℝ) ^ 2 else 0) *
        (if (q : ℤ) ∣ k.2.1 then (1 : ℝ) / (k.2.1 : ℝ) ^ 2 else 0))
      (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2) * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2))) :=
  hasSum_prod_nonneg (hasSum_ite_dvd_inv_sq hq) (hasSum_ite_dvd_inv_sq hq)
    (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> positivity)

private lemma hasSum_dvd_or_dvd_inv_sq {q : ℕ} (hq : 0 < q) :
    HasSum (fun k : NZ × NZ ↦ if (q : ℤ) ∣ k.1.1 ∨ (q : ℤ) ∣ k.2.1 then
        (1 : ℝ) / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2) else 0)
      (Real.pi ^ 4 / 9 * (2 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 4)) := by
  convert (hasSum_prod_nonneg hasSum_inv_sq_int_ne_zero hasSum_inv_sq_int_ne_zero
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).sub
    (hasSum_prod_nonneg (hasSum_ite_not_dvd_inv_sq hq) (hasSum_ite_not_dvd_inv_sq hq)
      (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> positivity)) using 1
  · ext k; by_cases h1 : (q : ℤ) ∣ k.1.1 <;> by_cases h2 : (q : ℤ) ∣ k.2.1 <;>
      simp [h1, h2] <;> ring
  · ring

end LatticeExpSums

/-! ### 4. Periodic and Extreme $L_2$ Discrepancy Formulas -/

section PeriodicAndExtreme

private lemma dvd_mul_iff_of_coprime {p q : ℤ} (hcop : IsCoprime p q) (k : ℤ) :
    q ∣ k * p ↔ q ∣ k :=
  ⟨fun hd ↦ hcop.symm.dvd_of_dvd_mul_right hd, fun hd ↦ dvd_mul_of_dvd_left hd p⟩

private lemma dvd_add_mul_iff_left {p q k₁ k₂ : ℤ} (hcop : IsCoprime p q) (h1 : q ∣ k₁) :
    q ∣ (k₁ + k₂ * p) ↔ q ∣ k₂ := (dvd_add_right h1).trans (dvd_mul_iff_of_coprime hcop k₂)

private lemma dvd_sub_mul_iff_left {p q k₁ k₂ : ℤ} (hcop : IsCoprime p q) (h1 : q ∣ k₁) :
    q ∣ (k₁ - k₂ * p) ↔ q ∣ k₂ := (dvd_sub_right h1).trans (dvd_mul_iff_of_coprime hcop k₂)

private lemma dvd_add_mul_iff_right {p q k₁ k₂ : ℤ} (h2 : q ∣ k₂) :
    q ∣ (k₁ + k₂ * p) ↔ q ∣ k₁ := dvd_add_left (dvd_mul_of_dvd_left h2 p)

private lemma dvd_sub_mul_iff_right {p q k₁ k₂ : ℤ} (h2 : q ∣ k₂) :
    q ∣ (k₁ - k₂ * p) ↔ q ∣ k₁ := dvd_sub_left (dvd_mul_of_dvd_left h2 p)

private lemma tsum_axis_dvd_inv_sq {q : ℕ} (hq : 0 < q) {c : ℤ} (hc : IsCoprime c (q : ℤ))
    (m : ℂ) :
    ∑' k : NZ, (1 / (k.1 : ℝ) ^ 2) * ‖if (q : ℤ) ∣ k.1 * c then m else 0‖ ^ 2 =
      ‖m‖ ^ 2 * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2)) := by
  rw [← ((hasSum_ite_dvd_inv_sq hq).mul_left (‖m‖ ^ 2)).tsum_eq]
  refine tsum_congr fun k ↦ ?_; by_cases hk : (q : ℤ) ∣ k.1
  · simp only [hk, (dvd_mul_iff_of_coprime hc k.1).mpr hk, ↓reduceIte]; ring
  · simp [hk, (dvd_mul_iff_of_coprime hc k.1).not.mpr hk]

private lemma l2PeriodicDiscrepancySq_two_split {N : ℕ} {P : Fin N → Fin 2 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 2) :
    l2PeriodicDiscrepancySq P =
      (1 / (6 * Real.pi ^ 2)) *
        (∑' k₁ : NZ, (1 / (k₁.1 : ℝ) ^ 2) * ‖latticeExpSum P k₁.1 0‖ ^ 2) +
      (1 / (6 * Real.pi ^ 2)) *
        (∑' k₂ : NZ, (1 / (k₂.1 : ℝ) ^ 2) * ‖latticeExpSum P 0 k₂.1‖ ^ 2) +
      (1 / (4 * Real.pi ^ 4)) * (∑' k : NZ × NZ,
        (1 / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2)) * ‖latticeExpSum P k.1.1 k.2.1‖ ^ 2) := by
  rw [l2PeriodicDiscrepancySq_eq_tsum_exp hP]
  let F (k : {k : Fin 2 → ℤ // k ≠ 0}) : ℝ := (1 / (zinterhofWeight k.1) ^ 2) *
    ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin 2, (k.1 i : ℝ) * P h i))‖ ^ 2
  change (1 / (3 : ℝ) ^ 2) * ∑' k, F k = _
  let e : (NZ ⊕ NZ) ⊕ (NZ × NZ) ≃ {k : Fin 2 → ℤ // k ≠ 0} :=
    { toFun := Sum.elim (Sum.elim
          (fun k₁ ↦ ⟨![k₁.1, 0], fun h ↦ k₁.2 (by simpa using congr_fun h 0)⟩)
          (fun k₂ ↦ ⟨![0, k₂.1], fun h ↦ k₂.2 (by simpa using congr_fun h 1)⟩))
        (fun k ↦ ⟨![k.1.1, k.2.1], fun h ↦ k.1.2 (by simpa using congr_fun h 0)⟩)
      invFun := fun k ↦
        if h1 : k.1 0 = 0 then
          Sum.inl (Sum.inr ⟨k.1 1, fun h2 ↦ k.2 (funext fun i ↦ by fin_cases i <;> assumption)⟩)
        else if h2 : k.1 1 = 0 then Sum.inl (Sum.inl ⟨k.1 0, h1⟩)
        else Sum.inr (⟨k.1 0, h1⟩, ⟨k.1 1, h2⟩)
      left_inv := by rintro ((⟨a, ha⟩ | ⟨b, hb⟩) | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩) <;> simp [*]
      right_inv := fun k ↦ by
        dsimp only []; split_ifs <;> (apply Subtype.ext; ext i; fin_cases i <;> simp [*]) }
  rw [← e.tsum_eq F]
  have hsum : Summable (F ∘ e) := (summable_zinterhof_exp P).comp_injective e.injective
  have hsumL : Summable ((F ∘ e) ∘ Sum.inl) := hsum.comp_injective Sum.inl_injective
  rw [show (∑' x, F (e x)) = ∑' x, (F ∘ e) x from rfl,
    Summable.tsum_sum hsumL (hsum.comp_injective Sum.inr_injective),
    show (∑' x, (F ∘ e) (Sum.inl x)) = ∑' x, ((F ∘ e) ∘ Sum.inl) x from rfl,
    Summable.tsum_sum (hsumL.comp_injective Sum.inl_injective)
      (hsumL.comp_injective Sum.inr_injective)]
  have hweight (n : ℤ) (hn : n ≠ 0) :
      1 / (zinterhofWeight1D n) ^ 2 = 3 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
    rw [zinterhofWeight1D_of_ne_zero hn, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      one_div_div, mul_pow, mul_pow, sq_abs]
    field_simp [pow_ne_zero 2 Real.pi_ne_zero, pow_ne_zero 2 (Int.cast_ne_zero (α := ℝ).mpr hn)]
    ring
  have hF (a b : ℤ) (hab : ![a, b] ≠ 0) : F ⟨![a, b], hab⟩ =
      (1 / (zinterhofWeight1D a) ^ 2) * (1 / (zinterhofWeight1D b) ^ 2) *
        ‖latticeExpSum P a b‖ ^ 2 := by
    simp only [F, norm_exp_sum_eq_norm_latticeExpSum, zinterhofWeight_def, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow]; ring
  rw [show ∑' k₁, ((F ∘ e) ∘ Sum.inl) (Sum.inl k₁) = (3 / (2 * Real.pi ^ 2)) *
        ∑' k₁ : NZ, (1 / (k₁.1 : ℝ) ^ 2) * ‖latticeExpSum P k₁.1 0‖ ^ 2 by
      rw [← tsum_mul_left]; exact tsum_congr fun k₁ ↦ by
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Sum.elim_inl, hF,
          zinterhofWeight1D_zero, hweight k₁.1 k₁.2]; ring,
    show ∑' k₂, ((F ∘ e) ∘ Sum.inl) (Sum.inr k₂) = (3 / (2 * Real.pi ^ 2)) *
        ∑' k₂ : NZ, (1 / (k₂.1 : ℝ) ^ 2) * ‖latticeExpSum P 0 k₂.1‖ ^ 2 by
      rw [← tsum_mul_left]; exact tsum_congr fun k₂ ↦ by
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hF,
          zinterhofWeight1D_zero, hweight k₂.1 k₂.2]; ring,
    show ∑' k, (F ∘ e) (Sum.inr k) = (9 / (4 * Real.pi ^ 4)) *
        ∑' k : NZ × NZ, (1 / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2)) *
          ‖latticeExpSum P k.1.1 k.2.1‖ ^ 2 by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Sum.elim_inr, hF,
          hweight k.1.1 k.1.2, hweight k.2.1 k.2.2]; ring]; ring

/-- Exact periodic $L_2$ discrepancy formula for $\mathcal{L}(p, q)$ when $q > 0$ and
$\gcd(p, q) = 1$. -/
theorem l2PeriodicDiscrepancySq_planarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    l2PeriodicDiscrepancySq (planarRationalLattice p q) =
      1 / (4 * (q : ℝ) ^ 2) * cosecantSqLatticeSum p q + 1 / 9 + 1 / (36 * (q : ℝ) ^ 2) := by
  rw [l2PeriodicDiscrepancySq_two_split (planarRationalLattice_mem_unitCube hq)]
  have haxis1 : ∑' k₁ : NZ, (1 / (k₁.1 : ℝ) ^ 2) *
      ‖latticeExpSum (planarRationalLattice p q) k₁.1 0‖ ^ 2 =
      ‖(q : ℂ)‖ ^ 2 * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2)) := by
    simpa [expSum_planarRationalLattice hq] using tsum_axis_dvd_inv_sq hq isCoprime_one_left (q : ℂ)
  have haxis2 : ∑' k₂ : NZ, (1 / (k₂.1 : ℝ) ^ 2) *
      ‖latticeExpSum (planarRationalLattice p q) 0 k₂.1‖ ^ 2 =
      ‖(q : ℂ)‖ ^ 2 * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2)) := by
    simpa [expSum_planarRationalLattice hq] using tsum_axis_dvd_inv_sq hq hcop (q : ℂ)
  have hboth : ∑' k : NZ × NZ, (1 / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2)) *
        ‖latticeExpSum (planarRationalLattice p q) k.1.1 k.2.1‖ ^ 2 =
      (q : ℝ) ^ 2 * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2) * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2))) +
        (q : ℝ) ^ 2 * ((Real.pi ^ 4 / (q : ℝ) ^ 4) * cosecantSqLatticeSum p q) := by
    rw [← (((hasSum_dvd_and_dvd_inv_sq hq).mul_left ((q : ℝ) ^ 2)).add
      ((hasSum_nonMult_pair_inv_sq hq hcop).mul_left ((q : ℝ) ^ 2))).tsum_eq]
    refine tsum_congr fun k ↦ ?_; rw [expSum_planarRationalLattice hq]
    by_cases h1 : (q : ℤ) ∣ k.1.1 <;> by_cases h2 : (q : ℤ) ∣ k.2.1
    · simp [h1, h2, dvd_add_mul_iff_left hcop h1]; ring
    · simp [h1, h2, dvd_add_mul_iff_left hcop h1]
    · simp [h1, h2, dvd_add_mul_iff_right h2]
    · by_cases hd : (q : ℤ) ∣ (k.1.1 + k.2.1 * p) <;> simp [h1, h2, hd]; ring
  rw [haxis1, haxis2, hboth, Complex.norm_natCast]
  field_simp [Nat.cast_ne_zero.mpr hq.ne', pow_ne_zero 2 Real.pi_ne_zero]; ring

/-- Exact periodic $L_2$ discrepancy formula for $\widetilde{\mathcal{L}}(p, q)$ when $q > 0$
and $\gcd(p, q) = 1$. -/
theorem l2PeriodicDiscrepancySq_symmPlanarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    l2PeriodicDiscrepancySq (symmPlanarRationalLattice p q) =
      1 / (2 * (q : ℝ) ^ 2) * cosecantSqLatticeSum p q + 4 / 9 + 1 / (9 * (q : ℝ) ^ 2) +
        if Even q then 1 / (2 * (q : ℝ) ^ 2) else 0 := by
  rw [l2PeriodicDiscrepancySq_two_split (symmPlanarRationalLattice_mem_unitCube hq)]
  have hite (P : Prop) [Decidable P] :
      (if P then (q : ℂ) else 0) + (if P then (q : ℂ) else 0) = if P then 2 * (q : ℂ) else 0 := by
    split_ifs <;> ring
  have haxis1 : ∑' k₁ : NZ, (1 / (k₁.1 : ℝ) ^ 2) *
      ‖latticeExpSum (symmPlanarRationalLattice p q) k₁.1 0‖ ^ 2 =
      ‖(2 * (q : ℂ))‖ ^ 2 * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2)) := by
    simpa [expSum_symmPlanarRationalLattice hq, hite] using
      tsum_axis_dvd_inv_sq hq isCoprime_one_left (2 * (q : ℂ))
  have haxis2 : ∑' k₂ : NZ, (1 / (k₂.1 : ℝ) ^ 2) *
      ‖latticeExpSum (symmPlanarRationalLattice p q) 0 k₂.1‖ ^ 2 =
      ‖(2 * (q : ℂ))‖ ^ 2 * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2)) := by
    simpa [expSum_symmPlanarRationalLattice hq, dvd_neg, hite] using
      tsum_axis_dvd_inv_sq hq hcop (2 * (q : ℂ))
  have hboth : ∑' k : NZ × NZ, (1 / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2)) *
        ‖latticeExpSum (symmPlanarRationalLattice p q) k.1.1 k.2.1‖ ^ 2 =
      4 * (q : ℝ) ^ 2 * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2) * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2))) +
        ((2 * Real.pi ^ 4 / (q : ℝ) ^ 2) * cosecantSqLatticeSum p q +
          if Even q then 2 * Real.pi ^ 4 / (q : ℝ) ^ 2 else 0) := by
    rw [← (((hasSum_dvd_and_dvd_inv_sq hq).mul_left (4 * (q : ℝ) ^ 2)).add
      (hasSum_symm_nonMult_inv_sq hq hcop)).tsum_eq]
    refine tsum_congr fun k ↦ ?_; rw [expSum_symmPlanarRationalLattice hq]
    by_cases h1 : (q : ℤ) ∣ k.1.1 <;> by_cases h2 : (q : ℤ) ∣ k.2.1
    · simp [h1, h2, dvd_add_mul_iff_left hcop h1, dvd_sub_mul_iff_left hcop h1, ← two_mul]; ring
    · simp [h1, h2, dvd_add_mul_iff_left hcop h1, dvd_sub_mul_iff_left hcop h1]
    · simp [h1, h2, dvd_add_mul_iff_right h2, dvd_sub_mul_iff_right h2]
    · simp [h1, h2]
  rw [haxis1, haxis2, hboth, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  split_ifs <;> field_simp [Nat.cast_ne_zero.mpr hq.ne', pow_ne_zero 2 Real.pi_ne_zero] <;> ring

/-- Exact extreme $L_2$ discrepancy formula for $\mathcal{L}(p, q)$ when $q > 0$ and
$\gcd(p, q) = 1$. -/
theorem l2ExtremeDiscrepancySq_planarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    l2ExtremeDiscrepancySq (planarRationalLattice p q) =
      1 / (16 * (q : ℝ) ^ 2) * cosecantSqLatticeSum p q + 1 / 72 - 1 / (144 * (q : ℝ) ^ 2) := by
  rw [l2ExtremeDiscrepancySq_two_eq_tsum (planarRationalLattice_mem_unitCube hq),
    show ∑' k : NZ × NZ, (1 / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2)) *
        ‖latticeExpSum (planarRationalLattice p q) k.1.1 k.2.1 -
          latticeExpSum (planarRationalLattice p q) k.1.1 0 -
          latticeExpSum (planarRationalLattice p q) 0 k.2.1‖ ^ 2 =
      (q : ℝ) ^ 2 * (Real.pi ^ 4 / 9 * (2 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 4)) +
        (q : ℝ) ^ 2 * ((Real.pi ^ 4 / (q : ℝ) ^ 4) * cosecantSqLatticeSum p q) by
      rw [← (((hasSum_dvd_or_dvd_inv_sq hq).mul_left ((q : ℝ) ^ 2)).add
        ((hasSum_nonMult_pair_inv_sq hq hcop).mul_left ((q : ℝ) ^ 2))).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp only [expSum_planarRationalLattice hq, zero_mul, add_zero, zero_add]
      by_cases h1 : (q : ℤ) ∣ k.1.1
      · by_cases h2 : (q : ℤ) ∣ k.2.1 <;>
          simp [h1, h2, dvd_mul_iff_of_coprime hcop, dvd_add_mul_iff_left hcop h1] <;> ring
      · by_cases h2 : (q : ℤ) ∣ k.2.1
        · simp [h1, h2, dvd_mul_iff_of_coprime hcop, dvd_add_mul_iff_right h2]; ring
        · by_cases hd : (q : ℤ) ∣ (k.1.1 + k.2.1 * p) <;>
            simp [h1, h2, dvd_mul_iff_of_coprime hcop, hd]; ring]
  field_simp [Nat.cast_ne_zero.mpr hq.ne', pow_ne_zero 2 Real.pi_ne_zero]; ring

/-- Affine relation between periodic and extreme $L_2$ discrepancies of $\mathcal{L}(p, q)$
when $q > 0$ and $\gcd(p, q) = 1$. -/
theorem l2PeriodicDiscrepancySq_planarRationalLattice_eq_four_mul_extreme {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : IsCoprime p (q : ℤ)) :
    l2PeriodicDiscrepancySq (planarRationalLattice p q) =
      4 * l2ExtremeDiscrepancySq (planarRationalLattice p q) + 1 / 18 + 1 / (18 * (q : ℝ) ^ 2) := by
  rw [l2PeriodicDiscrepancySq_planarRationalLattice hq hcop,
    l2ExtremeDiscrepancySq_planarRationalLattice hq hcop]; ring

/-- Exact extreme $L_2$ discrepancy formula for $\widetilde{\mathcal{L}}(p, q)$ when $q > 0$
and $\gcd(p, q) = 1$. -/
theorem l2ExtremeDiscrepancySq_symmPlanarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    l2ExtremeDiscrepancySq (symmPlanarRationalLattice p q) =
      1 / (8 * (q : ℝ) ^ 2) * cosecantSqLatticeSum p q + 1 / 18 - 1 / (36 * (q : ℝ) ^ 2) +
        if Even q then 1 / (8 * (q : ℝ) ^ 2) else 0 := by
  rw [l2ExtremeDiscrepancySq_two_eq_tsum (symmPlanarRationalLattice_mem_unitCube hq),
    show ∑' k : NZ × NZ, (1 / ((k.1.1 : ℝ) ^ 2 * (k.2.1 : ℝ) ^ 2)) *
        ‖latticeExpSum (symmPlanarRationalLattice p q) k.1.1 k.2.1 -
          latticeExpSum (symmPlanarRationalLattice p q) k.1.1 0 -
          latticeExpSum (symmPlanarRationalLattice p q) 0 k.2.1‖ ^ 2 =
      4 * (q : ℝ) ^ 2 * (Real.pi ^ 4 / 9 * (2 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 4)) +
        ((2 * Real.pi ^ 4 / (q : ℝ) ^ 2) * cosecantSqLatticeSum p q +
          if Even q then 2 * Real.pi ^ 4 / (q : ℝ) ^ 2 else 0) by
      rw [← (((hasSum_dvd_or_dvd_inv_sq hq).mul_left (4 * (q : ℝ) ^ 2)).add
        (hasSum_symm_nonMult_inv_sq hq hcop)).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp only [expSum_symmPlanarRationalLattice hq, zero_mul, add_zero, sub_zero, zero_add,
        zero_sub, dvd_neg]
      by_cases h1 : (q : ℤ) ∣ k.1.1
      · by_cases h2 : (q : ℤ) ∣ k.2.1 <;> simp [h1, h2, dvd_mul_iff_of_coprime hcop,
          dvd_add_mul_iff_left hcop h1, dvd_sub_mul_iff_left hcop h1, ← two_mul] <;> ring
      · by_cases h2 : (q : ℤ) ∣ k.2.1
        · simp [h1, h2, dvd_mul_iff_of_coprime hcop, dvd_add_mul_iff_right h2,
            dvd_sub_mul_iff_right h2, ← two_mul]; ring
        · simp [h1, h2, dvd_mul_iff_of_coprime hcop]]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  split_ifs <;> field_simp [hqR, pow_ne_zero 2 Real.pi_ne_zero] <;> ring

end PeriodicAndExtreme

/-! ### 5. Boundary Modes and Standard $L_2$ Discrepancy Formulas -/

section StarDiscrepancy

private lemma sin_pi_mul_div_ne_zero {q : ℕ} (hq : 0 < q) {c : ℤ} (hnd : ¬ ((q : ℤ) ∣ c)) :
    Real.sin (Real.pi * (c : ℝ) / (q : ℝ)) ≠ 0 := by
  intro h; rw [Real.sin_eq_zero_iff] at h; rcases h with ⟨k, hk⟩
  have hc : (c : ℝ) / (q : ℝ) = (k : ℝ) :=
    mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hk)
  have hZ : c = k * (q : ℤ) := by exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hq.ne')).mp hc
  exact hnd ⟨k, by linarith⟩

private lemma sin_pi_mul_coprime_ne_zero {q r : ℕ} {c : ℤ} (hq : 0 < q)
    (hcop : IsCoprime c (q : ℤ)) (hr : r ∈ Finset.Ico 1 q) :
    Real.sin (Real.pi * (r : ℝ) * (c : ℝ) / (q : ℝ)) ≠ 0 := by
  have hr' := Finset.mem_Ico.mp hr
  have h := sin_pi_mul_div_ne_zero hq (c := (r : ℤ) * c) fun hd ↦ by
    have := Nat.le_of_dvd hr'.1 (Int.ofNat_dvd.mp ((dvd_mul_iff_of_coprime hcop r).mp hd)); omega
  rwa [show Real.pi * (((r : ℤ) * c : ℤ) : ℝ) / (q : ℝ) =
    Real.pi * (r : ℝ) * (c : ℝ) / (q : ℝ) by push_cast; ring] at h

private def mulModEquiv {p u v : ℤ} {q : ℕ} (hq : 0 < q) (huv : u * p + v * (q : ℤ) = 1) :
    Fin q ≃ Fin q :=
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hlt (a : ℤ) : (a % (q : ℤ)).toNat < q := by
    have := Int.emod_nonneg a hqZ.ne'; have := Int.emod_lt_of_pos a hqZ; omega
  have hinv (a b : ℤ) (hab : a * b + v * (q : ℤ) = 1) (k : Fin q) :
      ((((k.val : ℤ) * a % (q : ℤ)).toNat : ℤ) * b % (q : ℤ)).toNat = k.val := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne'), Int.mul_emod, Int.emod_emod,
      ← Int.mul_emod, show (k.val : ℤ) * a * b = (k.val : ℤ) + (-(k.val : ℤ) * v) * (q : ℤ) by
        linear_combination (k.val : ℤ) * hab, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast k.isLt), Int.toNat_natCast]
  { toFun := fun k ↦ ⟨((k.val : ℤ) * p % (q : ℤ)).toNat, hlt _⟩
    invFun := fun j ↦ ⟨((j.val : ℤ) * u % (q : ℤ)).toNat, hlt _⟩
    left_inv := fun k ↦ Fin.ext (hinv p u (by linarith) k)
    right_inv := fun j ↦ Fin.ext (hinv u p huv j) }

private lemma fract_mul_div_eq_mulModEquiv {p u v : ℤ} {q : ℕ} (hq : 0 < q)
    (huv : u * p + v * (q : ℤ) = 1) (k : Fin q) :
    Int.fract ((k.val : ℝ) * (p : ℝ) / (q : ℝ)) = ((mulModEquiv hq huv k).val : ℝ) / (q : ℝ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  set r : ℤ := ((k.val : ℤ) * p) % (q : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqZ.ne'
  rw [show (k.val : ℝ) * (p : ℝ) / (q : ℝ) =
      (r : ℝ) / (q : ℝ) + (((k.val : ℤ) * p / (q : ℤ) : ℤ) : ℝ) by
    have hR : (k.val : ℝ) * (p : ℝ) =
        (r : ℝ) + (q : ℝ) * (((k.val : ℤ) * p / (q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by linarith [Int.mul_ediv_add_emod ((k.val : ℤ) * p) (q : ℤ)] :
        (k.val : ℤ) * p = r + (q : ℤ) * ((k.val : ℤ) * p / (q : ℤ)))
    field_simp [Nat.cast_ne_zero.mpr hq.ne']; linarith, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨div_nonneg (by exact_mod_cast hr0) (Nat.cast_nonneg q),
      (div_lt_one (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast Int.emod_lt_of_pos _ hqZ)⟩]
  simp only [mulModEquiv, Equiv.coe_fn_mk]
  rw [show ((r.toNat : ℕ) : ℝ) = (r : ℝ) by exact_mod_cast Int.toNat_of_nonneg hr0]

private lemma sum_div_fin_eq {q : ℕ} (hq : 0 < q) :
    ∑ h : Fin q, (h.val : ℝ) / (q : ℝ) = ((q : ℝ) - 1) / 2 := by
  have hnat (n : ℕ) : 2 * ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) q]
  have := hnat q; field_simp [Nat.cast_ne_zero.mpr hq.ne']; linarith

private lemma boundaryMode00_planarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    ∑ h : Fin q, (1 - planarRationalLattice p q h 0) * (1 - planarRationalLattice p q h 1) -
        (q : ℝ) / 4 = (GaussSum.dedekindSum p (q : ℤ) : ℝ) + 3 / 4 := by
  obtain ⟨u, v, huv⟩ := hcop
  let X (h : Fin q) : ℝ := planarRationalLattice p q h 0
  let Y (h : Fin q) : ℝ := planarRationalLattice p q h 1
  have hx : ∑ h : Fin q, (1 / 2 - X h) = 1 / 2 := by
    simp [X, Finset.sum_sub_distrib, sum_div_fin_eq hq]; ring
  have hy : ∑ h : Fin q, (1 / 2 - Y h) = 1 / 2 := by
    simp only [Y, planarRationalLattice_one, fract_mul_div_eq_mulModEquiv hq huv,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Equiv.sum_comp (mulModEquiv hq huv) (fun j : Fin q ↦ (j.val : ℝ) / (q : ℝ)),
      sum_div_fin_eq hq]; ring
  have hxy : ∑ h : Fin q, (1 / 2 - X h) * (1 / 2 - Y h) =
      (GaussSum.dedekindSum p (q : ℤ) : ℝ) + 1 / 4 := by
    simp only [X, Y, planarRationalLattice_zero, planarRationalLattice_one]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      (1 / 2 - (k : ℝ) / (q : ℝ)) * (1 / 2 - Int.fract ((k : ℝ) * (p : ℝ) / (q : ℝ)))) q,
      show Finset.range q = insert 0 (Finset.Ico 1 q) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_div, Int.fract_zero]
    have hfr := sum_half_sub_fract_eq_dedekindSum (p := p) hq ⟨u, v, huv⟩
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg q),
        (div_lt_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_lt.mpr (Finset.mem_Ico.mp hk).2)⟩]] at hfr
    rw [hfr]; ring
  change ∑ h : Fin q, (1 - X h) * (1 - Y h) - (q : ℝ) / 4 = _
  rw [show ∑ h : Fin q, (1 - X h) * (1 - Y h) - (q : ℝ) / 4 =
      (1 / 2) * ∑ h : Fin q, (1 / 2 - X h) + (1 / 2) * ∑ h : Fin q, (1 / 2 - Y h) +
      ∑ h : Fin q, (1 / 2 - X h) * (1 / 2 - Y h) by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      show (q : ℝ) / 4 = ∑ _h : Fin q, (1 / 4 : ℝ) by simp [div_eq_mul_inv],
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hx, hy, hxy]; ring

private lemma weighted_root_sum {q : ℕ} (hq : 0 < q) {c : ℤ} (hnd : ¬ ((q : ℤ) ∣ c)) :
    (1 / 2 : ℂ) + ∑ j : Fin q, (((j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) *
        exp2pi (-((c : ℝ) * (j.val : ℝ) / (q : ℝ))) =
      (Complex.I / 2) * ((Real.cos (Real.pi * (c : ℝ) / (q : ℝ)) /
        Real.sin (Real.pi * (c : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let ζ : ℂ := exp2pi (-(c : ℝ) / (q : ℝ))
  have hpow (j : ℕ) : exp2pi (-((c : ℝ) * (j : ℝ) / (q : ℝ))) = ζ ^ j := by
    dsimp only [ζ]; rw [exp2pi, exp2pi, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨n, hn⟩ := (exp2pi_eq_one_iff _).mp h1
    have hZ : -c = n * (q : ℤ) := by exact_mod_cast (div_eq_iff hqR).mp hn
    exact hnd ⟨-n, by linarith⟩
  have hζq : ζ ^ q = 1 := by
    rw [← hpow q, show -((c : ℝ) * (q : ℝ) / (q : ℝ)) = ((-c : ℤ) : ℝ) by
      push_cast; field_simp [hqR], exp2pi_int]
  have hgeom : ∑ j ∈ Finset.range q, ζ ^ j = 0 :=
    (mul_eq_zero.mp (by rw [geom_sum_mul, hζq, sub_self])).resolve_right (sub_ne_zero.mpr hζne)
  have hind (n : ℕ) : (1 - ζ) * ∑ j ∈ Finset.range n, (j : ℂ) * ζ ^ j + (n : ℂ) * ζ ^ n =
      (∑ j ∈ Finset.range n, ζ ^ j) + ζ ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, pow_succ]
      push_cast; linear_combination ih
  have hsum : (1 - ζ) * ((1 / 2 : ℂ) + ∑ j : Fin q, (((j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) *
      exp2pi (-((c : ℝ) * (j.val : ℝ) / (q : ℝ)))) = -(1 + ζ) / 2 := by
    have hq_id := hind q; rw [hζq, hgeom] at hq_id
    rw [show ∑ j : Fin q, (((j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) *
        exp2pi (-((c : ℝ) * (j.val : ℝ) / (q : ℝ))) =
        (1 / (q : ℂ)) * ∑ j ∈ Finset.range q, (j : ℂ) * ζ ^ j by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (((j : ℝ) / (q : ℝ) : ℝ) : ℂ) *
        exp2pi (-((c : ℝ) * (j : ℝ) / (q : ℝ)))) q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hpow j]; push_cast; ring]
    field_simp [Nat.cast_ne_zero.mpr hq.ne']; linear_combination 2 * hq_id
  set θ : ℝ := Real.pi * (c : ℝ) / (q : ℝ)
  let eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have heθζ : eθ * ζ = Complex.exp (-(θ : ℂ) * Complex.I) := by
    dsimp only [eθ, ζ, exp2pi, θ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsin : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sin_pi_mul_div_ne_zero hq hnd)
  refine mul_left_cancel₀ (sub_ne_zero.mpr hζne.symm) (hsum.trans ?_)
  symm; apply mul_left_cancel₀ (Complex.exp_ne_zero ((θ : ℂ) * Complex.I))
  change eθ * ((1 - ζ) * _) = eθ * _
  rw [← mul_assoc, show eθ * (1 - ζ) = 2 * Complex.I * (Real.sin θ : ℂ) by
      rw [mul_sub, mul_one, heθζ, Complex.ofReal_sin, Complex.sin]
      field_simp [show (2 * Complex.I : ℂ) ≠ 0 by simp]; rw [Complex.I_sq]; ring,
    show eθ * (-(1 + ζ) / 2) = -(Real.cos θ : ℂ) by
      rw [show eθ * (-(1 + ζ) / 2) = -(eθ + eθ * ζ) / 2 by ring, heθζ,
        Complex.ofReal_cos, Complex.cos]; ring,
    Complex.ofReal_div]; field_simp [hsin]; rw [Complex.I_sq]; ring

private noncomputable def boundaryModeVal (q : ℕ) (c k : ℤ) : ℂ :=
  if (q : ℤ) ∣ k then -(((q : ℝ) / 2 : ℝ) : ℂ)
  else (Complex.I / 2) * ((Real.cos (Real.pi * ((k * c : ℤ) : ℝ) / (q : ℝ)) /
    Real.sin (Real.pi * ((k * c : ℤ) : ℝ) / (q : ℝ)) : ℝ) : ℂ)

private lemma boundaryMode_root_sum {q : ℕ} (hq : 0 < q) {c : ℤ} (hcop : IsCoprime c (q : ℤ))
    (k : ℤ) :
    (∑ j : Fin q, ((1 - (j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) *
        (1 - exp2pi (-(((k * c : ℤ) : ℝ) * (j.val : ℝ) / (q : ℝ))))) -
      (((q : ℝ) / 2 : ℝ) : ℂ) = boundaryModeVal q c k := by
  have h1sum : ∑ j : Fin q, ((1 - (j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) =
      (((q : ℝ) / 2 + 1 / 2 : ℝ) : ℂ) := by
    exact_mod_cast (by simp [Finset.sum_sub_distrib, sum_div_fin_eq hq]; ring :
      ∑ j : Fin q, (1 - (j.val : ℝ) / (q : ℝ)) = (q : ℝ) / 2 + 1 / 2)
  let E (j : Fin q) : ℂ := exp2pi (-(((k * c : ℤ) : ℝ) * (j.val : ℝ) / (q : ℝ)))
  change (∑ j : Fin q, ((1 - (j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * (1 - E j)) - _ = _
  rw [show (∑ j : Fin q, ((1 - (j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * (1 - E j)) -
        (((q : ℝ) / 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) - ∑ j : Fin q, ((1 - (j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * E j by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h1sum]; push_cast; ring, boundaryModeVal]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have h1 (j : Fin q) : E j = 1 := by
      dsimp only [E]; rw [show -(((((q : ℤ) * m) * c : ℤ) : ℝ) * (j.val : ℝ) / (q : ℝ)) =
        ((-(m * c * j.val) : ℤ) : ℝ) by
        push_cast; field_simp [Nat.cast_ne_zero.mpr hq.ne'], exp2pi_int]
    simp_rw [h1, mul_one, h1sum]; push_cast; ring
  · have hndc : ¬ ((q : ℤ) ∣ (k * c)) := fun h ↦ hd ((dvd_mul_iff_of_coprime hcop k).mp h)
    have hzero : ∑ j : Fin q, E j = 0 := by
      have h := sum_exp2pi_div_eq_ite hq (-(k * c))
      rw [ite_eq_right (mt dvd_neg.mp hndc)] at h
      convert h using 1; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [E]; congr 1; push_cast; ring
    rw [show (1 / 2 : ℂ) - ∑ j : Fin q, ((1 - (j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * E j =
        (1 / 2 : ℂ) + ∑ j : Fin q, (((j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * E j by
      simp_rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, Finset.sum_sub_distrib,
        hzero]; ring]
    exact weighted_root_sum hq hndc

private lemma boundaryModeX_planarRationalLattice {p u v : ℤ} {q : ℕ} (hq : 0 < q)
    (huv : u * p + v * (q : ℤ) = 1) (k₁ : ℤ) :
    (∑ h : Fin q, ((1 - planarRationalLattice p q h 1 : ℝ) : ℂ) *
        (1 - exp2pi (-(k₁ : ℝ) * planarRationalLattice p q h 0))) - (((q : ℝ) / 2 : ℝ) : ℂ) =
      boundaryModeVal q u k₁ := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  rw [← boundaryMode_root_sum hq ⟨p, v, by linarith⟩ k₁]; congr 1
  let e := mulModEquiv hq huv; rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hR : ((e.symm j).val : ℝ) = (j.val : ℝ) * (u : ℝ) -
      (q : ℝ) * (((j.val : ℤ) * u / (q : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (by
      dsimp only [e, mulModEquiv, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')]
      linarith [Int.mul_ediv_add_emod ((j.val : ℤ) * u) (q : ℤ)] :
      ((e.symm j).val : ℤ) = (j.val : ℤ) * u - (q : ℤ) * ((j.val : ℤ) * u / (q : ℤ)))
  rw [show planarRationalLattice p q (e.symm j) 1 = (j.val : ℝ) / (q : ℝ) by
      simp [planarRationalLattice_one, fract_mul_div_eq_mulModEquiv hq huv, e],
    planarRationalLattice_zero,
    show -(k₁ : ℝ) * (((e.symm j).val : ℝ) / (q : ℝ)) =
      -(((k₁ * u : ℤ) : ℝ) * (j.val : ℝ) / (q : ℝ)) +
        ((k₁ * ((j.val : ℤ) * u / (q : ℤ)) : ℤ) : ℝ) by
      rw [hR]; push_cast; field_simp [Nat.cast_ne_zero.mpr hq.ne']; ring, exp2pi_add_int]

private lemma boundaryModeY_planarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) (k₂ : ℤ) :
    (∑ h : Fin q, ((1 - planarRationalLattice p q h 0 : ℝ) : ℂ) *
        (1 - exp2pi (-(k₂ : ℝ) * planarRationalLattice p q h 1))) - (((q : ℝ) / 2 : ℝ) : ℂ) =
      boundaryModeVal q p k₂ := by
  rw [← boundaryMode_root_sum hq hcop k₂]; congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [planarRationalLattice_zero, planarRationalLattice_one, Int.fract]
  rw [show -(k₂ : ℝ) * ((h.val : ℝ) * (p : ℝ) / (q : ℝ) -
      (⌊(h.val : ℝ) * (p : ℝ) / (q : ℝ)⌋ : ℤ)) =
    -(((k₂ * p : ℤ) : ℝ) * (h.val : ℝ) / (q : ℝ)) +
      ((k₂ * ⌊(h.val : ℝ) * (p : ℝ) / (q : ℝ)⌋ : ℤ) : ℝ) by push_cast; ring, exp2pi_add_int]

private lemma tsum_boundary_cot_sq {c : ℤ} {q : ℕ} (hq : 0 < q) (hcop : IsCoprime c (q : ℤ)) :
    ∑' k : NZ, (1 / (4 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2)) * ‖boundaryModeVal q c k.1‖ ^ 2 =
      1 / 48 + 1 / (16 * (q : ℝ) ^ 2) * (cosecantSqLatticeSum c q - ((q : ℝ) ^ 2 - 1) / 3) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  let g (k : ℤ) : ℝ := (1 / 4) * (Real.cos (Real.pi * ((k * c : ℤ) : ℝ) / (q : ℝ)) /
    Real.sin (Real.pi * ((k * c : ℤ) : ℝ) / (q : ℝ))) ^ 2
  have hg_per (k m : ℤ) : g (k + m * (q : ℤ)) = g k := by
    have h1 : ((-1 : ℝ) ^ (m * c)) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    dsimp only [g]; rw [show Real.pi * ((((k + m * (q : ℤ)) * c : ℤ)) : ℝ) / (q : ℝ) =
        Real.pi * ((k * c : ℤ) : ℝ) / (q : ℝ) + ((m * c : ℤ) : ℝ) * Real.pi by
      push_cast; field_simp [hqR], div_pow, div_pow, Real.cos_add_int_mul_pi,
      Real.sin_add_int_mul_pi, mul_pow, mul_pow, h1, one_mul, one_mul]
  have hdvd : HasSum (fun k : NZ ↦
      if (q : ℤ) ∣ k.1 then (1 / (4 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2)) * ((q : ℝ) / 2) ^ 2 else 0)
      (1 / 48) := by
    convert (hasSum_ite_dvd_inv_sq hq).mul_left (((q : ℝ) / 2) ^ 2 / (4 * Real.pi ^ 2)) using 1
    · ext k; split_ifs <;> ring
    · field_simp [hqR, hpi]; ring
  have hndvd : HasSum (fun k : NZ ↦
      if ¬ ((q : ℤ) ∣ k.1) then (1 / (4 * Real.pi ^ 2)) * (g k.1 / (k.1 : ℝ) ^ 2) else 0)
      (1 / (16 * (q : ℝ) ^ 2) * (cosecantSqLatticeSum c q - ((q : ℝ) ^ 2 - 1) / 3)) := by
    convert (hasSum_ite_not_dvd_mul_inv_sq hq g hg_per
      (fun _ ↦ by dsimp [g]; positivity)).mul_left (1 / (4 * Real.pi ^ 2)) using 1
    · ext k; split_ifs <;> ring
    · rw [cosecantSqLatticeSum_def, ← sum_Ico_one_div_sin_sq hq, ← Finset.sum_sub_distrib,
        show ∑ r ∈ Finset.Ico 1 q, g (r : ℤ) / Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2 =
            (1 / 4) * ∑ r ∈ Finset.Ico 1 q,
              (1 / (Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2 *
                  Real.sin (Real.pi * (r : ℝ) * (c : ℝ) / (q : ℝ)) ^ 2) -
                1 / Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hs1 : Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ≠ 0 := by
            simpa using sin_pi_mul_coprime_ne_zero hq isCoprime_one_left hr
          dsimp only [g]
          rw [show Real.pi * (((r : ℤ) * c : ℤ) : ℝ) / (q : ℝ) =
            Real.pi * (r : ℝ) * (c : ℝ) / (q : ℝ) by push_cast; ring, div_pow, Real.cos_sq']
          field_simp [hs1, sin_pi_mul_coprime_ne_zero hq hcop hr],
        ← mul_assoc, ← mul_assoc]; congr 1; field_simp [hqR, hpi]; ring
  rw [← (hdvd.add hndvd).tsum_eq]
  refine tsum_congr fun k ↦ ?_; rw [boundaryModeVal]; by_cases hk : (q : ℤ) ∣ k.1
  · simp [hk]
  · simp only [hk, ↓reduceIte, not_false_eq_true, zero_add, norm_mul, norm_div, Complex.norm_I,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, sq_abs, g]; ring

/-- Cosecant-and-Dedekind closed form for $(L_{2, q}^*(\mathcal{L}(p, q)))^2$ when
$q > 0$ and $\gcd(p, q) = 1$. -/
theorem l2StarDiscrepancySq_planarRationalLattice_eq_cosecant {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    l2StarDiscrepancySq (planarRationalLattice p q) =
      3 / (16 * (q : ℝ) ^ 2) * cosecantSqLatticeSum p q +
        ((GaussSum.dedekindSum p (q : ℤ) : ℝ) + 3 / 4) ^ 2 +
        1 / 72 + 5 / (144 * (q : ℝ) ^ 2) := by
  obtain ⟨u, v, huv⟩ := hcop
  have hdiff := l2StarDiscrepancySq_sub_extreme_two (planarRationalLattice_mem_unitCube (p := p) hq)
  rw [boundaryMode00_planarRationalLattice hq ⟨u, v, huv⟩] at hdiff
  simp_rw [boundaryModeX_planarRationalLattice hq huv,
    boundaryModeY_planarRationalLattice hq ⟨u, v, huv⟩] at hdiff
  have hinv : cosecantSqLatticeSum u q = cosecantSqLatticeSum p q :=
    (cosecantSqLatticeSum_eq_of_mul_modEq_one (Int.modEq_iff_dvd.mpr ⟨v, by linarith⟩)).symm
  rw [tsum_boundary_cot_sq hq ⟨p, v, by linarith⟩, tsum_boundary_cot_sq hq ⟨u, v, huv⟩, hinv,
    l2ExtremeDiscrepancySq_planarRationalLattice hq ⟨u, v, huv⟩] at hdiff
  rw [eq_add_of_sub_eq hdiff]; field_simp [Nat.cast_ne_zero.mpr hq.ne']; ring

/-- Exact standard $L_2$ star discrepancy formula for $\mathcal{L}(p, q)$ (Bilyk--Temlyakov--Yu)
when $q > 0$ and $\gcd(p, q) = 1$. -/
theorem l2StarDiscrepancySq_planarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    l2StarDiscrepancySq (planarRationalLattice p q) =
      1 / (16 * (q : ℝ) ^ 2) *
        ∑ r ∈ Finset.Ico 1 q,
          (1 + 2 * Real.cos (Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2) /
            (Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2 *
              Real.sin (Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2) +
        ((GaussSum.dedekindSum p (q : ℤ) : ℝ) + 3 / 4) ^ 2 +
        1 / 18 - 1 / (144 * (q : ℝ) ^ 2) := by
  rw [l2StarDiscrepancySq_planarRationalLattice_eq_cosecant hq hcop,
    show ∑ r ∈ Finset.Ico 1 q,
        (1 + 2 * Real.cos (Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2) /
          (Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2 *
            Real.sin (Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2) =
      3 * cosecantSqLatticeSum p q - 2 * (((q : ℝ) ^ 2 - 1) / 3) by
    rw [cosecantSqLatticeSum_def, ← sum_Ico_one_div_sin_sq hq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hs1 : Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ≠ 0 := by
      simpa using sin_pi_mul_coprime_ne_zero hq isCoprime_one_left hr
    rw [Real.cos_sq']; field_simp [hs1, sin_pi_mul_coprime_ne_zero hq hcop hr]; ring]
  field_simp [Nat.cast_ne_zero.mpr hq.ne']; ring

/-- Exact standard $L_2$ star discrepancy formula for the symmetrized rational lattice
$\widetilde{\mathcal{L}}(p, q)$ when $q > 0$ and $\gcd(p, q) = 1$. -/
theorem l2StarDiscrepancySq_symmPlanarRationalLattice {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    l2StarDiscrepancySq (symmPlanarRationalLattice p q) =
      1 / (8 * (q : ℝ) ^ 2) * cosecantSqLatticeSum p q + 89 / 36 - 1 / (36 * (q : ℝ) ^ 2) +
        if Even q then 1 / (8 * (q : ℝ) ^ 2) else 0 := by
  obtain ⟨u, v, huv⟩ := hcop; have hcop' : IsCoprime p (q : ℤ) := ⟨u, v, huv⟩
  have hdiff := l2StarDiscrepancySq_sub_extreme_two
    (symmPlanarRationalLattice_mem_unitCube (p := p) hq)
  have h00 : ∑ h : Fin (2 * q), (1 - symmPlanarRationalLattice p q h 0) *
        (1 - symmPlanarRationalLattice p q h 1) - ((2 * q : ℕ) : ℝ) / 4 = 3 / 2 := by
    rw [sum_symmPlanarRationalLattice p q (fun x ↦ (1 - x 0) * (1 - x 1))]
    have h1 := boundaryMode00_planarRationalLattice hq hcop'
    have h2 := boundaryMode00_planarRationalLattice hq hcop'.neg_left
    rw [GaussSum.dedekindSum_neg_left, Rat.cast_neg] at h2; push_cast; linarith
  have hcot (k c : ℤ) : boundaryModeVal q c k + boundaryModeVal q (-c) k =
      if (q : ℤ) ∣ k then -((q : ℂ)) else 0 := by
    dsimp only [boundaryModeVal]; split_ifs
    · push_cast; ring
    · rw [show Real.pi * ((k * (-c) : ℤ) : ℝ) / (q : ℝ) =
        -(Real.pi * ((k * c : ℤ) : ℝ) / (q : ℝ)) by push_cast; ring,
        Real.cos_neg, Real.sin_neg, div_neg]; push_cast; ring
  have hax : ∑' k : NZ, (1 / (4 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2)) *
        ‖if (q : ℤ) ∣ k.1 then -((q : ℂ)) else 0‖ ^ 2 = 1 / 12 := by
    rw [show (1 / 12 : ℝ) = (q : ℝ) ^ 2 / (4 * Real.pi ^ 2) * (Real.pi ^ 2 / (3 * (q : ℝ) ^ 2)) by
      field_simp [Nat.cast_ne_zero.mpr hq.ne', pow_ne_zero 2 Real.pi_ne_zero]; ring,
      ← ((hasSum_ite_dvd_inv_sq hq).mul_left ((q : ℝ) ^ 2 / (4 * Real.pi ^ 2))).tsum_eq]
    exact tsum_congr fun k ↦ by by_cases hk : (q : ℤ) ∣ k.1 <;> simp [hk]; ring
  have h2q : ((((2 * q : ℕ) : ℝ) / 2 : ℝ) : ℂ) =
      (((q : ℝ) / 2 : ℝ) : ℂ) + (((q : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hk1 (k₁ : ℤ) : (∑ h : Fin (2 * q), ((1 - symmPlanarRationalLattice p q h 1 : ℝ) : ℂ) *
        (1 - exp2pi (-(k₁ : ℝ) * symmPlanarRationalLattice p q h 0))) -
        ((((2 * q : ℕ) : ℝ) / 2 : ℝ) : ℂ) = if (q : ℤ) ∣ k₁ then -((q : ℂ)) else 0 := by
    rw [sum_symmPlanarRationalLattice p q (fun x ↦ ((1 - x 1 : ℝ) : ℂ) *
      (1 - exp2pi (-(k₁ : ℝ) * x 0))), ← hcot k₁ u, h2q]
    linear_combination boundaryModeX_planarRationalLattice hq huv k₁ +
      boundaryModeX_planarRationalLattice hq (p := -p) (u := -u) (v := v) (by linarith) k₁
  have hk2 (k₂ : ℤ) : (∑ h : Fin (2 * q), ((1 - symmPlanarRationalLattice p q h 0 : ℝ) : ℂ) *
        (1 - exp2pi (-(k₂ : ℝ) * symmPlanarRationalLattice p q h 1))) -
        ((((2 * q : ℕ) : ℝ) / 2 : ℝ) : ℂ) = if (q : ℤ) ∣ k₂ then -((q : ℂ)) else 0 := by
    rw [sum_symmPlanarRationalLattice p q (fun x ↦ ((1 - x 0 : ℝ) : ℂ) *
      (1 - exp2pi (-(k₂ : ℝ) * x 1))), ← hcot k₂ p, h2q]
    linear_combination boundaryModeY_planarRationalLattice hq hcop' k₂ +
      boundaryModeY_planarRationalLattice hq hcop'.neg_left k₂
  simp_rw [h00, hk1, hk2, hax] at hdiff
  rw [l2ExtremeDiscrepancySq_symmPlanarRationalLattice hq hcop'] at hdiff; linarith

end StarDiscrepancy

/-! ### 6. Uniform Perturbation Bound for $L_2$ Star Discrepancy -/

section Perturbation

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ 1) (hv : ∀ i ∈ s, |v i| ≤ 1) :
    |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hvs : |∏ i ∈ s, v i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    have h1 := hu a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
    calc |u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i|
        = |u a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) + (u a - v a) * ∏ i ∈ s, v i| := by ring_nf
      _ ≤ |u a| * |∏ i ∈ s, u i - ∏ i ∈ s, v i| + |u a - v a| * |∏ i ∈ s, v i| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ 1 * (∑ i ∈ s, |u i - v i|) + |u a - v a| * 1 := by gcongr
      _ = |u a - v a| + ∑ i ∈ s, |u i - v i| := by ring

/-- Explicit Lipschitz stability bound for `l2StarDiscrepancySq` on $[0, 1)^d$: if
$|P_k(i) - Q_k(i)| \le \varepsilon$ for all $k, i$, then
$|(L_{2, N}^*(P))^2 - (L_{2, N}^*(Q))^2| \le 5 d N^2 \varepsilon$. -/
theorem abs_l2StarDiscrepancySq_sub_le {d N : ℕ} {P Q : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) (hQ : ∀ k, Q k ∈ unitCube d) {ε : ℝ}
    (hclose : ∀ k i, |P k i - Q k i| ≤ ε) :
    |l2StarDiscrepancySq P - l2StarDiscrepancySq Q| ≤ 5 * (d : ℝ) * (N : ℝ) ^ 2 * ε := by
  rw [l2StarDiscrepancySq_eq_warnock hP, l2StarDiscrepancySq_eq_warnock hQ]
  set S1 := ∑ k : Fin N, (∏ i : Fin d, (1 - P k i ^ 2) - ∏ i : Fin d, (1 - Q k i ^ 2))
  set S2 := ∑ k : Fin N, ∑ l : Fin N,
    (∏ i : Fin d, (1 - max (P k i) (P l i)) - ∏ i : Fin d, (1 - max (Q k i) (Q l i)))
  have h1 : |S1| ≤ (N : ℝ) * (2 * (d : ℝ) * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ : Fin N ↦ 2 * (d : ℝ) * ε) fun k _ ↦ ?_).trans_eq (by simp))
    refine (abs_prod_sub_prod_le Finset.univ _ _ (fun i _ ↦ ?_) (fun i _ ↦ ?_)).trans
      ((Finset.sum_le_sum (g := fun _ : Fin d ↦ 2 * ε) fun i _ ↦ ?_).trans_eq (by simp; ring))
    · have ⟨h0, h1⟩ := mem_unitCube.mp (hP k) i; rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · have ⟨h0, h1⟩ := mem_unitCube.mp (hQ k) i; rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · have ⟨hp0, hp1⟩ := mem_unitCube.mp (hP k) i; have ⟨hq0, hq1⟩ := mem_unitCube.mp (hQ k) i
      rw [show (1 - P k i ^ 2) - (1 - Q k i ^ 2) = -(P k i + Q k i) * (P k i - Q k i) by ring,
        abs_mul, abs_neg, abs_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) (hclose k i) (abs_nonneg _) (by norm_num)
  have h2 : |S2| ≤ (N : ℝ) ^ 2 * ((d : ℝ) * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ : Fin N ↦ (N : ℝ) * ((d : ℝ) * ε)) fun k _ ↦ ?_).trans_eq (by simp [sq]; ring))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ : Fin N ↦ (d : ℝ) * ε) fun l _ ↦ ?_).trans_eq (by simp))
    refine (abs_prod_sub_prod_le Finset.univ _ _ (fun i _ ↦ ?_) (fun i _ ↦ ?_)).trans
      ((Finset.sum_le_sum (g := fun _ : Fin d ↦ ε) fun i _ ↦ ?_).trans_eq (by simp))
    · have ⟨h0, h1⟩ := mem_unitCube.mp (hP k) i; have ⟨_, h1'⟩ := mem_unitCube.mp (hP l) i
      rw [abs_of_nonneg (by simp [h1.le, h1'.le])]; linarith [le_max_left (P k i) (P l i)]
    · have ⟨h0, h1⟩ := mem_unitCube.mp (hQ k) i; have ⟨_, h1'⟩ := mem_unitCube.mp (hQ l) i
      rw [abs_of_nonneg (by simp [h1.le, h1'.le])]; linarith [le_max_left (Q k i) (Q l i)]
    · rw [show (1 - max (P k i) (P l i)) - (1 - max (Q k i) (Q l i)) =
        max (Q k i) (Q l i) - max (P k i) (P l i) by ring]
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
        (by rw [abs_sub_comm]; exact hclose k i) (by rw [abs_sub_comm]; exact hclose l i))
  have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  rw [show _ - _ = -(2 * (N : ℝ) / (2 : ℝ) ^ d) * S1 + S2 by
    simp only [S1, S2, Finset.sum_sub_distrib]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hS1' : 2 * (N : ℝ) / (2 : ℝ) ^ d * |S1| ≤ 2 * (N : ℝ) / 1 * ((N : ℝ) * (2 * (d : ℝ) * ε)) :=
    mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one h2d) h1 (abs_nonneg _)
      (by positivity)
  linarith

end Perturbation

end NumberTheory.Discrepancy
