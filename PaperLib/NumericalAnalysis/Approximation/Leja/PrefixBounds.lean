module

public import PaperLib.NumericalAnalysis.Approximation.Leja.CircleLebesgue
public import PaperLib.NumericalAnalysis.Approximation.Leja.RealProjection
public import PaperLib.NumericalAnalysis.Approximation.LowerGrid.Basic
public import PaperLib.NumericalAnalysis.Approximation.LowerGrid.Lebesgue

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Univariate Prefix Lebesgue Constant Bounds for $\mathfrak{R}$-Leja Sequences

Univariate prefix Lebesgue constant estimates for real-projected $\mathfrak{R}$-Leja sequences on
$[-1, 1]$:

* Complete Chebyshev–Lobatto prefix bounds `Leja.univariateLebesgueConstant_two_pow_add_one_le`
  ($L(2^r + 1) \le 4(r + 2)$) and its homogeneous weakening
  `Leja.univariateLebesgueConstant_two_pow_add_one_le_eight` ($L(2^r + 1) \le 8(r + 1)$),
  convenient for linear-in-$(r + 1)$ and quadratic comparisons.
* Dyadic prefix bound `Leja.univariateLebesgueConstant_two_pow_le`:
  $L(2^\ell) \le 3 \cdot 2^\ell$.
* Chkifa's binary prefix bound `Leja.univariateLebesgueConstant_two_pow_add_one_add_le` with the
  sharper constant $6$:
  $L(2^r + 1 + l) \le 6 \cdot 2^{r + \sigma_1(l) - \sigma_0(l)} U_{2^{\sigma_0(l)}}$,
  together with `Leja.univariateLebesgueConstant_chkifa_le` matching Chkifa's classical constant
  $6\sqrt{5}$ (used in the binary envelope `Leja.univariateLebesgueConstant_envelope_le` and the
  uniform quadratic bound `Leja.univariateLebesgueConstant_le_quadratic`).
-/

public section

open scoped Polynomial

namespace Leja

/-! ### 1. Bridge from `LowerGrid.univariateLebesgueConstant` to `Lagrange.basis` -/

private lemma univariateLebesgueFunction_eq_sum_image {p : ℕ → ℝ} (hp : Function.Injective p)
    (a : ℕ) (x : ℝ) :
    LowerGrid.univariateLebesgueFunction p a x =
      ∑ y ∈ (Finset.range a).image p,
        |(Lagrange.basis ((Finset.range a).image p) id y).eval x| := by
  classical
  rw [LowerGrid.univariateLebesgueFunction_def]
  let e : Fin a ≃ {y // y ∈ (Finset.range a).image p} :=
    { toFun := fun k ↦ ⟨p k, Finset.mem_image_of_mem p (Finset.mem_range.mpr k.isLt)⟩
      invFun := fun y ↦ ⟨Classical.choose (Finset.mem_image.mp y.2),
        Finset.mem_range.mp (Classical.choose_spec (Finset.mem_image.mp y.2)).1⟩
      left_inv := fun k ↦ Fin.ext (hp (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image_of_mem p (Finset.mem_range.mpr k.isLt)))).2)
      right_inv := fun y ↦ Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
  rw [← Finset.sum_attach ((Finset.range a).image p)]
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  congr 1
  have hbasis : LowerGrid.univariateLagrangeBasis p a k =
      Lagrange.basis ((Finset.range a).image p) id (p k) := by
    rw [LowerGrid.univariateLagrangeBasis_def, Lagrange.basis, Lagrange.basis]
    have herase : ((Finset.range a).image p).erase (p k) =
        ((Finset.univ : Finset (Fin a)).erase k).image (fun j : Fin a ↦ p j) := by
      ext y; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range, Finset.mem_univ]
      constructor
      · rintro ⟨hne, j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, ⟨fun hkj ↦ hne (congrArg (fun r : Fin a ↦ p r.1) hkj), trivial⟩, rfl⟩
      · rintro ⟨j, ⟨hjk, _⟩, rfl⟩
        exact ⟨fun heq ↦ hjk (Fin.ext (hp heq)), j.1, j.2, rfl⟩
    rw [herase, Finset.prod_image fun i _ j _ hij ↦ Fin.ext (hp hij)]
    rfl
  rw [hbasis]; rfl

private lemma univariateLebesgueConstant_le_diskLebesgueConstant_of_preimage
    {p : ℕ → ℝ} (hp_inj : Function.Injective p) (hp_mem : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1)
    {a : ℕ} (ha : 2 ≤ a) (hp0 : p 0 = 1) (hp1 : p 1 = -1)
    {Z : Finset ℂ} (hZ : ∀ z : ℂ, z ∈ Z ↔ ‖z‖ = 1 ∧ z.re ∈ (Finset.range a).image p) :
    LowerGrid.univariateLebesgueConstant p a ≤ diskLebesgueConstant Z := by
  obtain ⟨x, hx, hmax⟩ := LowerGrid.exists_eq_univariateLebesgueConstant p a
  rw [← hmax, univariateLebesgueFunction_eq_sum_image hp_inj a x]
  refine realLebesgueFunction_le_diskLebesgueConstant ?_ ?_ ?_ hZ hx
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hp0⟩
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), hp1⟩
  · intro y hy; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact hp_mem k

/-! ### 2. Complete, dyadic, and Chkifa binary prefix bounds for $\mathfrak{R}$-Leja sequences -/

private lemma image_re_rootsOfUnity_two :
    ((Finset.univ : Finset (Fin 2)).image (rootOfUnity 2)).image Complex.re = {1, -1} := by
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  have hr0 : rootOfUnity 2 0 = 1 := by simp [rootOfUnity_def]
  have hr1 : rootOfUnity 2 1 = -1 := by
    rw [rootOfUnity_def]
    have hval : ((1 : Fin 2) : ℕ) = 1 := rfl
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((1 : Fin 2) : ℕ) : ℂ) / 2) = -1
    rw [hval]; push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  constructor
  · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
    fin_cases k
    · exact Or.inl (by simp [hr0])
    · exact Or.inr (by simp [hr1])
  · rintro (rfl | rfl)
    · exact ⟨1, ⟨0, hr0⟩, Complex.one_re⟩
    · exact ⟨-1, ⟨1, hr1⟩, by simp⟩

/-- **Complete Chebyshev–Lobatto prefix bound**: for every $\mathfrak{R}$-Leja sequence `p` and
every $r \ge 0$, $L(2^r + 1) \le 4(r + 2)$. -/
theorem univariateLebesgueConstant_two_pow_add_one_le {p : ℕ → ℝ} (hp : IsRLejaSeq p) (r : ℕ) :
    LowerGrid.univariateLebesgueConstant p (2 ^ r + 1) ≤ 4 * ((r : ℝ) + 2) := by
  have hp_inj := hp.injective
  have hp_mem := hp.mem_Icc
  obtain ⟨z, hz, rfl⟩ := (isRLejaSeq_def p).mp hp
  rcases eq_or_ne r 0 with rfl | hr0
  · let Z : Finset ℂ := (Finset.univ : Finset (Fin 2)).image (rootOfUnity 2)
    have hZ_set : IsLejaCircleSet 0 0 Z := isLejaCircleSet_rootsOfUnity 0
    have hP_eq : (Finset.range 2).image (rLejaSeq z) = Z.image Complex.re := by
      rw [show Finset.range 2 = {0, 1} by decide, Finset.image_insert, Finset.image_singleton,
        rLejaSeq_zero hz, rLejaSeq_one hz, image_re_rootsOfUnity_two]
    have hle := univariateLebesgueConstant_le_diskLebesgueConstant_of_preimage hp_inj hp_mem
      (a := 2) (by decide) (rLejaSeq_zero hz) (rLejaSeq_one hz)
      (fun w ↦ by rw [hP_eq]; exact isLejaCircleSet_mem_iff_re hZ_set w)
    have hU : diskLebesgueConstant Z ≤ 2 := by
      rw [← rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant]
      exact_mod_cast rootsOfUnityLebesgueConstant_le_self 2
    norm_num at hle ⊢; linarith
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    obtain ⟨hZ, hre⟩ := isLejaCircleSet_of_isDiskLejaSeq hz hr1 (Nat.two_pow_pos r)
    set Z := ((Finset.range (2 ^ (r + 1) + 0)).image z) ∪
      ((Finset.range (2 ^ (r + 1) + 0)).image fun k ↦ starRingEnd ℂ (z k))
    have himg := rLejaSeq_image_range_eq hz hr1 (Nat.zero_le (2 ^ r))
    have hP_eq : (Finset.range (2 ^ r + 1)).image (rLejaSeq z) = Z.image Complex.re := by
      simpa only [add_zero] using himg.trans hre.symm
    have h0 : Finset.equivBitIndices 0 = ∅ := by simp [Finset.equivBitIndices_apply]
    have hZ_eq_roots : Z = (Finset.univ : Finset (Fin (2 ^ (r + 1)))).image
        (rootOfUnity (2 ^ (r + 1))) := by
      obtain ⟨_, _, _, _, _, _, _, hmem⟩ := (isLejaCircleSet_def r 0 Z).mp hZ
      obtain ⟨_, _, _, _, _, _, _, hmemR⟩ :=
        (isLejaCircleSet_def r 0 _).mp (isLejaCircleSet_rootsOfUnity r)
      ext w; rw [hmem, hmemR]; simp [h0]
    calc LowerGrid.univariateLebesgueConstant (rLejaSeq z) (2 ^ r + 1)
        ≤ diskLebesgueConstant Z :=
          univariateLebesgueConstant_le_diskLebesgueConstant_of_preimage hp_inj hp_mem
            (by have := Nat.two_pow_pos r; omega) (rLejaSeq_zero hz) (rLejaSeq_one hz)
            (fun w ↦ by rw [hP_eq]; exact isLejaCircleSet_mem_iff_re hZ w)
      _ = rootsOfUnityLebesgueConstant (2 ^ (r + 1)) := by
          rw [hZ_eq_roots, ← rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant]
      _ ≤ 4 * (((r + 1 : ℕ) : ℝ) + 1) := rootsOfUnityLebesgueConstant_two_pow_le_log (r + 1)
      _ = 4 * ((r : ℝ) + 2) := by push_cast; ring

/-- Homogeneous linear-in-$(r + 1)$ weakening $L(2^r + 1) \le 8(r + 1)$ of
`univariateLebesgueConstant_two_pow_add_one_le`, valid for every $\mathfrak{R}$-Leja sequence `p`
and every $r \ge 0$. -/
theorem univariateLebesgueConstant_two_pow_add_one_le_eight {p : ℕ → ℝ} (hp : IsRLejaSeq p)
    (r : ℕ) :
    LowerGrid.univariateLebesgueConstant p (2 ^ r + 1) ≤ 8 * ((r : ℝ) + 1) := by
  have h := univariateLebesgueConstant_two_pow_add_one_le hp r
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith

private lemma rootsOfUnityLebesgueConstant_two_pow_le_sqrt_two_pow (k : ℕ) :
    rootsOfUnityLebesgueConstant (2 ^ k) ≤ (Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp [rootsOfUnityLebesgueConstant_one]
  | succ k ih =>
    rw [pow_succ', pow_succ']
    calc rootsOfUnityLebesgueConstant (2 * 2 ^ k)
        ≤ rootsOfUnityLebesgueConstant 2 * rootsOfUnityLebesgueConstant (2 ^ k) :=
          rootsOfUnityLebesgueConstant_mul_le (by decide) Nat.one_le_two_pow
      _ ≤ Real.sqrt 2 * (Real.sqrt 2) ^ k := by
          refine mul_le_mul rootsOfUnityLebesgueConstant_two_le ih ?_ (by positivity)
          rw [rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant]
          exact diskLebesgueConstant_nonneg _

private lemma sin_le_two_sin_avg {θ α : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hα : α ∈ Set.Icc 0 Real.pi) :
    Real.sin θ ≤ 2 * Real.sin ((θ + α) / 2) := by
  have hprod : Real.sin θ + Real.sin α =
      2 * Real.sin ((θ + α) / 2) * Real.cos ((θ - α) / 2) := by
    have h1 := Real.sin_add ((θ + α) / 2) ((θ - α) / 2)
    have h2 := Real.sin_sub ((θ + α) / 2) ((θ - α) / 2)
    rw [show (θ + α) / 2 + (θ - α) / 2 = θ by ring] at h1
    rw [show (θ + α) / 2 - (θ - α) / 2 = α by ring] at h2
    linarith
  have hsin_α : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc hα
  have hsin_avg : 0 ≤ Real.sin ((θ + α) / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hα.1], by linarith [hθ.2, hα.2]⟩
  have hcos_le : Real.cos ((θ - α) / 2) ≤ 1 := Real.cos_le_one _
  calc Real.sin θ
      ≤ Real.sin θ + Real.sin α := by linarith
    _ = 2 * Real.sin ((θ + α) / 2) * Real.cos ((θ - α) / 2) := hprod
    _ ≤ 2 * Real.sin ((θ + α) / 2) * 1 := by gcongr
    _ = 2 * Real.sin ((θ + α) / 2) := mul_one _

private lemma abs_lagrange_basis_eq_div {S : Finset ℝ} {y x : ℝ} :
    |(Lagrange.basis S id y).eval x| =
      |∏ u ∈ S.erase y, (x - u)| / |∏ u ∈ S.erase y, (y - u)| := by
  rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod, Finset.abs_prod,
    Finset.abs_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  dsimp only [id_eq]
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, abs_mul, abs_inv, div_eq_mul_inv, mul_comm]

private lemma lagrange_sum_insert_split {P_dy : Finset ℝ} {p_star : ℝ}
    (hp_not : p_star ∉ P_dy) (hcard : 1 ≤ P_dy.card) (x : ℝ) :
    ∑ y ∈ P_dy, |(Lagrange.basis P_dy id y).eval x| ≤
      (∑ y ∈ insert p_star P_dy, |(Lagrange.basis (insert p_star P_dy) id y).eval x|) +
        |(Lagrange.basis (insert p_star P_dy) id p_star).eval x| *
          ∑ y ∈ P_dy, |(Lagrange.basis P_dy id y).eval p_star| := by
  classical
  set P_cl := insert p_star P_dy
  have hp_star_mem : p_star ∈ P_cl := Finset.mem_insert_self _ _
  have hPcl_card : P_cl.card = P_dy.card + 1 := Finset.card_insert_of_notMem hp_not
  have hlag_id : ∀ y ∈ P_dy, (Lagrange.basis P_dy id y).eval x =
      (Lagrange.basis P_cl id y).eval x +
        (Lagrange.basis P_dy id y).eval p_star * (Lagrange.basis P_cl id p_star).eval x := by
    intro y hy
    set Q : ℝ[X] := Lagrange.basis P_cl id y +
      Polynomial.C ((Lagrange.basis P_dy id y).eval p_star) * Lagrange.basis P_cl id p_star
    have hdegL : (Lagrange.basis P_dy id y).degree < P_cl.card := by
      rw [Lagrange.degree_basis Function.injective_id.injOn hy, hPcl_card]
      exact_mod_cast (by omega : P_dy.card - 1 < P_dy.card + 1)
    have hdegQ : Q.degree < P_cl.card := by
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [Lagrange.degree_basis Function.injective_id.injOn (Finset.mem_insert_of_mem hy),
          hPcl_card]
        exact_mod_cast (by omega : P_dy.card + 1 - 1 < P_dy.card + 1)
      · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        refine (add_le_add_left Polynomial.degree_C_le _).trans_lt ?_
        rw [zero_add, Lagrange.degree_basis Function.injective_id.injOn hp_star_mem, hPcl_card]
        exact_mod_cast (by omega : P_dy.card + 1 - 1 < P_dy.card + 1)
    have hpoly_eq : Lagrange.basis P_dy id y = Q :=
      Polynomial.eq_of_degrees_lt_of_eval_index_eq P_cl Function.injective_id.injOn hdegL hdegQ
        fun u hu ↦ by
          have ev_self : ∀ (S : Finset ℝ) (v : ℝ), v ∈ S →
              (Lagrange.basis S id v).eval v = 1 := fun S v hv ↦
            Lagrange.eval_basis_self (s := S) (v := id) Function.injective_id.injOn hv
          have ev_ne : ∀ (S : Finset ℝ) (v w : ℝ), v ≠ w → w ∈ S →
              (Lagrange.basis S id v).eval w = 0 := fun S v w hvw hw ↦
            Lagrange.eval_basis_of_ne (s := S) (v := id) hvw hw
          dsimp only [Q, id_eq]
          rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          rcases Finset.mem_insert.mp hu with rfl | hu_dy
          · rw [ev_ne P_cl y u (fun h ↦ hp_not (h ▸ hy)) hp_star_mem,
              ev_self P_cl u hp_star_mem, mul_one, zero_add]
          · have hu_cl : u ∈ P_cl := Finset.mem_insert_of_mem hu_dy
            rw [ev_ne P_cl p_star u (fun h ↦ hp_not (h ▸ hu_dy)) hu_cl, mul_zero, add_zero]
            by_cases hyu : y = u
            · subst hyu; rw [ev_self P_dy y hy, ev_self P_cl y hu_cl]
            · rw [ev_ne P_dy y u hyu hu_dy, ev_ne P_cl y u hyu hu_cl]
    have hevQ := congrArg (Polynomial.eval x) hpoly_eq
    dsimp only [Q] at hevQ
    rwa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hevQ
  calc ∑ y ∈ P_dy, |(Lagrange.basis P_dy id y).eval x|
      ≤ ∑ y ∈ P_dy, (|(Lagrange.basis P_cl id y).eval x| +
          |(Lagrange.basis P_dy id y).eval p_star| * |(Lagrange.basis P_cl id p_star).eval x|) :=
        Finset.sum_le_sum fun y hy ↦ by
          rw [hlag_id y hy]; exact (abs_add_le _ _).trans (by rw [abs_mul])
    _ = (∑ y ∈ P_dy, |(Lagrange.basis P_cl id y).eval x|) +
          |(Lagrange.basis P_cl id p_star).eval x| *
            ∑ y ∈ P_dy, |(Lagrange.basis P_dy id y).eval p_star| := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm]
    _ ≤ (∑ y ∈ P_cl, |(Lagrange.basis P_cl id y).eval x|) +
          |(Lagrange.basis P_cl id p_star).eval x| *
            ∑ y ∈ P_dy, |(Lagrange.basis P_dy id y).eval p_star| :=
        add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
          (fun y hy ↦ Finset.mem_insert_of_mem hy) (fun _ _ _ ↦ abs_nonneg _)) le_rfl

private lemma chebyshevLobatto_nodal_deriv_eq {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    {Z : Finset ℂ} (hZ : IsLejaCircleSet ℓ 0 Z) {y : ℝ} (hy : y ∈ Z.image Complex.re) :
    |∏ u ∈ (Z.image Complex.re).erase y, (y - u)| =
      (if y = 1 ∨ y = -1 then 2 else 1) * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ)) := by
  classical
  set P_cl := Z.image Complex.re
  have h1_cl : (1 : ℝ) ∈ P_cl := Finset.mem_image.mpr ⟨1, isLejaCircleSet_one_mem hZ, by simp⟩
  have hm1_cl : (-1 : ℝ) ∈ P_cl :=
    Finset.mem_image.mpr ⟨-1, isLejaCircleSet_neg_one_mem hZ, by simp⟩
  have hPcl_Icc : ∀ u ∈ P_cl, u ∈ Set.Icc (-1 : ℝ) 1 := fun _ hu ↦ isLejaCircleSet_re_mem_Icc hZ hu
  have hPcl_card : P_cl.card = 2 ^ ℓ + 1 := by rw [isLejaCircleSet_re_card hZ, add_zero]
  have h0_bits : Finset.equivBitIndices 0 = ∅ := by simp [Finset.equivBitIndices_apply]
  have hZ_deriv : ∀ w ∈ Z, ‖∏ u ∈ Z.erase w, (w - u)‖ = (2 : ℝ) ^ (ℓ + 1) := fun w hw ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, hZ_prod⟩ := isLejaCircleSet_prod_eq hZ
    simp only [h0_bits, Finset.prod_empty, mul_one] at hZ_prod
    have hderiv := congrArg Polynomial.derivative hZ_prod
    have hlhs : (∏ u ∈ Z, (Polynomial.X - Polynomial.C u)).derivative.eval w =
        ∏ u ∈ Z.erase w, (w - u) := by
      rw [← Finset.mul_prod_erase Z (fun u ↦ Polynomial.X - Polynomial.C u) hw,
        Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
        Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun u _ ↦ by simp
    have hrhs : ((Polynomial.X : ℂ[X]) ^ 2 ^ (ℓ + 1) - 1).derivative.eval w =
        (2 ^ (ℓ + 1) : ℂ) * w ^ (2 ^ (ℓ + 1) - 1) := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      push_cast; rfl
    have hev := congrArg (Polynomial.eval w) hderiv
    rw [hlhs, hrhs] at hev
    rw [hev, norm_mul, norm_pow, Complex.norm_ofNat, norm_pow,
      isLejaCircleSet_norm_eq_one hZ hw, one_pow, mul_one]
  obtain ⟨w, hwZ, hwre⟩ := Finset.mem_image.mp hy
  have hwn := isLejaCircleSet_norm_eq_one hZ hwZ
  have hd := norm_nodal_deriv_unit_circle_preimage h1_cl hm1_cl hPcl_Icc
    (isLejaCircleSet_mem_iff_re hZ) hwZ
  rw [hZ_deriv w hwZ, hPcl_card, hwre] at hd
  have hw_pm : (w = 1 ∨ w = -1) ↔ (y = 1 ∨ y = -1) := by
    constructor
    · rintro (rfl | rfl) <;> [exact Or.inl (by simpa using hwre.symm);
        exact Or.inr (by simpa using hwre.symm)]
    · rintro (rfl | rfl)
      · have him0 : w.im = 0 := by
          have := Complex.normSq_eq_norm_sq w
          rw [Complex.normSq_apply, hwn, hwre] at this; nlinarith
        exact Or.inl (Complex.ext (by simpa using hwre) (by simpa using him0))
      · have him0 : w.im = 0 := by
          have := Complex.normSq_eq_norm_sq w
          rw [Complex.normSq_apply, hwn, hwre] at this; nlinarith
        exact Or.inr (Complex.ext (by simpa using hwre) (by simpa using him0))
  have hpow_ge2 : 2 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hℓ1
  split_ifs with hy_pm
  · rw [ite_eq_left (hw_pm.mpr hy_pm)] at hd
    have hpow : (2 : ℝ) ^ (ℓ + 1) =
        (2 : ℝ) ^ (2 ^ ℓ + 1 - 2) * (2 * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ))) := by
      rw [← zpow_natCast (2 : ℝ) (ℓ + 1), ← zpow_natCast (2 : ℝ) (2 ^ ℓ + 1 - 2),
        show (2 : ℝ) * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ)) =
          (2 : ℝ) ^ ((1 : ℤ) + ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ))) by
          rw [zpow_add₀ (by norm_num), zpow_one],
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      rw [show (2 ^ ℓ + 1 - 2 : ℕ) = 2 ^ ℓ - 1 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hpow] at hd
    exact (mul_left_cancel₀ (by positivity) hd).symm
  · rw [ite_eq_right (fun h ↦ hy_pm (hw_pm.mp h))] at hd
    have hpow : (2 : ℝ) ^ (ℓ + 1) =
        (2 : ℝ) ^ (2 ^ ℓ + 1 - 1) * (1 * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ))) := by
      rw [one_mul, ← zpow_natCast (2 : ℝ) (ℓ + 1), ← zpow_natCast (2 : ℝ) (2 ^ ℓ + 1 - 1),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; rw [show (2 ^ ℓ + 1 - 1 : ℕ) = 2 ^ ℓ by omega]; push_cast; ring
    rw [hpow] at hd
    exact (mul_left_cancel₀ (by positivity) hd).symm

private lemma dyadic_lebesgue_eval_extra_le {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    {P_dy : Finset ℝ} {p_star : ℝ} {Z : Finset ℂ} (hZ : IsLejaCircleSet ℓ 0 Z)
    (hp_not : p_star ∉ P_dy) (h1_dy : (1 : ℝ) ∈ P_dy) (hm1_dy : (-1 : ℝ) ∈ P_dy)
    (hP_eq_Z : insert p_star P_dy = Z.image Complex.re)
    (hcard_dy : P_dy.card = 2 ^ ℓ) :
    ∑ y ∈ P_dy, |(Lagrange.basis P_dy id y).eval p_star| ≤ (2 : ℝ) ^ ℓ := by
  classical
  set P_cl := insert p_star P_dy
  have hp_star_mem : p_star ∈ P_cl := Finset.mem_insert_self _ _
  have hp_star_ne1 : p_star ≠ 1 := fun h ↦ hp_not (h ▸ h1_dy)
  have hp_star_nem1 : p_star ≠ -1 := fun h ↦ hp_not (h ▸ hm1_dy)
  have hterm_val : ∀ y ∈ P_dy, |(Lagrange.basis P_dy id y).eval p_star| ≤
      (if y = 1 ∨ y = -1 then (1 / 2 : ℝ) else 1) := fun y hy ↦ by
    have hy_ne : y ≠ p_star := fun h ↦ hp_not (h ▸ hy)
    have hy_cl : y ∈ P_cl := Finset.mem_insert_of_mem hy
    have hnum : |∏ u ∈ P_dy.erase y, (p_star - u)| * |p_star - y| =
        |∏ u ∈ P_cl.erase p_star, (p_star - u)| := by
      rw [← abs_mul, mul_comm, Finset.mul_prod_erase P_dy (fun u ↦ p_star - u) hy,
        Finset.erase_insert hp_not]
    have hden : |∏ u ∈ P_dy.erase y, (y - u)| * |y - p_star| =
        |∏ u ∈ P_cl.erase y, (y - u)| := by
      rw [← abs_mul, mul_comm, Finset.erase_insert_of_ne hy_ne.symm,
        Finset.prod_insert (fun h ↦ hp_not (Finset.mem_of_mem_erase h))]
    have hd_pstar := chebyshevLobatto_nodal_deriv_eq hℓ1 hZ (hP_eq_Z ▸ hp_star_mem)
    rw [← hP_eq_Z, ite_eq_right (by tauto)] at hd_pstar
    have hd_y := chebyshevLobatto_nodal_deriv_eq hℓ1 hZ (hP_eq_Z ▸ hy_cl)
    rw [← hP_eq_Z] at hd_y
    have hy_pos : 0 < |y - p_star| := abs_pos.mpr (sub_ne_zero.mpr hy_ne)
    have hden_pos : 0 < |∏ u ∈ P_dy.erase y, (y - u)| := by
      have h1 : 0 < |∏ u ∈ P_cl.erase y, (y - u)| := by rw [hd_y]; split_ifs <;> positivity
      nlinarith
    have hval_eq : |(Lagrange.basis P_dy id y).eval p_star| =
        if y = 1 ∨ y = -1 then (1 / 2 : ℝ) else 1 := by
      rw [abs_lagrange_basis_eq_div, div_eq_iff hden_pos.ne']
      have h1 : |∏ u ∈ P_dy.erase y, (p_star - u)| * |y - p_star| =
          1 * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ)) := by
        rwa [abs_sub_comm p_star y, hd_pstar] at hnum
      have h2' : |∏ u ∈ P_dy.erase y, (y - u)| * |y - p_star| =
          (if y = 1 ∨ y = -1 then 2 else 1) * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ)) :=
        hden.trans hd_y
      split_ifs at h2' ⊢
      · refine mul_right_cancel₀ hy_pos.ne' ?_
        calc |∏ u ∈ P_dy.erase y, (p_star - u)| * |y - p_star|
            = (1 / 2) * (2 * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ))) := by rw [h1]; ring
          _ = (1 / 2) * |∏ u ∈ P_dy.erase y, (y - u)| * |y - p_star| := by rw [← h2']; ring
      · refine mul_right_cancel₀ hy_pos.ne' ?_
        calc |∏ u ∈ P_dy.erase y, (p_star - u)| * |y - p_star|
            = |∏ u ∈ P_dy.erase y, (y - u)| * |y - p_star| := h1.trans h2'.symm
          _ = 1 * |∏ u ∈ P_dy.erase y, (y - u)| * |y - p_star| := by ring
    exact hval_eq.le
  calc ∑ y ∈ P_dy, |(Lagrange.basis P_dy id y).eval p_star|
      ≤ ∑ y ∈ P_dy, (if y = 1 ∨ y = -1 then (1 / 2 : ℝ) else 1) := Finset.sum_le_sum hterm_val
    _ ≤ ∑ _y ∈ P_dy, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (P_dy.card : ℝ) := by simp
    _ = (2 : ℝ) ^ ℓ := by rw [hcard_dy, Nat.cast_pow, Nat.cast_ofNat]

private lemma norm_exp_sub_conj_exp_eq_two_sin {θ α : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hα : α ∈ Set.Icc 0 Real.pi) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) -
        starRingEnd ℂ (Complex.exp ((α : ℂ) * Complex.I))‖ =
      2 * Real.sin ((θ + α) / 2) := by
  have hsin_nn : 0 ≤ Real.sin ((θ + α) / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hα.1], by linarith [hθ.2, hα.2]⟩
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) -
      starRingEnd ℂ (Complex.exp ((α : ℂ) * Complex.I)) =
      Complex.exp ((((θ - α) / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((((θ + α) / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-((θ + α) / 2) : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> (congr 1; push_cast; ring)
  have h2 : Complex.exp ((((θ + α) / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-((θ + α) / 2) : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin ((θ + α) / 2) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_sin]; ring
  rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hsin_nn]

private lemma chebyshevLobatto_basis_interior_le_two {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    {Z : Finset ℂ} (hZ : IsLejaCircleSet ℓ 0 Z)
    {p_star : ℝ} (hp_star_mem : p_star ∈ Z.image Complex.re)
    (hp_ne1 : p_star ≠ 1) (hp_nem1 : p_star ≠ -1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Lagrange.basis (Z.image Complex.re) id p_star).eval x| ≤ 2 := by
  classical
  set P_cl := Z.image Complex.re
  by_cases hxp : x = p_star
  · subst hxp
    have hself := Lagrange.eval_basis_self (s := P_cl) (v := id)
      Function.injective_id.injOn hp_star_mem
    dsimp only [id_eq] at hself; rw [hself]; norm_num
  · have h1_cl : (1 : ℝ) ∈ P_cl := Finset.mem_image.mpr ⟨1, isLejaCircleSet_one_mem hZ, by simp⟩
    have hm1_cl : (-1 : ℝ) ∈ P_cl :=
      Finset.mem_image.mpr ⟨-1, isLejaCircleSet_neg_one_mem hZ, by simp⟩
    have hPcl_Icc : ∀ y ∈ P_cl, y ∈ Set.Icc (-1 : ℝ) 1 :=
      fun _ hy ↦ isLejaCircleSet_re_mem_Icc hZ hy
    have hPcl_card : P_cl.card = 2 ^ ℓ + 1 := by rw [isLejaCircleSet_re_card hZ, add_zero]
    have h0_bits : Finset.equivBitIndices 0 = ∅ := by simp [Finset.equivBitIndices_apply]
    have hZ_eq_roots : Z = (Finset.univ : Finset (Fin (2 ^ (ℓ + 1)))).image
        (rootOfUnity (2 ^ (ℓ + 1))) := by
      obtain ⟨_, _, _, _, _, _, _, hmem⟩ := (isLejaCircleSet_def ℓ 0 Z).mp hZ
      obtain ⟨_, _, _, _, _, _, _, hmemR⟩ :=
        (isLejaCircleSet_def ℓ 0 _).mp (isLejaCircleSet_rootsOfUnity ℓ)
      ext w; rw [hmem, hmemR]; simp [h0_bits]
    set θ := Real.arccos x
    set α := Real.arccos p_star
    have hθ_Icc : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
    have hα_Icc : α ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg p_star, Real.arccos_le_pi p_star⟩
    set z_x : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set w_s : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    have hzx_norm : ‖z_x‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hws_norm : ‖w_s‖ = 1 := Complex.norm_exp_ofReal_mul_I α
    have hzx_re : z_x.re = x := (Complex.exp_ofReal_mul_I_re θ).trans (Real.cos_arccos hx.1 hx.2)
    have hws_re : w_s.re = p_star := (Complex.exp_ofReal_mul_I_re α).trans
      (Real.cos_arccos (hPcl_Icc _ hp_star_mem).1 (hPcl_Icc _ hp_star_mem).2)
    have hws_Z : w_s ∈ Z :=
      (isLejaCircleSet_mem_iff_re hZ w_s).mpr ⟨hws_norm, hws_re.symm ▸ hp_star_mem⟩
    have hnod := norm_nodal_unit_circle_preimage_eval h1_cl hm1_cl hPcl_Icc
      (isLejaCircleSet_mem_iff_re hZ) hzx_norm
    rw [hzx_re, hPcl_card] at hnod
    have hprodZ : ∏ w ∈ Z, (z_x - w) = z_x ^ 2 ^ (ℓ + 1) - 1 := by
      obtain ⟨_, _, _, _, _, _, _, _, hZ_prod⟩ := isLejaCircleSet_prod_eq hZ
      have hev := congrArg (Polynomial.eval z_x) hZ_prod
      simpa only [h0_bits, Finset.prod_empty, mul_one, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one] using hev
    have hquad : ‖z_x - w_s‖ * ‖z_x - starRingEnd ℂ w_s‖ = 2 * |x - p_star| := by
      have hzm : z_x * starRingEnd ℂ z_x = 1 := by rw [Complex.mul_conj', hzx_norm]; norm_num
      have hwm : w_s * starRingEnd ℂ w_s = 1 := by rw [Complex.mul_conj', hws_norm]; norm_num
      have hzs : z_x + starRingEnd ℂ z_x = 2 * (x : ℂ) := by
        rw [Complex.add_conj, hzx_re, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hws : w_s + starRingEnd ℂ w_s = 2 * (p_star : ℂ) := by
        rw [Complex.add_conj, hws_re, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hfac : (z_x - w_s) * (z_x - starRingEnd ℂ w_s) = z_x * (2 * ((x - p_star : ℝ) : ℂ)) := by
        push_cast; linear_combination hwm - hzm + z_x * hzs - z_x * hws
      rw [← norm_mul, hfac, norm_mul, hzx_norm, one_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs]
    have hzx_sub : ‖z_x - starRingEnd ℂ z_x‖ = 2 * Real.sin θ := by
      simpa [z_x, add_halves] using norm_exp_sub_conj_exp_eq_two_sin hθ_Icc hθ_Icc
    have hzw_conj : ‖z_x - starRingEnd ℂ w_s‖ = 2 * Real.sin ((θ + α) / 2) :=
      norm_exp_sub_conj_exp_eq_two_sin hθ_Icc hα_Icc
    have hgeom_le : ‖z_x ^ 2 ^ (ℓ + 1) - 1‖ ≤ (2 : ℝ) ^ (ℓ + 1) * ‖z_x - w_s‖ := by
      obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp (hZ_eq_roots ▸ hws_Z)
      have hk_basis := norm_rootsOfUnityBasis_eval_le_one (2 ^ (ℓ + 1)) k hzx_norm.le
      have hev := rootsOfUnityBasis_eval (2 ^ (ℓ + 1)) k z_x
      have hgeom := geom_sum_mul (z_x / rootOfUnity (2 ^ (ℓ + 1)) k) (2 ^ (ℓ + 1))
      rw [div_pow, rootOfUnity_pow, div_one] at hgeom
      have hnorm_geom := congrArg norm hgeom
      rw [norm_mul, show z_x / rootOfUnity (2 ^ (ℓ + 1)) k - 1 =
        (z_x - rootOfUnity (2 ^ (ℓ + 1)) k) / rootOfUnity (2 ^ (ℓ + 1)) k by
        rw [sub_div, div_self (norm_ne_zero_iff.mp (by rw [norm_rootOfUnity]; exact one_ne_zero))],
        norm_div, norm_rootOfUnity, div_one, hk_eq] at hnorm_geom
      have hnorm_ev := congrArg norm hev
      rw [norm_mul, norm_inv, Complex.norm_natCast] at hnorm_ev
      have hsum_le : ‖∑ t ∈ Finset.range (2 ^ (ℓ + 1)), (z_x / w_s) ^ t‖ ≤ (2 : ℝ) ^ (ℓ + 1) := by
        have hpos : (0 : ℝ) < ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by positivity
        rw [hnorm_ev, hk_eq] at hk_basis
        simpa using (inv_mul_le_iff₀ hpos).mp hk_basis
      rw [← hnorm_geom]
      exact mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
    have hd_pstar := chebyshevLobatto_nodal_deriv_eq hℓ1 hZ hp_star_mem
    rw [ite_eq_right (by tauto), one_mul] at hd_pstar
    have hxp_pos : 0 < |x - p_star| := abs_pos.mpr (sub_ne_zero.mpr hxp)
    have hden_pos : 0 < |∏ u ∈ P_cl.erase p_star, (p_star - u)| := by rw [hd_pstar]; positivity
    rw [abs_lagrange_basis_eq_div, div_le_iff₀ hden_pos]
    refine le_of_mul_le_mul_left ?_ hxp_pos
    rw [← abs_mul, Finset.mul_prod_erase P_cl (fun u ↦ x - u) hp_star_mem, hd_pstar]
    have hpow_prod : (2 : ℝ) ^ (2 ^ ℓ + 1) * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ)) =
        2 * (2 : ℝ) ^ (ℓ + 1) := by
      rw [← zpow_natCast (2 : ℝ) (2 ^ ℓ + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : ((2 ^ ℓ + 1 : ℕ) : ℤ) + ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ)) = ((ℓ + 2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp, zpow_natCast, pow_succ']
    have hsin_ineq := sin_le_two_sin_avg hθ_Icc hα_Icc
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ ℓ + 1))
    calc (2 : ℝ) ^ (2 ^ ℓ + 1) * |∏ u ∈ P_cl, (x - u)|
        = (2 * Real.sin θ) * ‖z_x ^ 2 ^ (ℓ + 1) - 1‖ := by
          rw [← hnod, norm_mul, hzx_sub, hprodZ]
      _ ≤ (2 * (2 * Real.sin ((θ + α) / 2))) * ((2 : ℝ) ^ (ℓ + 1) * ‖z_x - w_s‖) :=
          mul_le_mul (by linarith) hgeom_le (norm_nonneg _) (by rw [← hzw_conj]; positivity)
      _ = (2 : ℝ) ^ (ℓ + 1) * (2 * (‖z_x - w_s‖ * ‖z_x - starRingEnd ℂ w_s‖)) := by
          rw [hzw_conj]; ring
      _ = (2 : ℝ) ^ (2 ^ ℓ + 1) *
            (|x - p_star| * (2 * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ)))) := by
          rw [hquad]
          calc (2 : ℝ) ^ (ℓ + 1) * (2 * (2 * |x - p_star|))
              = 2 * ((2 : ℝ) ^ (2 ^ ℓ + 1) * (2 : ℝ) ^ ((ℓ + 1 : ℤ) - (2 ^ ℓ : ℤ))) *
                  |x - p_star| := by rw [hpow_prod]; ring
            _ = _ := by ring

/-- **Dyadic prefix bound**: for every $\mathfrak{R}$-Leja sequence `p` and every $\ell \ge 0$,
$L(2^\ell) \le 3 \cdot 2^\ell$. -/
theorem univariateLebesgueConstant_two_pow_le {p : ℕ → ℝ} (hp : IsRLejaSeq p) (ℓ : ℕ) :
    LowerGrid.univariateLebesgueConstant p (2 ^ ℓ) ≤ 3 * (2 : ℝ) ^ ℓ := by
  have hp_inj := hp.injective
  have hp_mem := hp.mem_Icc
  obtain ⟨z, hz, rfl⟩ := (isRLejaSeq_def p).mp hp
  rcases ℓ with _ | _ | m
  · simp [LowerGrid.univariateLebesgueConstant_one]
  · let Z : Finset ℂ := (Finset.univ : Finset (Fin 2)).image (rootOfUnity 2)
    have hZ_set : IsLejaCircleSet 0 0 Z := isLejaCircleSet_rootsOfUnity 0
    have hP_eq : (Finset.range 2).image (rLejaSeq z) = Z.image Complex.re := by
      rw [show Finset.range 2 = {0, 1} by decide, Finset.image_insert, Finset.image_singleton,
        rLejaSeq_zero hz, rLejaSeq_one hz, image_re_rootsOfUnity_two]
    have hle := univariateLebesgueConstant_le_diskLebesgueConstant_of_preimage hp_inj hp_mem
      (a := 2) (by decide) (rLejaSeq_zero hz) (rLejaSeq_one hz)
      (fun w ↦ by rw [hP_eq]; exact isLejaCircleSet_mem_iff_re hZ_set w)
    have hU : diskLebesgueConstant Z ≤ 2 := by
      rw [← rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant]
      exact_mod_cast rootsOfUnityLebesgueConstant_le_self 2
    norm_num at hle ⊢; linarith
  · set ℓ := m + 2
    have hℓ1 : 1 ≤ ℓ := by omega
    set P_cl := (Finset.range (2 ^ ℓ + 1)).image (rLejaSeq z)
    set P_dy := (Finset.range (2 ^ ℓ)).image (rLejaSeq z)
    set p_star := rLejaSeq z (2 ^ ℓ)
    have hp_not : p_star ∉ P_dy := fun h ↦ by
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_range] at hk; have := hp_inj heq; omega
    have hP_ins : P_cl = insert p_star P_dy := by
      dsimp only [P_cl, P_dy, p_star]; rw [Finset.range_add_one, Finset.image_insert]
    have hcard_dy : P_dy.card = 2 ^ ℓ := by
      rw [Finset.card_image_of_injective _ hp_inj, Finset.card_range]
    obtain ⟨hZ, hre⟩ := isLejaCircleSet_of_isDiskLejaSeq hz hℓ1 (Nat.two_pow_pos ℓ)
    set Z := ((Finset.range (2 ^ (ℓ + 1) + 0)).image z) ∪
      ((Finset.range (2 ^ (ℓ + 1) + 0)).image fun k ↦ starRingEnd ℂ (z k))
    have hP_eq_Z : P_cl = Z.image Complex.re := by
      simpa only [P_cl, add_zero] using
        (rLejaSeq_image_range_eq hz hℓ1 (Nat.zero_le (2 ^ ℓ))).trans hre.symm
    have h0_bits : Finset.equivBitIndices 0 = ∅ := by simp [Finset.equivBitIndices_apply]
    have hZ_eq_roots : Z = (Finset.univ : Finset (Fin (2 ^ (ℓ + 1)))).image
        (rootOfUnity (2 ^ (ℓ + 1))) := by
      obtain ⟨_, _, _, _, _, _, _, hmem⟩ := (isLejaCircleSet_def ℓ 0 Z).mp hZ
      obtain ⟨_, _, _, _, _, _, _, hmemR⟩ :=
        (isLejaCircleSet_def ℓ 0 _).mp (isLejaCircleSet_rootsOfUnity ℓ)
      ext w; rw [hmem, hmemR]; simp [h0_bits]
    have h1_dy : (1 : ℝ) ∈ P_dy := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
      (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hℓ1; omega), rLejaSeq_zero hz⟩
    have hm1_dy : (-1 : ℝ) ∈ P_dy := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr
      (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hℓ1; omega), rLejaSeq_one hz⟩
    have hlambda_pstar := dyadic_lebesgue_eval_extra_le hℓ1 hZ hp_not h1_dy hm1_dy
      (hP_ins ▸ hP_eq_Z) hcard_dy
    have hp_star_Z : p_star ∈ Z.image Complex.re := by
      rw [← hP_eq_Z, hP_ins]; exact Finset.mem_insert_self _ _
    obtain ⟨x, hx, hmax⟩ := LowerGrid.exists_eq_univariateLebesgueConstant (rLejaSeq z) (2 ^ ℓ)
    rw [← hmax, univariateLebesgueFunction_eq_sum_image hp_inj (2 ^ ℓ) x]
    have hsum_split := lagrange_sum_insert_split hp_not
      (by rw [hcard_dy]; exact Nat.one_le_two_pow) x
    rw [← hP_ins] at hsum_split
    have hl_pstar := chebyshevLobatto_basis_interior_le_two hℓ1 hZ hp_star_Z
      (fun h ↦ hp_not (h ▸ h1_dy)) (fun h ↦ hp_not (h ▸ hm1_dy)) hx
    rw [← hP_eq_Z] at hl_pstar
    have hcl_le : ∑ y ∈ P_cl, |(Lagrange.basis P_cl id y).eval x| ≤ (2 : ℝ) ^ ℓ := by
      calc ∑ y ∈ P_cl, |(Lagrange.basis P_cl id y).eval x|
          ≤ diskLebesgueConstant Z :=
            realLebesgueFunction_le_diskLebesgueConstant
              (by rw [hP_ins]; exact Finset.mem_insert_of_mem h1_dy)
              (by rw [hP_ins]; exact Finset.mem_insert_of_mem hm1_dy)
              (fun y hy ↦ by rw [hP_eq_Z] at hy; exact isLejaCircleSet_re_mem_Icc hZ hy)
              (fun w ↦ by rw [hP_eq_Z]; exact isLejaCircleSet_mem_iff_re hZ w) hx
        _ = rootsOfUnityLebesgueConstant (2 ^ (ℓ + 1)) := by
            rw [hZ_eq_roots, ← rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant]
        _ ≤ (Real.sqrt 2) ^ (ℓ + 1) := rootsOfUnityLebesgueConstant_two_pow_le_sqrt_two_pow (ℓ + 1)
        _ ≤ (Real.sqrt 2) ^ (2 * ℓ) :=
            pow_le_pow_right₀
              (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by omega)
        _ = (2 : ℝ) ^ ℓ := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
    calc ∑ y ∈ P_dy, |(Lagrange.basis P_dy id y).eval x|
        ≤ (2 : ℝ) ^ ℓ + 2 * (2 : ℝ) ^ ℓ :=
          hsum_split.trans (add_le_add hcl_le
            (mul_le_mul hl_pstar hlambda_pstar
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)))
      _ = 3 * (2 : ℝ) ^ ℓ := by ring

/-- **Chkifa's binary prefix bound (sharpened constant `6`)**: for every $\mathfrak{R}$-Leja
sequence `p`, every $r \ge 1$, and every $1 \le l < 2^r$,
$L(2^r + 1 + l) \le 6 \cdot 2^{r + \sigma_1(l) - \sigma_0(l)} U_{2^{\sigma_0(l)}}$. -/
theorem univariateLebesgueConstant_two_pow_add_one_add_le {p : ℕ → ℝ} (hp : IsRLejaSeq p)
    {r l : ℕ} (hr : 1 ≤ r) (hl1 : 1 ≤ l) (hl : l < 2 ^ r) :
    LowerGrid.univariateLebesgueConstant p (2 ^ r + 1 + l) ≤
      6 * (2 : ℝ) ^ (r + l.popcount - binaryTrailingZeros l) *
        rootsOfUnityLebesgueConstant (2 ^ binaryTrailingZeros l) := by
  have hp_inj := hp.injective
  have hp_mem := hp.mem_Icc
  obtain ⟨z, hz, rfl⟩ := (isRLejaSeq_def p).mp hp
  obtain ⟨hZ, hre⟩ := isLejaCircleSet_of_isDiskLejaSeq hz hr hl
  set Z := ((Finset.range (2 ^ (r + 1) + l)).image z) ∪
    ((Finset.range (2 ^ (r + 1) + l)).image fun k ↦ starRingEnd ℂ (z k))
  have himg := rLejaSeq_image_range_eq hz hr hl.le
  have hP_eq : (Finset.range (2 ^ r + 1 + l)).image (rLejaSeq z) = Z.image Complex.re :=
    himg.trans hre.symm
  have h6 := (diskLebesgueConstant_isLejaCircleSet_le l.popcount r l Z hZ rfl).2 hl1
  exact (univariateLebesgueConstant_le_diskLebesgueConstant_of_preimage hp_inj hp_mem
    (by have := Nat.two_pow_pos r; omega) (rLejaSeq_zero hz) (rLejaSeq_one hz)
    (fun w ↦ by rw [hP_eq]; exact isLejaCircleSet_mem_iff_re hZ w)).trans h6

/-- **Chkifa's binary prefix bound (classical constant $6\sqrt{5}$)**: weakening of
`univariateLebesgueConstant_two_pow_add_one_add_le` matching Chkifa's stated constant $6\sqrt{5}$,
for every $\mathfrak{R}$-Leja sequence `p`, every $r \ge 1$, and every $1 \le l < 2^r$:
$L(2^r + 1 + l) \le 6\sqrt{5} \cdot 2^{r + \sigma_1(l) - \sigma_0(l)} U_{2^{\sigma_0(l)}}$. -/
theorem univariateLebesgueConstant_chkifa_le {p : ℕ → ℝ} (hp : IsRLejaSeq p)
    {r l : ℕ} (hr : 1 ≤ r) (hl1 : 1 ≤ l) (hl : l < 2 ^ r) :
    LowerGrid.univariateLebesgueConstant p (2 ^ r + 1 + l) ≤
      6 * Real.sqrt 5 * (2 : ℝ) ^ (r + l.popcount - binaryTrailingZeros l) *
        rootsOfUnityLebesgueConstant (2 ^ binaryTrailingZeros l) := by
  have h6 := univariateLebesgueConstant_two_pow_add_one_add_le hp hr hl1 hl
  have h6_le : (6 : ℝ) ≤ 6 * Real.sqrt 5 := by
    have : (1 : ℝ) ≤ Real.sqrt 5 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hU_nn : 0 ≤ rootsOfUnityLebesgueConstant (2 ^ binaryTrailingZeros l) := by
    rw [rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant]
    exact diskLebesgueConstant_nonneg _
  exact h6.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h6_le (by positivity)) hU_nn)

/-- **Binary envelope bound**: for every $\mathfrak{R}$-Leja sequence `p`, every $r \ge 1$, and
every $1 \le l < 2^r$, $L(2^r + 1 + l) \le 6\sqrt{5} \cdot 2^r \cdot 2^{\sigma_1(l)}$. -/
theorem univariateLebesgueConstant_envelope_le {p : ℕ → ℝ} (hp : IsRLejaSeq p)
    {r l : ℕ} (hr : 1 ≤ r) (hl1 : 1 ≤ l) (hl : l < 2 ^ r) :
    LowerGrid.univariateLebesgueConstant p (2 ^ r + 1 + l) ≤
      6 * Real.sqrt 5 * (2 : ℝ) ^ r * (2 : ℝ) ^ l.popcount := by
  have h := univariateLebesgueConstant_chkifa_le hp hr hl1 hl
  have hd_lt : binaryTrailingZeros l < r := binaryTrailingZeros_lt_of_lt_two_pow hl1 hl
  have hU := rootsOfUnityLebesgueConstant_two_pow_le_self (binaryTrailingZeros l)
  calc LowerGrid.univariateLebesgueConstant p (2 ^ r + 1 + l)
      ≤ 6 * Real.sqrt 5 * (2 : ℝ) ^ (r + l.popcount - binaryTrailingZeros l) *
          (2 : ℝ) ^ binaryTrailingZeros l :=
        h.trans (mul_le_mul_of_nonneg_left hU (by positivity))
    _ = 6 * Real.sqrt 5 *
          ((2 : ℝ) ^ (r + l.popcount - binaryTrailingZeros l) *
            (2 : ℝ) ^ binaryTrailingZeros l) := by ring
    _ = 6 * Real.sqrt 5 * (2 : ℝ) ^ r * (2 : ℝ) ^ l.popcount := by
        rw [← pow_add, show r + l.popcount - binaryTrailingZeros l + binaryTrailingZeros l =
          r + l.popcount by omega, pow_add]; ring

private lemma exists_block_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ r k : ℕ, 1 ≤ r ∧ k < 2 ^ r ∧ m = 2 ^ r + 1 + k := by
  set r := Nat.log 2 (m - 1)
  have hm1_ge : 2 ≤ m - 1 := by omega
  have hr1 : 1 ≤ r := Nat.le_log_of_pow_le (by decide) (by simpa using hm1_ge)
  have hlo : 2 ^ r ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : m - 1 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨r, m - 1 - 2 ^ r, hr1, ?_, by omega⟩
  rw [pow_succ'] at hhi; omega

/-- **Uniform quadratic bound** $L(a) \le 6\sqrt{5} \cdot a^2$ for all $a \ge 1$ and all
$\mathfrak{R}$-Leja sequences `p`. -/
theorem univariateLebesgueConstant_le_quadratic {p : ℕ → ℝ} (hp : IsRLejaSeq p)
    {a : ℕ} (ha : 1 ≤ a) :
    LowerGrid.univariateLebesgueConstant p a ≤ 6 * Real.sqrt 5 * (a : ℝ) ^ 2 := by
  have h6s5 : (8 : ℝ) ≤ 6 * Real.sqrt 5 := by
    have : (4 : ℝ) / 3 ≤ Real.sqrt 5 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | ha3
  · rw [LowerGrid.univariateLebesgueConstant_one]; norm_num; linarith
  · have h2 := univariateLebesgueConstant_two_pow_le hp 1
    norm_num at h2 ⊢; linarith
  · obtain ⟨r, l, hr1, hl_lt, rfl⟩ := exists_block_of_three_le ha3
    rcases eq_or_ne l 0 with rfl | hl0
    · have hc := univariateLebesgueConstant_two_pow_add_one_le_eight hp r
      have hr_le : (r : ℝ) + 1 ≤ ((2 ^ r + 1 + 0 : ℕ) : ℝ) ^ 2 := by
        have h1 : r + 1 ≤ 2 ^ r + 1 := Nat.add_le_add_right (Nat.lt_two_pow_self (n := r)).le 1
        have h2 : (r : ℝ) + 1 ≤ ((2 ^ r + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : (1 : ℝ) ≤ ((2 ^ r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ r + 1)
        simp only [add_zero]; nlinarith
      calc LowerGrid.univariateLebesgueConstant p (2 ^ r + 1 + 0)
          ≤ 8 * ((r : ℝ) + 1) := by simpa using hc
        _ ≤ 6 * Real.sqrt 5 * ((2 ^ r + 1 + 0 : ℕ) : ℝ) ^ 2 :=
            mul_le_mul h6s5 hr_le (by positivity) (by positivity)
    · have he := univariateLebesgueConstant_envelope_le hp hr1 (Nat.pos_of_ne_zero hl0) hl_lt
      have hb_le : l.popcount ≤ r := by
        rw [Nat.popcount_def]
        exact (Finset.card_le_card fun k hk ↦
          Finset.mem_range.mpr (equivBitIndices_lt_of_lt_two_pow hl_lt hk)).trans_eq
          (Finset.card_range r)
      have hpow_le : (2 : ℝ) ^ r * (2 : ℝ) ^ l.popcount ≤
          ((2 ^ r + 1 + l : ℕ) : ℝ) ^ 2 := by
        have h1 : (2 : ℝ) ^ l.popcount ≤ (2 : ℝ) ^ r :=
          pow_le_pow_right₀ (by norm_num) hb_le
        have h2 : (2 : ℝ) ^ r ≤ ((2 ^ r + 1 + l : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ^ r ≤ 2 ^ r + 1 + l)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]
      calc LowerGrid.univariateLebesgueConstant p (2 ^ r + 1 + l)
          ≤ 6 * Real.sqrt 5 * ((2 : ℝ) ^ r * (2 : ℝ) ^ l.popcount) := by
            simpa [mul_assoc] using he
        _ ≤ 6 * Real.sqrt 5 * ((2 ^ r + 1 + l : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)

end Leja

end
