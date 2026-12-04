module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Regularized Caputo Fractional Derivatives and Volterra Equivalence for Caputo Cauchy Problems

Develops `regularizedCaputoDerivWithin` on real normed spaces, proves integer reduction and
coincidence with `caputoDerivOrder` on $C^{\lceil p \rceil}([a, b])$, establishes the
Kilbas–Srivastava–Trujillo (KST) Volterra integral equivalence for order $p \in (1, 2]$ Caputo
Cauchy problems on real Banach spaces, extends it to nonlinear Caputo IVPs with global Lipschitz
uniqueness, and constructs power-law and interior $C^1 \setminus C^2$ regularity-sharpness
witnesses.

## Main declarations

- `MeasureTheory.regularizedCaputoDerivWithin` (`_def`, `_nat`, `_of_mem_Ioo_one_two`, `_congr`,
  `_eq_caputoDerivOrder`): regularized Caputo derivative within $[a, b]$ and smooth coincidence.
- `ODE.caputoDefectIntegral` (`_def`, `_two`, `_of_ne_two`), `ODE.IsCaputoCauchySol`
  (`isCaputoCauchySol_iff`), `ODE.isCaputoCauchySol_iff_volterra`: order-$p \in (1, 2]$ Caputo
  defect integral, Cauchy solution predicate, and KST Volterra equivalence on real Banach spaces.
- `ODE.IsCaputoIVPSol` (`isCaputoIVPSol_iff`), `ODE.isCaputoIVPSol_iff_volterra`,
  `ODE.isCaputoIVPSol_unique_of_lipschitz`: nonlinear Caputo IVP equivalence and global uniqueness.
- `ODE.isCaputoCauchySol_sub_rpow`, `ODE.isCaputoCauchySol_regularity_sharpness`,
  `ODE.exists_not_isCaputoCauchySol`: power-law, $C^1 \setminus C^2$ sharpness, and negative
  witnesses.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

/-! ### Regularized Caputo Fractional Derivative -/

section RegularizedCaputo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularized left-sided Caputo fractional derivative within $[a, b]$: equals $u^{(n)}$ when
$p = n \in \mathbb{N}$ and the Riemann–Liouville derivative of the Taylor-subtracted remainder
$s \mapsto u(s) - \sum_{k = 0}^{\lceil p \rceil - 1} \frac{(s - a)^k}{k!} u_{[a, b]}^{(k)}(a)$
otherwise. -/
noncomputable def regularizedCaputoDerivWithin (p a b : ℝ) (u : ℝ → E) (t : ℝ) : E :=
  if p = (Nat.ceil p : ℝ) then iteratedDeriv (Nat.ceil p) u t
  else riemannLiouvilleDerivOrder (Nat.ceil p) p a
    (fun s ↦ u s - ∑ k ∈ Finset.range (Nat.ceil p),
      ((s - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k u (Icc a b) a) t

/-- Definitional unfolding of `MeasureTheory.regularizedCaputoDerivWithin`. -/
lemma regularizedCaputoDerivWithin_def (p a b : ℝ) (u : ℝ → E) (t : ℝ) :
    regularizedCaputoDerivWithin p a b u t =
      if p = (Nat.ceil p : ℝ) then iteratedDeriv (Nat.ceil p) u t
      else riemannLiouvilleDerivOrder (Nat.ceil p) p a
        (fun s ↦ u s - ∑ k ∈ Finset.range (Nat.ceil p),
          ((s - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k u (Icc a b) a) t := rfl

/-- At integer order $p = n \in \mathbb{N}$, `regularizedCaputoDerivWithin` reduces to
`iteratedDeriv n u t`. -/
@[simp, grind =] theorem regularizedCaputoDerivWithin_nat (n : ℕ) (a b : ℝ) (u : ℝ → E) (t : ℝ) :
    regularizedCaputoDerivWithin (n : ℝ) a b u t = iteratedDeriv n u t := by
  simp [regularizedCaputoDerivWithin_def, Nat.ceil_natCast]

/-- For $p \in (1, 2)$, `regularizedCaputoDerivWithin` takes the order-$2$ remainder form
$D_{a^+}^{2, p}(s \mapsto u(s) - u(a) - (s - a) \cdot u_{[a, b]}'(a))(t)$. -/
theorem regularizedCaputoDerivWithin_of_mem_Ioo_one_two {p a b : ℝ} {u : ℝ → E} {t : ℝ}
    (hp : p ∈ Ioo 1 2) :
    regularizedCaputoDerivWithin p a b u t =
      riemannLiouvilleDerivOrder 2 p a
        (fun s ↦ u s - u a - (s - a) • derivWithin u (Icc a b) a) t := by
  have hceil : Nat.ceil p = 2 :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num; exact hp.1, hp.2.le⟩
  have hne : p ≠ (Nat.ceil p : ℝ) := by rw [hceil]; norm_num; exact hp.2.ne
  rw [regularizedCaputoDerivWithin_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hceil]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, iteratedDerivWithin_zero, one_smul, pow_one,
    Nat.factorial_one, iteratedDerivWithin_one, sub_add_eq_sub_sub]

/-- Locality of `regularizedCaputoDerivWithin` on `Set.Icc a b` for $t \in (a, b)$. -/
theorem regularizedCaputoDerivWithin_congr {p a b t : ℝ} {u v : ℝ → E}
    (ht : t ∈ Ioo a b) (huv : EqOn u v (Icc a b)) :
    regularizedCaputoDerivWithin p a b u t = regularizedCaputoDerivWithin p a b v t := by
  rw [regularizedCaputoDerivWithin_def, regularizedCaputoDerivWithin_def]
  split_ifs with hp
  · exact (huv.mono Ioo_subset_Icc_self).iteratedDeriv_of_isOpen isOpen_Ioo (Nat.ceil p) ht
  · refine riemannLiouvilleDerivOrder_congr ht fun s hs ↦ ?_
    rw [huv (Ioo_subset_Icc_self hs)]
    refine congrArg (v s - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have ha : a ∈ Icc a b := ⟨le_rfl, (ht.1.trans ht.2).le⟩
    rw [huv.eventuallyEq_nhdsWithin.iteratedDerivWithin_eq (huv ha)]

private lemma iteratedDeriv_sub_pow_at (k j : ℕ) (a : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (s - a) ^ j) a = if j = k then (k.factorial : ℝ) else 0 := by
  rw [show (fun s : ℝ ↦ (s - a) ^ j) = fun s ↦ (s + (-a)) ^ j by ext s; rw [sub_eq_add_neg],
    iteratedDeriv_comp_add_const k (fun x : ℝ ↦ x ^ j) (-a)]
  dsimp only; rw [add_neg_cancel, iteratedDeriv_fun_pow_zero]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- Smooth coincidence: on a real Banach space $E$, for $0 < p$ non-integer, $a < b$,
$u \in C^{\lceil p \rceil}([a, b])$, and $t \in (a, b)$, `regularizedCaputoDerivWithin`
coincides with `caputoDerivOrder (Nat.ceil p) p a u t`. -/
theorem regularizedCaputoDerivWithin_eq_caputoDerivOrder [CompleteSpace E] {p a b t : ℝ}
    {u : ℝ → E} (hp0 : 0 < p) (hp_ne : p ≠ (Nat.ceil p : ℝ)) (hab : a < b)
    (hu : ContDiffOn ℝ (Nat.ceil p) u (Icc a b)) (ht : t ∈ Ioo a b) :
    regularizedCaputoDerivWithin p a b u t = caputoDerivOrder (Nat.ceil p) p a u t := by
  set n : ℕ := Nat.ceil p
  have hn : 1 ≤ n := Nat.ceil_pos.mpr hp0
  have hp_hi : p < (n : ℝ) := lt_of_le_of_ne (Nat.le_ceil p) hp_ne
  have hp_lo : (n : ℝ) - 1 < p := by
    by_contra hle; push Not at hle
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hceil_le : n ≤ n - 1 := Nat.ceil_le.mpr (h1.symm ▸ hle)
    omega
  let P : ℝ → E := fun s ↦ ∑ j ∈ Finset.range n,
    ((s - a) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j u (Icc a b) a
  let w : ℝ → E := fun s ↦ u s - P s
  have hP_cd : ContDiff ℝ ⊤ P := ContDiff.sum fun j _ ↦
    (((contDiff_id.sub contDiff_const).pow j).div_const _).smul contDiff_const
  have hw_cd : ContDiffOn ℝ n w (Icc a b) := hu.sub (hP_cd.contDiffOn.of_le le_top)
  have hP_der_at : ∀ k : ℕ, ∀ x : ℝ,
      iteratedDeriv k P x = ∑ j ∈ Finset.range n,
        (iteratedDeriv k (fun s : ℝ ↦ (s - a) ^ j) x / (j.factorial : ℝ)) •
          iteratedDerivWithin j u (Icc a b) a := fun k x ↦ by
    rw [show P = fun s ↦ ∑ j ∈ Finset.range n, ((s - a) ^ j / (j.factorial : ℝ)) •
        iteratedDerivWithin j u (Icc a b) a from rfl,
      iteratedDeriv_fun_sum fun j _ ↦
        (((contDiffAt_id.sub contDiffAt_const).pow j).div_const _).smul contDiffAt_const]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_smul_const (((contDiffAt_id.sub contDiffAt_const).pow j).div_const _),
      iteratedDeriv_div_const]
  have hzero : ∀ k < n, iteratedDerivWithin k w (Icc a b) a = 0 := fun k hk ↦ by
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    rw [show w = u - P from rfl, iteratedDerivWithin_sub ha (uniqueDiffOn_Icc hab)
        ((hu a ha).of_le (by exact_mod_cast hk.le)) (hP_cd.contDiffWithinAt.of_le le_top),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hP_cd.contDiffAt.of_le le_top) ha, hP_der_at k a,
      show (∑ j ∈ Finset.range n,
          (iteratedDeriv k (fun s : ℝ ↦ (s - a) ^ j) a / (j.factorial : ℝ)) •
            iteratedDerivWithin j u (Icc a b) a) =
          ∑ j ∈ Finset.range n, if j = k then iteratedDerivWithin j u (Icc a b) a else 0 from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [iteratedDeriv_sub_pow_at k j a]
          split_ifs with hjk
          · subst hjk; rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_smul]
          · rw [zero_div, zero_smul]]
    simp [Finset.mem_range.mpr hk]
  have hcap : caputoDerivOrder n p a w t = caputoDerivOrder n p a u t := by
    rw [caputoDerivOrder_def, caputoDerivOrder_def]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Ioo a b := ⟨hs.1, hs.2.trans ht.2⟩
    have hPn_zero : iteratedDeriv n P s = 0 := by
      rw [hP_der_at n s]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hpow0 : iteratedDeriv n (fun x : ℝ ↦ (x - a) ^ j) s = 0 := by
        rw [show (fun x : ℝ ↦ (x - a) ^ j) = fun x ↦ (x + (-a)) ^ j by
            ext x; rw [sub_eq_add_neg],
          iteratedDeriv_comp_add_const n (fun x : ℝ ↦ x ^ j) (-a)]
        dsimp only
        rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hj),
          Nat.cast_zero, zero_mul]
      rw [hpow0, zero_div, zero_smul]
    rw [show w = u - P from rfl, iteratedDeriv_sub (hu.contDiffAt (Icc_mem_nhds hs_mem.1 hs_mem.2))
        (hP_cd.contDiffAt.of_le le_top), hPn_zero, sub_zero]
  rw [regularizedCaputoDerivWithin_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ne)]
  change riemannLiouvilleDerivOrder n p a w t = caputoDerivOrder n p a u t
  rw [riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum_within hn hp_lo hp_hi ht hw_cd,
    hcap, Finset.sum_eq_zero fun k hk ↦ by rw [hzero k (Finset.mem_range.mp hk), smul_zero],
    add_zero]

end RegularizedCaputo

end MeasureTheory

namespace ODE

open MeasureTheory

/-! ### Order-$p \in (1, 2]$ Caputo Cauchy Solution and KST Volterra Equivalence -/

section CaputoCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Order-$p \in (1, 2]$ Caputo defect integral of $u$ at basepoint $a$ with initial data
$(\alpha_1, \chi_1)$: $s \mapsto u(s) - \alpha_1 - (s - a)\chi_1$ at $p = 2$, and
$I_{a^+}^{2 - p}(s \mapsto u(s) - \alpha_1 - (s - a)\chi_1)$ otherwise. -/
noncomputable def caputoDefectIntegral (p a : ℝ) (α₁ χ₁ : E) (u : ℝ → E) : ℝ → E :=
  if p = 2 then fun s ↦ u s - α₁ - (s - a) • χ₁
  else riemannLiouvilleIntegral (2 - p) a (fun s ↦ u s - α₁ - (s - a) • χ₁)

/-- Definitional unfolding of `ODE.caputoDefectIntegral`. -/
lemma caputoDefectIntegral_def (p a : ℝ) (α₁ χ₁ : E) (u : ℝ → E) :
    caputoDefectIntegral p a α₁ χ₁ u =
      if p = 2 then fun s ↦ u s - α₁ - (s - a) • χ₁
      else riemannLiouvilleIntegral (2 - p) a (fun s ↦ u s - α₁ - (s - a) • χ₁) := rfl

/-- At $p = 2$, `caputoDefectIntegral` reduces to the linear-defect remainder. -/
@[simp, grind =] theorem caputoDefectIntegral_two (a : ℝ) (α₁ χ₁ : E) (u : ℝ → E) :
    caputoDefectIntegral 2 a α₁ χ₁ u = fun s ↦ u s - α₁ - (s - a) • χ₁ := by
  simp [caputoDefectIntegral_def]

/-- For $p \neq 2$, `caputoDefectIntegral` reduces to $I_{a^+}^{2 - p}$ of the defect. -/
@[simp, grind =] theorem caputoDefectIntegral_of_ne_two {p : ℝ} (hp : p ≠ 2) (a : ℝ)
    (α₁ χ₁ : E) (u : ℝ → E) :
    caputoDefectIntegral p a α₁ χ₁ u =
      riemannLiouvilleIntegral (2 - p) a (fun s ↦ u s - α₁ - (s - a) • χ₁) := by
  simp [caputoDefectIntegral_def, hp]

/-- Solution predicate for the order-$p \in (1, 2]$ regularized Caputo Cauchy problem on
$[a, b]$: ${}^C D_{a^+}^p u(t) = h(t)$ on $(a, b)$ with $u(a) = \alpha_1$,
$u_{[a, b]}'(a) = \chi_1$, $u \in C([a, b])$, and twice-differentiable defect on $(a, b)$. -/
def IsCaputoCauchySol (p a b : ℝ) (α₁ χ₁ : E) (h : ℝ → E) (u : ℝ → E) : Prop :=
  ContinuousOn u (Icc a b) ∧ u a = α₁ ∧ HasDerivWithinAt u χ₁ (Icc a b) a ∧
    DifferentiableOn ℝ (caputoDefectIntegral p a α₁ χ₁ u) (Ioo a b) ∧
    DifferentiableOn ℝ (deriv (caputoDefectIntegral p a α₁ χ₁ u)) (Ioo a b) ∧
    ∀ t ∈ Ioo a b, regularizedCaputoDerivWithin p a b u t = h t

/-- Unfolding equivalence for `ODE.IsCaputoCauchySol`. -/
@[simp, grind =] theorem isCaputoCauchySol_iff (p a b : ℝ) (α₁ χ₁ : E) (h : ℝ → E) (u : ℝ → E) :
    IsCaputoCauchySol p a b α₁ χ₁ h u ↔
      ContinuousOn u (Icc a b) ∧ u a = α₁ ∧ HasDerivWithinAt u χ₁ (Icc a b) a ∧
        DifferentiableOn ℝ (caputoDefectIntegral p a α₁ χ₁ u) (Ioo a b) ∧
        DifferentiableOn ℝ (deriv (caputoDefectIntegral p a α₁ χ₁ u)) (Ioo a b) ∧
        ∀ t ∈ Ioo a b, regularizedCaputoDerivWithin p a b u t = h t := Iff.rfl

/-- Continuity on $[a, b]$ of a Caputo Cauchy solution. -/
theorem IsCaputoCauchySol.continuousOn {p a b : ℝ} {α₁ χ₁ : E} {h u : ℝ → E}
    (hsol : IsCaputoCauchySol p a b α₁ χ₁ h u) : ContinuousOn u (Icc a b) := hsol.1

/-- Left initial value $u(a) = \alpha_1$ of a Caputo Cauchy solution. -/
theorem IsCaputoCauchySol.eval_left {p a b : ℝ} {α₁ χ₁ : E} {h u : ℝ → E}
    (hsol : IsCaputoCauchySol p a b α₁ χ₁ h u) : u a = α₁ := hsol.2.1

/-- Right-sided derivative at $a$ within $[a, b]$ of a Caputo Cauchy solution. -/
theorem IsCaputoCauchySol.hasDerivWithinAt_left {p a b : ℝ} {α₁ χ₁ : E} {h u : ℝ → E}
    (hsol : IsCaputoCauchySol p a b α₁ χ₁ h u) : HasDerivWithinAt u χ₁ (Icc a b) a := hsol.2.2.1

/-- Value of `derivWithin u (Icc a b) a` for a Caputo Cauchy solution when $a < b$. -/
theorem IsCaputoCauchySol.derivWithin_left {p a b : ℝ} {α₁ χ₁ : E} {h u : ℝ → E}
    (hab : a < b) (hsol : IsCaputoCauchySol p a b α₁ χ₁ h u) : derivWithin u (Icc a b) a = χ₁ :=
  hsol.hasDerivWithinAt_left.derivWithin
    ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ⟨le_rfl, hab.le⟩)

/-- Differential equation satisfaction on $(a, b)$ for a Caputo Cauchy solution. -/
theorem IsCaputoCauchySol.eq_rhs {p a b : ℝ} {α₁ χ₁ : E} {h u : ℝ → E}
    (hsol : IsCaputoCauchySol p a b α₁ χ₁ h u) :
    ∀ t ∈ Ioo a b, regularizedCaputoDerivWithin p a b u t = h t := hsol.2.2.2.2.2

private lemma tendsto_sub_rpow_zero {a r : ℝ} (hr : 0 < r) (s : Set ℝ) :
    Tendsto (fun t : ℝ ↦ (t - a) ^ r) (𝓝[s] a) (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ t - a) (𝓝 a) (𝓝 0) := by
    simpa [sub_self] using (tendsto_id (x := 𝓝 a)).sub (tendsto_const_nhds (x := a))
  have hcomp := ((Real.continuous_rpow_const hr.le).tendsto 0).comp hsub
  rw [Real.zero_rpow hr.ne'] at hcomp
  exact hcomp.mono_left nhdsWithin_le_nhds

private lemma hasDerivWithinAt_riemannLiouvilleIntegral_zero_of_one_lt {p a b : ℝ} {h : ℝ → E}
    (hp : 1 < p) (hh : ContinuousOn h (Icc a b)) :
    HasDerivWithinAt (riemannLiouvilleIntegral p a h) 0 (Icc a b) a := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa using ((tendsto_sub_rpow_zero (sub_pos.mpr hp) (Icc a b \ {a})).const_mul M).div_const
      (Real.Gamma (p + 1)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hat : a < t := lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)
  have hta : 0 < t - a := sub_pos.mpr hat
  have hbound := norm_riemannLiouvilleIntegral_le (by linarith : 0 < p) hat.le
    fun s hs ↦ hM s ⟨hs.1.le, hs.2.le.trans ht.1.2⟩
  rw [slope_def_module, riemannLiouvilleIntegral_same, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hta]
  calc (t - a)⁻¹ * ‖riemannLiouvilleIntegral p a h t‖
      ≤ (t - a)⁻¹ * (M * (t - a) ^ p / Real.Gamma (p + 1)) := by gcongr
    _ = M * (t - a) ^ (p - 1) / Real.Gamma (p + 1) := by
        rw [← Real.rpow_neg_one, show (t - a) ^ (-1 : ℝ) * (M * (t - a) ^ p / Real.Gamma (p + 1)) =
            M * ((t - a) ^ (-1 : ℝ) * (t - a) ^ p) / Real.Gamma (p + 1) by ring,
          ← Real.rpow_add hta, neg_add_eq_sub]

private lemma hasDerivWithinAt_caputoDefectIntegral_zero {p a b : ℝ} {w : ℝ → E}
    (hp : p ∈ Ioo 1 2) (hwa : w a = 0) (hwa' : HasDerivWithinAt w 0 (Icc a b) a) :
    HasDerivWithinAt (riemannLiouvilleIntegral (2 - p) a w) 0 (Icc a b) a := by
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp hwa') 1 zero_lt_one
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa using (tendsto_sub_rpow_zero (sub_pos.mpr hp.2) (Icc a b \ {a})).div_const
      (Real.Gamma (3 - p)))
  have hball : Ioo (a - δ) (a + δ) ∈ 𝓝[Icc a b \ {a}] a :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [self_mem_nhdsWithin, hball] with t ht htd
  have hat : a < t := lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)
  have hta : 0 < t - a := sub_pos.mpr hat
  have hw_le : ∀ s ∈ Ioo a t, ‖w s‖ ≤ t - a := fun s hs ↦ by
    have hsd := hδ_spec ⟨⟨hs.1.le, hs.2.le.trans ht.1.2⟩, hs.1.ne'⟩
      (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2, htd.2])
    rw [dist_zero_right, slope_def_module, hwa, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (sub_pos.mpr hs.1)] at hsd
    linarith [(inv_mul_lt_one₀ (sub_pos.mpr hs.1)).mp (by simpa using hsd), hs.2]
  have hbound := norm_riemannLiouvilleIntegral_le (by linarith [hp.2] : 0 < 2 - p) hat.le hw_le
  rw [show (2 - p) + 1 = 3 - p by ring] at hbound
  rw [slope_def_module, riemannLiouvilleIntegral_same, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hta]
  calc (t - a)⁻¹ * ‖riemannLiouvilleIntegral (2 - p) a w t‖
      ≤ (t - a)⁻¹ * ((t - a) * (t - a) ^ (2 - p) / Real.Gamma (3 - p)) := by gcongr
    _ = (t - a) ^ (2 - p) / Real.Gamma (3 - p) := by
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hta.ne', one_mul]

variable [CompleteSpace E]

private lemma second_order_ivp_eq_riemannLiouvilleIntegral_two {a b : ℝ} {w h : ℝ → E}
    (hab : a < b) (hh : ContinuousOn h (Icc a b)) (hw_cont : ContinuousOn w (Icc a b))
    (hwa : w a = 0) (hwa' : HasDerivWithinAt w 0 (Icc a b) a)
    (hw_diff : DifferentiableOn ℝ w (Ioo a b)) (hwd_diff : DifferentiableOn ℝ (deriv w) (Ioo a b))
    (hw2 : ∀ t ∈ Ioo a b, deriv (deriv w) t = h t) :
    ∀ t ∈ Icc a b, w t = riemannLiouvilleIntegral 2 a h t := by
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let v : ℝ → E := fun t ↦ deriv w m + ∫ s in m..t, h s
  have hv_cont : ContinuousOn v (Icc a b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (hh.intervalIntegrable_of_Icc hab.le : IntervalIntegrable h volume a b)
      (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hm)
    rw [uIcc_of_le hab.le] at hp; exact continuousOn_const.add hp
  have hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (h t) t := fun t ht ↦ by
    have hm_int : IntervalIntegrable h volume m t := (hh.mono
      (uIcc_subset_Icc (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self ht))).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter h (𝓝 t) :=
      (hh.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    simpa [v] using (intervalIntegral.integral_hasDerivAt_right hm_int hsm
      (hh.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add (deriv w m)
  have hdw_eq : EqOn (deriv w) v (Ioo a b) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected hwd_diff
      (fun t ht ↦ (hv_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [hw2 t ht, (hv_deriv t ht).deriv]) hm (by simp [v])
  have hw_int : ∀ t ∈ Icc a b, w t = ∫ s in a..t, v s := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · simp [hwa]
    · have ht_sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le (hw_cont.mono ht_sub)
        (fun s hs ↦ by
          have hs_mem : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
          have hd := ((hw_diff s hs_mem).differentiableAt
            (Ioo_mem_nhds hs_mem.1 hs_mem.2)).hasDerivAt
          rwa [hdw_eq hs_mem] at hd) ((hv_cont.mono ht_sub).intervalIntegrable_of_Icc hat.le)
      rw [hwa, sub_zero] at hsub; exact hsub.symm
  have hva : v a = 0 := by
    have hsm : StronglyMeasurableAtFilter v (𝓝[>] a) := ⟨Ioo a b, Ioo_mem_nhdsGT hab,
      (hv_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hcwa : ContinuousWithinAt v (Ioi a) a :=
      (hv_cont a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
    have hv_has : HasDerivWithinAt (fun t ↦ ∫ s in a..t, v s) (v a) (Icc a b) a :=
      (intervalIntegral.integral_hasDerivWithinAt_right
        (by simp : IntervalIntegrable v volume a a) hsm hcwa).mono Icc_subset_Ici_self
    have hw_has := hv_has.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin hw_int)
      (by simpa using hw_int a ⟨le_rfl, hab.le⟩)
    have huniq := (uniqueDiffOn_Icc hab).uniqueDiffWithinAt ⟨le_rfl, hab.le⟩
    exact (hw_has.derivWithin huniq).symm.trans (hwa'.derivWithin huniq)
  have hv_eq : ∀ s ∈ Icc a b, v s = riemannLiouvilleIntegral 1 a h s := fun s hs ↦ by
    have h1 : IntervalIntegrable h volume a m :=
      (hh.mono (Icc_subset_Icc_right (Ioo_subset_Icc_self hm).2)).intervalIntegrable_of_Icc
        (Ioo_subset_Icc_self hm).1
    have h2 : IntervalIntegrable h volume m s :=
      (hh.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hm) hs)).intervalIntegrable
    rw [show v s = v s - v a by rw [hva, sub_zero]]; dsimp only [v]
    rw [add_sub_add_left_eq_sub, sub_eq_add_neg, ← intervalIntegral.integral_symm, add_comm,
      intervalIntegral.integral_add_adjacent_intervals h1 h2, riemannLiouvilleIntegral_one,
      intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
  intro t ht
  have hcongr : ∫ s in a..t, v s = ∫ s in a..t, riemannLiouvilleIntegral 1 a h s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; exact hv_eq s ⟨hs.1, hs.2.trans ht.2⟩
  rw [hw_int t ht, hcongr, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    ← riemannLiouvilleIntegral_one,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos one_pos hh ht,
    show (1 : ℝ) + 1 = 2 by norm_num]

/-- **KST Volterra equivalence for order-$p \in (1, 2]$ Caputo Cauchy problems**:
on a real Banach space $E$, for $p \in (1, 2]$, $a < b$, and $h \in C([a, b])$, $u$ satisfies
`ODE.IsCaputoCauchySol p a b α₁ χ₁ h u` if and only if for every $t \in [a, b]$,
$u(t) = \alpha_1 + (t - a)\chi_1 + (I_{a^+}^p h)(t)$. -/
theorem isCaputoCauchySol_iff_volterra {p a b : ℝ} {α₁ χ₁ : E} {h u : ℝ → E}
    (hp : p ∈ Ioc 1 2) (hab : a < b) (hh : ContinuousOn h (Icc a b)) :
    IsCaputoCauchySol p a b α₁ χ₁ h u ↔
      ∀ t ∈ Icc a b, u t = α₁ + (t - a) • χ₁ + riemannLiouvilleIntegral p a h t := by
  let w : ℝ → E := fun s ↦ u s - α₁ - (s - a) • χ₁
  constructor
  · intro hsol
    have hw_cont : ContinuousOn w (Icc a b) := (hsol.continuousOn.sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)
    have hwa : w a = 0 := by simp [w, hsol.eval_left]
    have hwa' : HasDerivWithinAt w 0 (Icc a b) a := by
      have hlin := ((hasDerivWithinAt_id a (Icc a b)).sub_const a).smul_const χ₁
      simpa [w] using (hsol.hasDerivWithinAt_left.sub_const α₁).fun_sub hlin
    rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
    · have hw_diff : DifferentiableOn ℝ w (Ioo a b) := by
        simpa [caputoDefectIntegral_two] using hsol.2.2.2.1
      have hwd_diff : DifferentiableOn ℝ (deriv w) (Ioo a b) := by
        simpa [caputoDefectIntegral_two] using hsol.2.2.2.2.1
      have hw2 : ∀ t ∈ Ioo a b, deriv (deriv w) t = h t := fun t ht ↦ by
        have hdu_eq : EqOn (deriv u) (fun s ↦ deriv w s + χ₁) (Ioo a b) := fun s hs ↦ by
          have hws := ((hw_diff s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)).hasDerivAt
          have hls : HasDerivAt (fun r : ℝ ↦ α₁ + (r - a) • χ₁) χ₁ s := by
            simpa using (((hasDerivAt_id' s).sub_const a).smul_const χ₁).const_add α₁
          rw [show u = fun r ↦ w r + (α₁ + (r - a) • χ₁) by ext r; dsimp only [w]; abel]
          exact (hws.add hls).deriv
        have hreg := hsol.eq_rhs t ht
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, regularizedCaputoDerivWithin_nat,
          iteratedDeriv_succ, iteratedDeriv_one] at hreg
        have hdt := ((hwd_diff t ht).differentiableAt
          (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt.add_const χ₁
        rw [← hreg, (hdt.congr_of_eventuallyEq
          (Eventually.mono (Ioo_mem_nhds ht.1 ht.2) hdu_eq)).deriv]
      have hrep := second_order_ivp_eq_riemannLiouvilleIntegral_two hab hh hw_cont hwa hwa'
        hw_diff hwd_diff hw2
      intro t ht; rw [← hrep t ht]; dsimp only [w]; abel
    · let D : ℝ → E := riemannLiouvilleIntegral (2 - p) a w
      have hD_eq := caputoDefectIntegral_of_ne_two hp_lt.ne a α₁ χ₁ u
      have hD_diff : DifferentiableOn ℝ D (Ioo a b) := by simpa [hD_eq] using hsol.2.2.2.1
      have hDd_diff : DifferentiableOn ℝ (deriv D) (Ioo a b) := by
        simpa [hD_eq] using hsol.2.2.2.2.1
      have hD2 : ∀ t ∈ Ioo a b, deriv (deriv D) t = h t := fun t ht ↦ by
        have hreg := hsol.eq_rhs t ht
        rwa [regularizedCaputoDerivWithin_of_mem_Ioo_one_two ⟨hp.1, hp_lt⟩,
          hsol.eval_left, hsol.derivWithin_left hab, riemannLiouvilleDerivOrder_def, Nat.cast_two,
          iteratedDeriv_succ, iteratedDeriv_one] at hreg
      have hD_rep := second_order_ivp_eq_riemannLiouvilleIntegral_two hab hh
        (continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hp_lt) hab.le hw_cont)
        (riemannLiouvilleIntegral_same (2 - p) a w)
        (hasDerivWithinAt_caputoDefectIntegral_zero ⟨hp.1, hp_lt⟩ hwa hwa')
        hD_diff hDd_diff hD2
      let Hp : ℝ → E := riemannLiouvilleIntegral p a h
      have hHp_cont := continuousOn_riemannLiouvilleIntegral (by linarith [hp.1]) hab.le hh
      let g : ℝ → E := fun s ↦ w s - Hp s
      have hg_cont : ContinuousOn g (Icc a b) := hw_cont.sub hHp_cont
      have hg_int0 : ∀ t ∈ Icc a b, riemannLiouvilleIntegral (2 - p) a g t = 0 := fun t ht ↦ by
        have hsem := riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hp_lt)
          (by linarith [hp.1]) hh ht
        rw [sub_add_cancel] at hsem
        rw [show g = w - Hp from rfl, riemannLiouvilleIntegral_sub
            (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hp_lt)
              (hw_cont.mono (Icc_subset_Icc_right ht.2)))
            (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hp_lt)
              (hHp_cont.mono (Icc_subset_Icc_right ht.2))),
          ← (hD_rep t ht).trans hsem.symm, sub_self]
      have hg1 : ∀ t ∈ Icc a b, riemannLiouvilleIntegral 1 a g t = 0 := fun t ht ↦ by
        rw [show (1 : ℝ) = (p - 1) + (2 - p) by ring,
          ← riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hp.1)
            (sub_pos.mpr hp_lt) hg_cont ht,
          riemannLiouvilleIntegral_congr (g := (0 : ℝ → E))
            fun s hs ↦ hg_int0 s ⟨hs.1.le, hs.2.le.trans ht.2⟩, riemannLiouvilleIntegral_zero]
      have hg_Ioo : EqOn g 0 (Ioo a b) := fun t ht ↦ by
        have hev : riemannLiouvilleIntegral 1 a g =ᶠ[𝓝 t] (0 : ℝ → E) :=
          Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hg1 s (Ioo_subset_Icc_self hs)
        have h1 := iteratedDeriv_riemannLiouvilleIntegral_nat (n := 1) le_rfl hg_cont ht
        rw [Nat.cast_one, hev.iteratedDeriv_eq 1, iteratedDeriv_const_zero] at h1; exact h1.symm
      have hg_Icc := hg_Ioo.of_subset_closure hg_cont continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo hab.ne).symm.subset
      intro t ht; have hwt : w t = Hp t := sub_eq_zero.mp (hg_Icc ht)
      dsimp only [w, Hp] at hwt; rw [← hwt]; abel
  · intro hvolt
    let Hp : ℝ → E := riemannLiouvilleIntegral p a h
    have hp0 : 0 < p := by linarith [hp.1]
    have hu_cont : ContinuousOn u (Icc a b) :=
      ((continuousOn_const.add ((continuousOn_id.sub continuousOn_const).smul
        continuousOn_const)).add
        (continuousOn_riemannLiouvilleIntegral hp0 hab.le hh)).congr fun t ht ↦ hvolt t ht
    have hua : u a = α₁ := by rw [hvolt a ⟨le_rfl, hab.le⟩]; simp
    have hua' : HasDerivWithinAt u χ₁ (Icc a b) a := by
      have hlin := (((hasDerivWithinAt_id a (Icc a b)).sub_const a).smul_const χ₁).const_add α₁
      have hsum : HasDerivWithinAt (fun t ↦ α₁ + (t - a) • χ₁ + Hp t) χ₁ (Icc a b) a := by
        simpa using hlin.fun_add (hasDerivWithinAt_riemannLiouvilleIntegral_zero_of_one_lt hp.1 hh)
      exact hsum.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin hvolt)
        (hvolt a ⟨le_rfl, hab.le⟩)
    let H₂ : ℝ → E := riemannLiouvilleIntegral ((2 : ℕ) : ℝ) a h
    have hH₂_cd := contDiffOn_riemannLiouvilleIntegral_nat (n := 2) (by omega) hh
    have hH₂_der : ∀ t ∈ Ioo a b, iteratedDeriv 2 H₂ t = h t := fun t ht ↦
      iteratedDeriv_riemannLiouvilleIntegral_nat (n := 2) (by omega) hh ht
    have hdef_eq : EqOn (caputoDefectIntegral p a α₁ χ₁ u) H₂ (Ioo a b) := fun t ht ↦ by
      rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
      · rw [caputoDefectIntegral_two]; dsimp only [H₂]
        rw [hvolt t (Ioo_subset_Icc_self ht), Nat.cast_two]; abel
      · rw [caputoDefectIntegral_of_ne_two hp_lt.ne]
        calc riemannLiouvilleIntegral (2 - p) a w t
            = riemannLiouvilleIntegral (2 - p) a Hp t := riemannLiouvilleIntegral_congr
                fun s hs ↦ by
                  dsimp only [w, Hp]; rw [hvolt s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩]; abel
          _ = riemannLiouvilleIntegral ((2 - p) + p) a h t :=
              riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hp_lt) hp0 hh
                (Ioo_subset_Icc_self ht)
          _ = H₂ t := by simp [H₂]
    refine ⟨hu_cont, hua, hua', (hH₂_cd.differentiableOn (by norm_num)).congr hdef_eq,
      ((hH₂_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn one_ne_zero).congr
        fun x hx ↦ by
          simpa only [iteratedDeriv_one] using hdef_eq.iteratedDeriv_of_isOpen isOpen_Ioo 1 hx,
      fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
    · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, regularizedCaputoDerivWithin_nat]
      have hev : u =ᶠ[𝓝 t] fun s ↦ α₁ + (s - a) • χ₁ + Hp s :=
        Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hvolt s (Ioo_subset_Icc_self hs)
      have hlin_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ α₁ + (s - a) • χ₁) t :=
        contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const)
      have hlin2 : iteratedDeriv 2 (fun s : ℝ ↦ α₁ + (s - a) • χ₁) t = 0 := by
        have hd1 : deriv (fun s : ℝ ↦ α₁ + (s - a) • χ₁) = fun _ ↦ χ₁ := by
          ext s; simpa using ((((hasDerivAt_id' s).sub_const a).smul_const χ₁).const_add α₁).deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
      rw [hev.iteratedDeriv_eq 2, show Hp = H₂ by simp [Hp, H₂],
        iteratedDeriv_fun_add hlin_cd (hH₂_cd.contDiffAt (Ioo_mem_nhds ht.1 ht.2)),
        hlin2, zero_add]
      exact hH₂_der t ht
    · have hda := hua'.derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ⟨le_rfl, hab.le⟩)
      rw [regularizedCaputoDerivWithin_of_mem_Ioo_one_two ⟨hp.1, hp_lt⟩, hua, hda,
        riemannLiouvilleDerivOrder_def, Nat.cast_two,
        ← caputoDefectIntegral_of_ne_two hp_lt.ne a α₁ χ₁ u,
        hdef_eq.iteratedDeriv_of_isOpen isOpen_Ioo 2 ht, hH₂_der t ht]

end CaputoCauchy

/-! ### Nonlinear Caputo Initial Value Problems and Global Lipschitz Uniqueness -/

section CaputoIVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution predicate for the nonlinear order-$p \in (1, 2]$ regularized Caputo initial value
problem ${}^C D_{a^+}^p u(t) = f(t, u(t))$ on $(a, b)$ with $u([a, b]) \subseteq D$,
$u(a) = \alpha_1$, and $u_{[a, b]}'(a) = \chi_1$. -/
def IsCaputoIVPSol (p a b : ℝ) (D : Set E) (α₁ χ₁ : E) (f : ℝ → E → E) (u : ℝ → E) : Prop :=
  (∀ t ∈ Icc a b, u t ∈ D) ∧ IsCaputoCauchySol p a b α₁ χ₁ (fun t ↦ f t (u t)) u

/-- Unfolding equivalence for `ODE.IsCaputoIVPSol`. -/
@[simp, grind =] theorem isCaputoIVPSol_iff (p a b : ℝ) (D : Set E) (α₁ χ₁ : E)
    (f : ℝ → E → E) (u : ℝ → E) :
    IsCaputoIVPSol p a b D α₁ χ₁ f u ↔
      (∀ t ∈ Icc a b, u t ∈ D) ∧ IsCaputoCauchySol p a b α₁ χ₁ (fun t ↦ f t (u t)) u := Iff.rfl

/-- Domain invariance $u([a, b]) \subseteq D$ of a nonlinear Caputo IVP solution. -/
theorem IsCaputoIVPSol.mem_domain {p a b : ℝ} {D : Set E} {α₁ χ₁ : E} {f : ℝ → E → E}
    {u : ℝ → E} (hsol : IsCaputoIVPSol p a b D α₁ χ₁ f u) : ∀ t ∈ Icc a b, u t ∈ D := hsol.1

/-- Underlying `ODE.IsCaputoCauchySol` of a nonlinear Caputo IVP solution. -/
theorem IsCaputoIVPSol.isCaputoCauchySol {p a b : ℝ} {D : Set E} {α₁ χ₁ : E}
    {f : ℝ → E → E} {u : ℝ → E} (hsol : IsCaputoIVPSol p a b D α₁ χ₁ f u) :
    IsCaputoCauchySol p a b α₁ χ₁ (fun t ↦ f t (u t)) u := hsol.2

/-- Continuity on $[a, b]$ of a nonlinear Caputo IVP solution. -/
theorem IsCaputoIVPSol.continuousOn {p a b : ℝ} {D : Set E} {α₁ χ₁ : E} {f : ℝ → E → E}
    {u : ℝ → E} (hsol : IsCaputoIVPSol p a b D α₁ χ₁ f u) : ContinuousOn u (Icc a b) :=
  hsol.isCaputoCauchySol.continuousOn

/-- Left initial value $u(a) = \alpha_1$ of a nonlinear Caputo IVP solution. -/
theorem IsCaputoIVPSol.eval_left {p a b : ℝ} {D : Set E} {α₁ χ₁ : E} {f : ℝ → E → E}
    {u : ℝ → E} (hsol : IsCaputoIVPSol p a b D α₁ χ₁ f u) : u a = α₁ :=
  hsol.isCaputoCauchySol.eval_left

/-- Right-sided derivative at $a$ within $[a, b]$ of a nonlinear Caputo IVP solution. -/
theorem IsCaputoIVPSol.hasDerivWithinAt_left {p a b : ℝ} {D : Set E} {α₁ χ₁ : E}
    {f : ℝ → E → E} {u : ℝ → E} (hsol : IsCaputoIVPSol p a b D α₁ χ₁ f u) :
    HasDerivWithinAt u χ₁ (Icc a b) a := hsol.isCaputoCauchySol.hasDerivWithinAt_left

/-- Differential equation satisfaction on $(a, b)$ for a nonlinear Caputo IVP solution. -/
theorem IsCaputoIVPSol.eq_rhs {p a b : ℝ} {D : Set E} {α₁ χ₁ : E} {f : ℝ → E → E}
    {u : ℝ → E} (hsol : IsCaputoIVPSol p a b D α₁ χ₁ f u) :
    ∀ t ∈ Ioo a b, regularizedCaputoDerivWithin p a b u t = f t (u t) :=
  hsol.isCaputoCauchySol.eq_rhs

variable [CompleteSpace E]

/-- **Volterra equivalence for nonlinear order-$p \in (1, 2]$ Caputo IVPs**:
on a real Banach space $E$, for $p \in (1, 2]$, $a < b$, and $f$ jointly continuous on
$[a, b] \times D$, $u$ satisfies `ODE.IsCaputoIVPSol p a b D α₁ χ₁ f u` if and only if
$u \in C([a, b])$, $u([a, b]) \subseteq D$, and $u$ satisfies the Volterra equation on $[a, b]$. -/
theorem isCaputoIVPSol_iff_volterra {p a b : ℝ} {D : Set E} {α₁ χ₁ : E} {f : ℝ → E → E}
    {u : ℝ → E} (hp : p ∈ Ioc 1 2) (hab : a < b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ D)) :
    IsCaputoIVPSol p a b D α₁ χ₁ f u ↔
      ContinuousOn u (Icc a b) ∧ (∀ t ∈ Icc a b, u t ∈ D) ∧
        ∀ t ∈ Icc a b,
          u t = α₁ + (t - a) • χ₁ + riemannLiouvilleIntegral p a (fun s ↦ f s (u s)) t := by
  constructor
  · intro hsol
    have hfu : ContinuousOn (fun s ↦ f s (u s)) (Icc a b) :=
      hf.comp (continuousOn_id.prodMk hsol.continuousOn) fun s hs ↦ ⟨hs, hsol.mem_domain s hs⟩
    exact ⟨hsol.continuousOn, hsol.mem_domain,
      (isCaputoCauchySol_iff_volterra hp hab hfu).mp hsol.isCaputoCauchySol⟩
  · rintro ⟨hu_cont, huD, hvolt⟩
    have hfu : ContinuousOn (fun s ↦ f s (u s)) (Icc a b) :=
      hf.comp (continuousOn_id.prodMk hu_cont) fun s hs ↦ ⟨hs, huD s hs⟩
    exact ⟨huD, (isCaputoCauchySol_iff_volterra hp hab hfu).mpr hvolt⟩

/-- **Global uniqueness for nonlinear order-$p \in (1, 2]$ Caputo IVPs under a Lipschitz
condition**: on a real Banach space $E$, for $p \in (1, 2]$, $a < b$, $f$ jointly continuous on
$[a, b] \times D$, and $f(t, \cdot)$ $L$-Lipschitz on $D$ uniformly in $t \in [a, b]$, any two
solutions of `ODE.IsCaputoIVPSol p a b D α₁ χ₁ f` agree everywhere on $[a, b]$. -/
theorem isCaputoIVPSol_unique_of_lipschitz {p a b L : ℝ} {D : Set E} {α₁ χ₁ : E}
    {f : ℝ → E → E} {u₁ u₂ : ℝ → E} (hp : p ∈ Ioc 1 2) (hab : a < b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ D))
    (hLip : ∀ t ∈ Icc a b, ∀ x ∈ D, ∀ y ∈ D, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (h1 : IsCaputoIVPSol p a b D α₁ χ₁ f u₁) (h2 : IsCaputoIVPSol p a b D α₁ χ₁ f u₂) :
    ∀ t ∈ Icc a b, u₁ t = u₂ t := by
  obtain ⟨hu₁_cont, hu₁_D, hu₁_volt⟩ := (isCaputoIVPSol_iff_volterra hp hab hf).mp h1
  obtain ⟨hu₂_cont, hu₂_D, hu₂_volt⟩ := (isCaputoIVPSol_iff_volterra hp hab hf).mp h2
  have hp0 : 0 < p := by linarith [hp.1]
  have hG_pos := Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)
  have hGp_pos := Real.Gamma_pos_of_pos hp0
  let L₁ : ℝ := max L 1
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  let δ : ℝ := (Real.Gamma (p + 1) / (2 * L₁)) ^ (1 / p)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) (1 / p)
  have hδ_pow : δ ^ p = Real.Gamma (p + 1) / (2 * L₁) := by
    dsimp only [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  let g₁ : ℝ → E := fun s ↦ f s (u₁ s)
  let g₂ : ℝ → E := fun s ↦ f s (u₂ s)
  have hg₁_cont : ContinuousOn g₁ (Icc a b) :=
    hf.comp (continuousOn_id.prodMk hu₁_cont) fun s hs ↦ ⟨hs, hu₁_D s hs⟩
  have hg₂_cont : ContinuousOn g₂ (Icc a b) :=
    hf.comp (continuousOn_id.prodMk hu₂_cont) fun s hs ↦ ⟨hs, hu₂_D s hs⟩
  have hstep : ∀ c ∈ Icc a b, (∀ s ∈ Icc a c, u₁ s = u₂ s) →
      ∀ t ∈ Icc a (min b (c + δ)), u₁ t = u₂ t := fun c hc hc_eq ↦ by
    let d : ℝ := min b (c + δ)
    have hd_sub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc.1 (min_le_left b (c + δ))
    obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (le_min hc.2 (by linarith))) ((hu₁_cont.sub hu₂_cont).mono hd_sub).norm
    let M : ℝ := ‖u₁ t₀ - u₂ t₀‖
    have hM_zero : M = 0 := by
      rcases le_or_gt t₀ c with htc | hct
      · simp [M, hc_eq t₀ ⟨(hd_sub ht₀).1, htc⟩]
      · have ht₀_ab : t₀ ∈ Icc a b := hd_sub ht₀
        have hdiff_eq : u₁ t₀ - u₂ t₀ = riemannLiouvilleIntegral p a (g₁ - g₂) t₀ := by
          rw [hu₁_volt t₀ ht₀_ab, hu₂_volt t₀ ht₀_ab, add_sub_add_left_eq_sub,
            riemannLiouvilleIntegral_sub
              (ContinuousOn.riemannLiouvilleIntegrable hp0
                (hg₁_cont.mono (Icc_subset_Icc_right ht₀_ab.2)))
              (ContinuousOn.riemannLiouvilleIntegrable hp0
                (hg₂_cont.mono (Icc_subset_Icc_right ht₀_ab.2)))]
        let F : ℝ → ℝ :=
          (Ioo c t₀).indicator (fun s ↦ ((t₀ - s) ^ (p - 1) / Real.Gamma p) * (L₁ * M))
        have hF_int : IntegrableOn F (Ioo a t₀) := by
          dsimp only [F]
          rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
            inter_eq_left.mpr (Ioo_subset_Ioo_left hc.1)]
          simpa only [smul_eq_mul] using (riemannLiouvilleIntegrable_iff).mp
            (ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) hp0
              (continuousOn_const (c := L₁ * M)) (a := c) (x := t₀))
        have hle_int : M ≤ ∫ s in Ioo a t₀, F s := by
          rw [show M = ‖riemannLiouvilleIntegral p a (g₁ - g₂) t₀‖ by rw [← hdiff_eq],
            riemannLiouvilleIntegral_def]
          refine norm_integral_le_of_norm_le hF_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          by_cases hsc : s ≤ c
          · simp [F, indicator_of_notMem (fun (h : s ∈ Ioo c t₀) ↦ hsc.not_gt h.1),
              g₁, g₂, hc_eq s ⟨hs.1.le, hsc⟩]
          · have hcs : c < s := lt_of_not_ge hsc
            have hmem : s ∈ Ioo c t₀ := ⟨hcs, hs.2⟩
            have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht₀_ab.2⟩
            have hnorm_g : ‖g₁ s - g₂ s‖ ≤ L₁ * M := by
              calc ‖f s (u₁ s) - f s (u₂ s)‖
                  ≤ L * ‖u₁ s - u₂ s‖ := hLip s hs_ab (u₁ s) (hu₁_D s hs_ab) (u₂ s) (hu₂_D s hs_ab)
                _ ≤ L₁ * ‖u₁ s - u₂ s‖ := by gcongr; exact le_max_left L 1
                _ ≤ L₁ * M := by gcongr; exact ht₀_max ⟨hcs.le, hs.2.le.trans ht₀.2⟩
            dsimp only [F]
            rw [indicator_of_mem hmem, norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hGp_pos]
            exact mul_le_mul_of_nonneg_left hnorm_g
              (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGp_pos.le)
        have hF_eval : ∫ s in Ioo a t₀, F s = (L₁ * M) * (t₀ - c) ^ p / Real.Gamma (p + 1) := by
          have hconst := riemannLiouvilleIntegral_const (E := ℝ) hp0 hct.le (L₁ * M) (a := c)
            (x := t₀)
          rw [riemannLiouvilleIntegral_def] at hconst; dsimp only [F]
          rw [integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hc.1),
            show (∫ s in Ioo c t₀, ((t₀ - s) ^ (p - 1) / Real.Gamma p) * (L₁ * M)) =
              ∫ s in Ioo c t₀, ((t₀ - s) ^ (p - 1) / Real.Gamma p) • (L₁ * M) by rfl, hconst]
          ring
        have hpow_le : (t₀ - c) ^ p ≤ δ ^ p := Real.rpow_le_rpow (sub_nonneg.mpr ht₀.1)
          (by linarith [ht₀.2, min_le_right b (c + δ)]) hp0.le
        have hM_half : M ≤ (1 / 2 : ℝ) * M := by
          calc M ≤ (L₁ * M) * (t₀ - c) ^ p / Real.Gamma (p + 1) := hle_int.trans_eq hF_eval
            _ ≤ (L₁ * M) * δ ^ p / Real.Gamma (p + 1) := by gcongr
            _ = (1 / 2 : ℝ) * M := by rw [hδ_pow]; field_simp [hG_pos.ne', hL₁_pos.ne']
        linarith [norm_nonneg (u₁ t₀ - u₂ t₀)]
    intro t ht
    rcases le_or_gt t c with htc | hct
    · exact hc_eq t ⟨ht.1, htc⟩
    · have hle : ‖u₁ t - u₂ t‖ ≤ M := ht₀_max ⟨hct.le, ht.2⟩
      rw [hM_zero] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hind : ∀ n : ℕ, ∀ t ∈ Icc a (min b (a + (n : ℝ) * δ)), u₁ t = u₂ t := fun n ↦ by
    induction n with
    | zero =>
      intro t ht; simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hab.le] at ht
      rw [le_antisymm ht.2 ht.1, h1.eval_left, h2.eval_left]
    | succ n ih =>
      let c : ℝ := min b (a + (n : ℝ) * δ)
      have hc : c ∈ Icc a b :=
        ⟨le_min hab.le (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
      have hmin_le : min b (a + ((n + 1 : ℕ) : ℝ) * δ) ≤ min b (c + δ) := by
        rcases le_total b (a + (n : ℝ) * δ) with hle | hle
        · rw [show c = b from min_eq_left hle]
          exact le_min (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith [hδ_pos]))
        · rw [show c = a + (n : ℝ) * δ from min_eq_right hle, Nat.cast_add, Nat.cast_one,
            add_mul, one_mul, add_assoc]
      intro t ht; exact hstep c hc ih t ⟨ht.1, ht.2.trans hmin_le⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hmin : min b (a + (N : ℝ) * δ) = b :=
    min_eq_left (by nlinarith [(div_lt_iff₀ hδ_pos).mp hN])
  intro t ht; exact hind N t (by rw [hmin]; exact ht)

end CaputoIVP

/-! ### Power-Law and Interior $C^1 \setminus C^2$ Regularity-Sharpness Witnesses -/

section Witnesses

/-- **Power-law witness**: for $p \in (1, 2]$, $a < b$, $\gamma \ge 0$, and
$\alpha_1, \chi_1 \in \mathbb{R}$,
$u(t) = \alpha_1 + \chi_1 (t - a) +
  \frac{\Gamma(\gamma + 1)}{\Gamma(p + \gamma + 1)} (t - a)^{p + \gamma}$
solves `ODE.IsCaputoCauchySol p a b α₁ χ₁ (fun s ↦ (s - a) ^ γ) u`. -/
theorem isCaputoCauchySol_sub_rpow {p a b γ : ℝ} (hp : p ∈ Ioc 1 2) (hab : a < b)
    (hγ : 0 ≤ γ) (α₁ χ₁ : ℝ) :
    IsCaputoCauchySol p a b α₁ χ₁ (fun s ↦ (s - a) ^ γ)
      (fun t ↦ α₁ + χ₁ * (t - a) +
        Real.Gamma (γ + 1) / Real.Gamma (p + γ + 1) * (t - a) ^ (p + γ)) := by
  have hh_cont : ContinuousOn (fun s : ℝ ↦ (s - a) ^ γ) (Icc a b) :=
    ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hγ).continuousOn
  rw [isCaputoCauchySol_iff_volterra hp hab hh_cont]
  intro t ht; rw [smul_eq_mul, mul_comm (t - a) χ₁]; congr 1
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rw [sub_self, Real.zero_rpow (by linarith [hp.1]), mul_zero, riemannLiouvilleIntegral_same]
  · rw [riemannLiouvilleIntegral_sub_rpow (by linarith [hp.1]) (by linarith) hat]

private lemma hasDerivAt_posPart_rpow_seven_quarters (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 (s - 1 / 2)) ^ ((7 : ℝ) / 4))
      ((7 / 4 : ℝ) * (max 0 (t - 1 / 2)) ^ ((3 : ℝ) / 4)) t := by
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · have hev : (fun s : ℝ ↦ (max 0 (s - 1 / 2)) ^ ((7 : ℝ) / 4)) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      rw [max_eq_left (sub_nonpos.mpr (mem_Iio.mp hs).le), Real.zero_rpow (by norm_num)]; rfl
    rw [max_eq_left (sub_nonpos.mpr hlt.le), Real.zero_rpow (by norm_num), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, Real.zero_rpow (by norm_num), mul_zero,
      hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun s : ℝ ↦ |s - 1 / 2| ^ ((3 : ℝ) / 4)) (𝓝[≠] (1 / 2)) (𝓝 0) := by
      have hsub : Tendsto (fun s : ℝ ↦ |s - 1 / 2|) (𝓝 (1 / 2 : ℝ)) (𝓝 0) := by
        simpa [sub_self] using
          ((tendsto_id (x := 𝓝 (1 / 2 : ℝ))).sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))).abs
      have hcomp := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).tendsto 0).comp
        hsub
      rw [Real.zero_rpow (by norm_num)] at hcomp
      exact hcomp.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1 / 2)
    rw [slope_def_field, sub_self, max_self, Real.zero_rpow (by norm_num),
      sub_zero, Real.norm_eq_abs, abs_div]
    rcases lt_or_gt_of_ne hs with hslt | hsgt
    · rw [max_eq_left (sub_nonpos.mpr hslt.le), Real.zero_rpow (by norm_num), abs_zero, zero_div]
      positivity
    · have hpos : 0 < s - 1 / 2 := sub_pos.mpr hsgt
      rw [max_eq_right hpos.le, abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_pos hpos,
        div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos,
        show (7 / 4 : ℝ) + -1 = 3 / 4 by norm_num]
  · have hev : (fun s : ℝ ↦ (max 0 (s - 1 / 2)) ^ ((7 : ℝ) / 4)) =ᶠ[𝓝 t]
        fun s ↦ (s - 1 / 2) ^ ((7 : ℝ) / 4) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      rw [max_eq_right (sub_nonneg.mpr (mem_Ioi.mp hs).le)]
    have hpos : 0 < t - 1 / 2 := sub_pos.mpr hgt
    rw [max_eq_right hpos.le]
    simpa [show (7 / 4 : ℝ) - 1 = 3 / 4 by norm_num, mul_comm] using
      ((((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).rpow_const (p := (7 / 4 : ℝ))
        (Or.inl hpos.ne')).congr_of_eventuallyEq hev)

/-- **Interior $C^1 \setminus C^2$ regularity-sharpness witness**: on $[0, 1]$ at order $p = 3/2$
with $h(s) = (\max(0, s - 1/2))^{1/4}$, $h$ is continuous on $[0, 1]$ and
$u(t) = \frac{\Gamma(5/4)}{\Gamma(11/4)}(\max(0, t - 1/2))^{7/4}$ solves
`ODE.IsCaputoCauchySol (3 / 2) 0 1 0 0 h u` and satisfies $u \in C^1(\mathbb{R})$, yet
`¬ DifferentiableAt ℝ (deriv u) (1 / 2)`. -/
theorem isCaputoCauchySol_regularity_sharpness :
    let h : ℝ → ℝ := fun s ↦ (max 0 (s - 1 / 2)) ^ ((1 : ℝ) / 4)
    let u : ℝ → ℝ := fun t ↦
      (Real.Gamma (5 / 4) / Real.Gamma (11 / 4)) * (max 0 (t - 1 / 2)) ^ ((7 : ℝ) / 4)
    ContinuousOn h (Icc 0 1) ∧ IsCaputoCauchySol (3 / 2) 0 1 0 0 h u ∧
      ContDiff ℝ 1 u ∧ ¬ DifferentiableAt ℝ (deriv u) (1 / 2) := by
  intro h u
  set c : ℝ := Real.Gamma (5 / 4) / Real.Gamma (11 / 4)
  have hc_pos : 0 < c := div_pos (Real.Gamma_pos_of_pos (by norm_num))
    (Real.Gamma_pos_of_pos (by norm_num))
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    ((continuous_const.max (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousOn
  have hsol : IsCaputoCauchySol (3 / 2) 0 1 0 0 h u := by
    rw [isCaputoCauchySol_iff_volterra (by norm_num) zero_lt_one hh_cont]
    intro t ht; rw [smul_zero, add_zero, zero_add]
    rcases le_or_gt t (1 / 2) with hle | hgt
    · rw [show u t = 0 by dsimp only [u]; rw [max_eq_left (sub_nonpos.mpr hle),
          Real.zero_rpow (by norm_num), mul_zero],
        riemannLiouvilleIntegral_def, setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          dsimp only [h]; rw [max_eq_left (by linarith [hs.2]), Real.zero_rpow (by norm_num),
            smul_zero]]
    · have hhint := (riemannLiouvilleIntegrable_iff).mp (ContinuousOn.riemannLiouvilleIntegrable
        (by norm_num : (0 : ℝ) < 3 / 2) (hh_cont.mono (Icc_subset_Icc_right ht.2)))
      have hleft0 : ∫ s in Ioo (0 : ℝ) (1 / 2),
          ((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) • h s = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          dsimp only [h]; rw [max_eq_left (by linarith [hs.2]), Real.zero_rpow (by norm_num),
            smul_zero]
      have hright : ∫ s in Ico (1 / 2) t,
          ((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) • h s =
          riemannLiouvilleIntegral (3 / 2) (1 / 2) (fun s ↦ (s - 1 / 2) ^ ((1 : ℝ) / 4)) t := by
        rw [integral_Ico_eq_integral_Ioo, riemannLiouvilleIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [h]; rw [max_eq_right (sub_nonneg.mpr hs.1.le)]
      have hrl_eq : riemannLiouvilleIntegral (3 / 2) 0 h t =
          riemannLiouvilleIntegral (3 / 2) (1 / 2) (fun s ↦ (s - 1 / 2) ^ ((1 : ℝ) / 4)) t := by
        rw [riemannLiouvilleIntegral_def, (Ioo_union_Ico_eq_Ioo (by norm_num) hgt.le).symm,
          setIntegral_union (disjoint_left.mpr fun s (hs1 : s ∈ Ioo (0 : ℝ) (1 / 2))
            (hs2 : s ∈ Ico (1 / 2) t) ↦ not_lt_of_ge hs2.1 hs1.2) measurableSet_Ico
            (hhint.mono_set (Ioo_subset_Ioo_right hgt.le))
            (hhint.mono_set (Ico_subset_Ioo_left (by norm_num : (0 : ℝ) < 1 / 2))),
          hleft0, zero_add, hright]
      rw [hrl_eq, riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) hgt]
      dsimp only [u]; rw [max_eq_right (sub_nonneg.mpr hgt.le)]; norm_num
  have hu_der : ∀ t : ℝ,
      HasDerivAt u ((7 / 4 : ℝ) * c * (max 0 (t - 1 / 2)) ^ ((3 : ℝ) / 4)) t := fun t ↦ by
    simpa [u, c, mul_assoc, mul_left_comm] using
      (hasDerivAt_posPart_rpow_seven_quarters t).const_mul c
  have hdu_eq : deriv u = fun t : ℝ ↦ (7 / 4 : ℝ) * c * (max 0 (t - 1 / 2)) ^ ((3 : ℝ) / 4) :=
    funext fun t ↦ (hu_der t).deriv
  have hu_c1 : ContDiff ℝ 1 u := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hu_der t).differentiableAt, ?_⟩
    rw [hdu_eq]
    exact continuous_const.mul ((continuous_const.max
      (continuous_id.sub continuous_const)).rpow_const fun _ ↦ Or.inr (by norm_num))
  have hnot_diff : ¬ DifferentiableAt ℝ (deriv u) (1 / 2) := by
    intro hdiff
    set L : ℝ := deriv (deriv u) (1 / 2)
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt) 1 zero_lt_one
    set c₁ : ℝ := (7 / 4 : ℝ) * c
    have hc₁_pos : 0 < c₁ := by positivity
    set ε : ℝ := min (1 / 2) (min (δ / 2) (c₁ / (|L| + 2)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hδ_pos) (by positivity))
    have hε4_pos : 0 < ε ^ 4 := pow_pos hε_pos 4
    have hε4_lt_δ : ε ^ 4 < δ := by
      have hpow : ε ^ 4 ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le
        (by linarith [min_le_left (1 / 2) (min (δ / 2) (c₁ / (|L| + 2)))]) (by omega)
      rw [pow_one] at hpow
      linarith [((min_le_right _ _).trans (min_le_left _ _) : ε ≤ δ / 2)]
    set t : ℝ := 1 / 2 + ε ^ 4
    have hbound : slope (deriv u) (1 / 2) t < L + 1 := by
      have hdist := hδ_spec (by simp [t, hε4_pos.ne'] : t ∈ ({(1 / 2 : ℝ)}ᶜ))
        (by rw [Real.dist_eq, show t - 1 / 2 = ε ^ 4 by dsimp [t]; ring, abs_of_pos hε4_pos]
            exact hε4_lt_δ)
      rw [Real.dist_eq, abs_lt] at hdist; linarith
    have hslope_val : slope (deriv u) (1 / 2) t = c₁ / ε := by
      rw [slope_def_field, hdu_eq]; dsimp only [t]
      rw [sub_self, max_self, Real.zero_rpow (by norm_num), mul_zero, sub_zero,
        add_sub_cancel_left, max_eq_right hε4_pos.le,
        show (ε ^ 4) ^ ((3 : ℝ) / 4) = ε ^ 3 by
          rw [← Real.rpow_natCast ε 4, ← Real.rpow_mul hε_pos.le]; norm_num]
      field_simp [hε_pos.ne']
    have hbig : |L| + 2 ≤ c₁ / ε := (le_div_iff₀ hε_pos).mpr (by
      have hε_c : ε ≤ c₁ / (|L| + 2) := (min_le_right _ _).trans (min_le_right _ _)
      calc (|L| + 2) * ε ≤ (|L| + 2) * (c₁ / (|L| + 2)) := by gcongr
        _ = c₁ := mul_div_cancel₀ _ (by positivity))
    linarith [le_abs_self L]
  exact ⟨hh_cont, hsol, hu_c1, hnot_diff⟩

/-- Negative non-tautology witness for `ODE.IsCaputoCauchySol`: initial-value mismatch
precludes solution status. -/
theorem exists_not_isCaputoCauchySol :
    ∃ (p a b α₁ χ₁ : ℝ) (h u : ℝ → ℝ), ¬ IsCaputoCauchySol p a b α₁ χ₁ h u :=
  ⟨2, 0, 1, 1, 0, fun _ ↦ 0, fun _ ↦ 0, fun hsol ↦ zero_ne_one hsol.eval_left⟩

end Witnesses

end ODE
