/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.NilfactorGowers.IntervalGowersNorm

/-!
# Base-Case Witnesses and Sharpness Counterexamples for the $U^{s+1}[N]$ Inverse Theorem

Unconditional base-case nilsequence correlation witnesses and hypothesis-sharpness
counterexamples accompanying the Green–Tao–Ziegler inverse theorem for the interval-localized
Gowers norms $U^{s+1}[N]$, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Unconditional nilsequence correlation witnesses**: for every step $s \ge 1$ and scale
   $N \ge 1$, both the constant function $f \equiv 1$ (`green_tao_ziegler_witness_const_one`)
   and every linear phase $n \mapsto e^{2\pi i \alpha n}$
   (`green_tao_ziegler_witness_linearPhase`) satisfy $\|f\|_{U^{s+1}[N]} = 1$ and correlate on
   the $1$-step circle nilmanifold $\mathrm{Multiplicative}\,\mathbb{R} / \mathbb{Z}$ with
   correlation $1$ and $(1 + 2\pi)^{-1}$ respectively.
2. **Hypothesis-sharpness counterexamples**:
   - necessity of the $L^\infty$ bound (`not_green_tao_ziegler_of_unbounded`): for every $s \ge 1$
     and $c > 0$, a single spike at $n = 1$ on $[1, N]$ has $\|f\|_{U^{s+1}[N]} \ge 1$ while
     having correlation strictly less than $c$ with every $1$-bounded observable on every
     homogeneous space $G / \Gamma$;
   - necessity of $\delta > 0$ (`not_green_tao_ziegler_of_delta_eq_zero`): at $\delta = 0$, the
     identically zero function refutes the uniform correlation conclusion for every $s$;
   - step sharpness (`exists_u2_small_u3_one_gaussPhase`): for every $\varepsilon > 0$, an odd
     modulus $N \ge 3$ gives `ZMod.quadGaussPhase N` with unit modulus, $\|q_N\|_{U^3} = 1$, and
     $\|q_N\|_{U^2} < \varepsilon$.

## Main declarations

* `PaperLib.Dynamics.NilfactorGowers.green_tao_ziegler_witness_const_one`,
  `PaperLib.Dynamics.NilfactorGowers.green_tao_ziegler_witness_linearPhase`.
* `PaperLib.Dynamics.NilfactorGowers.not_green_tao_ziegler_of_unbounded`,
  `PaperLib.Dynamics.NilfactorGowers.not_green_tao_ziegler_of_delta_eq_zero`,
  `PaperLib.Dynamics.NilfactorGowers.exists_u2_small_u3_one_gaussPhase`.

## References

* B. Green, T. Tao, and T. Ziegler, *An inverse theorem for the Gowers $U^{s+1}[N]$-norm*,
  Ann. of Math. (2) **176** (2012), no. 2, 1231–1372, doi:10.4007/annals.2012.176.2.11.
* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. **11** (2001),
  465–588, doi:10.1007/s00039-001-0332-9.
* B. Green and T. Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*,
  Ann. of Math. (2) **175** (2012), no. 2, 465–540, doi:10.4007/annals.2012.175.2.2.
* T. Tao, *Higher Order Fourier Analysis*, Graduate Studies in Mathematics 142, Amer. Math.
  Soc., 2012, doi:10.1090/gsm/142.
* B. Host and B. Kra, *Nilpotent Structures in Ergodic Theory*, Mathematical Surveys and
  Monographs 236, Amer. Math. Soc., 2018, doi:10.1090/surv/236.
-/

public section

open AddCommGroup Finset
open scoped BigOperators

namespace PaperLib.Dynamics.NilfactorGowers

attribute [scoped instance] QuotientGroup.realMulMetricSpace

/-! ### Section 1: Unconditional Nilsequence Correlation Witnesses -/

section BaseCaseWitnesses

private lemma isNilmanifoldLattice_circleIntSubgroup_of_le {s : ℕ} (hs : 1 ≤ s) :
    QuotientGroup.circleIntSubgroup.IsNilmanifoldLattice s := by
  have h1 := QuotientGroup.isNilmanifoldLattice_circleIntSubgroup
  rw [Subgroup.isNilmanifoldLattice_iff] at h1 ⊢
  exact ⟨h1.1.mono (Group.isFiltration_lowerCentralFiltration _) hs, h1.2⟩

/-- Unconditional nilsequence witness for all $s \ge 1$ and $N \ge 1$: the constant function
$f \equiv 1$ satisfies $\|1\|_{U^{s+1}[N]} = 1$ and achieves correlation $1$ with a $1$-bounded
$1$-Lipschitz nilsequence on the $s$-step circle nilmanifold
$\mathrm{Multiplicative}\,\mathbb{R} / \mathbb{Z}$. -/
theorem green_tao_ziegler_witness_const_one {s N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) :
    intervalGowersNorm (s + 1) N (fun _ ↦ 1) = 1 ∧
    QuotientGroup.circleIntSubgroup.IsNilmanifoldLattice s ∧
    Group.IsFiltration (Group.lowerCentralFiltration (Multiplicative ℝ)) ∧
    Group.HasFiltrationDegree (Group.lowerCentralFiltration (Multiplicative ℝ)) s ∧
    ∃ (g : ℤ → Multiplicative ℝ) (Φ : Multiplicative ℝ ⧸ QuotientGroup.circleIntSubgroup → ℂ),
      Group.IsPolySeq (Group.lowerCentralFiltration (Multiplicative ℝ)) g ∧
      (∀ x, ‖Φ x‖ ≤ 1) ∧
      (∀ x y, dist (Φ x) (Φ y) ≤
        QuotientGroup.cosetDist QuotientGroup.circleIntSubgroup x y) ∧
      ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        (1 : ℂ) * starRingEnd ℂ
          (Φ (QuotientGroup.mk (s := QuotientGroup.circleIntSubgroup) (g n)))‖ = 1 := by
  have hdeg : Group.HasFiltrationDegree (Group.lowerCentralFiltration (Multiplicative ℝ)) s :=
    QuotientGroup.hasFiltrationDegree_lowerCentralFiltration_realMul.mono
      (Group.isFiltration_lowerCentralFiltration _) hs
  refine ⟨intervalGowersNorm_one (by omega) hN,
    isNilmanifoldLattice_circleIntSubgroup_of_le hs,
    Group.isFiltration_lowerCentralFiltration _, hdeg, fun _ ↦ 1, fun _ ↦ 1,
    Group.isPolySeq_const (Group.isFiltration_lowerCentralFiltration _) 1, fun _ ↦ by simp,
    fun x y ↦ by
      rw [dist_self]
      exact QuotientGroup.cosetDist_nonneg QuotientGroup.circleIntSubgroup x y,
    ?_⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, Nat.card_Icc, hN0]

/-- Unconditional nilsequence witness for all $s \ge 1$, $N \ge 1$, and $\alpha \in \mathbb{R}$:
the linear phase $f(n) = e^{2\pi i \alpha n}$ has unit modulus, satisfies
$\|f\|_{U^{s+1}[N]} = 1$, and correlates by $(1 + 2\pi)^{-1}$ with the $1$-bounded $1$-Lipschitz
character observable `QuotientGroup.circleExpObs` along $g(n) = \mathrm{ofAdd}(\alpha)^n$ on the
$s$-step circle nilmanifold $\mathrm{Multiplicative}\,\mathbb{R} / \mathbb{Z}$. -/
theorem green_tao_ziegler_witness_linearPhase {s N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) (α : ℝ) :
    (∀ n : ℕ, ‖Complex.exp (2 * Real.pi * Complex.I * (α * (n : ℝ)))‖ = 1) ∧
    intervalGowersNorm (s + 1) N
      (fun n ↦ Complex.exp (2 * Real.pi * Complex.I * (α * (n : ℝ)))) = 1 ∧
    QuotientGroup.circleIntSubgroup.IsNilmanifoldLattice s ∧
    Group.IsFiltration (Group.lowerCentralFiltration (Multiplicative ℝ)) ∧
    Group.HasFiltrationDegree (Group.lowerCentralFiltration (Multiplicative ℝ)) s ∧
    ∃ g : ℤ → Multiplicative ℝ,
      Group.IsPolySeq (Group.lowerCentralFiltration (Multiplicative ℝ)) g ∧
      (∀ x, ‖QuotientGroup.circleExpObs x‖ ≤ 1) ∧
      (∀ x y, dist (QuotientGroup.circleExpObs x) (QuotientGroup.circleExpObs y) ≤
        QuotientGroup.cosetDist QuotientGroup.circleIntSubgroup x y) ∧
      ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        Complex.exp (2 * Real.pi * Complex.I * (α * (n : ℝ))) *
          starRingEnd ℂ (QuotientGroup.circleExpObs
            (QuotientGroup.mk (s := QuotientGroup.circleIntSubgroup) (g n)))‖ =
        (1 + 2 * Real.pi)⁻¹ := by
  have hdeg : Group.HasFiltrationDegree (Group.lowerCentralFiltration (Multiplicative ℝ)) s :=
    QuotientGroup.hasFiltrationDegree_lowerCentralFiltration_realMul.mono
      (Group.isFiltration_lowerCentralFiltration _) hs
  let g : ℤ → Multiplicative ℝ := fun n ↦ Multiplicative.ofAdd α ^ n * 1
  refine ⟨fun n ↦ ?_, intervalGowersNorm_linearPhase_eq_one (by omega) hN α,
    isNilmanifoldLattice_circleIntSubgroup_of_le hs,
    Group.isFiltration_lowerCentralFiltration _, hdeg, g,
    Group.isPolySeq_zpow_mul (Group.isFiltration_lowerCentralFiltration _) _ _,
    QuotientGroup.norm_circleExpObs_le_one, QuotientGroup.dist_circleExpObs_le_cosetDist, ?_⟩
  · rw [show 2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * ((n : ℝ) : ℂ)) =
        (((2 * Real.pi * (α * (n : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · have hterm (n : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (α * (n : ℝ))) *
          starRingEnd ℂ (QuotientGroup.circleExpObs
            (QuotientGroup.mk (s := QuotientGroup.circleIntSubgroup) (g n))) =
          (1 + 2 * Real.pi : ℂ)⁻¹ := by
      rw [QuotientGroup.circleExpObs_mk, map_mul, map_inv₀,
        show starRingEnd ℂ (1 + 2 * Real.pi : ℂ) = (1 + 2 * Real.pi : ℂ) by
          rw [show (1 + 2 * Real.pi : ℂ) = ((1 + 2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.conj_ofReal],
        show Multiplicative.toAdd (g (n : ℤ)) = α * (n : ℝ) by simp [g]; ring,
        ← Complex.exp_conj, mul_left_comm, ← Complex.exp_add]
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * ((n : ℝ) : ℂ)) +
          starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ) : ℝ) : ℂ))) = 0 := by
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hexp, Complex.exp_zero, mul_one]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (∑ n ∈ Finset.Icc 1 N,
        Complex.exp (2 * Real.pi * Complex.I * (α * (n : ℝ))) *
          starRingEnd ℂ (QuotientGroup.circleExpObs
            (QuotientGroup.mk (s := QuotientGroup.circleIntSubgroup) (g n)))) =
        (N : ℂ) * (1 + 2 * Real.pi : ℂ)⁻¹ := by
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_const, Nat.card_Icc]; simp
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul, norm_inv,
      show (1 + 2 * Real.pi : ℂ) = ((1 + 2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith [Real.pi_pos])]

end BaseCaseWitnesses

/-! ### Section 2: Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

private lemma four_mul_add_two_le_three_mul_two_pow {s : ℕ} (hs : 1 ≤ s) :
    4 * (s + 2) ≤ 3 * 2 ^ (s + 1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ]; omega

private lemma lt_rpow_quarter_of_pow_four_lt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 4 < x) :
    a < x ^ ((1 : ℝ) / 4) := by
  have hrt := Real.rpow_lt_rpow (pow_nonneg ha 4) h (by norm_num : (0 : ℝ) < 1 / 4)
  rwa [show (a ^ 4) ^ ((1 : ℝ) / 4) = a by
    rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast ha (by norm_num)]] at hrt

/-- Sharpness of the $1$-boundedness hypothesis in the Green–Tao–Ziegler inverse theorem: for
every step $s \ge 1$ and target $c > 0$, a single spike at $n = 1$ of suitable height on $[1, N]$
has $\|f\|_{U^{s+1}[N]} \ge 1$, yet has correlation strictly less than $c$ with every $1$-bounded
observable on every homogeneous space $G / \Gamma$. -/
theorem not_green_tao_ziegler_of_unbounded.{u} {s : ℕ} (hs : 1 ≤ s) {c : ℝ} (hc : 0 < c) :
    ∃ (N : ℕ) (f : ℕ → ℂ),
      1 ≤ N ∧
      1 ≤ intervalGowersNorm (s + 1) N f ∧
      ∀ (G : Type u) [Group G] (Γ : Subgroup G) (g : ℤ → G) (Φ : G ⧸ Γ → ℂ),
        (∀ x, ‖Φ x‖ ≤ 1) →
        ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          f n * starRingEnd ℂ (Φ (QuotientGroup.mk (s := Γ) (g n)))‖ < c := by
  set α : ℝ := ((s + 2 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ)
  have hα_le : α ≤ 3 / 4 := by
    dsimp [α]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hnat : (4 * (s + 2) : ℝ) ≤ (3 * 2 ^ (s + 1) : ℝ) := by
      exact_mod_cast four_mul_add_two_le_three_mul_two_pow hs
    push_cast at hnat ⊢; linarith
  set A : ℝ := ((2 ^ (s + 2) : ℕ) : ℝ) ^ α
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) α
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((A / c) ^ 4)
  set N : ℕ := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_gt : (A / c) ^ 4 < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_max_right 1 N₀)
  set M : ℝ := ((2 ^ (s + 2) * N : ℝ) ^ α)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) α
  let f : ℕ → ℂ := fun n ↦ if n = 1 then (M : ℂ) else 0
  refine ⟨N, f, hN1, ?_, fun G _ Γ g Φ hΦ ↦ ?_⟩
  · have hsp := intervalGowersNorm_single_spike_ge (k := s + 1) (by omega) hN1 hM_pos.le
    have hden : ((2 ^ (s + 1 + 1) * N : ℝ) ^ (((s + 1 + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ))) = M :=
      rfl
    rwa [hden, div_self hM_pos.ne'] at hsp
  · have hsum : (∑ n ∈ Finset.Icc 1 N,
        f n * starRingEnd ℂ (Φ (QuotientGroup.mk (s := Γ) (g n)))) =
        (M : ℂ) * starRingEnd ℂ (Φ (QuotientGroup.mk (s := Γ) (g 1))) := by
      rw [Finset.sum_eq_single 1]
      · simp [f]
      · intro b _ hb; simp [f, hb]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) h
    rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, norm_mul,
      Complex.norm_of_nonneg hM_pos.le, RCLike.norm_conj]
    have hle_MdivN : (N : ℝ)⁻¹ * (M * ‖Φ (QuotientGroup.mk (s := Γ) (g 1))‖) ≤ M / (N : ℝ) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hΦ _) hM_pos.le).trans_eq (mul_one M)) (by positivity)
    refine hle_MdivN.trans_lt ?_
    have hM_eq : M = A * (N : ℝ) ^ α := by
      dsimp [M, A]; rw [Real.mul_rpow (by positivity) hN_pos.le]; push_cast; rfl
    have hpow_le : (N : ℝ) ^ α ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge_one hα_le
    have hM_div_le : M / (N : ℝ) ≤ A / (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [hM_eq]
      have hdiv : (N : ℝ) ^ ((3 : ℝ) / 4) / (N : ℝ) = ((N : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hN_pos, show (3 : ℝ) / 4 - 1 = -((1 : ℝ) / 4) by norm_num,
          Real.rpow_neg hN_pos.le]
      calc A * (N : ℝ) ^ α / (N : ℝ)
          ≤ A * (N : ℝ) ^ ((3 : ℝ) / 4) / (N : ℝ) := by gcongr
        _ = A * ((N : ℝ) ^ ((3 : ℝ) / 4) / (N : ℝ)) := by ring
        _ = A / (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [hdiv, ← div_eq_mul_inv]
    refine hM_div_le.trans_lt ?_
    have hroot_lt : A / c < (N : ℝ) ^ ((1 : ℝ) / 4) :=
      lt_rpow_quarter_of_pow_four_lt (by positivity) hN_gt
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
    linarith [(div_lt_iff₀ hc).mp hroot_lt]

/-- Sharpness of the positivity hypothesis $0 < \delta$ in the Green–Tao–Ziegler inverse theorem:
for every $s \in \mathbb{N}$, weakening $0 < \delta$ to $\delta = 0$ refutes the conclusion via the
identically zero function $f = 0$. -/
theorem not_green_tao_ziegler_of_delta_eq_zero.{u} (s : ℕ) :
    ¬ ∃ (K : ℕ) (c : ℝ) (G : Fin K → Type u)
      (_ : ∀ m, Group (G m)) (_ : ∀ m, MetricSpace (G m))
      (_ : ∀ m, IsTopologicalGroup (G m)) (_ : ∀ m, ConnectedSpace (G m))
      (Γ : ∀ m, Subgroup (G m)) (_ : ∀ m, (Γ m).IsNilmanifoldLattice s)
      (F : ∀ m, ℕ → Subgroup (G m)),
      0 < c ∧
      (∀ m (x y z : G m), dist (x * z) (y * z) = dist x y) ∧
      (∀ m, Group.IsFiltration (F m) ∧ Group.HasFiltrationDegree (F m) s) ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (f : ℕ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) →
        (0 : ℝ) ≤ intervalGowersNorm (s + 1) N f →
        ∃ (m : Fin K) (g : ℤ → G m) (Φ : G m ⧸ Γ m → ℂ),
          Group.IsPolySeq (F m) g ∧ (∀ x, ‖Φ x‖ ≤ 1) ∧
          (∀ x y, dist (Φ x) (Φ y) ≤ QuotientGroup.cosetDist (Γ m) x y) ∧
          c ≤ ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
            f n * starRingEnd ℂ (Φ (QuotientGroup.mk (s := Γ m) (g n)))‖ := by
  rintro ⟨K, c, G, _, _, _, _, Γ, _, F, hc, _, _, hgtz⟩
  obtain ⟨m, g, Φ, _, _, _, hcorr⟩ :=
    hgtz 1 le_rfl (0 : ℕ → ℂ) (fun _ _ ↦ by simp) (intervalGowersNorm_nonneg (s + 1) 1 0)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, norm_zero] at hcorr
  linarith

/-- Step-sharpness separation between $U^2$ and $U^3$: for every $\varepsilon > 0$, there exists an
odd modulus $N \ge 3$ such that `ZMod.quadGaussPhase N` is $1$-bounded with
$\|\cdot\|_{U^3(\mathbb{Z}/N\mathbb{Z})} = 1$ yet
$\|\cdot\|_{U^2(\mathbb{Z}/N\mathbb{Z})} < \varepsilon$, showing that step-$1$ (Fourier/$U^2$)
structure does not control the $U^3$ norm. -/
theorem exists_u2_small_u3_one_gaussPhase {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N),
      Odd N ∧ 3 ≤ N ∧
      (∀ x : ZMod N, ‖ZMod.quadGaussPhase N x‖ = 1) ∧
      gowersNorm 3 (ZMod.quadGaussPhase N) = 1 ∧
      gowersNorm 2 (ZMod.quadGaussPhase N) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((ε⁻¹) ^ 4)
  set N : ℕ := 2 * (k + 1) + 1
  have hNe : NeZero N := ⟨by omega⟩
  have hodd : Odd N := ⟨k + 1, rfl⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_gt : (ε⁻¹) ^ 4 < (N : ℝ) := hk.trans (by exact_mod_cast (by omega : k < N))
  refine ⟨N, hNe, hodd, by omega, ZMod.norm_quadGaussPhase N,
    ZMod.gowersNorm_three_quadGaussPhase N, ?_⟩
  rw [ZMod.gowersNorm_two_quadGaussPhase hodd, neg_div, Real.rpow_neg hN_pos.le]
  have hrt := lt_rpow_quarter_of_pow_four_lt (inv_nonneg.mpr hε.le) hN_gt
  simpa using inv_strictAnti₀ (inv_pos.mpr hε) hrt

end SharpnessCounterexamples

end PaperLib.Dynamics.NilfactorGowers
