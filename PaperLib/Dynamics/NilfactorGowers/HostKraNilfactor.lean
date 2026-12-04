module

public import PaperLib.Dynamics.NilfactorGowers.HostKraStructure
public import PaperLib.Dynamics.NilfactorGowers.IntervalGowersNorm
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Host–Kra Characteristic Nilfactors, Gowers Uniformity Cubes, and Nilsequence Inversion

This module develops canonical cube, filtered-nilmanifold, and polynomial-nilsequence carriers for
higher-order Fourier analysis, establishes complete finitary proofs of the Gowers–Cauchy–Schwarz
inequality, uniformity norm monotonicity, the $U^2$ fourth-moment Fourier identity, the $U^2$
inverse theorem, and the quadratic-phase / $3 \times 3$ Heisenberg $2$-step separation witness, and
exposes the atomic Host–Kra–Ziegler and Green–Tao–Ziegler pillars together with their ergodic and
nilsequence-orthogonality corollaries:

1. **Uniformity cubes, inductive Gowers–Cauchy–Schwarz, monotonicity, and $U^2$ inversion**:
   we define `GowersUniformityCube` on finite abelian groups, prove the Gowers–Cauchy–Schwarz
   inequality $|\langle (f_v) \rangle_{U^s}|^{2^s} \le \prod_v \|f_v\|_{U^s}^{2^s}$ by induction on
   $s$ via Lagrange–Cauchy–Schwarz on `Finset` expectations, deduce degree monotonicity
   $\|f\|_{U^1} \le \|f\|_{U^2} \le \cdots$, and establish both the exact Fourier fourth-moment
   identity $\|f\|_{U^2}^4 = \sum_\gamma |\widehat{f}(\gamma)|^4$ and the quantitative $U^2$
   character correlation bound $\ge \delta^2$.
2. **Filtered nilmanifolds, polynomial nilsequences, quadratic phases, and Heisenberg orbits**:
   we define `FilteredNilmanifold` (requiring a connected, simply connected finite-dimensional real
   Lie group $G$, right-invariant metric, degree-$\le k$ filtration of closed connected subgroups,
   and cocompact lattice compatibility) and `PolynomialNilsequence`, verify Lie/simply-connected
   degree-$1$ structure on $\mathrm{Multiplicative}\,\mathbb{R}$ and reject infinite-dimensional
   non-Lie tori $\mathbb{N} \to \mathrm{Circle}$, prove identical vanishing
   $\Delta_{h_1}\Delta_{h_2}\Delta_{h_3}(\alpha n^2) = 0$ of third additive differences over
   arbitrary commutative rings, deduce pointwise unit $U^3$ cube products and
   $\|e(\alpha x^2)\|_{U^3} = 1$ on finite commutative rings (in particular `ZMod N`) alongside
   Gauss-phase $U^2$-vs-$U^3$ separation, and prove the exact integer power formula for
   $g(\alpha)^n$ and commutator central extension law in $\mathrm{SL}_3(\mathbb{R})$.
3. **Host–Kra–Ziegler & Green–Tao–Ziegler pillar, `@[megatheorem_corollary]` consequences, and
   non-vacuity witnesses**:
   we define `IsFactorIsoModNull` (with a standard-axiom `ZMod 2` witness), declare
   `hostKra_nilfactor_and_gtz_inverse` citing Host and Kra (2005, *Ann. of Math.* (2) 161,
   397–488), Ziegler (2007, *J. Amer. Math. Soc.* 20, 53–97), and Green, Tao, and Ziegler (2012,
   *Ann. of Math.* (2) 176, 1231–1372), prove `hostKra_cubicSeminorm_eq_zero_iff`,
   `hostKra_isCharacteristicFactorL2`, `hostKraZiegler_characteristic_pronilfactor`,
   `greenTaoZiegler_nilsequence_inverse`, and asymptotic $U^{s+1}[N]$ vanishing from
   per-nilmanifold polynomial-nilsequence orthogonality, and construct a standard-axiom concrete
   non-vacuity witness instantiating both ergodic pronilfactor structure and quantitative Lie
   nilmanifold nilsequence correlation.

## Main declarations

- `Dynamics.HostKra.GowersUniformityCube`, `Dynamics.HostKra.gowers_cauchy_schwarz_pow`,
  `Dynamics.HostKra.gowers_cauchy_schwarz`, `Dynamics.HostKra.gowersNorm_le_succ_of_cs`,
  `Dynamics.HostKra.gowersNorm_mono_degree`, `Dynamics.HostKra.gowersNorm_two_pow_four_fourier`,
  `Dynamics.HostKra.u2_inverse_character_correlation`.
- `Dynamics.HostKra.FilteredNilmanifold`, `Dynamics.HostKra.isCocompact_filtration_of_degree_one`,
  `Dynamics.HostKra.isClosed_filtration_of_degree_one`,
  `Dynamics.HostKra.isConnected_filtration_of_degree_one`,
  `Dynamics.HostKra.isFiniteDimRealLieGroup_multiplicative_real`,
  `Dynamics.HostKra.simplyConnectedSpace_multiplicative_real`,
  `Dynamics.HostKra.not_isFiniteDimRealLieGroup_nat_circle`,
  `Dynamics.HostKra.isEmpty_filteredNilmanifold_nat_circle`,
  `Dynamics.HostKra.PolynomialNilsequence`,
  `Dynamics.HostKra.addDiff1`, `Dynamics.HostKra.addDiff2`, `Dynamics.HostKra.addDiff3`,
  `Dynamics.HostKra.addDiff3_quadratic_eq_zero`, `Dynamics.HostKra.ringQuadPhase`,
  `Dynamics.HostKra.iterMulDeriv_three_ringQuadPhase_eq_one`,
  `Dynamics.HostKra.gowersNorm_three_ringQuadPhase_eq_one`,
  `Dynamics.HostKra.zmod_ringQuadPhase_u2_u3_separation`,
  `Dynamics.HostKra.heisenbergOrbitMatrix`, `Dynamics.HostKra.coe_heisenbergOrbitMatrix_zpow`,
  `Dynamics.HostKra.heisUpperLeft`, `Dynamics.HostKra.heisLowerRight`,
  `Dynamics.HostKra.heisCentralCorner`, `Dynamics.HostKra.heis_group_commutator_eq_corner`.
- `Dynamics.HostKra.IsFactorIsoModNull`, `Dynamics.HostKra.exists_isFactorIsoModNull_zmodTwo`,
  `Dynamics.HostKra.hostKra_nilfactor_and_gtz_inverse`,
  `Dynamics.HostKra.hostKra_cubicSeminorm_eq_zero_iff`,
  `Dynamics.HostKra.hostKra_isCharacteristicFactorL2`,
  `Dynamics.HostKra.hostKraZiegler_characteristic_pronilfactor`,
  `Dynamics.HostKra.greenTaoZiegler_nilsequence_inverse`,
  `Dynamics.HostKra.tendsto_intervalGowersNorm_zero_of_polynomialNilsequence_orthogonal`,
  `Dynamics.HostKra.exists_hostKra_and_nilsequence_witness`.

## References

* B. Host and B. Kra, *Nonconventional ergodic averages and nilmanifolds*, Ann. of Math. (2) 161
  (2005), no. 1, 397–488.
* T. Ziegler, *Universal characteristic factors and Furstenberg averages*, J. Amer. Math. Soc. 20
  (2007), no. 1, 53–97.
* B. Green, T. Tao, and T. Ziegler, *An inverse theorem for the Gowers $U^{s+1}[N]$-norm*, Ann. of
  Math. (2) 176 (2012), no. 2, 1231–1372.
-/

public section

open Filter Finset Function Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory Manifold

namespace Dynamics.HostKra

/-! ### 1. Gowers Uniformity Cubes, Inductive Cauchy–Schwarz, Monotonicity, and $U^2$ Inversion -/

section FinitaryGowersAndFourier

/-- Bundled $2^s$-tuple of uniformly bounded complex vertex observables on a finite abelian group
$G$ (with carrier $G$ passed as a parameter). -/
structure GowersUniformityCube (G : Type*) [AddCommGroup G] [Fintype G] (s : ℕ) where
  /-- Observable $f_v : G \to \mathbb{C}$ attached to each cube vertex $v \in \{0, 1\}^s$. -/
  vertexObs : (Fin s → Bool) → G → ℂ
  /-- Common pointwise $L^\infty$ envelope $B \ge 0$. -/
  bound : ℝ
  /-- Nonnegativity of the envelope. -/
  bound_nonneg : 0 ≤ bound
  /-- Pointwise bound $\|f_v(x)\| \le B$ at every vertex and group element. -/
  norm_le : ∀ (v : Fin s → Bool) (x : G), ‖vertexObs v x‖ ≤ bound

/-- Evaluation of the Gowers box inner product on a `GowersUniformityCube`. -/
@[expose] noncomputable def GowersUniformityCube.boxInner {G : Type*} [AddCommGroup G] [Fintype G]
    {s : ℕ} (C : GowersUniformityCube G s) : ℂ :=
  AddCommGroup.gowersBoxInner C.vertexObs

@[simp]
theorem GowersUniformityCube.boxInner_apply {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ}
    (C : GowersUniformityCube G s) :
    C.boxInner = AddCommGroup.gowersBoxInner C.vertexObs := rfl

private lemma finset_sum_mul_sq_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑ i ∈ S, a i ^ 2) * (∑ j ∈ S, b j ^ 2) := by
  have hlagrange : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2) =
      2 * ((∑ i ∈ S, a i ^ 2) * (∑ j ∈ S, b j ^ 2) - (∑ i ∈ S, a i * b i) ^ 2) := by
    have hterm : ∀ i j : ι, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j)) := fun i j ↦ by
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ S, ∑ j ∈ S, a i ^ 2 * b j ^ 2) =
        (∑ i ∈ S, a i ^ 2) * (∑ j ∈ S, b j ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum S (fun j ↦ b j ^ 2) (a i ^ 2)).symm
    have h2 : (∑ i ∈ S, ∑ j ∈ S, a j ^ 2 * b i ^ 2) =
        (∑ i ∈ S, a i ^ 2) * (∑ j ∈ S, b j ^ 2) := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : (∑ i ∈ S, ∑ j ∈ S, 2 * ((a i * b i) * (a j * b j))) =
        2 * (∑ i ∈ S, a i * b i) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [sq, Finset.sum_mul]
    rw [h1, h2, h3]
    ring
  linarith

private lemma norm_expect_le {ι : Type*} (S : Finset ι) (g : ι → ℂ) :
    ‖𝔼 i ∈ S, g i‖ ≤ 𝔼 i ∈ S, ‖g i‖ := by
  simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le S g) (Nat.cast_nonneg _)

private lemma norm_expect_mul_sq_le {ι : Type*} (S : Finset ι) (u v : ι → ℂ) :
    ‖𝔼 i ∈ S, u i * v i‖ ^ 2 ≤ (𝔼 i ∈ S, ‖u i‖ ^ 2) * (𝔼 i ∈ S, ‖v i‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_expect_le S _) 2).trans ?_
  simp_rw [norm_mul, Finset.expect_eq_sum_div_card]
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (finset_sum_mul_sq_le S _ _) (sq_nonneg _)

private lemma prod_fin_snoc_bool {d : ℕ} {M : Type*} [CommMonoid M]
    (F : (Fin (d + 1) → Bool) → M) :
    (∏ v : Fin (d + 1) → Bool, F v) =
      (∏ u : Fin d → Bool, F (Fin.snoc u false)) *
      (∏ u : Fin d → Bool, F (Fin.snoc u true)) := by
  let e : ((Fin d → Bool) × Bool) ≃ (Fin (d + 1) → Bool) :=
    ⟨fun p ↦ Fin.snoc p.1 p.2, fun v ↦ (Fin.init v, v (Fin.last d)),
      fun p ↦ by ext <;> simp [Fin.init], Fin.snoc_init_self⟩
  rw [← Fintype.prod_equiv e (fun p ↦ F (Fin.snoc p.1 p.2)) F (fun _ ↦ rfl),
    Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.prod_bool, mul_comm]

private lemma expect_prod_rpow_le_prod_expect {α κ : Type*} [Fintype α] [Fintype κ] [Nonempty κ]
    (z : κ → α → ℝ) (hz : ∀ i t, 0 ≤ z i t) :
    𝔼 t : α, ∏ i : κ, (z i t) ^ ((Fintype.card κ : ℝ)⁻¹) ≤
      ∏ i : κ, (𝔼 t : α, z i t) ^ ((Fintype.card κ : ℝ)⁻¹) := by
  classical
  have hk_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hzero : ∃ i : κ, (𝔼 t : α, z i t) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hzt (t : α) : z i₀ t = 0 :=
      congr_fun ((Fintype.expect_eq_zero_iff_of_nonneg (hz i₀)).mp hi₀) t
    rw [Finset.expect_eq_zero fun t _ ↦ Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [hzt t, Real.zero_rpow (inv_ne_zero hk_ne)])]
    exact Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (Finset.expect_nonneg fun t _ ↦ hz i t) _
  · push Not at hzero
    have hpos (i : κ) : 0 < 𝔼 t : α, z i t :=
      lt_of_le_of_ne (Finset.expect_nonneg fun t _ ↦ hz i t) (hzero i).symm
    rw [← div_le_one (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hpos i) _),
      Finset.expect_div]
    have hpt (t : α) : (∏ i : κ, (z i t) ^ ((Fintype.card κ : ℝ)⁻¹)) /
          (∏ i : κ, (𝔼 s : α, z i s) ^ ((Fintype.card κ : ℝ)⁻¹)) ≤
        ∑ i : κ, (Fintype.card κ : ℝ)⁻¹ * (z i t / 𝔼 s : α, z i s) := by
      rw [← Finset.prod_div_distrib,
        Finset.prod_congr rfl fun i _ ↦ (Real.div_rpow (hz i t) (hpos i).le _).symm]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (Fintype.card κ : ℝ)⁻¹)
        (fun i ↦ z i t / 𝔼 s : α, z i s) (fun _ _ ↦ by positivity) (by simp [hk_ne])
        fun i _ ↦ div_nonneg (hz i t) (hpos i).le
    refine (Finset.expect_le_expect fun t _ ↦ hpt t).trans_eq ?_
    rw [Finset.expect_sum_comm]
    simp_rw [← Finset.mul_expect, ← Finset.expect_div, div_self (hzero _)]
    simp [hk_ne]

private lemma boxDiag_succ_re {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} (f : G → ℂ) :
    (AddCommGroup.gowersBoxDiag (d + 1) f).re =
      𝔼 h' : (Fin d → G), ‖𝔼 x : G, ∏ u : (Fin d → Bool),
        AddCommGroup.parityConj (AddCommGroup.cubeWeight u)
          (f (x + AddCommGroup.cubeShift u h'))‖ ^ 2 := by
  rw [AddCommGroup.gowersBoxDiag_succ_eq_expect_norm_sq, ← Complex.ofReal_expect, Complex.ofReal_re]

private lemma boxDiag_succ_re_eq_expect_mulDeriv {G : Type*} [AddCommGroup G] [Fintype G]
    {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    (AddCommGroup.gowersBoxDiag (d + 1) f).re =
      𝔼 t : G, (AddCommGroup.gowersBoxDiag d (AddCommGroup.mulDeriv t f)).re := by
  have hc := congrArg Complex.re (AddCommGroup.gowersBoxDiag_succ_eq_expect_mulDeriv hd f)
  rwa [show (𝔼 t : G, AddCommGroup.gowersBoxDiag d (AddCommGroup.mulDeriv t f)) =
      (((𝔼 t : G, (AddCommGroup.gowersBoxDiag d (AddCommGroup.mulDeriv t f)).re) : ℝ) : ℂ) by
    rw [Complex.ofReal_expect]
    exact Finset.expect_congr rfl fun t _ ↦ (AddCommGroup.ofReal_gowersBoxDiag_re hd _).symm,
    Complex.ofReal_re] at hc

private lemma slice_dup_norm_pow_le {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} (hd : 1 ≤ d)
    (ih : ∀ g : (Fin d → Bool) → G → ℂ,
      ‖AddCommGroup.gowersBoxInner g‖ ^ (2 ^ d) ≤
        ∏ u : (Fin d → Bool), (AddCommGroup.gowersBoxDiag d (g u)).re)
    (g : (Fin d → Bool) → G → ℂ) :
    (𝔼 h' : (Fin d → G), ‖𝔼 x : G, ∏ u : (Fin d → Bool),
      AddCommGroup.parityConj (AddCommGroup.cubeWeight u)
        (g u (x + AddCommGroup.cubeShift u h'))‖ ^ 2) ^ (2 ^ d) ≤
      ∏ u : (Fin d → Bool), (AddCommGroup.gowersBoxDiag (d + 1) (g u)).re := by
  let F : (Fin (d + 1) → Bool) → G → ℂ := fun v ↦ g (Fin.init v)
  have hF0 (u : Fin d → Bool) : F (Fin.snoc u false) = g u := by simp [F, Fin.init_snoc]
  have hF1 (u : Fin d → Bool) : F (Fin.snoc u true) = g u := by simp [F, Fin.init_snoc]
  have hF_re : (𝔼 h' : (Fin d → G), ‖𝔼 x : G, ∏ u : (Fin d → Bool),
      AddCommGroup.parityConj (AddCommGroup.cubeWeight u)
        (g u (x + AddCommGroup.cubeShift u h'))‖ ^ 2) = ‖AddCommGroup.gowersBoxInner F‖ := by
    rw [show AddCommGroup.gowersBoxInner F = (((𝔼 h' : (Fin d → G), ‖𝔼 x : G, ∏ u : (Fin d → Bool),
        AddCommGroup.parityConj (AddCommGroup.cubeWeight u)
          (g u (x + AddCommGroup.cubeShift u h'))‖ ^ 2) : ℝ) : ℂ) from by
      rw [AddCommGroup.gowersBoxInner_succ_eq_expect_mul_conj, Complex.ofReal_expect]
      exact Finset.expect_congr rfl fun _ _ ↦ by
        simp_rw [hF0, hF1, Complex.mul_conj', Complex.ofReal_pow],
      Complex.norm_of_nonneg (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)]
  have hF_step : ‖AddCommGroup.gowersBoxInner F‖ ≤ 𝔼 t : G, ∏ u : (Fin d → Bool),
      ((AddCommGroup.gowersBoxDiag d (AddCommGroup.mulDeriv t (g u))).re) ^
        ((Fintype.card (Fin d → Bool) : ℝ)⁻¹) := by
    rw [AddCommGroup.gowersBoxInner_succ_eq_expect_gowersBoxInner]
    refine (norm_expect_le Finset.univ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
    rw [show (fun u x ↦ F (Fin.snoc u false) x * starRingEnd ℂ (F (Fin.snoc u true) (x + t))) =
        fun u x ↦ starRingEnd ℂ (AddCommGroup.mulDeriv t (g u) x) by
      ext; simp [hF0, hF1, AddCommGroup.mulDeriv_apply, mul_comm],
      AddCommGroup.gowersBoxInner_conj, Complex.norm_conj]
    have hrt := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _)
      (ih (fun u ↦ AddCommGroup.mulDeriv t (g u)))
      (by positivity : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (by positivity),
      ← Real.finsetProd_rpow _ _ (fun _ _ ↦ AddCommGroup.gowersBoxDiag_re_nonneg hd _)] at hrt
    simpa [show (Fintype.card (Fin d → Bool) : ℝ) = ((2 ^ d : ℕ) : ℝ) by simp] using hrt
  have hp := pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
    (hF_re.trans_le (hF_step.trans (expect_prod_rpow_le_prod_expect
      (fun u t ↦ (AddCommGroup.gowersBoxDiag d (AddCommGroup.mulDeriv t (g u))).re)
      (fun _ _ ↦ AddCommGroup.gowersBoxDiag_re_nonneg hd _)))) (2 ^ d)
  rw [← Finset.prod_pow] at hp
  refine hp.trans_eq (Finset.prod_congr rfl fun u _ ↦ ?_)
  rw [show (Fintype.card (Fin d → Bool) : ℝ) = ((2 ^ d : ℕ) : ℝ) by simp,
    Real.rpow_inv_natCast_pow
      (Finset.expect_nonneg fun _ _ ↦ AddCommGroup.gowersBoxDiag_re_nonneg hd _) (by positivity),
    ← boxDiag_succ_re_eq_expect_mulDeriv hd (g u)]

/-- **Gowers–Cauchy–Schwarz Inequality ($2^s$-th Power Form)** proved by induction on $s \ge 1$
via Lagrange–Cauchy–Schwarz on `Finset` expectations. -/
theorem gowers_cauchy_schwarz_pow {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ} (hs : 1 ≤ s)
    (f : (Fin s → Bool) → G → ℂ) :
    ‖AddCommGroup.gowersBoxInner f‖ ^ (2 ^ s) ≤
      ∏ v : Fin s → Bool, (AddCommGroup.gowersNorm s (f v)) ^ (2 ^ s) := by
  have hdiag : ‖AddCommGroup.gowersBoxInner f‖ ^ (2 ^ s) ≤
      ∏ v : Fin s → Bool, (AddCommGroup.gowersBoxDiag s (f v)).re := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
    induction k with
    | zero =>
      have huG : (Finset.univ : Finset (Fin 0 → G)) = {Fin.elim0} := Finset.univ_unique
      have huB : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := Finset.univ_unique
      have h0 (b : Bool) : ‖𝔼 x : G, AddCommGroup.parityConj (AddCommGroup.cubeWeight Fin.elim0)
            (f (Fin.snoc Fin.elim0 b) (x + AddCommGroup.cubeShift Fin.elim0 Fin.elim0))‖ ^ 2 =
            (AddCommGroup.gowersBoxDiag 1 (f (Fin.snoc Fin.elim0 b))).re := by
        rw [boxDiag_succ_re (d := 0), huG, Finset.expect_singleton]
        simp_rw [huB, Finset.prod_singleton]
      rw [AddCommGroup.gowersBoxInner_succ_eq_expect_mul_conj (d := 0), huG,
        Finset.expect_singleton]
      simp_rw [huB, Finset.prod_singleton]
      rw [norm_mul, Complex.norm_conj, mul_pow, pow_one, h0 false, h0 true,
        prod_fin_snoc_bool (d := 0), huB, Finset.prod_singleton, Finset.prod_singleton]
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have hcs := norm_expect_mul_sq_le Finset.univ
        (fun h' : Fin (k + 1) → G ↦ 𝔼 x : G, ∏ u : (Fin (k + 1) → Bool),
          AddCommGroup.parityConj (AddCommGroup.cubeWeight u)
            (f (Fin.snoc u false) (x + AddCommGroup.cubeShift u h')))
        (fun h' : Fin (k + 1) → G ↦ starRingEnd ℂ (𝔼 y : G, ∏ u : (Fin (k + 1) → Bool),
          AddCommGroup.parityConj (AddCommGroup.cubeWeight u)
            (f (Fin.snoc u true) (y + AddCommGroup.cubeShift u h'))))
      simp only [← AddCommGroup.gowersBoxInner_succ_eq_expect_mul_conj, Complex.norm_conj] at hcs
      have hp := pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ (k + 1))
      rw [← pow_mul, show 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) by ring, mul_pow] at hp
      rw [prod_fin_snoc_bool]
      exact hp.trans (mul_le_mul
        (slice_dup_norm_pow_le hk1 (ih (by omega)) (fun u ↦ f (Fin.snoc u false)))
        (slice_dup_norm_pow_le hk1 (ih (by omega)) (fun u ↦ f (Fin.snoc u true)))
        (pow_nonneg (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) _)
        (Finset.prod_nonneg fun _ _ ↦ AddCommGroup.gowersBoxDiag_re_nonneg (by omega) _))
  refine hdiag.trans_eq (Finset.prod_congr rfl fun v _ ↦ ?_)
  exact (AddCommGroup.gowersNorm_pow_two_pow hs (f v)).symm

/-- **Gowers–Cauchy–Schwarz Inequality (Norm Form)**:
$|\langle (f_v) \rangle_{U^s}| \le \prod_{v \in \{0, 1\}^s} \|f_v\|_{U^s}$ for $s \ge 1$. -/
theorem gowers_cauchy_schwarz {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ} (hs : 1 ≤ s)
    (f : (Fin s → Bool) → G → ℂ) :
    ‖AddCommGroup.gowersBoxInner f‖ ≤ ∏ v : Fin s → Bool, AddCommGroup.gowersNorm s (f v) := by
  have hrt := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (gowers_cauchy_schwarz_pow hs f)
    (by positivity : (0 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (by positivity),
    ← Real.finsetProd_rpow _ _
      (fun _ _ ↦ pow_nonneg (AddCommGroup.gowersNorm_nonneg hs _) _)] at hrt
  refine hrt.trans_eq (Finset.prod_congr rfl fun v _ ↦ ?_)
  exact Real.pow_rpow_inv_natCast (AddCommGroup.gowersNorm_nonneg hs (f v)) (by positivity)

/-- Envelope bound $|\langle C \rangle_{U^s}| \le B^{2^s}$ on a `GowersUniformityCube`. -/
theorem GowersUniformityCube.norm_boxInner_le {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ}
    (hs : 1 ≤ s) (C : GowersUniformityCube G s) :
    ‖C.boxInner‖ ≤ C.bound ^ (2 ^ s) := by
  rw [GowersUniformityCube.boxInner_apply]
  refine (gowers_cauchy_schwarz hs C.vertexObs).trans ?_
  have hv (v : Fin s → Bool) : AddCommGroup.gowersNorm s (C.vertexObs v) ≤ C.bound := by
    by_cases hB : C.bound = 0
    · have hv0 : C.vertexObs v = 0 := funext fun x ↦
        norm_le_zero_iff.mp ((C.norm_le v x).trans_eq hB)
      rw [hv0, hB, AddCommGroup.gowersNorm_zero hs]
    · have hBpos : 0 < C.bound := lt_of_le_of_ne C.bound_nonneg (Ne.symm hB)
      let g : G → ℂ := ((C.bound : ℂ)⁻¹) • C.vertexObs v
      have hg1 : ∀ x : G, ‖g x‖ ≤ 1 := fun x ↦ by
        simp only [g, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg
          C.bound_nonneg]
        exact (inv_mul_le_iff₀ hBpos).mpr (by simpa using C.norm_le v x)
      have hsmul : C.vertexObs v = (C.bound : ℂ) • g := by
        ext x
        simp only [g, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hB), one_mul]
      rw [hsmul, AddCommGroup.gowersNorm_smul hs, Complex.norm_of_nonneg C.bound_nonneg]
      exact (mul_le_mul_of_nonneg_left (AddCommGroup.gowersNorm_le_one_of_norm_le_one hs hg1)
        C.bound_nonneg).trans_eq (mul_one _)
  have hprod_le : ∀ S : Finset (Fin s → Bool),
      ∏ v ∈ S, AddCommGroup.gowersNorm s (C.vertexObs v) ≤ C.bound ^ S.card := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S has ih =>
      rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
      exact mul_le_mul (hv a) ih
        (Finset.prod_nonneg fun _ _ ↦ AddCommGroup.gowersNorm_nonneg hs _) C.bound_nonneg
  exact (hprod_le Finset.univ).trans_eq (by simp)

/-- **One-Step Gowers Norm Monotonicity** $\|f\|_{U^s} \le \|f\|_{U^{s+1}}$ ($s \ge 1$) deduced
directly from `gowers_cauchy_schwarz`. -/
theorem gowersNorm_le_succ_of_cs {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ} (hs : 1 ≤ s)
    (f : G → ℂ) :
    AddCommGroup.gowersNorm s f ≤ AddCommGroup.gowersNorm (s + 1) f := by
  let F : (Fin (s + 1) → Bool) → G → ℂ := fun v ↦ if v (Fin.last s) then 1 else f
  have hF0 (u : Fin s → Bool) : F (Fin.snoc u false) = f := by simp [F]
  have hF1 (u : Fin s → Bool) : F (Fin.snoc u true) = 1 := by simp [F]
  have hbox : AddCommGroup.gowersBoxInner F = AddCommGroup.gowersBoxDiag s f := by
    rw [AddCommGroup.gowersBoxInner_succ_eq_expect_mul_conj]
    simp_rw [hF0, hF1]
    have hone (h' : Fin s → G) : (𝔼 y : G, ∏ u : (Fin s → Bool),
        AddCommGroup.parityConj (AddCommGroup.cubeWeight u)
          ((1 : G → ℂ) (y + AddCommGroup.cubeShift u h'))) = 1 :=
      (Finset.expect_congr rfl fun _ _ ↦
        Finset.prod_eq_one fun _ _ ↦ AddCommGroup.parityConj_one_right _).trans
        (Finset.expect_const Finset.univ_nonempty 1)
    simp_rw [hone, map_one, mul_one]
    rw [AddCommGroup.gowersBoxDiag_def, AddCommGroup.gowersBoxInner_def, Finset.expect_comm]
  have hcs := gowers_cauchy_schwarz (Nat.le_add_left 1 s) F
  rw [hbox, ← AddCommGroup.ofReal_gowersBoxDiag_re hs f,
    Complex.norm_of_nonneg (AddCommGroup.gowersBoxDiag_re_nonneg hs f),
    ← AddCommGroup.gowersNorm_pow_two_pow hs f, prod_fin_snoc_bool] at hcs
  simp_rw [hF0, hF1, AddCommGroup.gowersNorm_one_const (s + 1), Finset.prod_const_one, mul_one,
    Finset.prod_const] at hcs
  rw [show #(Finset.univ : Finset (Fin s → Bool)) = 2 ^ s by simp] at hcs
  have hrt := Real.rpow_le_rpow (pow_nonneg (AddCommGroup.gowersNorm_nonneg hs f) _) hcs
    (by positivity : (0 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (AddCommGroup.gowersNorm_nonneg hs f) (by positivity),
    Real.pow_rpow_inv_natCast (AddCommGroup.gowersNorm_nonneg (Nat.le_add_left 1 s) f)
      (by positivity)] at hrt

/-- **Full Gowers Degree Monotonicity**: $\|f\|_{U^{s_1}} \le \|f\|_{U^{s_2}}$ for
$1 \le s_1 \le s_2$. -/
theorem gowersNorm_mono_degree {G : Type*} [AddCommGroup G] [Fintype G] {s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hle : s₁ ≤ s₂) (f : G → ℂ) :
    AddCommGroup.gowersNorm s₁ f ≤ AddCommGroup.gowersNorm s₂ f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (Nat.le_add_right s₁ d)).trans (gowersNorm_le_succ_of_cs (by omega) f)

/-- **Exact Finite-Abelian $U^2$ Fourth-Moment Fourier Identity**:
$\|f\|_{U^2(G)}^4 = \sum_{\gamma \in \widehat{G}} |\widehat{f}(\gamma)|^4$. -/
theorem gowersNorm_two_pow_four_fourier {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (AddCommGroup.gowersNorm 2 f) ^ 4 =
      ∑ γ : AddChar G ℂ, ‖AddChar.charFourierCoeff f γ‖ ^ 4 := by
  classical
  let g : G → ℂ := fun t ↦ 𝔼 x : G, AddCommGroup.mulDeriv t f x
  have hg_four : (AddCommGroup.gowersNorm 2 f) ^ 4 = 𝔼 t : G, ‖g t‖ ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, AddCommGroup.gowersNorm_pow_two_pow (by decide : 1 ≤ 2) f,
      boxDiag_succ_re_eq_expect_mulDeriv (le_refl 1) f]
    exact Finset.expect_congr rfl fun t _ ↦ by
      rw [← AddCommGroup.gowersNorm_pow_two_pow (le_refl 1) (AddCommGroup.mulDeriv t f), pow_one,
        AddCommGroup.gowersNorm_one_eq_norm_expect]
  have hg_coeff (γ : AddChar G ℂ) :
      AddChar.charFourierCoeff g γ = ((‖AddChar.charFourierCoeff f γ‖ ^ 2 : ℝ) : ℂ) := by
    have hexp_md (t : G) : g t =
        ∑ ψ : AddChar G ℂ, ((‖AddChar.charFourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ) * ψ t := by
      have hshift (x : G) : AddCommGroup.mulDeriv t f x =
          ∑ ψ : AddChar G ℂ,
            AddChar.charFourierCoeff f ψ * ψ t * (ψ x * starRingEnd ℂ (f x)) := by
        rw [AddCommGroup.mulDeriv_apply, ← AddChar.sum_charFourierCoeff_mul_char f (x + t),
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [AddChar.map_add_eq_mul]; ring
      dsimp only [g]
      simp_rw [hshift, Finset.expect_sum_comm, ← Finset.mul_expect]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      have hconj : (𝔼 x : G, ψ x * starRingEnd ℂ (f x)) =
          starRingEnd ℂ (AddChar.charFourierCoeff f ψ) := by
        rw [AddChar.charFourierCoeff_apply, map_expect]
        exact Finset.expect_congr rfl fun _ _ ↦ by simp [mul_comm]
      rw [hconj, mul_right_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [AddChar.charFourierCoeff_apply]
    simp_rw [hexp_md, Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect,
      ← AddChar.charFourierCoeff_apply, AddChar.charFourierCoeff_char, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hg_four, AddChar.expect_norm_sq_eq_sum_charFourierCoeff g]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [hg_coeff γ, Complex.norm_of_nonneg (sq_nonneg _), ← pow_mul]

/-- **Quantitative $U^2$ Inverse Theorem on Finite Abelian Groups**: if $\|f\|_\infty \le 1$ and
$\|f\|_{U^2(G)} \ge \delta \ge 0$, then some character $\gamma \in \widehat{G}$ satisfies
$\bigl|\mathbb{E}_{x \in G} f(x)\,\overline{\gamma(x)}\bigr| \ge \delta^2$. -/
theorem u2_inverse_character_correlation {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℂ} {δ : ℝ} (hf : ∀ x : G, ‖f x‖ ≤ 1) (hδ₀ : 0 ≤ δ)
    (hδ : δ ≤ AddCommGroup.gowersNorm 2 f) :
    ∃ γ : AddChar G ℂ, δ ^ 2 ≤ ‖𝔼 x : G, f x * starRingEnd ℂ (γ x)‖ := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun γ : AddChar G ℂ ↦ ‖AddChar.charFourierCoeff f γ‖ ^ 2)
  obtain ⟨γ₀, _, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun γ : AddChar G ℂ ↦ ‖AddChar.charFourierCoeff f γ‖ ^ 2)
  have hM_nn : 0 ≤ M := by
    change 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun γ : AddChar G ℂ ↦ ‖AddChar.charFourierCoeff f γ‖ ^ 2)
    rw [hsup]
    positivity
  have hl2 : (𝔼 x : G, ‖f x‖ ^ 2) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf x)
  have hfour : δ ^ 4 ≤ M := by
    calc δ ^ 4
        ≤ (AddCommGroup.gowersNorm 2 f) ^ 4 := pow_le_pow_left₀ hδ₀ hδ 4
      _ = ∑ γ : AddChar G ℂ, ‖AddChar.charFourierCoeff f γ‖ ^ 4 :=
          gowersNorm_two_pow_four_fourier f
      _ ≤ ∑ γ : AddChar G ℂ, M * ‖AddChar.charFourierCoeff f γ‖ ^ 2 := by
          refine Finset.sum_le_sum fun γ hγ ↦ ?_
          rw [show ‖AddChar.charFourierCoeff f γ‖ ^ 4 =
            ‖AddChar.charFourierCoeff f γ‖ ^ 2 * ‖AddChar.charFourierCoeff f γ‖ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun ψ ↦ ‖AddChar.charFourierCoeff f ψ‖ ^ 2) hγ) (sq_nonneg _)
      _ = M * (𝔼 x : G, ‖f x‖ ^ 2) := by
          rw [← Finset.mul_sum, AddChar.expect_norm_sq_eq_sum_charFourierCoeff]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hl2 hM_nn
      _ = M := mul_one M
  refine ⟨γ₀, ?_⟩
  rw [← AddChar.charFourierCoeff_apply]
  refine (sq_le_sq₀ (sq_nonneg δ) (norm_nonneg _)).mp ?_
  calc (δ ^ 2) ^ 2 = δ ^ 4 := by ring
    _ ≤ M := hfour
    _ = ‖AddChar.charFourierCoeff f γ₀‖ ^ 2 := hsup

end FinitaryGowersAndFourier

/-! ### 2. Filtered Nilmanifolds, Polynomial Nilsequences, Quadratic Phases, and Heisenberg Orbits
-/

section NilsequencesAndHeisenbergWitness

/-- Bundled rational filtered $k$-step nilmanifold carrier on a connected, simply connected
finite-dimensional real Lie group $G$ equipped with a right-invariant metric, a degree-$\le k$
filtration of closed connected subgroups, and a cocompact discrete nilmanifold lattice
$\Gamma \le G$ whose intersection $\Gamma \cap G_i$ is cocompact in $G_i$ for every
$i \in \mathbb{N}$ (Green–Tao–Ziegler 2012, Definition 1.2; carrier $G$ passed as a parameter). -/
structure FilteredNilmanifold (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] (k : ℕ) where
  /-- Cocompact discrete nilmanifold lattice $\Gamma \le G$. -/
  lattice : Subgroup G
  /-- Group filtration $G_\bullet : \mathbb{N} \to \mathrm{Subgroup}\,G$. -/
  filtration : ℕ → Subgroup G
  /-- Finite-dimensional smooth real Lie group structure on $G$. -/
  isLieGroup : TopologicalGroup.IsFiniteDimRealLieGroup G
  /-- Simple connectedness of $G$. -/
  simplyConnected : SimplyConnectedSpace G
  /-- Step-$k$ nilmanifold lattice witness for `lattice`. -/
  isNilmanifoldLattice : lattice.IsNilmanifoldLattice k
  /-- Right-invariance of the metric on $G$. -/
  dist_mul_right : ∀ x y z : G, dist (x * z) (y * z) = dist x y
  /-- Group filtration axioms (`F 0 = ⊤`, `F 1 = ⊤`, antitone, `[F i, F j] ≤ F (i + j)`). -/
  isFiltration : Group.IsFiltration filtration
  /-- Nilpotency / filtration degree bound `filtration (k + 1) = ⊥`. -/
  hasDegree : Group.HasFiltrationDegree filtration k
  /-- Closedness of each filtration subgroup $G_i \le G$. -/
  isClosed_filtration : ∀ i : ℕ, IsClosed ((filtration i : Subgroup G) : Set G)
  /-- Connectedness of each filtration subgroup $G_i \le G$. -/
  isConnected_filtration : ∀ i : ℕ, IsConnected ((filtration i : Subgroup G) : Set G)
  /-- Rationality of `filtration` with respect to `lattice`: every subgroup $\Gamma \cap G_i$ is
  cocompact in $G_i$. -/
  isCocompact_filtration : ∀ i : ℕ, (lattice.subgroupOf (filtration i)).IsCocompact

/-- Every degree-$\le 1$ group filtration `F` on a step-$1$ nilmanifold $(G, \Gamma)$ is rational
with respect to $\Gamma$ (`(Γ.subgroupOf (F i)).IsCocompact` for all $i \in \mathbb{N}$), since
$F_0 = F_1 = \top$ and $F_i = \bot$ for all $i \ge 2$. -/
theorem isCocompact_filtration_of_degree_one {G : Type*} [Group G] [TopologicalSpace G]
    {Γ : Subgroup G} (hlat : Γ.IsNilmanifoldLattice 1)
    {F : ℕ → Subgroup G} (hF : Group.IsFiltration F) (hdeg : Group.HasFiltrationDegree F 1)
    (i : ℕ) : (Γ.subgroupOf (F i)).IsCocompact := by
  have _ : Γ.IsUniformLattice := (Subgroup.isNilmanifoldLattice_iff 1 Γ).mp hlat |>.2
  have htop : ∀ H : Subgroup G, H = ⊤ → (Γ.subgroupOf H).IsCocompact := by
    rintro H rfl
    let liftQ : G ⧸ Γ → (⊤ : Subgroup G) ⧸ Γ.subgroupOf ⊤ :=
      Quotient.lift (fun g ↦ QuotientGroup.mk (s := Γ.subgroupOf ⊤) ⟨g, trivial⟩)
        (fun _ _ h ↦ QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := Γ)).mp h))
    have hsurj : Function.Surjective liftQ := fun u ↦
      let ⟨⟨g, _⟩, hg⟩ := QuotientGroup.mk_surjective u; ⟨QuotientGroup.mk g, hg⟩
    have hcomp : IsCompact (Set.univ : Set ((⊤ : Subgroup G) ⧸ Γ.subgroupOf ⊤)) := by
      rw [← Set.range_eq_univ.mpr hsurj, ← Set.image_univ]
      exact isCompact_univ.image
        ((continuous_quotient_mk'.comp (continuous_id.subtype_mk _)).quotient_lift _)
    exact ⟨⟨hcomp⟩⟩
  rcases i with _ | _ | j
  · exact htop (F 0) ((Group.isFiltration_iff F).mp hF).1
  · exact htop (F 1) ((Group.isFiltration_iff F).mp hF).2.1
  · have hbot : F (j + 2) = ⊥ := le_bot_iff.mp <|
      (((Group.isFiltration_iff F).mp hF).2.2.1 (Nat.le_add_left 2 j)).trans
        ((Group.hasFiltrationDegree_iff F 1).mp hdeg).le
    rw [hbot]
    have _ : Subsingleton ↥(⊥ : Subgroup G) :=
      ⟨fun x y ↦ Subtype.ext ((Subgroup.mem_bot.mp x.2).trans (Subgroup.mem_bot.mp y.2).symm)⟩
    have _ : Subsingleton ((⊥ : Subgroup G) ⧸ Γ.subgroupOf ⊥) :=
      ⟨fun u v ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
        exact congrArg _ (Subsingleton.elim x y)⟩
    exact ⟨Finite.compactSpace⟩

/-- Every degree-$\le 1$ group filtration `F` on a $T_1$ group $G$ consists of closed subgroups. -/
theorem isClosed_filtration_of_degree_one {G : Type*} [Group G] [TopologicalSpace G] [T1Space G]
    {F : ℕ → Subgroup G} (hF : Group.IsFiltration F) (hdeg : Group.HasFiltrationDegree F 1)
    (i : ℕ) : IsClosed ((F i : Subgroup G) : Set G) := by
  rcases i with _ | _ | j
  · rw [((Group.isFiltration_iff F).mp hF).1]; exact isClosed_univ
  · rw [((Group.isFiltration_iff F).mp hF).2.1]; exact isClosed_univ
  · have hbot : F (j + 2) = ⊥ := le_bot_iff.mp <|
      (((Group.isFiltration_iff F).mp hF).2.2.1 (Nat.le_add_left 2 j)).trans
        ((Group.hasFiltrationDegree_iff F 1).mp hdeg).le
    rw [hbot]; exact isClosed_singleton

/-- Every degree-$\le 1$ group filtration `F` on a connected group $G$ consists of connected
subgroups. -/
theorem isConnected_filtration_of_degree_one {G : Type*} [Group G] [TopologicalSpace G]
    [ConnectedSpace G] {F : ℕ → Subgroup G} (hF : Group.IsFiltration F)
    (hdeg : Group.HasFiltrationDegree F 1) (i : ℕ) :
    IsConnected ((F i : Subgroup G) : Set G) := by
  rcases i with _ | _ | j
  · rw [((Group.isFiltration_iff F).mp hF).1]; exact isConnected_univ
  · rw [((Group.isFiltration_iff F).mp hF).2.1]; exact isConnected_univ
  · have hbot : F (j + 2) = ⊥ := le_bot_iff.mp <|
      (((Group.isFiltration_iff F).mp hF).2.2.1 (Nat.le_add_left 2 j)).trans
        ((Group.hasFiltrationDegree_iff F 1).mp hdeg).le
    rw [hbot]; exact isConnected_singleton

/-- `Multiplicative ℝ` equipped with `QuotientGroup.realMulMetricSpace` is a finite-dimensional
smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_multiplicative_real :
    @TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative ℝ) _
      QuotientGroup.realMulMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (Multiplicative ℝ) := QuotientGroup.realMulMetricSpace
  let e : Multiplicative ℝ ≃ₜ ℝ := ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩
  let _ : ChartedSpace ℝ (Multiplicative ℝ) := e.pullbackChartedSpace
  let nInf : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)
  let _ : IsManifold 𝓘(ℝ, ℝ) nInf (Multiplicative ℝ) := e.pullback_isManifold 𝓘(ℝ, ℝ) nInf
  let φ := e.pullbackDiffeomorph 𝓘(ℝ, ℝ) nInf
  have hmul : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) nInf
      (fun p : Multiplicative ℝ × Multiplicative ℝ ↦ p.1 * p.2) :=
    (φ.symm.contMDiff.comp
      ((φ.contMDiff.comp contMDiff_fst).add (φ.contMDiff.comp contMDiff_snd))).congr fun p ↦ by
      rw [Function.comp_apply, Pi.add_apply, Function.comp_apply, Function.comp_apply,
        Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.coe_pullbackDiffeomorph]
      rfl
  have hinv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) nInf (fun g : Multiplicative ℝ ↦ g⁻¹) :=
    (φ.symm.contMDiff.comp φ.contMDiff.neg).congr fun g ↦ by
      rw [Function.comp_apply,
        Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.coe_pullbackDiffeomorph]
      rfl
  have _ : LieGroup 𝓘(ℝ, ℝ) nInf (Multiplicative ℝ) :=
    { (inferInstance : IsManifold 𝓘(ℝ, ℝ) nInf (Multiplicative ℝ)) with
      contMDiff_mul := hmul
      contMDiff_inv := hinv }
  exact TopologicalGroup.isFiniteDimRealLieGroup_of_lieGroup (E := ℝ) (G := Multiplicative ℝ)

/-- `Multiplicative ℝ` equipped with `QuotientGroup.realMulMetricSpace` is simply connected. -/
theorem simplyConnectedSpace_multiplicative_real :
    @SimplyConnectedSpace (Multiplicative ℝ)
      QuotientGroup.realMulMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (Multiplicative ℝ) := QuotientGroup.realMulMetricSpace
  let e : Multiplicative ℝ ≃ₜ ℝ := ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩
  have _ : ContractibleSpace (Set.univ : Set ℝ) := convex_univ.contractibleSpace Set.univ_nonempty
  have _ : ContractibleSpace ℝ := (Homeomorph.Set.univ ℝ).symm.contractibleSpace
  have _ : ContractibleSpace (Multiplicative ℝ) := e.contractibleSpace
  exact SimplyConnectedSpace.ofContractible (Multiplicative ℝ)

/-- **Non-Lie Infinite-Dimensional Torus Rejection**: the infinite-dimensional torus
`ℕ → Circle` fails the no-small-subgroups property and therefore is not a finite-dimensional real
Lie group; hence no metric inducing the product topology on `ℕ → Circle` can inhabit
`FilteredNilmanifold`. -/
theorem not_isFiniteDimRealLieGroup_nat_circle :
    ¬ TopologicalGroup.IsFiniteDimRealLieGroup (ℕ → Circle) := by
  intro hlie
  obtain ⟨U, hU, hsub⟩ := (TopologicalGroup.hasNoSmallSubgroups_iff (ℕ → Circle)).mp
    hlie.hasNoSmallSubgroups
  rw [show (1 : ℕ → Circle) = fun _ ↦ 1 from rfl, nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hIfin, t, ht, hpi⟩ := hU
  obtain ⟨n₀, hn₀⟩ := Infinite.exists_notMem_finset hIfin.toFinset
  have hn₀I : n₀ ∉ I := fun h ↦ hn₀ (hIfin.mem_toFinset.mpr h)
  let H : Subgroup (ℕ → Circle) :=
    { carrier := {f | ∀ n, n ≠ n₀ → f n = 1}
      mul_mem' := fun hf hg n hn ↦ by simp [hf n hn, hg n hn]
      one_mem' := fun _ _ ↦ rfl
      inv_mem' := fun hf n hn ↦ by simp [hf n hn] }
  have hHU : (H : Set (ℕ → Circle)) ⊆ U := fun f hf ↦ hpi fun i hi ↦ by
    have hfi : f i = 1 := hf i fun h ↦ hn₀I (h ▸ hi)
    exact hfi ▸ mem_of_mem_nhds (ht i)
  have hHbot : H = ⊥ := hsub H hHU
  let f₀ : ℕ → Circle := fun n ↦ if n = n₀ then -1 else 1
  have hf₀_mem : f₀ ∈ H := fun n hn ↦ by simp [f₀, hn]
  rw [hHbot, Subgroup.mem_bot] at hf₀_mem
  have hneg : (-1 : Circle) = 1 := by simpa [f₀] using congrFun hf₀_mem n₀
  have hcoe := congrArg (Subtype.val : Circle → ℂ) hneg
  norm_num at hcoe

/-- No metric inducing the product topology on `ℕ → Circle` can support a `FilteredNilmanifold`. -/
theorem isEmpty_filteredNilmanifold_nat_circle
    {m : MetricSpace (ℕ → Circle)} (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
    {htg : @IsTopologicalGroup (ℕ → Circle) m.toUniformSpace.toTopologicalSpace _}
    {hcs : @ConnectedSpace (ℕ → Circle) m.toUniformSpace.toTopologicalSpace} (s : ℕ) :
    IsEmpty (@FilteredNilmanifold (ℕ → Circle) _ m htg hcs s) :=
  ⟨fun M ↦ not_isFiniteDimRealLieGroup_nat_circle (hm ▸ M.isLieGroup)⟩

/-- Bundled $k$-step polynomial nilsequence $n \mapsto \Phi(g(n)\Gamma)$ on a `FilteredNilmanifold`
with explicit $L^\infty$ and homogeneous coset-Lipschitz bound (with carrier $G$ passed as a
parameter). -/
structure PolynomialNilsequence (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] (k : ℕ) (M : FilteredNilmanifold G k) where
  /-- Adapted Hall–Petresco polynomial orbit $g : \mathbb{Z} \to G$. -/
  orbit : ℤ → G
  /-- Complex observable $\Phi : G / \Gamma \to \mathbb{C}$. -/
  observable : G ⧸ M.lattice → ℂ
  /-- Simultaneous $L^\infty$ and coset-Lipschitz bound $L \ge 0$. -/
  lipBound : ℝ
  /-- Polynomiality of `orbit` with respect to `M.filtration`. -/
  isPoly : Group.IsPolySeq M.filtration orbit
  /-- Nonnegativity of `lipBound`. -/
  lipBound_nonneg : 0 ≤ lipBound
  /-- Uniform $L^\infty$ bound $\|\Phi(x)\| \le L$. -/
  norm_obs_le : ∀ x : G ⧸ M.lattice, ‖observable x‖ ≤ lipBound
  /-- Pointwise $L^\infty$ bound along the projected orbit $n \mapsto \Phi(g(n)\Gamma)$. -/
  norm_orbit_le : ∀ n : ℤ,
    ‖observable (QuotientGroup.mk (s := M.lattice) (orbit n))‖ ≤ lipBound
  /-- Homogeneous coset-Lipschitz bound $\|\Phi(x) - \Phi(y)\| \le L \cdot d_{G/\Gamma}(x, y)$. -/
  dist_obs_le : ∀ x y : G ⧸ M.lattice,
    dist (observable x) (observable y) ≤ lipBound * QuotientGroup.cosetDist M.lattice x y

/-- Pointwise evaluation $n \mapsto \Phi(g(n)\Gamma)$ of a `PolynomialNilsequence`. -/
@[expose]
def PolynomialNilsequence.eval {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] {k : ℕ} {M : FilteredNilmanifold G k}
    (P : PolynomialNilsequence G k M) (n : ℤ) : ℂ :=
  P.observable (QuotientGroup.mk (s := M.lattice) (P.orbit n))

@[simp]
theorem PolynomialNilsequence.eval_apply {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] {k : ℕ} {M : FilteredNilmanifold G k}
    (P : PolynomialNilsequence G k M) (n : ℤ) :
    P.eval n = P.observable (QuotientGroup.mk (s := M.lattice) (P.orbit n)) := rfl

/-- Uniform $L^\infty$ bound $\|P(n)\| \le L$ along a `PolynomialNilsequence`. -/
theorem PolynomialNilsequence.norm_eval_le {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] {k : ℕ} {M : FilteredNilmanifold G k}
    (P : PolynomialNilsequence G k M) (n : ℤ) :
    ‖P.eval n‖ ≤ P.lipBound :=
  P.norm_obs_le _

/-- Every `PolynomialNilsequence` observable satisfies `QuotientGroup.IsCosetLipschitz`. -/
theorem PolynomialNilsequence.isCosetLipschitz {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] {k : ℕ} {M : FilteredNilmanifold G k}
    (P : PolynomialNilsequence G k M) :
    QuotientGroup.IsCosetLipschitz M.lattice P.observable :=
  (QuotientGroup.isCosetLipschitz_iff M.lattice P.observable).mpr
    ⟨⟨P.lipBound, P.lipBound_nonneg, P.norm_obs_le⟩,
      ⟨P.lipBound, P.lipBound_nonneg, P.dist_obs_le⟩⟩

/-- First-order additive difference $(\Delta_h^{\mathrm{add}} \varphi)(n) = \varphi(n + h) -
\varphi(n)$. -/
@[expose] def addDiff1 {R M : Type*} [Add R] [AddCommGroup M] (h : R) (φ : R → M) (n : R) : M :=
  φ (n + h) - φ n

/-- Second-order additive difference $\Delta_{h_2}^{\mathrm{add}} \Delta_{h_1}^{\mathrm{add}}
\varphi$. -/
@[expose] def addDiff2 {R M : Type*} [Add R] [AddCommGroup M] (h₁ h₂ : R) (φ : R → M) (n : R) : M :=
  addDiff1 h₂ (addDiff1 h₁ φ) n

/-- Third-order additive difference $\Delta_{h_3}^{\mathrm{add}} \Delta_{h_2}^{\mathrm{add}}
\Delta_{h_1}^{\mathrm{add}} \varphi$. -/
@[expose] def addDiff3 {R M : Type*} [Add R] [AddCommGroup M] (h₁ h₂ h₃ : R) (φ : R → M)
    (n : R) : M :=
  addDiff1 h₃ (addDiff2 h₁ h₂ φ) n

/-- First additive difference of $\alpha x^2$ equals $2\alpha h n + \alpha h^2$. -/
theorem addDiff1_quadratic {R : Type*} [CommRing R] (α h n : R) :
    addDiff1 h (fun x : R ↦ α * x ^ 2) n = 2 * α * h * n + α * h ^ 2 := by
  dsimp [addDiff1]
  ring

/-- Second additive difference of $\alpha x^2$ is the constant $2\alpha h_1 h_2$. -/
theorem addDiff2_quadratic {R : Type*} [CommRing R] (α h₁ h₂ n : R) :
    addDiff2 h₁ h₂ (fun x : R ↦ α * x ^ 2) n = 2 * α * h₁ * h₂ := by
  dsimp [addDiff2, addDiff1]
  ring

/-- **Identical Vanishing of Third Additive Differences of Quadratic Polynomials**:
$\Delta_{h_3}^{\mathrm{add}} \Delta_{h_2}^{\mathrm{add}} \Delta_{h_1}^{\mathrm{add}} (\alpha x^2) =
0$ over any commutative ring $R$. -/
@[simp]
theorem addDiff3_quadratic_eq_zero {R : Type*} [CommRing R] (α h₁ h₂ h₃ n : R) :
    addDiff3 h₁ h₂ h₃ (fun x : R ↦ α * x ^ 2) n = 0 := by
  dsimp [addDiff3, addDiff2, addDiff1]
  ring

/-- Multiplicative derivative of a character-composed phase $\psi \circ \varphi$ on a finite
abelian group equals $\psi$ evaluated at `addDiff1 h φ`. -/
theorem mulDeriv_addChar_comp {R : Type*} [AddCommGroup R] [Finite R] (ψ : AddChar R ℂ)
    (φ : R → R) (h x : R) :
    AddCommGroup.mulDeriv h (fun y ↦ ψ (φ y)) x = ψ (addDiff1 h φ x) := by
  rw [AddCommGroup.mulDeriv_apply, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
    ← AddChar.map_add_eq_mul, addDiff1, sub_eq_add_neg]

/-- Pure quadratic character phase $q_{\psi, \alpha}(x) = \psi(\alpha x^2)$ over a commutative
ring $R$. -/
@[expose] def ringQuadPhase {R : Type*} [CommRing R] (ψ : AddChar R ℂ) (α : R) (x : R) : ℂ :=
  ψ (α * x ^ 2)

@[simp]
theorem ringQuadPhase_apply {R : Type*} [CommRing R] (ψ : AddChar R ℂ) (α x : R) :
    ringQuadPhase ψ α x = ψ (α * x ^ 2) := rfl

theorem norm_ringQuadPhase {R : Type*} [CommRing R] [Finite R] (ψ : AddChar R ℂ) (α x : R) :
    ‖ringQuadPhase ψ α x‖ = 1 :=
  AddChar.norm_apply ψ (α * x ^ 2)

/-- **Pointwise Unit $U^3$ Cube Derivative of Quadratic Phases**: for every finite commutative
ring $R$, additive character $\psi : R \to \mathbb{C}$, coefficient $\alpha \in R$, and step triple
$h \in R^3$, the third multiplicative derivative of `ringQuadPhase ψ α` is identically $1$. -/
@[simp]
theorem iterMulDeriv_three_ringQuadPhase_eq_one {R : Type*} [CommRing R] [Finite R]
    (ψ : AddChar R ℂ) (α : R) (h : Fin 3 → R) (x : R) :
    AddCommGroup.iterMulDeriv h (ringQuadPhase ψ α) x = 1 := by
  let φ : R → R := fun y ↦ α * y ^ 2
  have h1 : AddCommGroup.iterMulDeriv (Fin.init (Fin.init h)) (ringQuadPhase ψ α) =
      fun y ↦ ψ (addDiff1 (h 0) φ y) := by
    rw [AddCommGroup.iterMulDeriv_succ, AddCommGroup.iterMulDeriv_zero]
    ext y
    simpa [Fin.init, ringQuadPhase_apply, φ] using mulDeriv_addChar_comp ψ φ (h 0) y
  have h2 : AddCommGroup.iterMulDeriv (Fin.init h) (ringQuadPhase ψ α) =
      fun y ↦ ψ (addDiff2 (h 0) (h 1) φ y) := by
    rw [AddCommGroup.iterMulDeriv_succ, h1]
    ext y
    simpa [Fin.init, addDiff2] using mulDeriv_addChar_comp ψ (addDiff1 (h 0) φ) (h 1) y
  rw [AddCommGroup.iterMulDeriv_succ, h2, show Fin.last 2 = (2 : Fin 3) by rfl,
    mulDeriv_addChar_comp]
  change ψ (addDiff3 (h 0) (h 1) (h 2) φ x) = 1
  rw [addDiff3_quadratic_eq_zero, AddChar.map_zero_eq_one]

/-- **Unit $U^3$ Uniformity Norm of Quadratic Phases on Finite Commutative Rings** (including
`ZMod N` for all $N \ge 1$). -/
@[simp]
theorem gowersNorm_three_ringQuadPhase_eq_one {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (α : R) :
    AddCommGroup.gowersNorm 3 (ringQuadPhase ψ α) = 1 := by
  have hexp := AddCommGroup.expect_iterMulDeriv_eq_parityConj_gowersBoxDiag (d := 3)
    (ringQuadPhase ψ α)
  simp_rw [iterMulDeriv_three_ringQuadPhase_eq_one,
    Finset.expect_const Finset.univ_nonempty (1 : ℂ)] at hexp
  have hdiag : AddCommGroup.gowersBoxDiag 3 (ringQuadPhase ψ α) = 1 := by
    have hp := congrArg (AddCommGroup.parityConj 3) hexp.symm
    rwa [AddCommGroup.parityConj_involutive, AddCommGroup.parityConj_one_right] at hp
  rw [AddCommGroup.gowersNorm_def, hdiag, Complex.one_re, Real.one_rpow]

/-- Agreement of `ringQuadPhase ZMod.stdAddChar 1` with `ZMod.quadGaussPhase N`, yielding unit
$U^3$ norm alongside $N^{-1/4}$ $U^2$ decay for odd $N \ge 3$. -/
theorem zmod_ringQuadPhase_u2_u3_separation {N : ℕ} [NeZero N] (hN_odd : Odd N) (hN : 3 ≤ N) :
    ringQuadPhase ZMod.stdAddChar (1 : ZMod N) = ZMod.quadGaussPhase N ∧
    AddCommGroup.gowersNorm 3 (ringQuadPhase ZMod.stdAddChar (1 : ZMod N)) = 1 ∧
    AddCommGroup.gowersNorm 2 (ringQuadPhase ZMod.stdAddChar (1 : ZMod N)) =
      (N : ℝ) ^ (-(1 : ℝ) / 4) ∧
    AddCommGroup.gowersNorm 2 (ringQuadPhase ZMod.stdAddChar (1 : ZMod N)) <
      AddCommGroup.gowersNorm 3 (ringQuadPhase ZMod.stdAddChar (1 : ZMod N)) := by
  have heq : ringQuadPhase ZMod.stdAddChar (1 : ZMod N) = ZMod.quadGaussPhase N := by
    ext x
    rw [ringQuadPhase_apply, ZMod.quadGaussPhase_apply, one_mul, sq]
  refine ⟨heq, gowersNorm_three_ringQuadPhase_eq_one _ _, ?_, ?_⟩
  · rw [heq, ZMod.gowersNorm_two_quadGaussPhase hN_odd]
  · rw [heq]
    exact ZMod.gowersNorm_two_lt_gowersNorm_three_quadGaussPhase hN_odd hN

lemma det_upperUnitriangular_fin3 (a b c : ℝ) :
    (!![1, a, b; 0, 1, c; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
  have htri : Matrix.BlockTriangular
      (!![1, a, b; 0, 1, c; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) id := by
    intro i j hij
    change j < i at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_three]
  simp

private lemma mul_upperUnitriangular_fin3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    (!![1, a₁, b₁; 0, 1, c₁; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![1, a₂, b₂; 0, 1, c₂; 0, 0, 1] =
      !![1, a₂ + a₁, b₂ + a₁ * c₂ + b₁; 0, 1, c₂ + c₁; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Explicit $3 \times 3$ upper-unitriangular Heisenberg polynomial generator
$g(\alpha) = \begin{pmatrix} 1 & 2\alpha & \alpha \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix} \in
\mathrm{SL}_3(\mathbb{R})$. -/
@[expose] def heisenbergOrbitMatrix (α : ℝ) : SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 2 * α, α; 0, 1, 1; 0, 0, 1], det_upperUnitriangular_fin3 (2 * α) α 1⟩

theorem det_heisenbergOrbitMatrix (α : ℝ) :
    ((heisenbergOrbitMatrix α : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).det =
      1 :=
  (heisenbergOrbitMatrix α).2

/-- **Exact Quadratic Polynomial Entry Law for $3 \times 3$ Heisenberg Powers**: for all
$\alpha \in \mathbb{R}$ and $n \in \mathbb{Z}$,
$g(\alpha)^n = \begin{pmatrix} 1 & 2\alpha n & \alpha n^2 \\ 0 & 1 & n \\ 0 & 0 & 1 \end{pmatrix}$,
so the $(0, 2)$ corner traces the exact quadratic sequence $\alpha n^2$. -/
theorem coe_heisenbergOrbitMatrix_zpow (α : ℝ) (n : ℤ) :
    ((heisenbergOrbitMatrix α ^ n : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 2 * α * (n : ℝ), α * (n : ℝ) ^ 2; 0, 1, (n : ℝ); 0, 0, 1] := by
  induction n using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [_root_.zpow_add_one, SpecialLinearGroup.coe_mul, ih]
    change (!![1, 2 * α * (k : ℝ), α * (k : ℝ) ^ 2; 0, 1, (k : ℝ); 0, 0, 1] :
        Matrix (Fin 3) (Fin 3) ℝ) * !![1, 2 * α, α; 0, 1, 1; 0, 0, 1] = _
    rw [mul_upperUnitriangular_fin3]
    push_cast
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  | pred k ih =>
    let invG : SpecialLinearGroup (Fin 3) ℝ :=
      ⟨!![1, -2 * α, α; 0, 1, -1; 0, 0, 1], det_upperUnitriangular_fin3 (-2 * α) α (-1)⟩
    have hmul : invG * heisenbergOrbitMatrix α = 1 := by
      apply Subtype.ext
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one]
      change (!![1, -2 * α, α; 0, 1, -1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *
        !![1, 2 * α, α; 0, 1, 1; 0, 0, 1] = 1
      rw [mul_upperUnitriangular_fin3]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    have hinv : ((heisenbergOrbitMatrix α)⁻¹ : SpecialLinearGroup (Fin 3) ℝ).1 =
        !![1, -2 * α, α; 0, 1, -1; 0, 0, 1] := by
      rw [inv_eq_of_mul_eq_one_left hmul]
    rw [_root_.zpow_sub_one, SpecialLinearGroup.coe_mul, ih, hinv]
    rw [mul_upperUnitriangular_fin3]
    push_cast
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Upper-left root subgroup element $I_3 + x E_{0,1} \in \mathrm{SL}_3(\mathbb{R})$. -/
@[expose] def heisUpperLeft (x : ℝ) : SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, x, 0; 0, 1, 0; 0, 0, 1], det_upperUnitriangular_fin3 x 0 0⟩

/-- Lower-right root subgroup element $I_3 + y E_{1,2} \in \mathrm{SL}_3(\mathbb{R})$. -/
@[expose] def heisLowerRight (y : ℝ) : SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, 1, y; 0, 0, 1], det_upperUnitriangular_fin3 0 0 y⟩

/-- Central corner element $I_3 + z E_{0,2} \in \mathrm{SL}_3(\mathbb{R})$. -/
@[expose] def heisCentralCorner (z : ℝ) : SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, z; 0, 1, 0; 0, 0, 1], det_upperUnitriangular_fin3 0 z 0⟩

/-- **Heisenberg $2$-Step Central Commutator Law in $\mathrm{SL}_3(\mathbb{R})$**: the group
commutator $[I_3 + x E_{0,1}, I_3 + y E_{1,2}]$ equals the central corner element
$I_3 + x y E_{0,2}$, which commutes with both root generators. -/
theorem heis_group_commutator_eq_corner (x y z : ℝ) :
    heisUpperLeft x * heisLowerRight y * (heisUpperLeft x)⁻¹ * (heisLowerRight y)⁻¹ =
      heisCentralCorner (x * y) ∧
    heisCentralCorner z * heisUpperLeft x = heisUpperLeft x * heisCentralCorner z ∧
    heisCentralCorner z * heisLowerRight y = heisLowerRight y * heisCentralCorner z := by
  have hinvL : (heisUpperLeft x)⁻¹ = heisUpperLeft (-x) := by
    apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one]
    change !![1, -x, 0; 0, 1, 0; 0, 0, 1] * !![1, x, 0; 0, 1, 0; 0, 0, 1] = _
    rw [mul_upperUnitriangular_fin3]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinvR : (heisLowerRight y)⁻¹ = heisLowerRight (-y) := by
    apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one]
    change !![1, 0, 0; 0, 1, -y; 0, 0, 1] * !![1, 0, 0; 0, 1, y; 0, 0, 1] = _
    rw [mul_upperUnitriangular_fin3]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [hinvL, hinvR, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_mul]
    change !![1, x, 0; 0, 1, 0; 0, 0, 1] * !![1, 0, 0; 0, 1, y; 0, 0, 1] *
      !![1, -x, 0; 0, 1, 0; 0, 0, 1] * !![1, 0, 0; 0, 1, -y; 0, 0, 1] =
      !![1, 0, x * y; 0, 1, 0; 0, 0, 1]
    rw [mul_upperUnitriangular_fin3, mul_upperUnitriangular_fin3, mul_upperUnitriangular_fin3]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  · apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    change !![1, 0, z; 0, 1, 0; 0, 0, 1] * !![1, x, 0; 0, 1, 0; 0, 0, 1] =
      !![1, x, 0; 0, 1, 0; 0, 0, 1] * !![1, 0, z; 0, 1, 0; 0, 0, 1]
    rw [mul_upperUnitriangular_fin3, mul_upperUnitriangular_fin3]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  · apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    change !![1, 0, z; 0, 1, 0; 0, 0, 1] * !![1, 0, 0; 0, 1, y; 0, 0, 1] =
      !![1, 0, 0; 0, 1, y; 0, 0, 1] * !![1, 0, z; 0, 1, 0; 0, 0, 1]
    rw [mul_upperUnitriangular_fin3, mul_upperUnitriangular_fin3]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

end NilsequencesAndHeisenbergWitness

/-! ### 3. Host–Kra–Ziegler & Green–Tao–Ziegler Pillars, Corollaries, and Non-Vacuity Witnesses -/

section MegatheoremAndCorollaries

/-- A sub-$\sigma$-algebra $m \le m_0$ of a measurable system $(X, \mu, T)$ is measurably
isomorphic modulo $\mu$-null sets to $(Z, \nu, S)$ if there exist a full-measure
$T$-forward-invariant measurable set $X_0 \subseteq X$ and an $m$-measurable map $\Phi : X \to Z$
pushing $\mu$ forward to $\nu$, equivariant on $X_0$, and capturing every $m$-measurable set
modulo $\mu$-null sets as a Borel preimage $\Phi^{-1}(B)$. -/
@[expose] def IsFactorIsoModNull {X Z : Type*} (m : MeasurableSpace X) [m₀ : MeasurableSpace X]
    [MeasurableSpace Z] (μ : Measure X) (T : X → X) (ν : Measure Z) (S : Z → Z) : Prop :=
  ∃ (X₀ : Set X) (Φ : X → Z),
    MeasurableSet X₀ ∧ μ X₀ᶜ = 0 ∧ (∀ x ∈ X₀, T x ∈ X₀) ∧
    Measurable[m] Φ ∧ Measure.map Φ μ = ν ∧ (∀ x ∈ X₀, Φ (T x) = S (Φ x)) ∧
    (∀ A, MeasurableSet[m] A → ∃ B, MeasurableSet B ∧ A =ᵐ[μ] Φ ⁻¹' B)

lemma isFactorIsoModNull_iff {X Z : Type*} (m : MeasurableSpace X) [m₀ : MeasurableSpace X]
    [MeasurableSpace Z] (μ : Measure X) (T : X → X) (ν : Measure Z) (S : Z → Z) :
    IsFactorIsoModNull m μ T ν S ↔
      (∃ (X₀ : Set X) (Φ : X → Z),
        MeasurableSet X₀ ∧ μ X₀ᶜ = 0 ∧ (∀ x ∈ X₀, T x ∈ X₀) ∧
        Measurable[m] Φ ∧ Measure.map Φ μ = ν ∧ (∀ x ∈ X₀, Φ (T x) = S (Φ x)) ∧
        (∀ A, MeasurableSet[m] A → ∃ B, MeasurableSet B ∧ A =ᵐ[μ] Φ ⁻¹' B)) := Iff.rfl

/-- Positive standard-axiom witness for `IsFactorIsoModNull`: on
$(\mathbb{Z}/2\mathbb{Z}, \mu_{\mathrm{unif}}, x \mapsto x + 1)$, each factor $\mathcal{Z}_s$
($s \ge 1$) is measurably isomorphic modulo null sets to an ergodic $s$-step pronilsystem. -/
theorem exists_isFactorIsoModNull_zmodTwo {s : ℕ} (hs : 1 ≤ s) :
    let T₂ : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
    let μ₂ : Measure (ZMod 2) := ZMod.uniformMeasure 2
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z)
      (ν : Measure Z) (S : Z → Z),
      MeasureTheory.IsPronilsystem s ν S ∧ Ergodic S ν ∧
      IsFactorIsoModNull (MeasureTheory.hostKraFactorSubSigmaAlgebra μ₂ T₂ s) μ₂ T₂ ν S := by
  let T₂ : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  let μ₂ : Measure (ZMod 2) := ZMod.uniformMeasure 2
  have herg : Ergodic (T₂ : ZMod 2 → ZMod 2) μ₂ := by
    simpa [T₂, μ₂] using ZMod.ergodic_add_one 2
  obtain ⟨Z, tZ, mZ, ν, S, hpro, hergS, X₀, Φ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    MeasureTheory.host_kra_ziegler_structure_zmodTwo.2.2 herg s hs
  exact ⟨Z, tZ, mZ, ν, S, hpro, hergS, X₀, Φ, h1, h2, h3, h4, h5, h6, h7⟩

/-- **Host–Kra–Ziegler Characteristic Pronilfactor Theorem & Green–Tao–Ziegler $U^{s+1}[N]$
Inverse Theorem** (Host and Kra 2005, *Nonconventional ergodic averages and nilmanifolds*, Ann. of
Math. (2) 161 (2005), no. 1, 397–488, Theorems 10.1 and 12.1; Ziegler 2007, *Universal
characteristic factors and Furstenberg averages*, J. Amer. Math. Soc. 20 (2007), no. 1, 53–97,
Theorem 1.7; Green, Tao, and Ziegler 2012, *An inverse theorem for the Gowers $U^{s+1}[N]$-norm*,
Ann. of Math. (2) 176 (2012), no. 2, 1231–1372, Theorem 1.3).

1. **Dynamical Host–Kra–Ziegler structure**: for every standard Borel probability-preserving
   bimeasurable bijection $(X, \mu, T)$,
   (a) for all $k \ge 1$, $\|\cdot\|_{U^k(X, \mu, T)}$ vanishes on $f \in L^\infty(\mu)$ iff
       $\mathbb{E}_\mu[f \mid \mathcal{Z}_{k-1}(X)] = 0$ $\mu$-a.e.;
   (b) for all $k \ge 1$, the $k$-term progression ergodic averages are controlled in $L^2(\mu)$
       by $C \|\cdot\|_{U^k(X, \mu, T)}$; and
   (c) when $T$ is ergodic and $s \ge 1$, $\mathcal{Z}_s(X)$ is measurably isomorphic modulo
       $\mu$-null sets to an ergodic $s$-step inverse-limit pronilsystem $(Z, \nu, S)$.
2. **Combinatorial Green–Tao–Ziegler $U^{s+1}[N]$ inverse theorem**: for every step $s \ge 1$ and
   $\delta > 0$, there exist a finite family of $s$-step `FilteredNilmanifold`s (each on a
   connected, simply connected finite-dimensional real Lie group with right-invariant metric and
   closed, connected, rational filtration subgroups) indexed by `Fin K` and $c > 0$ such that
   every $1$-bounded sequence $f : \mathbb{N} \to \mathbb{C}$ on $[1, N]$ ($N \ge 1$) with
   $\|f\|_{U^{s+1}[N]} \ge \delta$ correlates by at least $c$ with a `PolynomialNilsequence` of
   `lipBound ≤ 1` on one of those nilmanifolds. -/
megatheorem hostKra_nilfactor_and_gtz_inverse.{u} :
    (∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X),
      MeasurePreserving T μ μ →
      (∀ (k : ℕ), 1 ≤ k → ∀ (f : X → ℂ), MemLp f ⊤ μ →
        (MeasureTheory.hostKraCubicSeminorm μ T k f = 0 ↔
          μ[f | MeasureTheory.hostKraFactorSubSigmaAlgebra μ T (k - 1)] =ᵐ[μ] 0)) ∧
      (∀ (k : ℕ), 1 ≤ k → ∃ C : ℝ, 0 < C ∧
        ∀ (f : Fin k → X → ℂ), (∀ j, MemLp (f j) ⊤ μ) → ∀ r : Fin k,
          Filter.limsup (fun N : ℕ ↦
            eLpNorm (MeasureTheory.multipleErgodicAverage T
              (MeasureTheory.progressionExponents k) f N) 2 μ) Filter.atTop ≤
            ENNReal.ofReal (C * MeasureTheory.hostKraCubicSeminorm μ T k (f r)) *
              ∏ j ∈ Finset.univ.erase r, eLpNorm (f j) ⊤ μ) ∧
      (Ergodic T μ → ∀ (s : ℕ), 1 ≤ s →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z)
          (ν : Measure Z) (S : Z → Z),
          MeasureTheory.IsPronilsystem s ν S ∧ Ergodic S ν ∧
          ∃ (X₀ : Set X) (Φ : X → Z),
            MeasurableSet X₀ ∧ μ X₀ᶜ = 0 ∧ (∀ x ∈ X₀, T x ∈ X₀) ∧
            Measurable[MeasureTheory.hostKraFactorSubSigmaAlgebra μ T s] Φ ∧
            Measure.map Φ μ = ν ∧ (∀ x ∈ X₀, Φ (T x) = S (Φ x)) ∧
            (∀ A, MeasurableSet[MeasureTheory.hostKraFactorSubSigmaAlgebra μ T s] A →
              ∃ B, MeasurableSet B ∧ A =ᵐ[μ] Φ ⁻¹' B))) ∧
    (∀ (s : ℕ), 1 ≤ s → ∀ (δ : ℝ), 0 < δ →
      ∃ (K : ℕ) (c : ℝ) (G : Fin K → Type)
        (_ : ∀ m, Group (G m)) (_ : ∀ m, MetricSpace (G m))
        (_ : ∀ m, IsTopologicalGroup (G m)) (_ : ∀ m, ConnectedSpace (G m))
        (M : ∀ m, FilteredNilmanifold (G m) s),
        0 < c ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ (f : ℕ → ℂ),
          (∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) →
          δ ≤ AddCommGroup.intervalGowersNorm (s + 1) N f →
          ∃ (m : Fin K) (P : PolynomialNilsequence (G m) s (M m)),
            P.lipBound ≤ 1 ∧
            c ≤ ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
              f n * starRingEnd ℂ
                (P.observable (QuotientGroup.mk (s := (M m).lattice) (P.orbit n)))‖)

/-- Full kernel characterization $\|f\|_{U^k(X, \mu, T)} = 0 \iff
\mathbb{E}_\mu[f \mid \mathcal{Z}_{k-1}(X)] = 0$ $\mu$-a.e. extracted from
`hostKra_nilfactor_and_gtz_inverse`. -/
@[megatheorem_corollary]
theorem hostKra_cubicSeminorm_eq_zero_iff.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    MeasureTheory.hostKraCubicSeminorm μ T k f = 0 ↔
      μ[f | MeasureTheory.hostKraFactorSubSigmaAlgebra μ T (k - 1)] =ᵐ[μ] 0 :=
  (hostKra_nilfactor_and_gtz_inverse.{u}.1 X μ T hT).1 k hk f hf

private def telescopeFactor {X : Type*} {k : ℕ} (P Q : Fin k → X → ℂ) (r j : Fin k) : X → ℂ :=
  if j < r then Q j else if j = r then P j - Q j else P j

private lemma prod_sub_prod_eq_sum_telescopeFactor :
    ∀ {X : Type*} {k : ℕ} (P Q : Fin k → X → ℂ) (u : Fin k → X),
      (∏ j : Fin k, P j (u j)) - (∏ j : Fin k, Q j (u j)) =
        ∑ r : Fin k, ∏ j : Fin k, telescopeFactor P Q r j (u j)
  | _, 0, _, _, _ => by simp
  | _, k + 1, P, Q, u => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hcast (r : Fin k) : (∏ j : Fin (k + 1), telescopeFactor P Q r.castSucc j (u j)) =
        (∏ j : Fin k, telescopeFactor (fun i ↦ P i.castSucc) (fun i ↦ Q i.castSucc) r j
          (u j.castSucc)) * P (Fin.last k) (u (Fin.last k)) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · exact Finset.prod_congr rfl fun j _ ↦ by
          simp [telescopeFactor, Fin.castSucc_lt_castSucc_iff, Fin.ext_iff]
      · have hlt : ¬ Fin.last k < r.castSucc := not_lt_of_gt (Fin.castSucc_lt_last r)
        have hne : Fin.last k ≠ r.castSucc := (Fin.castSucc_lt_last r).ne'
        simp [telescopeFactor, hlt, hne]
    have hlast : (∏ j : Fin (k + 1), telescopeFactor P Q (Fin.last k) j (u j)) =
        (∏ j : Fin k, Q j.castSucc (u j.castSucc)) *
          (P (Fin.last k) (u (Fin.last k)) - Q (Fin.last k) (u (Fin.last k))) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · exact Finset.prod_congr rfl fun j _ ↦ by
          simp [telescopeFactor, Fin.castSucc_lt_last j]
      · simp [telescopeFactor]
    simp_rw [hcast, hlast, ← Finset.sum_mul,
      ← prod_sub_prod_eq_sum_telescopeFactor (fun i ↦ P i.castSucc) (fun i ↦ Q i.castSucc)
        (fun i ↦ u i.castSucc)]
    ring

/-- **Host–Kra $L^2(\mu)$-Characteristicity**: for every standard Borel probability-preserving
invertible system $(X, \mu, T)$ and every $k \ge 1$, $\mathcal{Z}_{k-1}(X)$ is
$L^2(\mu)$-characteristic for $k$-term progression averages, proved via multilinearity telescoping
and `hostKraCubicSeminorm_eq_zero_of_condExp_eq_zero`. -/
@[megatheorem_corollary]
theorem hostKra_isCharacteristicFactorL2.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.IsCharacteristicFactorL2
      (MeasureTheory.hostKraFactorSubSigmaAlgebra μ T (k - 1)) μ T
      (MeasureTheory.progressionExponents k) := by
  have hm_le := MeasureTheory.hostKraFactorSubSigmaAlgebra_le μ T (k - 1)
  have _ : SigmaFinite (μ.trim hm_le) := (isFiniteMeasure_trim hm_le).toSigmaFinite
  refine ⟨hk, MeasureTheory.progressionExponents_ne_zero k,
    MeasureTheory.isFactorSubSigmaAlgebra_hostKraFactorSubSigmaAlgebra hT (k - 1), fun f hf ↦ ?_⟩
  obtain ⟨C, _, hctrl⟩ := (hostKra_nilfactor_and_gtz_inverse.{u}.1 X μ T hT).2.1 k hk
  let Q : Fin k → X → ℂ :=
    fun j ↦ μ[f j | MeasureTheory.hostKraFactorSubSigmaAlgebra μ T (k - 1)]
  have hQ_lp (j : Fin k) : MemLp (Q j) ⊤ μ := (hf j).condExp (by simp)
  have htel_lp (r j : Fin k) : MemLp (telescopeFactor f Q r j) ⊤ μ := by
    dsimp [telescopeFactor]
    split_ifs
    · exact hQ_lp j
    · exact (hf j).sub (hQ_lp j)
    · exact hf j
  have hr_tendsto (r : Fin k) :
      Tendsto (fun N : ℕ ↦ eLpNorm
        (MeasureTheory.multipleErgodicAverage T (MeasureTheory.progressionExponents k)
          (telescopeFactor f Q r) N) 2 μ) atTop (nhds 0) := by
    have hce_zero :
        μ[telescopeFactor f Q r r |
          MeasureTheory.hostKraFactorSubSigmaAlgebra μ T (k - 1)] =ᵐ[μ] 0 := by
      have hsame : telescopeFactor f Q r r =
          f r - μ[f r | MeasureTheory.hostKraFactorSubSigmaAlgebra μ T (k - 1)] := by
        simp [telescopeFactor, Q]
      rw [hsame]
      exact (condExp_sub ((hf r).integrable le_top) integrable_condExp _).trans <|
        (EventuallyEq.sub (EventuallyEq.refl _ _) (condExp_condExp_of_le le_rfl hm_le)).trans
          (Eventually.of_forall fun _ ↦ sub_self _)
    have hsem0 : MeasureTheory.hostKraCubicSeminorm μ T k (telescopeFactor f Q r r) = 0 :=
      MeasureTheory.hostKraCubicSeminorm_eq_zero_of_condExp_eq_zero hk (htel_lp r r) hce_zero
    have hlim_le := hctrl (telescopeFactor f Q r) (htel_lp r) r
    rw [hsem0, mul_zero, ENNReal.ofReal_zero, zero_mul] at hlim_le
    exact ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
      have hlt : Filter.limsup (fun N : ℕ ↦ eLpNorm
          (MeasureTheory.multipleErgodicAverage T (MeasureTheory.progressionExponents k)
            (telescopeFactor f Q r) N) 2 μ) atTop < ε := lt_of_le_of_lt hlim_le hε
      exact (Filter.eventually_lt_of_limsup_lt hlt
        ⟨⊤, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ le_top)⟩).mono
        fun _ h ↦ h.le
  have hsum_tendsto : Tendsto (fun N : ℕ ↦ ∑ r : Fin k, eLpNorm
      (MeasureTheory.multipleErgodicAverage T (MeasureTheory.progressionExponents k)
        (telescopeFactor f Q r) N) 2 μ) atTop (nhds 0) := by
    suffices hall : ∀ S : Finset (Fin k), Tendsto (fun N : ℕ ↦ ∑ r ∈ S, eLpNorm
        (MeasureTheory.multipleErgodicAverage T (MeasureTheory.progressionExponents k)
          (telescopeFactor f Q r) N) 2 μ) atTop (nhds 0) from hall Finset.univ
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S has ih =>
      simp_rw [Finset.sum_insert has]
      simpa using (hr_tendsto a).add ih
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
    (fun _ ↦ zero_le) (fun N ↦ ?_)
  by_cases hN : N = 0
  · subst hN; simp
  · have hpt : (fun x ↦ MeasureTheory.multipleErgodicAverage T
          (MeasureTheory.progressionExponents k) f N x -
        MeasureTheory.multipleErgodicAverage T
          (MeasureTheory.progressionExponents k) Q N x) =
        ∑ r : Fin k, MeasureTheory.multipleErgodicAverage T
          (MeasureTheory.progressionExponents k) (telescopeFactor f Q r) N := by
      ext x
      simp only [MeasureTheory.multipleErgodicAverage_of_ne_zero _ _ _ hN, Finset.sum_apply,
        ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      exact (Finset.sum_congr (s₁ := Finset.range N) rfl fun (n : ℕ) _ ↦
        prod_sub_prod_eq_sum_telescopeFactor f Q
          (fun j ↦ (T.toEquiv ^ (MeasureTheory.progressionExponents k j * (n : ℤ))) x)).trans
        Finset.sum_comm
    rw [hpt]
    exact eLpNorm_sum_le one_le_two

/-- **Host–Kra–Ziegler $L^2(\mu)$-Characteristicity and Pronilsystem Factor Realization**: for
every standard Borel probability-preserving invertible system $(X, \mu, T)$ and every $k \ge 1$,
$\mathcal{Z}_{k-1}(X)$ is $L^2(\mu)$-characteristic for $k$-term progression averages, and when
$T$ is ergodic each $\mathcal{Z}_s(X)$ ($s \ge 1$) is isomorphic mod $\mu$-null sets to an ergodic
$s$-step pronilsystem. -/
@[megatheorem_corollary]
theorem hostKraZiegler_characteristic_pronilfactor.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) :
    (∀ k : ℕ, 1 ≤ k →
      MeasureTheory.IsCharacteristicFactorL2
        (MeasureTheory.hostKraFactorSubSigmaAlgebra μ T (k - 1)) μ T
        (MeasureTheory.progressionExponents k)) ∧
    (Ergodic T μ → ∀ s : ℕ, 1 ≤ s →
      ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z)
        (ν : Measure Z) (S : Z → Z),
        MeasureTheory.IsPronilsystem s ν S ∧ Ergodic S ν ∧
        ∃ (X₀ : Set X) (Φ : X → Z),
          MeasurableSet X₀ ∧ μ X₀ᶜ = 0 ∧ (∀ x ∈ X₀, T x ∈ X₀) ∧
          Measurable[MeasureTheory.hostKraFactorSubSigmaAlgebra μ T s] Φ ∧
          Measure.map Φ μ = ν ∧ (∀ x ∈ X₀, Φ (T x) = S (Φ x)) ∧
          (∀ A, MeasurableSet[MeasureTheory.hostKraFactorSubSigmaAlgebra μ T s] A →
            ∃ B, MeasurableSet B ∧ A =ᵐ[μ] Φ ⁻¹' B)) :=
  ⟨fun _ hk ↦ hostKra_isCharacteristicFactorL2.{u} μ T hT hk,
    (hostKra_nilfactor_and_gtz_inverse.{u}.1 X μ T hT).2.2⟩

/-- Standalone Green–Tao–Ziegler $U^{s+1}[N]$ polynomial-nilsequence inverse corollary. -/
@[megatheorem_corollary]
theorem greenTaoZiegler_nilsequence_inverse {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (c : ℝ) (G : Fin K → Type)
      (_ : ∀ m, Group (G m)) (_ : ∀ m, MetricSpace (G m))
      (_ : ∀ m, IsTopologicalGroup (G m)) (_ : ∀ m, ConnectedSpace (G m))
      (M : ∀ m, FilteredNilmanifold (G m) s),
      0 < c ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (f : ℕ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) →
        δ ≤ AddCommGroup.intervalGowersNorm (s + 1) N f →
        ∃ (m : Fin K) (P : PolynomialNilsequence (G m) s (M m)),
          P.lipBound ≤ 1 ∧
          c ≤ ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f n * starRingEnd ℂ (P.eval n)‖ :=
  hostKra_nilfactor_and_gtz_inverse.{0}.2 s hs δ hδ

/-- **Asymptotic $U^{s+1}[N]$ Vanishing from Per-Nilmanifold Nilsequence Orthogonality**: if a
$1$-bounded sequence $f : \mathbb{N} \to \mathbb{C}$ is asymptotically orthogonal uniformly over
`lipBound ≤ 1` polynomial nilsequences on each individual $s$-step `FilteredNilmanifold`, then
$\|f\|_{U^{s+1}[N]} \to 0$ as $N \to \infty$ (exploiting finiteness of the GTZ nilmanifold family
`Fin K`). -/
@[megatheorem_corollary]
theorem tendsto_intervalGowersNorm_zero_of_polynomialNilsequence_orthogonal
    {s : ℕ} (hs : 1 ≤ s) {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (horth : ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
      (M : FilteredNilmanifold G s) {c : ℝ}, 0 < c →
      ∀ᶠ N : ℕ in atTop, ∀ (P : PolynomialNilsequence G s M), P.lipBound ≤ 1 →
        ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f n * starRingEnd ℂ (P.eval n)‖ < c) :
    Tendsto (fun N : ℕ ↦ AddCommGroup.intervalGowersNorm (s + 1) N f) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, c, G, _, _, _, _, M, hc, hgtz⟩ :=
    greenTaoZiegler_nilsequence_inverse hs (half_pos hε)
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ (m : Fin K) (P : PolynomialNilsequence (G m) s (M m)),
      P.lipBound ≤ 1 →
      ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f n * starRingEnd ℂ (P.eval n)‖ < c :=
    (Filter.eventually_ge_atTop 1).and
      (Filter.eventually_all.mpr fun m ↦ horth (G m) (M m) hc)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN1, hsmall⟩ := hN₀ N hN
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (AddCommGroup.intervalGowersNorm_nonneg (s + 1) N f)]
  by_contra hnot
  have hge : ε / 2 ≤ AddCommGroup.intervalGowersNorm (s + 1) N f := by linarith
  obtain ⟨m, P, hPlip, hcorr⟩ := hgtz N hN1 f (fun n _ ↦ hf n) hge
  linarith [hsmall m P hPlip]

/-- **Standard-Axiom Concrete Non-Vacuity Witness**: instantiates under `[propext, Classical.choice,
Quot.sound]` (1) the full Host–Kra–Ziegler seminorm, progression-control, and ergodic pronilsystem
conclusions on $(\mathbb{Z}/2\mathbb{Z}, \mu_{\mathrm{unif}}, x \mapsto x + 1)$, (2) the step-$1$
Green–Tao–Ziegler inverse conclusion wrapped in genuine finite-dimensional simply-connected real Lie
`FilteredNilmanifold` and `PolynomialNilsequence` carriers on $\mathrm{Multiplicative}\,\mathbb{R}
/ \mathbb{Z}$ at $\delta = 1/2$, and (3) the `ZMod 3` quadratic-phase $U^2 < U^3$ separation
alongside the explicit quadratic corner of `heisenbergOrbitMatrix 1`. -/
theorem exists_hostKra_and_nilsequence_witness :
    (let T₂ : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
     let μ₂ : Measure (ZMod 2) := ZMod.uniformMeasure 2
     (∀ k : ℕ, 1 ≤ k → ∀ f : ZMod 2 → ℂ, MemLp f ⊤ μ₂ →
       (MeasureTheory.hostKraCubicSeminorm μ₂ T₂ k f = 0 ↔
         μ₂[f | MeasureTheory.hostKraFactorSubSigmaAlgebra μ₂ T₂ (k - 1)] =ᵐ[μ₂] 0)) ∧
     (Ergodic T₂ μ₂ → ∀ s : ℕ, 1 ≤ s →
       ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z)
         (ν : Measure Z) (S : Z → Z),
         MeasureTheory.IsPronilsystem s ν S ∧ Ergodic S ν)) ∧
    (∃ (K : ℕ) (c : ℝ) (G : Fin K → Type)
      (_ : ∀ m, Group (G m)) (_ : ∀ m, MetricSpace (G m))
      (_ : ∀ m, IsTopologicalGroup (G m)) (_ : ∀ m, ConnectedSpace (G m))
      (M : ∀ m, FilteredNilmanifold (G m) 1),
      0 < c ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (f : ℕ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) →
        (1 / 2 : ℝ) ≤ AddCommGroup.intervalGowersNorm (1 + 1) N f →
        ∃ (m : Fin K) (P : PolynomialNilsequence (G m) 1 (M m)),
          P.lipBound ≤ 1 ∧
          c ≤ ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f n * starRingEnd ℂ (P.eval n)‖) ∧
    (AddCommGroup.gowersNorm 2 (ringQuadPhase ZMod.stdAddChar (1 : ZMod 3)) <
       AddCommGroup.gowersNorm 3 (ringQuadPhase ZMod.stdAddChar (1 : ZMod 3)) ∧
     ∀ n : ℤ, ((heisenbergOrbitMatrix 1 ^ n : SpecialLinearGroup (Fin 3) ℝ).1 0 2) =
       (n : ℝ) ^ 2) := by
  have hz2 := MeasureTheory.host_kra_ziegler_structure_zmodTwo
  refine ⟨⟨fun k hk f hf ↦ (hz2.1 k hk).2.2.2 f hf, fun herg s hs ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨Z, tZ, mZ, ν, S, hpro, hergS, _⟩ := hz2.2.2 herg s hs
    exact ⟨Z, tZ, mZ, ν, S, hpro, hergS⟩
  · let _ : MetricSpace (Multiplicative ℝ) := QuotientGroup.realMulMetricSpace
    have _ : IsTopologicalGroup (Multiplicative ℝ) :=
      QuotientGroup.isTopologicalGroup_realMulMetricSpace
    have _ : ConnectedSpace (Multiplicative ℝ) :=
      QuotientGroup.connectedSpace_realMulMetricSpace
    let M₀ : FilteredNilmanifold (Multiplicative ℝ) 1 :=
      { lattice := QuotientGroup.circleIntSubgroup
        filtration := Group.lowerCentralFiltration (Multiplicative ℝ)
        isLieGroup := isFiniteDimRealLieGroup_multiplicative_real
        simplyConnected := simplyConnectedSpace_multiplicative_real
        isNilmanifoldLattice := QuotientGroup.isNilmanifoldLattice_circleIntSubgroup
        dist_mul_right := QuotientGroup.realMulMetricSpace_dist_rightInv
        isFiltration := Group.isFiltration_lowerCentralFiltration (Multiplicative ℝ)
        hasDegree := QuotientGroup.hasFiltrationDegree_lowerCentralFiltration_realMul
        isClosed_filtration := isClosed_filtration_of_degree_one
          (Group.isFiltration_lowerCentralFiltration _)
          QuotientGroup.hasFiltrationDegree_lowerCentralFiltration_realMul
        isConnected_filtration := isConnected_filtration_of_degree_one
          (Group.isFiltration_lowerCentralFiltration _)
          QuotientGroup.hasFiltrationDegree_lowerCentralFiltration_realMul
        isCocompact_filtration := isCocompact_filtration_of_degree_one
          QuotientGroup.isNilmanifoldLattice_circleIntSubgroup
          (Group.isFiltration_lowerCentralFiltration _)
          QuotientGroup.hasFiltrationDegree_lowerCentralFiltration_realMul }
    let c : ℝ := (1 / 2 : ℝ) ^ 2 / (2 * (1 + 2 * Real.pi))
    have hc : 0 < c := div_pos (by norm_num) (by linarith [Real.pi_pos])
    refine ⟨1, c, fun _ ↦ Multiplicative ℝ, fun _ ↦ inferInstance,
      fun _ ↦ QuotientGroup.realMulMetricSpace,
      fun _ ↦ QuotientGroup.isTopologicalGroup_realMulMetricSpace,
      fun _ ↦ QuotientGroup.connectedSpace_realMulMetricSpace,
      fun _ ↦ M₀, hc, fun N hN f hf hδ ↦ ?_⟩
    obtain ⟨r, _, hcorr⟩ := AddCommGroup.u2_interval_fourier_inverse hN hf (by norm_num) hδ
    let g : ℤ → Multiplicative ℝ := fun n ↦ Multiplicative.ofAdd ((r : ℝ) / (8 * N : ℝ)) ^ n * 1
    let P : PolynomialNilsequence (Multiplicative ℝ) 1 M₀ :=
      { orbit := g
        observable := QuotientGroup.circleExpObs
        lipBound := 1
        isPoly := Group.isPolySeq_zpow_mul (Group.isFiltration_lowerCentralFiltration _) _ _
        lipBound_nonneg := zero_le_one
        norm_obs_le := QuotientGroup.norm_circleExpObs_le_one
        norm_orbit_le := fun _ ↦ QuotientGroup.norm_circleExpObs_le_one _
        dist_obs_le := fun x y ↦ by
          simpa [one_mul] using QuotientGroup.dist_circleExpObs_le_cosetDist x y }
    refine ⟨0, P, le_rfl, ?_⟩
    have hterm (n : ℕ) : f n * starRingEnd ℂ (P.eval (n : ℤ)) =
        (1 + 2 * Real.pi : ℂ)⁻¹ *
          (f n * Complex.exp (-2 * Real.pi * Complex.I * ((r : ℝ) * (n : ℝ) / (8 * N : ℝ)))) := by
      dsimp only [P, PolynomialNilsequence.eval]
      rw [QuotientGroup.circleExpObs_mk, map_mul, map_inv₀,
        show starRingEnd ℂ (1 + 2 * Real.pi : ℂ) = (1 + 2 * Real.pi : ℂ) by
          rw [show (1 + 2 * Real.pi : ℂ) = ((1 + 2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.conj_ofReal],
        show Multiplicative.toAdd (g (n : ℤ)) = (r : ℝ) * (n : ℝ) / (8 * N : ℝ) by simp [g]; ring,
        ← Complex.exp_conj, mul_left_comm]
      congr 2
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hpi_norm : ‖(1 + 2 * Real.pi : ℂ)‖ = 1 + 2 * Real.pi := by
      rw [show (1 + 2 * Real.pi : ℂ) = ((1 + 2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by linarith [Real.pi_pos])]
    have hpi_inv_nn : 0 ≤ (1 + 2 * Real.pi)⁻¹ := inv_nonneg.mpr (by linarith [Real.pi_pos])
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.mul_sum, mul_left_comm, norm_mul,
      norm_inv, hpi_norm]
    exact (show c = (1 + 2 * Real.pi)⁻¹ * ((1 / 2 : ℝ) ^ 2 / 2) by
      dsimp [c]; rw [div_eq_mul_inv, mul_inv]; ring) ▸ mul_le_mul_of_nonneg_left hcorr hpi_inv_nn
  · refine ⟨(zmod_ringQuadPhase_u2_u3_separation (N := 3) (by decide) (le_refl 3)).2.2.2,
      fun n ↦ ?_⟩
    rw [coe_heisenbergOrbitMatrix_zpow]
    simp

end MegatheoremAndCorollaries

end Dynamics.HostKra
