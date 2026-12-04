module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.BrjunoMultiplier.FormalSchroeder
public import PaperLib.Dynamics.LocalHolomorphicDynamics.BrjunoMultiplier.Witnesses
public import PaperLib.Dynamics.LocalHolomorphicDynamics.SiegelDisk
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius

import TauCeti.Analysis.Analytic.Inverse

/-!
# Cremer's Periodic-Point Accumulation and Non-Linearizability Theorem

When a complex polynomial $P \in \mathbb{C}[X]$ of degree $d \ge 2$ is monic and fixes the origin
with a degree-$d$ Cremer multiplier $\mu = P'(0)$, small-divisor powers $\lVert \mu^q - 1 \rVert <
\varepsilon^{d^q - 1}$ force the $q$-th composition iterate $P^{[q]}$ to have nontrivial periodic
points accumulating at $0$. Because no local analytic rotation disk with an irrationally indifferent
multiplier can contain periodic points other than its center, the origin admits neither a local
analytic rotation disk nor a normalized Koenigs linearizer and lies in the Julia set
$\mathcal{J}(P)$. Moreover, although $P$ possesses unique normalized formal Schröder conjugacy and
linearizer power series in $\mathbb{C}\llbracket X \rrbracket$, both formal series have convergence
radius $0$ (in sharp contrast to both the Brjuno/Diophantine Siegel regime and the linear rotation
$z \mapsto \lambda_2 z$).

## Main declarations

- `Dynamics.IsCremerMultiplier.two_le`, `norm_eq_one`, `ne_zero`, `pow_ne_one`,
  `exists_pow_sub_one_lt`, `anti_degree`, `not_isCremerMultiplier_zero`,
  `not_isCremerMultiplier_one`: projection API, degree antitonicity, and low-degree guards.
- `Dynamics.IsCremerMultiplier.isIrrationallyIndifferentFixedPt_eval_zero`,
  `exists_isPeriodicPt_lt`, `not_exists_isLocalRotationDisk_eval_zero`,
  `not_exists_isKoenigsLinearizer_eval_zero`, `zero_mem_juliaSet_eval`:
  **Cremer's theorem** (periodic-point accumulation, non-linearizability, $0 \in \mathcal{J}(P)$).
- `Dynamics.IsCremerMultiplier.existsUnique_isFormalSchroederConj_coe`,
  `existsUnique_isFormalSchroederLin_coe`,
  `exists_isLocalRotationDisk_evalAt_of_isFormalSchroederConj`,
  `isKoenigsLinearizer_evalAt_of_isFormalSchroederLin`,
  `Dynamics.IsCremerMultiplier.radius_formalSchroederConj_eq_zero`,
  `Dynamics.IsCremerMultiplier.radius_formalSchroederLin_eq_zero`:
  unique formal Schröder conjugacy and linearizer series, analytic bridges, and **Cremer
  radius-$0$ divergence** for monic degree-$d$ Cremer polynomials.
- `Dynamics.isIrrationallyIndifferentFixedPt_cremerMultiplier_two_quadratic_zero`,
  `exists_isPeriodicPt_lt_cremerMultiplier_two_quadratic`,
  `not_exists_isLocalRotationDisk_cremerMultiplier_two_quadratic_zero`,
  `not_exists_isKoenigsLinearizer_cremerMultiplier_two_quadratic_zero`,
  `zero_mem_juliaSet_cremerMultiplier_two_quadratic`,
  `radius_formalSchroederConj_cremerMultiplier_two_quadratic_eq_zero`,
  `radius_formalSchroederLin_cremerMultiplier_two_quadratic_eq_zero`:
  quadratic Cremer specialization for $q_{\lambda_2}(z) = \lambda_2 z + z^2$ at $0$.
- `Dynamics.isIrrationallyIndifferentFixedPt_cremerMultiplier_two_mul_zero`,
  `isLocalRotationDisk_cremerMultiplier_two_mul_id_zero_one`,
  `isKoenigsLinearizer_cremerMultiplier_two_mul_id_zero`,
  `zero_mem_fatouSet_cremerMultiplier_two_mul`,
  `formalSchroederConj_cremerMultiplier_two_mul_eq_X`,
  `radius_formalSchroederConj_cremerMultiplier_two_mul_eq_top`,
  `formalSchroederLin_cremerMultiplier_two_mul_eq_X`,
  `radius_formalSchroederLin_cremerMultiplier_two_mul_eq_top`:
  linear contrast $z \mapsto \lambda_2 z$ showing $d \ge 2$ is essential for radius-$0$ divergence.
-/

@[expose] public section

open Filter Function Metric Polynomial Set
open scoped ENNReal NNReal PowerSeries Topology

namespace Dynamics

/-! ### Projection API and degree monotonicity for Cremer multipliers -/

section CremerMultiplierAPI

namespace IsCremerMultiplier

section Projections
variable {d : ℕ} {μ : ℂ}

/-- The degree parameter of a Cremer multiplier satisfies $2 \le d$. -/
theorem two_le (h : IsCremerMultiplier d μ) : 2 ≤ d :=
  (isCremerMultiplier_iff.mp h).1

/-- Every Cremer multiplier is unimodular ($\lVert \mu \rVert = 1$). -/
theorem norm_eq_one (h : IsCremerMultiplier d μ) : ‖μ‖ = 1 :=
  (isCremerMultiplier_iff.mp h).2.1

/-- Every Cremer multiplier is nonzero. -/
theorem ne_zero (h : IsCremerMultiplier d μ) : μ ≠ 0 :=
  norm_pos_iff.mp (by linarith [h.norm_eq_one])

/-- No positive integer power of a Cremer multiplier equals $1$. -/
theorem pow_ne_one (h : IsCremerMultiplier d μ) {q : ℕ} (hq : 1 ≤ q) : μ ^ q ≠ 1 :=
  (isCremerMultiplier_iff.mp h).2.2.1 q hq

/-- For every $\varepsilon > 0$, a degree-$d$ Cremer multiplier satisfies
$\lVert \mu^q - 1 \rVert < \varepsilon^{d^q - 1}$ for some $q \ge 1$. -/
theorem exists_pow_sub_one_lt (h : IsCremerMultiplier d μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 1 ≤ q ∧ ‖μ ^ q - 1‖ < ε ^ (d ^ q - 1) :=
  (isCremerMultiplier_iff.mp h).2.2.2 ε hε

end Projections

/-- **Degree antitonicity of Cremer multipliers**: if $\mu$ is a degree-$d'$ Cremer multiplier and
$2 \le d \le d'$, then $\mu$ is also a degree-$d$ Cremer multiplier. -/
theorem anti_degree {d d' : ℕ} {μ : ℂ} (h : IsCremerMultiplier d' μ)
    (hd : 2 ≤ d) (hdd' : d ≤ d') :
    IsCremerMultiplier d μ := by
  rw [isCremerMultiplier_iff]
  refine ⟨hd, h.norm_eq_one, fun q hq ↦ h.pow_ne_one hq, fun ε hε ↦ ?_⟩
  let η : ℝ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  have hη_le_one : η ≤ 1 := min_le_right ε 1
  have hη_le_ε : η ≤ ε := min_le_left ε 1
  obtain ⟨q, hq1, hq_lt⟩ := h.exists_pow_sub_one_lt hη_pos
  have hexp : d ^ q - 1 ≤ d' ^ q - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_left hdd' q) 1
  refine ⟨q, hq1, hq_lt.trans_le ?_⟩
  calc
    η ^ (d' ^ q - 1) ≤ η ^ (d ^ q - 1) := pow_le_pow_of_le_one hη_pos.le hη_le_one hexp
    _ ≤ ε ^ (d ^ q - 1) := pow_le_pow_left₀ hη_pos.le hη_le_ε (d ^ q - 1)

end IsCremerMultiplier

/-- Degree $0$ is excluded from `Dynamics.IsCremerMultiplier`. -/
theorem not_isCremerMultiplier_zero (μ : ℂ) : ¬ IsCremerMultiplier 0 μ := by
  simp [isCremerMultiplier_iff]

/-- Degree $1$ is excluded from `Dynamics.IsCremerMultiplier`. -/
theorem not_isCremerMultiplier_one (μ : ℂ) : ¬ IsCremerMultiplier 1 μ := by
  simp [isCremerMultiplier_iff]

end CremerMultiplierAPI

/-! ### Polynomial iterate factorization and root-product small-divisor estimates -/

section PolynomialIterateHelpers

private lemma monic_polyIterate {P : ℂ[X]} (hmon : P.Monic) (hd : 1 ≤ P.natDegree) (q : ℕ) :
    (P.polyIterate q).Monic := by
  induction q with
  | zero =>
    rw [polyIterate_zero]
    exact monic_X
  | succ q ih =>
    rw [polyIterate_succ, Monic.def, leadingCoeff_comp]
    · rw [hmon.leadingCoeff, ih.leadingCoeff, one_pow, one_mul]
    · rw [natDegree_polyIterate]
      exact (pow_pos (by omega : 0 < P.natDegree) q).ne'

private lemma eval_zero_polyIterate {P : ℂ[X]} (hP0 : P.eval 0 = 0) (q : ℕ) :
    (P.polyIterate q).eval 0 = 0 := by
  rw [eval_polyIterate]
  exact ((show IsFixedPt (fun w : ℂ ↦ P.eval w) 0 from hP0).iterate q).eq

private lemma eval_derivative_polyIterate_zero {P : ℂ[X]} (hP0 : P.eval 0 = 0) (q : ℕ) :
    (P.polyIterate q).derivative.eval 0 = (P.derivative.eval 0) ^ q := by
  have hfix : IsFixedPt (fun w : ℂ ↦ P.eval w) 0 := hP0
  rw [eval_derivative_polyIterate]
  have hconst : ∀ i ∈ Finset.range q,
      P.derivative.eval ((fun y : ℂ ↦ P.eval y)^[i] 0) = P.derivative.eval 0 := by
    intro i _
    rw [(hfix.iterate i).eq]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range]

private lemma exists_monic_cofactor_sub_X {Q : ℂ[X]} {D : ℕ}
    (hmon : Q.Monic) (hdeg : Q.natDegree = D) (hD : 2 ≤ D) (hQ0 : Q.eval 0 = 0) :
    ∃ R : ℂ[X], Q - X = X * R ∧ R.Monic ∧ R.natDegree = D - 1 ∧
      R.eval 0 = Q.derivative.eval 0 - 1 := by
  have hsub_eval : (Q - X).eval 0 = 0 := by simp [hQ0]
  have hdvd : (X : ℂ[X]) ∣ Q - X := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  obtain ⟨R, hR⟩ := hdvd
  have hlt : (X : ℂ[X]).degree < Q.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, degree_X, hdeg]
    exact_mod_cast (by omega : 1 < D)
  have hmon_sub : (Q - X).Monic := hmon.sub_of_left hlt
  have hmon_mul : (X * R).Monic := hR ▸ hmon_sub
  have hR_mon : R.Monic := monic_X.of_mul_monic_left hmon_mul
  have hdeg_sub : (Q - X).natDegree = D := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact hdeg
    · rw [natDegree_X, hdeg]; omega
  have hdeg_mul : (X * R).natDegree = 1 + R.natDegree := by
    rw [monic_X.natDegree_mul hR_mon, natDegree_X]
  have hR_deg : R.natDegree = D - 1 := by
    have : D = 1 + R.natDegree := by rw [← hdeg_sub, hR, hdeg_mul]
    omega
  have hderiv : (Q - X).derivative.eval 0 = (X * R).derivative.eval 0 :=
    congr_arg (fun S : ℂ[X] ↦ S.derivative.eval 0) hR
  have hR0 : R.eval 0 = Q.derivative.eval 0 - 1 := by
    simp only [derivative_sub, derivative_X, derivative_mul, one_mul, eval_sub, eval_one,
      eval_add, eval_mul, eval_X, zero_mul, add_zero] at hderiv
    exact hderiv.symm
  exact ⟨R, hR, hR_mon, hR_deg, hR0⟩

private lemma exists_root_norm_lt_of_monic {R : ℂ[X]} {N : ℕ} {ε : ℝ}
    (hmon : R.Monic) (hdeg : R.natDegree = N) (hR0 : R.eval 0 ≠ 0)
    (hε : 0 < ε) (hn : ‖R.eval 0‖ < ε ^ N) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < ε ∧ R.eval z = 0 := by
  have hsp : R.Splits := IsAlgClosed.splits R
  have hcard : R.roots.card = N := by rw [← hsp.natDegree_eq_card_roots, hdeg]
  have heval : R.eval 0 = (R.roots.map (fun r : ℂ ↦ (0 : ℂ) - r)).prod :=
    hsp.eval_eq_prod_roots_of_monic hmon 0
  have hprod_norm : (R.roots.map norm).prod = ‖R.eval 0‖ := by
    rw [heval, Multiset.norm_prod_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ ↦ by simp
  by_contra! hall
  have hle_root : ∀ r ∈ R.roots, ε ≤ ‖r‖ := by
    intro r hr
    have hr_root : R.eval r = 0 := isRoot_of_mem_roots hr
    have hr_ne : r ≠ 0 := fun hr0 ↦ hR0 (hr0 ▸ hr_root)
    by_contra hlt
    exact hall r hr_ne (lt_of_not_ge hlt) hr_root
  have hpow_le : ε ^ N ≤ (R.roots.map norm).prod := by
    have hrep : ε ^ N = (R.roots.map (Function.const ℂ ε)).prod := by
      rw [Multiset.map_const, Multiset.prod_replicate, hcard]
    rw [hrep]
    exact Multiset.prod_map_le_prod_map₀ (Function.const ℂ ε) norm (fun _ _ ↦ hε.le) hle_root
  linarith [hpow_le, hprod_norm]

end PolynomialIterateHelpers

/-! ### Cremer's periodic-point accumulation and non-linearizability theorem -/

section CremerTheorem

private lemma constantCoeff_coe_eq_zero_of_eval_zero {P : ℂ[X]} (hP0 : P.eval 0 = 0) :
    PowerSeries.constantCoeff (P : ℂ⟦X⟧) = 0 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, hP0]

private lemma deriv_eval_zero_eq_coeff_one (P : ℂ[X]) :
    deriv (fun w : ℂ ↦ P.eval w) 0 = PowerSeries.coeff 1 (P : ℂ⟦X⟧) := by
  rw [Polynomial.deriv, Polynomial.coeff_coe]
  simpa using (P.taylor_coeff_one 0).symm

private lemma coeff_one_coe_eq_of_derivative_eval_zero {P : ℂ[X]} {μ : ℂ}
    (hP'0 : P.derivative.eval 0 = μ) : PowerSeries.coeff 1 (P : ℂ⟦X⟧) = μ := by
  rw [← Polynomial.deriv, deriv_eval_zero_eq_coeff_one] at hP'0
  exact hP'0

namespace IsCremerMultiplier

/-- For any complex polynomial $P \in \mathbb{C}[X]$ fixing $0$ whose derivative $P'(0) = \mu$ is a
degree-$d$ Cremer multiplier, $0$ is an irrationally indifferent fixed point of $z \mapsto P(z)$. -/
theorem isIrrationallyIndifferentFixedPt_eval_zero {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) :
    IsIrrationallyIndifferentFixedPt (fun z ↦ P.eval z) 0 := by
  rw [isIrrationallyIndifferentFixedPt_iff_explicit]
  have hderiv : deriv (fun z : ℂ ↦ P.eval z) 0 = μ := by
    rw [Polynomial.deriv, hP'0]
  refine ⟨hP0, P.differentiableAt, ?_, ?_⟩
  · rw [hderiv, hcr.norm_eq_one]
  · intro m hm
    rw [hderiv]
    exact hcr.pow_ne_one hm

/-- **Cremer's periodic-point accumulation theorem**: if $P \in \mathbb{C}[X]$ is a monic polynomial
of degree $d$ fixing $0$ whose multiplier $P'(0) = \mu$ is a degree-$d$ Cremer multiplier, then for
every $\varepsilon > 0$ there exist $q \ge 1$ and $z \in \mathbb{C} \setminus \{0\}$ with
$\lVert z \rVert < \varepsilon$ and $(w \mapsto P(w))^{[q]}(z) = z$. -/
theorem exists_isPeriodicPt_lt {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (z : ℂ), 1 ≤ q ∧ z ≠ 0 ∧ ‖z‖ < ε ∧
      Function.IsPeriodicPt (fun w ↦ P.eval w) q z := by
  have hd : 2 ≤ d := hcr.two_le
  obtain ⟨q, hq1, hq_lt⟩ := hcr.exists_pow_sub_one_lt hε
  have hd1 : 1 ≤ P.natDegree := by omega
  have hdq : 2 ≤ d ^ q := by
    calc
      2 ≤ d ^ 1 := by simpa using hd
      _ ≤ d ^ q := Nat.pow_le_pow_right (by omega) hq1
  let Q : ℂ[X] := P.polyIterate q
  have hQ_mon : Q.Monic := monic_polyIterate hmon hd1 q
  have hQ_deg : Q.natDegree = d ^ q := by rw [natDegree_polyIterate, hdeg]
  have hQ0 : Q.eval 0 = 0 := eval_zero_polyIterate hP0 q
  have hQ'0 : Q.derivative.eval 0 = μ ^ q := by
    rw [eval_derivative_polyIterate_zero hP0 q, hP'0]
  obtain ⟨R, hR, hR_mon, hR_deg, hR0⟩ := exists_monic_cofactor_sub_X hQ_mon hQ_deg hdq hQ0
  have hR0_eq : R.eval 0 = μ ^ q - 1 := by rw [hR0, hQ'0]
  have hR0_ne : R.eval 0 ≠ 0 := by
    rw [hR0_eq]
    exact sub_ne_zero.mpr (hcr.pow_ne_one hq1)
  have hR0_lt : ‖R.eval 0‖ < ε ^ (d ^ q - 1) := by rwa [hR0_eq]
  obtain ⟨z, hz_ne, hz_lt, hz_root⟩ :=
    exists_root_norm_lt_of_monic hR_mon hR_deg hR0_ne hε hR0_lt
  refine ⟨q, z, hq1, hz_ne, hz_lt, ?_⟩
  have hsub_z : (Q - X).eval z = 0 := by
    rw [hR, eval_mul, eval_X, hz_root, mul_zero]
  have hQz : Q.eval z = z := by
    rw [eval_sub, eval_X] at hsub_z
    exact sub_eq_zero.mp hsub_z
  change (fun w : ℂ ↦ P.eval w)^[q] z = z
  rw [← eval_polyIterate]
  exact hQz

/-- **Cremer exclusion of local analytic rotation disks**: if $P \in \mathbb{C}[X]$ is a monic
polynomial of degree $d$ fixing $0$ whose multiplier $P'(0) = \mu$ is a degree-$d$ Cremer
multiplier, then $z \mapsto P(z)$ admits no local analytic rotation disk around $0$. -/
theorem not_exists_isLocalRotationDisk_eval_zero {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) :
    ¬ ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk (fun z ↦ P.eval z) ψ 0 r₀ := by
  rintro ⟨r₀, ψ, hψ⟩
  have hirr := hcr.isIrrationallyIndifferentFixedPt_eval_zero hP0 hP'0
  have hopen : IsOpen (ψ '' Metric.ball 0 r₀) := hψ.isOpen_image_ball le_rfl
  have hmem0 : (0 : ℂ) ∈ ψ '' Metric.ball 0 r₀ := hψ.center_mem_image hψ.radius_pos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  obtain ⟨q, z, hq1, hz_ne, hz_lt, hper⟩ := hcr.exists_isPeriodicPt_lt hmon hdeg hP0 hP'0 hε
  have hz_mem : z ∈ ψ '' Metric.ball 0 r₀ := hball (by simpa [Metric.mem_ball] using hz_lt)
  exact hz_ne (hψ.eq_of_isPeriodicPt_mem_image hirr.norm_deriv_eq_one
    (hirr.deriv_pow_ne_one hq1) hz_mem hper)

/-- **Cremer's non-linearizability theorem**: if $P \in \mathbb{C}[X]$ is a monic polynomial of
degree $d$ fixing $0$ whose multiplier $P'(0) = \mu$ is a degree-$d$ Cremer multiplier, then
$z \mapsto P(z)$ admits no normalized Koenigs linearizer at $0$. -/
theorem not_exists_isKoenigsLinearizer_eval_zero {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) :
    ¬ ∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z ↦ P.eval z) φ 0 := by
  have hind := (hcr.isIrrationallyIndifferentFixedPt_eval_zero hP0 hP'0).isIndifferentFixedPt
  have hf_an : AnalyticAt ℂ (fun z : ℂ ↦ P.eval z) 0 :=
    (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) 0 (Set.mem_univ 0)
  rw [hind.exists_isKoenigsLinearizer_iff_exists_isLocalRotationDisk hf_an]
  exact hcr.not_exists_isLocalRotationDisk_eval_zero hmon hdeg hP0 hP'0

/-- **Cremer fixed points lie in the Julia set**: if $P \in \mathbb{C}[X]$ is a monic polynomial of
degree $d$ fixing $0$ whose multiplier $P'(0) = \mu$ is a degree-$d$ Cremer multiplier, then
$0 \in \mathcal{J}(P)$. -/
theorem zero_mem_juliaSet_eval {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) :
    (0 : ℂ) ∈ juliaSet (fun z ↦ P.eval z) := by
  have hind := (hcr.isIrrationallyIndifferentFixedPt_eval_zero hP0 hP'0).isIndifferentFixedPt
  exact (hind.not_exists_isKoenigsLinearizer_iff_mem_juliaSet P.differentiable).mp
    (hcr.not_exists_isKoenigsLinearizer_eval_zero hmon hdeg hP0 hP'0)

/-- **Formal vs. analytic Schröder conjugacy contrast for Cremer polynomials**: although a monic
degree-$d$ Cremer polynomial $P \in \mathbb{C}[X]$ with $P(0) = 0$ and $P'(0) = \mu$ admits no local
analytic rotation disk around $0$, its formal power series coercion
$(P : \mathbb{C}\llbracket X \rrbracket)$ still admits a unique normalized formal Schröder
conjugacy solving $P(H(X)) = H(\mu X)$. -/
theorem existsUnique_isFormalSchroederConj_coe {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) :
    ∃! H : ℂ⟦X⟧, PowerSeries.IsFormalSchroederConj (P : ℂ⟦X⟧) μ H :=
  PowerSeries.existsUnique_isFormalSchroederConj
    (constantCoeff_coe_eq_zero_of_eval_zero hP0)
    (coeff_one_coe_eq_of_derivative_eval_zero hP'0) hcr.ne_zero fun _ hm ↦ hcr.pow_ne_one hm

/-- **Formal vs. analytic Schröder contrast for Cremer polynomials**: although a monic degree-$d$
Cremer polynomial $P \in \mathbb{C}[X]$ with $P(0) = 0$ and $P'(0) = \mu$ admits no analytic Koenigs
linearizer at $0$, its formal power series coercion $(P : \mathbb{C}\llbracket X \rrbracket)$ still
admits a unique normalized formal Schröder linearizer solving $\Phi(P(X)) = \mu \Phi(X)$. -/
theorem existsUnique_isFormalSchroederLin_coe {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) :
    ∃! Φ : ℂ⟦X⟧, PowerSeries.IsFormalSchroederLin (P : ℂ⟦X⟧) μ Φ :=
  PowerSeries.existsUnique_isFormalSchroederLin
    (constantCoeff_coe_eq_zero_of_eval_zero hP0)
    (coeff_one_coe_eq_of_derivative_eval_zero hP'0) hcr.ne_zero fun _ hm ↦ hcr.pow_ne_one hm

end IsCremerMultiplier

end CremerTheorem

/-! ### Convergence bridges and radius-$0$ divergence of formal Schröder series -/

section FormalSchroederConvergence

private lemma hasFPowerSeriesOnBall_evalAt {H : ℂ⟦X⟧} (hr : 0 < H.radius) :
    HasFPowerSeriesOnBall (H.evalAt : ℂ → ℂ)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n H) 0 H.radius := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n H
  have hp_rad : p.radius = H.radius := (PowerSeries.radius_eq_radius_ofScalars ℂ H).symm
  have hsum : p.sum = (H.evalAt : ℂ → ℂ) := by
    ext w
    change FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun n ↦ PowerSeries.coeff n H) w = _
    exact (PowerSeries.evalAt_eq_ofScalarsSum H w).symm
  rw [← hp_rad, ← hsum]
  exact p.hasFPowerSeriesOnBall (hp_rad ▸ hr)

private lemma deriv_evalAt_zero {H : ℂ⟦X⟧} (hr : 0 < H.radius) :
    deriv (H.evalAt : ℂ → ℂ) 0 = PowerSeries.coeff 1 H := by
  rw [(hasFPowerSeriesOnBall_evalAt hr).hasFPowerSeriesAt.deriv]
  simp

private lemma coeff_one_subst_of_constantCoeff_zero {F H : ℂ⟦X⟧}
    (hH0 : PowerSeries.constantCoeff H = 0) :
    PowerSeries.coeff 1 (F.subst H) = PowerSeries.coeff 1 F * PowerSeries.coeff 1 H := by
  rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' hH0) F 1, finsum_eq_single _ 1]
  · simp
  · intro d hd
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · obtain ⟨Q, hQ⟩ := PowerSeries.X_dvd_iff.mpr hH0
      have hc0 : PowerSeries.coeff 1 (H ^ d) = 0 := by
        rw [hQ, mul_pow, PowerSeries.coeff_X_pow_mul']
        exact ite_eq_right (by omega)
      simp [hc0]

private lemma radius_le_radius_pow (H : ℂ⟦X⟧) (k : ℕ) : H.radius ≤ (H ^ k).radius := by
  induction k with
  | zero => rw [pow_zero, ← Polynomial.coe_one, PowerSeries.radius_coe]; exact le_top
  | succ k ih =>
    rw [pow_succ]; exact (le_min ih le_rfl).trans (PowerSeries.min_radius_le_radius_mul _ _)

private lemma summable_norm_coeff_mul_pow_of_lt_radius {F : ℂ⟦X⟧} {t : ℝ≥0} {s : ℝ}
    (ht : (t : ℝ≥0∞) < F.radius) (hs : |s| < (t : ℝ)) :
    Summable fun n ↦ ‖PowerSeries.coeff n F‖ * s ^ n :=
  PowerSeries.IsRestricted.summable_norm_coeff_mul_pow
    (PowerSeries.isRestricted_of_lt_radius (r := (t : ℝ)) (by simpa [eNorm_eq_nnNorm] using ht))
    (by simpa [abs_of_nonneg t.coe_nonneg] using hs)

private lemma summable_norm_coeff_smul_pow_of_lt_radius {F : ℂ⟦X⟧} {w : ℂ}
    (hw : ‖w‖ₑ < F.radius) : Summable fun n ↦ ‖PowerSeries.coeff n F • w ^ n‖ := by
  obtain ⟨r, hwr, hrF⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hw
  rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at hwr
  exact PowerSeries.summable_norm_smul_pow_of_summable_norm_mul_pow
    (summable_norm_coeff_mul_pow_of_lt_radius hrF (by simpa using hwr))

private lemma evalAt_pow_of_lt_radius {H : ℂ⟦X⟧} {w : ℂ} (hw : ‖w‖ₑ < H.radius) :
    ∀ m : ℕ, (H ^ m).evalAt w = H.evalAt w ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_succ, PowerSeries.evalAt_mul_of_summable_norm
      (summable_norm_coeff_smul_pow_of_lt_radius (hw.trans_le (radius_le_radius_pow H m)))
      (summable_norm_coeff_smul_pow_of_lt_radius hw), evalAt_pow_of_lt_radius hw m]

private lemma evalAt_aeval_of_lt_radius {H : ℂ⟦X⟧} {w : ℂ} (hw : ‖w‖ₑ < H.radius)
    (P : ℂ[X]) : (Polynomial.aeval H P).evalAt w = P.eval (H.evalAt w) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range,
    PowerSeries.evalAt_sum_of_summable_norm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← evalAt_pow_of_lt_radius hw i, PowerSeries.evalAt_def, PowerSeries.evalAt_def]
    simp only [map_smul, smul_eq_mul, mul_assoc, tsum_mul_left]
  · intro i _
    simpa only [map_smul, smul_eq_mul, norm_mul, mul_assoc] using
      (summable_norm_coeff_smul_pow_of_lt_radius (hw.trans_le (radius_le_radius_pow H i))).mul_left
        ‖P.coeff i‖

/-- **Convergence bridge for formal Schröder conjugacies**: if $H \in \mathbb{C}\llbracket X
\rrbracket$ has strictly positive convergence radius and satisfies
`PowerSeries.IsFormalSchroederConj (P : ℂ⟦X⟧) μ H` for a polynomial $P \in \mathbb{C}[X]$, then
$H.\mathrm{evalAt}$ parametrizes a local analytic rotation disk for $w \mapsto P(w)$ around $0$. -/
theorem exists_isLocalRotationDisk_evalAt_of_isFormalSchroederConj {P : ℂ[X]} {μ : ℂ} {H : ℂ⟦X⟧}
    (hH : PowerSeries.IsFormalSchroederConj (P : ℂ⟦X⟧) μ H) (hr : 0 < H.radius) :
    ∃ r₀ > 0, IsLocalRotationDisk (fun w ↦ P.eval w) H.evalAt 0 r₀ := by
  obtain ⟨hH0, hH1, hHeq⟩ := PowerSeries.isFormalSchroederConj_iff.mp hH
  have hps := hasFPowerSeriesOnBall_evalAt hr
  have hH_an0 : AnalyticAt ℂ (H.evalAt : ℂ → ℂ) 0 :=
    hps.analyticOnNhd (0 : ℂ) (Metric.mem_eball_self hr)
  have hderiv_H : deriv (H.evalAt : ℂ → ℂ) 0 = 1 := by rw [deriv_evalAt_zero hr, hH1]
  have hstrict :=
    hH_an0.hasStrictDerivAt.hasStrictFDerivAt_equiv (by rw [hderiv_H]; exact one_ne_zero)
  obtain ⟨Θ, hΘ_coe, h0_src, -, -, -⟩ :=
    hH_an0.exists_openPartialHomeomorph hstrict.hasFDerivAt.fderiv univ_mem
  obtain ⟨r, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter Θ.open_source) 0
    ⟨Metric.mem_ball_self (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr_pos)), h0_src⟩
  have hball_lt {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀) : ‖w‖ₑ < H.radius :=
    lt_trans (by simpa [Metric.mem_ball, dist_zero_right, eNorm_eq_nnNorm,
      ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] using (hr₀_sub hw).1) hr_lt
  have hderiv_P : deriv (fun w : ℂ ↦ P.eval w) 0 = μ := by
    have hc1 := congr_arg (PowerSeries.coeff 1) hHeq
    rw [coeff_one_subst_of_constantCoeff_zero hH0, hH1, mul_one, ← PowerSeries.smul_eq_C_mul,
      ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale, pow_one, hH1, mul_one] at hc1
    rw [deriv_eval_zero_eq_coeff_one, hc1]
  refine ⟨r₀, hr₀, isLocalRotationDisk_iff.mpr ⟨hr₀,
    fun w hw ↦ hps.analyticOnNhd w (Metric.mem_eball.mpr (edist_zero_right w ▸ hball_lt hw)),
    fun w₁ hw₁ w₂ hw₂ heq ↦
      Θ.injOn (hr₀_sub hw₁).2 (hr₀_sub hw₂).2 (by simpa [hΘ_coe] using heq),
    by simp [hH0], hderiv_H, fun w hw ↦ ?_⟩⟩
  rw [hderiv_P, ← evalAt_aeval_of_lt_radius (hball_lt hw) P,
    ← PowerSeries.subst_coe (.of_constantCoeff_zero' hH0) P, hHeq, ← PowerSeries.smul_eq_C_mul,
    ← PowerSeries.rescale_eq_subst, PowerSeries.evalAt_rescale, smul_eq_mul]

private noncomputable def absPoly (P : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.C ‖P.coeff j‖ * Polynomial.X ^ j

private lemma absPoly_coeff (P : ℂ[X]) (j : ℕ) : (absPoly P).coeff j = ‖P.coeff j‖ := by
  simp only [absPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hj : j ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single j (fun _ _ hij ↦ ite_eq_right hij.symm) (fun h ↦ absurd hj h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun _ hi ↦ ite_eq_right fun h ↦ by rw [← h] at hi; exact hj hi]
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.le_of_not_lt (Finset.mem_range.not.mp hj))]

private lemma absPoly_eval_zero {P : ℂ[X]} (hP0 : P.eval 0 = 0) : (absPoly P).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, absPoly_coeff, coeff_zero_eq_eval_zero, hP0, norm_zero]

private lemma norm_coeff_pow_le_absPoly (P : ℂ[X]) (k n : ℕ) :
    ‖(P ^ k).coeff n‖ ≤ ((absPoly P) ^ k).coeff n := by
  induction k generalizing n with
  | zero => cases n <;> simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
    rw [norm_mul, absPoly_coeff]
    exact mul_le_mul_of_nonneg_right (ih ij.1) (norm_nonneg _)

private lemma evalAt_subst_coe_of_absPoly_eval_lt_radius {P : ℂ[X]} {Φ : ℂ⟦X⟧} {t : ℝ≥0}
    {w : ℂ} (hP0 : P.eval 0 = 0) (ht : (t : ℝ≥0∞) < Φ.radius) (hw : (absPoly P).eval ‖w‖ < t) :
    PowerSeries.evalAt (Φ.subst (P : ℂ⟦X⟧)) w = Φ.evalAt (P.eval w) := by
  have hnonneg : 0 ≤ (absPoly P).eval ‖w‖ := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg fun j _ ↦ by rw [absPoly_coeff]; positivity
  have hsum_k : Summable fun k : ℕ ↦ ‖PowerSeries.coeff k Φ‖ * ((absPoly P).eval ‖w‖) ^ k :=
    summable_norm_coeff_mul_pow_of_lt_radius ht (by simpa [abs_of_nonneg hnonneg] using hw)
  let f : ℕ → ℕ → ℂ := fun k n ↦ PowerSeries.coeff k Φ * ((P ^ k).coeff n * w ^ n)
  let N : ℕ → ℕ := fun k ↦ max ((P ^ k).natDegree + 1) (((absPoly P) ^ k).natDegree + 1)
  have hzero (k : ℕ) : ∀ n ∉ Finset.range (N k), f k n = 0 := fun n hn ↦ by
    simp [f, Polynomial.coeff_eq_zero_of_natDegree_lt
      (le_trans (le_max_left _ _) (Nat.le_of_not_lt (Finset.mem_range.not.mp hn)))]
  have hnorm_row (k : ℕ) : Summable fun n : ℕ ↦ ‖f k n‖ :=
    summable_of_ne_finset_zero (s := Finset.range (N k)) fun n hn ↦ by simp [hzero k n hn]
  have hrow_le (k : ℕ) :
      ∑' n : ℕ, ‖f k n‖ ≤ ‖PowerSeries.coeff k Φ‖ * ((absPoly P).eval ‖w‖) ^ k := by
    rw [tsum_eq_sum (s := Finset.range (N k)) fun n hn ↦ by simp [hzero k n hn]]
    calc
      ∑ n ∈ Finset.range (N k), ‖f k n‖
          ≤ ∑ n ∈ Finset.range (N k),
              ‖PowerSeries.coeff k Φ‖ * (((absPoly P) ^ k).coeff n * ‖w‖ ^ n) :=
            Finset.sum_le_sum fun n _ ↦ by
              simp only [f, norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (norm_coeff_pow_le_absPoly P k n) (by positivity))
                (norm_nonneg _)
      _ = ‖PowerSeries.coeff k Φ‖ * ((absPoly P).eval ‖w‖) ^ k := by
            rw [← Finset.mul_sum, ← Polynomial.eval_pow, Polynomial.eval_eq_sum_range]
            congr 1
            exact (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun n _ hn ↦ by
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt
                (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))]).symm
  have hrow_sum : Summable fun k : ℕ ↦ ∑' n : ℕ, ‖f k n‖ :=
    hsum_k.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_le
  have hprod : Summable (Function.uncurry f) :=
    ((summable_prod_of_nonneg fun p ↦ norm_nonneg (f p.1 p.2)).mpr
      ⟨hnorm_row, hrow_sum⟩).of_norm
  have hPs : PowerSeries.HasSubst (P : ℂ⟦X⟧) :=
    .of_constantCoeff_zero' (constantCoeff_coe_eq_zero_of_eval_zero hP0)
  have hlhs_term (n : ℕ) :
      PowerSeries.coeff n (Φ.subst (P : ℂ⟦X⟧)) • w ^ n = ∑' k : ℕ, f k n := by
    classical
    have hfin := PowerSeries.coeff_subst_finite' hPs Φ n
    have hcoeff_eq :
        (∑ᶠ k : ℕ, PowerSeries.coeff k Φ • PowerSeries.coeff n ((P : ℂ⟦X⟧) ^ k)) =
          ∑' k : ℕ, PowerSeries.coeff k Φ * (P ^ k).coeff n :=
      (finsum_eq_sum _ hfin).trans ((Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_eq_mul, ← Polynomial.coe_pow, Polynomial.coeff_coe]).trans
          (tsum_eq_sum (s := hfin.toFinset) fun k hk ↦ by
            simpa [hfin.mem_toFinset, ← Polynomial.coe_pow, or_iff_not_imp_left] using hk).symm)
    rw [PowerSeries.coeff_subst' hPs Φ n, smul_eq_mul, hcoeff_eq, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by simp [f, mul_assoc]
  have hrhs_term (k : ℕ) : ∑' n : ℕ, f k n = PowerSeries.coeff k Φ • P.eval w ^ k := by
    rw [tsum_eq_sum (s := Finset.range ((P ^ k).natDegree + 1)) fun n hn ↦ by
      simp [f, Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))]]
    rw [← Finset.mul_sum, ← Polynomial.eval_eq_sum_range, Polynomial.eval_pow, smul_eq_mul]
  calc PowerSeries.evalAt (Φ.subst (P : ℂ⟦X⟧)) w
      = ∑' n : ℕ, PowerSeries.coeff n (Φ.subst (P : ℂ⟦X⟧)) • w ^ n := PowerSeries.evalAt_def _ _
    _ = ∑' n : ℕ, ∑' k : ℕ, f k n := tsum_congr hlhs_term
    _ = ∑' k : ℕ, ∑' n : ℕ, f k n := hprod.tsum_comm
    _ = ∑' k : ℕ, PowerSeries.coeff k Φ • P.eval w ^ k := tsum_congr hrhs_term
    _ = Φ.evalAt (P.eval w) := (PowerSeries.evalAt_def _ _).symm

/-- **Convergence bridge for formal Schröder linearizers**: if $P \in \mathbb{C}[X]$ fixes $0$
and $\Phi \in \mathbb{C}\llbracket X \rrbracket$ has strictly positive convergence radius and
satisfies `PowerSeries.IsFormalSchroederLin (P : ℂ⟦X⟧) μ Φ`, then $\Phi.\mathrm{evalAt}$ is a
normalized Koenigs linearizer of $w \mapsto P(w)$ at $0$. -/
theorem isKoenigsLinearizer_evalAt_of_isFormalSchroederLin {P : ℂ[X]} {μ : ℂ} {Φ : ℂ⟦X⟧}
    (hP0 : P.eval 0 = 0) (hΦ : PowerSeries.IsFormalSchroederLin (P : ℂ⟦X⟧) μ Φ)
    (hr : 0 < Φ.radius) :
    IsKoenigsLinearizer (fun w ↦ P.eval w) Φ.evalAt 0 := by
  obtain ⟨hΦ0, hΦ1, hΦeq⟩ := PowerSeries.isFormalSchroederLin_iff.mp hΦ
  have hderiv_P : deriv (fun w : ℂ ↦ P.eval w) 0 = μ := by
    have hc1 := congr_arg (PowerSeries.coeff 1) hΦeq
    rw [coeff_one_subst_of_constantCoeff_zero (constantCoeff_coe_eq_zero_of_eval_zero hP0),
      hΦ1, one_mul, PowerSeries.coeff_C_mul, hΦ1, mul_one] at hc1
    rw [deriv_eval_zero_eq_coeff_one, hc1]
  obtain ⟨t, ht_pos, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hnhds : {z : ℂ | (absPoly P).eval ‖z‖ < t} ∈ 𝓝 (0 : ℂ) :=
    ((absPoly P).continuous.comp continuous_norm).continuousAt
      (Iio_mem_nhds (by simpa [absPoly_eval_zero hP0] using ENNReal.coe_pos.mp ht_pos))
  refine isKoenigsLinearizer_iff.mpr ⟨(hasFPowerSeriesOnBall_evalAt hr).analyticOnNhd
    (0 : ℂ) (Metric.mem_eball_self hr), by simp [hΦ0], by rw [deriv_evalAt_zero hr, hΦ1], ?_⟩
  filter_upwards [hnhds] with w hw
  have hmul : (PowerSeries.C μ * Φ).evalAt w = μ * Φ.evalAt w := by
    simp only [PowerSeries.evalAt_def, PowerSeries.coeff_C_mul, smul_eq_mul, mul_assoc,
      tsum_mul_left]
  change Φ.evalAt (P.eval w) = deriv (fun z : ℂ ↦ P.eval z) 0 * Φ.evalAt w
  rw [← evalAt_subst_coe_of_absPoly_eval_lt_radius hP0 ht_lt hw, hΦeq, hmul, hderiv_P]

namespace IsCremerMultiplier

/-- **Cremer radius-$0$ divergence of formal Schröder conjugacies**: if $P \in \mathbb{C}[X]$ is a
monic polynomial of degree $d$ fixing $0$ whose multiplier $P'(0) = \mu$ is a degree-$d$ Cremer
multiplier, then `PowerSeries.formalSchroederConj (P : ℂ⟦X⟧) μ` has convergence radius $0$. -/
theorem radius_formalSchroederConj_eq_zero {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) :
    (PowerSeries.formalSchroederConj (P : ℂ⟦X⟧) μ).radius = 0 := by
  by_contra hne
  have hH := PowerSeries.isFormalSchroederConj_formalSchroederConj
    (constantCoeff_coe_eq_zero_of_eval_zero hP0) (coeff_one_coe_eq_of_derivative_eval_zero hP'0)
    hcr.ne_zero fun _ hm ↦ hcr.pow_ne_one hm
  obtain ⟨r₀, -, hdisk⟩ :=
    exists_isLocalRotationDisk_evalAt_of_isFormalSchroederConj hH (pos_iff_ne_zero.mpr hne)
  exact hcr.not_exists_isLocalRotationDisk_eval_zero hmon hdeg hP0 hP'0 ⟨r₀, _, hdisk⟩

/-- **Cremer radius-$0$ divergence of formal Schröder linearizers**: if $P \in \mathbb{C}[X]$ is a
monic polynomial of degree $d$ fixing $0$ whose multiplier $P'(0) = \mu$ is a degree-$d$ Cremer
multiplier, then `PowerSeries.formalSchroederLin (P : ℂ⟦X⟧) μ` has convergence radius $0$. -/
theorem radius_formalSchroederLin_eq_zero {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) :
    (PowerSeries.formalSchroederLin (P : ℂ⟦X⟧) μ).radius = 0 := by
  by_contra hne
  have hΦ := PowerSeries.isFormalSchroederLin_formalSchroederLin
    (constantCoeff_coe_eq_zero_of_eval_zero hP0) (coeff_one_coe_eq_of_derivative_eval_zero hP'0)
    hcr.ne_zero fun _ hm ↦ hcr.pow_ne_one hm
  exact hcr.not_exists_isKoenigsLinearizer_eval_zero hmon hdeg hP0 hP'0
    ⟨_, isKoenigsLinearizer_evalAt_of_isFormalSchroederLin hP0 hΦ (pos_iff_ne_zero.mpr hne)⟩

end IsCremerMultiplier

end FormalSchroederConvergence

/-! ### Quadratic Cremer specialization and linear Fatou contrast witness -/

section CremerQuadraticAndContrast

private lemma cremerQuadratic_eq_eval :
    (fun z : ℂ ↦ cremerMultiplier 2 * z + z ^ 2) =
      fun z : ℂ ↦ (X ^ 2 + C (cremerMultiplier 2) * X : ℂ[X]).eval z := by
  ext z; simp [add_comm]

private lemma coe_cremerQuadratic :
    (PowerSeries.C (cremerMultiplier 2) * PowerSeries.X + PowerSeries.X ^ 2 : ℂ⟦X⟧) =
      ((X ^ 2 + C (cremerMultiplier 2) * X : ℂ[X]) : ℂ⟦X⟧) := by
  simp [add_comm]

private lemma monic_cremerQuadratic :
    (X ^ 2 + C (cremerMultiplier 2) * X : ℂ[X]).Monic :=
  (monic_X_pow 2).add_of_left <| (degree_mul_le _ _).trans_lt <|
    (add_le_add degree_C_le degree_X.le).trans_lt (by rw [degree_X_pow]; norm_num)

private lemma natDegree_cremerQuadratic :
    (X ^ 2 + C (cremerMultiplier 2) * X : ℂ[X]).natDegree = 2 :=
  (natDegree_add_eq_left_of_natDegree_lt <| (natDegree_C_mul_le _ _).trans_lt <| by
    rw [natDegree_X, natDegree_X_pow]; norm_num).trans (natDegree_X_pow 2)

private lemma eval_zero_cremerQuadratic :
    (X ^ 2 + C (cremerMultiplier 2) * X : ℂ[X]).eval 0 = 0 := by simp

private lemma derivative_eval_zero_cremerQuadratic :
    (X ^ 2 + C (cremerMultiplier 2) * X : ℂ[X]).derivative.eval 0 = cremerMultiplier 2 := by
  simp [derivative_pow]

/-- For the quadratic Cremer polynomial $q_{\lambda_2}(z) = \lambda_2 z + z^2$ where
$\lambda_2 := \exp(2\pi\mathrm{i}\theta_2)$, the origin is an irrationally indifferent fixed
point. -/
theorem isIrrationallyIndifferentFixedPt_cremerMultiplier_two_quadratic_zero :
    IsIrrationallyIndifferentFixedPt (fun z : ℂ ↦ cremerMultiplier 2 * z + z ^ 2) 0 := by
  rw [cremerQuadratic_eq_eval]
  exact (isCremerMultiplier_cremerMultiplier (le_refl 2)).isIrrationallyIndifferentFixedPt_eval_zero
    eval_zero_cremerQuadratic derivative_eval_zero_cremerQuadratic

/-- For the quadratic Cremer polynomial $q_{\lambda_2}(z) = \lambda_2 z + z^2$, nontrivial periodic
points accumulate at $0$: for every $\varepsilon > 0$ there exist $q \ge 1$ and $z \ne 0$ with
$\lVert z \rVert < \varepsilon$ and $q_{\lambda_2}^{[q]}(z) = z$. -/
theorem exists_isPeriodicPt_lt_cremerMultiplier_two_quadratic {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (z : ℂ), 1 ≤ q ∧ z ≠ 0 ∧ ‖z‖ < ε ∧
      Function.IsPeriodicPt (fun w : ℂ ↦ cremerMultiplier 2 * w + w ^ 2) q z := by
  rw [cremerQuadratic_eq_eval]
  exact (isCremerMultiplier_cremerMultiplier (le_refl 2)).exists_isPeriodicPt_lt
    monic_cremerQuadratic natDegree_cremerQuadratic eval_zero_cremerQuadratic
    derivative_eval_zero_cremerQuadratic hε

/-- The quadratic Cremer polynomial $q_{\lambda_2}(z) = \lambda_2 z + z^2$ admits no local analytic
rotation disk around $0$. -/
theorem not_exists_isLocalRotationDisk_cremerMultiplier_two_quadratic_zero :
    ¬ ∃ (r₀ : ℝ) (ψ : ℂ → ℂ),
      IsLocalRotationDisk (fun z : ℂ ↦ cremerMultiplier 2 * z + z ^ 2) ψ 0 r₀ := by
  rw [cremerQuadratic_eq_eval]
  exact (isCremerMultiplier_cremerMultiplier
    (le_refl 2)).not_exists_isLocalRotationDisk_eval_zero
    monic_cremerQuadratic natDegree_cremerQuadratic eval_zero_cremerQuadratic
    derivative_eval_zero_cremerQuadratic

/-- The quadratic Cremer polynomial $q_{\lambda_2}(z) = \lambda_2 z + z^2$ admits no normalized
Koenigs linearizer at $0$. -/
theorem not_exists_isKoenigsLinearizer_cremerMultiplier_two_quadratic_zero :
    ¬ ∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ cremerMultiplier 2 * z + z ^ 2) φ 0 := by
  rw [cremerQuadratic_eq_eval]
  exact (isCremerMultiplier_cremerMultiplier
    (le_refl 2)).not_exists_isKoenigsLinearizer_eval_zero
    monic_cremerQuadratic natDegree_cremerQuadratic eval_zero_cremerQuadratic
    derivative_eval_zero_cremerQuadratic

/-- For the quadratic Cremer polynomial $q_{\lambda_2}(z) = \lambda_2 z + z^2$, the irrationally
indifferent fixed point $0$ belongs to the Julia set $\mathcal{J}(q_{\lambda_2})$. -/
theorem zero_mem_juliaSet_cremerMultiplier_two_quadratic :
    (0 : ℂ) ∈ juliaSet (fun z : ℂ ↦ cremerMultiplier 2 * z + z ^ 2) := by
  rw [cremerQuadratic_eq_eval]
  exact (isCremerMultiplier_cremerMultiplier (le_refl 2)).zero_mem_juliaSet_eval
    monic_cremerQuadratic natDegree_cremerQuadratic eval_zero_cremerQuadratic
    derivative_eval_zero_cremerQuadratic

/-- For the quadratic Cremer polynomial $q_{\lambda_2}(z) = \lambda_2 z + z^2$, the unique
normalized formal Schröder conjugacy series has convergence radius $0$. -/
theorem radius_formalSchroederConj_cremerMultiplier_two_quadratic_eq_zero :
    (PowerSeries.formalSchroederConj
      (PowerSeries.C (cremerMultiplier 2) * PowerSeries.X + PowerSeries.X ^ 2)
      (cremerMultiplier 2)).radius = 0 := by
  rw [coe_cremerQuadratic]
  exact (isCremerMultiplier_cremerMultiplier (le_refl 2)).radius_formalSchroederConj_eq_zero
    monic_cremerQuadratic natDegree_cremerQuadratic eval_zero_cremerQuadratic
    derivative_eval_zero_cremerQuadratic

/-- For the quadratic Cremer polynomial $q_{\lambda_2}(z) = \lambda_2 z + z^2$, the unique
normalized formal Schröder linearizer series has convergence radius $0$. -/
theorem radius_formalSchroederLin_cremerMultiplier_two_quadratic_eq_zero :
    (PowerSeries.formalSchroederLin
      (PowerSeries.C (cremerMultiplier 2) * PowerSeries.X + PowerSeries.X ^ 2)
      (cremerMultiplier 2)).radius = 0 := by
  rw [coe_cremerQuadratic]
  exact (isCremerMultiplier_cremerMultiplier (le_refl 2)).radius_formalSchroederLin_eq_zero
    monic_cremerQuadratic natDegree_cremerQuadratic eval_zero_cremerQuadratic
    derivative_eval_zero_cremerQuadratic

/-- Positive linear contrast witness: the degree-$1$ rotation $z \mapsto \lambda_2 z$ with the same
Cremer multiplier $\lambda_2$ has an irrationally indifferent fixed point at $0$. -/
theorem isIrrationallyIndifferentFixedPt_cremerMultiplier_two_mul_zero :
    IsIrrationallyIndifferentFixedPt (fun z : ℂ ↦ cremerMultiplier 2 * z) 0 := by
  have hcr := isCremerMultiplier_cremerMultiplier (le_refl 2)
  rw [isIrrationallyIndifferentFixedPt_iff_explicit]
  have hd : HasDerivAt (fun z : ℂ ↦ cremerMultiplier 2 * z) (cremerMultiplier 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (cremerMultiplier 2)
  refine ⟨by simp [IsFixedPt], hd.differentiableAt, ?_, ?_⟩
  · rw [hd.deriv, hcr.norm_eq_one]
  · intro m hm
    rw [hd.deriv]
    exact hcr.pow_ne_one hm

/-- Positive linear contrast witness: the identity map parametrizes a local analytic rotation disk
of radius $1$ for $z \mapsto \lambda_2 z$ around $0$. -/
theorem isLocalRotationDisk_cremerMultiplier_two_mul_id_zero_one :
    IsLocalRotationDisk (fun z : ℂ ↦ cremerMultiplier 2 * z) id 0 1 := by
  have hd : deriv (fun z : ℂ ↦ cremerMultiplier 2 * z) 0 = cremerMultiplier 2 := by
    simp
  rw [isLocalRotationDisk_iff]
  refine ⟨zero_lt_one, analyticOnNhd_id, Set.injOn_id _, rfl, deriv_id (0 : ℂ), fun w _ ↦ ?_⟩
  simp [hd]

/-- Positive linear contrast witness: `id` is a normalized Koenigs linearizer of the degree-$1$
rotation $z \mapsto \lambda_2 z$ at $0$, showing that degree $d \ge 2$ nonlinearity is essential in
Cremer's non-linearizability theorem. -/
theorem isKoenigsLinearizer_cremerMultiplier_two_mul_id_zero :
    IsKoenigsLinearizer (fun z : ℂ ↦ cremerMultiplier 2 * z) id 0 :=
  isKoenigsLinearizer_id_const_mul (cremerMultiplier 2)

/-- Positive linear contrast witness: $(0 : \mathbb{C}) \in \mathcal{F}(z \mapsto \lambda_2 z)$ for
the degree-$1$ rotation with Cremer multiplier $\lambda_2$. -/
theorem zero_mem_fatouSet_cremerMultiplier_two_mul :
    (0 : ℂ) ∈ fatouSet (fun z : ℂ ↦ cremerMultiplier 2 * z) := by
  have hf : Differentiable ℂ (fun z : ℂ ↦ cremerMultiplier 2 * z) :=
    differentiable_id.const_mul (cremerMultiplier 2)
  have hind :=
    isIrrationallyIndifferentFixedPt_cremerMultiplier_two_mul_zero.isIndifferentFixedPt
  exact (hind.exists_isKoenigsLinearizer_iff_mem_fatouSet hf).mp
    ⟨id, isKoenigsLinearizer_cremerMultiplier_two_mul_id_zero⟩

/-- Positive linear contrast witness: the unique normalized formal Schröder conjugacy of
$\lambda_2 X$ is $X$ itself. -/
theorem formalSchroederConj_cremerMultiplier_two_mul_eq_X :
    PowerSeries.formalSchroederConj (PowerSeries.C (cremerMultiplier 2) * PowerSeries.X)
      (cremerMultiplier 2) = PowerSeries.X := by
  have hcr := isCremerMultiplier_cremerMultiplier (le_refl 2)
  exact (PowerSeries.eq_formalSchroederConj_of_isFormalSchroederConj
    (by simp) (by simp) hcr.ne_zero (fun _ hm ↦ hcr.pow_ne_one hm)
    (PowerSeries.isFormalSchroederConj_C_mul_X_X (cremerMultiplier 2))).symm

/-- Positive linear contrast witness: the normalized formal Schröder conjugacy of $\lambda_2 X$ has
infinite convergence radius $\infty$, showing that nonlinearity of degree $d \ge 2$ is essential for
Cremer radius-$0$ divergence. -/
theorem radius_formalSchroederConj_cremerMultiplier_two_mul_eq_top :
    (PowerSeries.formalSchroederConj (PowerSeries.C (cremerMultiplier 2) * PowerSeries.X)
      (cremerMultiplier 2)).radius = ⊤ := by
  rw [formalSchroederConj_cremerMultiplier_two_mul_eq_X, ← Polynomial.coe_X, PowerSeries.radius_coe]

/-- Positive linear contrast witness: the unique normalized formal Schröder linearizer of
$\lambda_2 X$ is $X$ itself. -/
theorem formalSchroederLin_cremerMultiplier_two_mul_eq_X :
    PowerSeries.formalSchroederLin (PowerSeries.C (cremerMultiplier 2) * PowerSeries.X)
      (cremerMultiplier 2) = PowerSeries.X := by
  have hcr := isCremerMultiplier_cremerMultiplier (le_refl 2)
  obtain ⟨Φ, -, hΦ⟩ := PowerSeries.existsUnique_isFormalSchroederLin
    (F := PowerSeries.C (cremerMultiplier 2) * PowerSeries.X)
    (by simp) (by simp) hcr.ne_zero fun _ hm ↦ hcr.pow_ne_one hm
  exact (hΦ _ (PowerSeries.isFormalSchroederLin_formalSchroederLin
    (by simp) (by simp) hcr.ne_zero fun _ hm ↦ hcr.pow_ne_one hm)).trans
    (hΦ _ (PowerSeries.isFormalSchroederLin_C_mul_X_X (cremerMultiplier 2))).symm

/-- Positive linear contrast witness: the normalized formal Schröder linearizer of $\lambda_2 X$ has
infinite convergence radius $\infty$, showing that nonlinearity of degree $d \ge 2$ is essential for
Cremer radius-$0$ divergence. -/
theorem radius_formalSchroederLin_cremerMultiplier_two_mul_eq_top :
    (PowerSeries.formalSchroederLin (PowerSeries.C (cremerMultiplier 2) * PowerSeries.X)
      (cremerMultiplier 2)).radius = ⊤ := by
  rw [formalSchroederLin_cremerMultiplier_two_mul_eq_X, ← Polynomial.coe_X, PowerSeries.radius_coe]

end CremerQuadraticAndContrast

end Dynamics
