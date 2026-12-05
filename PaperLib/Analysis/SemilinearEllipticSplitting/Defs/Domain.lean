module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Exterior Domains, Compact-Frontier Domains, and Focusing Critical Exponents

Geometric domain predicates and critical power-law scaling exponents for stationary focusing
nonlinear Schrödinger equations $-\Delta u + \lambda u + V(x) u = |u|^{p-2} u$ on open domains
$\Omega \subseteq \mathbb{R}^N$.

## Main declarations

* `TauCeti.IsExteriorOrWholeDomain`, `TauCeti.IsCompactFrontierOpenDomain`: exterior or whole-space
  domains and open domains with compact topological frontier in $\mathbb{R}^N$, together with
  non-vacuity and separation witnesses.
* `TauCeti.massCriticalExponent`, `TauCeti.massSubcriticalScaleExp`, `TauCeti.sobolevCriticalExp`:
  mass-critical ($L^2$-critical) exponent $2_c(N) = 2 + 4 / N$, mass-subcritical scaling exponent
  $s(N, p)$, and Sobolev $H^1$-critical exponent $2^*(N) = 2 N / (N - 2)$.
* `TauCeti.IsMassSubcritical`, `TauCeti.IsEnergySubcritical`: mass-subcritical and
  energy-subcritical power regimes, algebraic identities, inclusion, and witnesses.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Metric Set

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### Exterior domains, compact-frontier domains, and critical scaling exponents -/

section DomainsAndExponents

/-- Open subset $\Omega \subseteq \mathbb{R}^N$ with compact complement. -/
def IsExteriorOrWholeDomain {N : ℕ} (Ω : Set ℝ^[N]) : Prop := IsOpen Ω ∧ IsCompact Ωᶜ

/-- Definitional equality for `TauCeti.IsExteriorOrWholeDomain`. -/
theorem isExteriorOrWholeDomain_def {N : ℕ} (Ω : Set ℝ^[N]) :
    IsExteriorOrWholeDomain Ω = (IsOpen Ω ∧ IsCompact Ωᶜ) := by rfl

/-- Characterization of `TauCeti.IsExteriorOrWholeDomain`: $\Omega$ is open and $\Omega^c$ is
compact. -/
@[grind =] theorem isExteriorOrWholeDomain_iff {N : ℕ} {Ω : Set ℝ^[N]} :
    IsExteriorOrWholeDomain Ω ↔ IsOpen Ω ∧ IsCompact Ωᶜ := by rfl

/-- An exterior or whole-space domain is open. -/
theorem IsExteriorOrWholeDomain.isOpen {N : ℕ} {Ω : Set ℝ^[N]}
    (hΩ : IsExteriorOrWholeDomain Ω) : IsOpen Ω := hΩ.1

/-- An exterior or whole-space domain has compact complement. -/
theorem IsExteriorOrWholeDomain.isCompact_compl {N : ℕ} {Ω : Set ℝ^[N]}
    (hΩ : IsExteriorOrWholeDomain Ω) : IsCompact Ωᶜ := hΩ.2

/-- An exterior or whole-space domain has bounded complement. -/
theorem IsExteriorOrWholeDomain.isBounded_compl {N : ℕ} {Ω : Set ℝ^[N]}
    (hΩ : IsExteriorOrWholeDomain Ω) : IsBounded Ωᶜ := hΩ.2.isBounded

/-- An exterior or whole-space domain is Borel measurable. -/
theorem IsExteriorOrWholeDomain.measurableSet {N : ℕ} {Ω : Set ℝ^[N]}
    (hΩ : IsExteriorOrWholeDomain Ω) : MeasurableSet Ω := hΩ.1.measurableSet

/-- The whole space $\mathbb{R}^N$ is an exterior or whole-space domain. -/
theorem isExteriorOrWholeDomain_univ (N : ℕ) : IsExteriorOrWholeDomain (univ : Set ℝ^[N]) :=
  ⟨isOpen_univ, by simp⟩

/-- The exterior $\mathbb{R}^N \setminus \overline{B_R(x_0)}$ is an exterior domain. -/
theorem isExteriorOrWholeDomain_compl_closedBall {N : ℕ} (x₀ : ℝ^[N]) (R : ℝ) :
    IsExteriorOrWholeDomain (closedBall x₀ R)ᶜ :=
  ⟨isClosed_closedBall.isOpen_compl, by simpa using isCompact_closedBall x₀ R⟩

/-- For $N \ge 1$, every exterior or whole-space domain $\Omega$ is nonempty. -/
theorem IsExteriorOrWholeDomain.nonempty {N : ℕ} (hN : 1 ≤ N) {Ω : Set ℝ^[N]}
    (hΩ : IsExteriorOrWholeDomain Ω) : Ω.Nonempty := by
  rcases isBounded_iff_forall_norm_le.mp hΩ.isBounded_compl with ⟨R, hR⟩
  let v : ℝ^[N] := PiLp.single 2 ⟨0, hN⟩ (max R 0 + 1)
  refine ⟨v, by_contra fun hv ↦ ?_⟩
  have hnorm : ‖v‖ = max R 0 + 1 := by rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  linarith [hR v hv, le_max_left R 0]

/-- For $N \ge 1$, no open metric ball $B_R(x_0) \subseteq \mathbb{R}^N$ is an exterior domain. -/
theorem not_isExteriorOrWholeDomain_ball {N : ℕ} (hN : 1 ≤ N) (x₀ : ℝ^[N]) (R : ℝ) :
    ¬ IsExteriorOrWholeDomain (ball x₀ R) := by
  intro h
  rcases isBounded_iff_forall_norm_le.mp h.isBounded_compl with ⟨M, hM⟩
  let t : ℝ := max (|R| + ‖x₀‖) M + 1
  let v : ℝ^[N] := PiLp.single 2 ⟨0, hN⟩ t
  have hnorm_v : ‖v‖ = t := by rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hv_compl : v ∈ (ball x₀ R)ᶜ := by
    rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
    have ht1 : |R| + ‖x₀‖ < t := by dsimp [t]; linarith [le_max_left (|R| + ‖x₀‖) M]
    linarith [norm_sub_norm_le v x₀, le_abs_self R]
  have ht2 : M < t := by dsimp [t]; linarith [le_max_right (|R| + ‖x₀‖) M]
  linarith [hM v hv_compl]

/-- Open subset $\Omega \subseteq \mathbb{R}^N$ with compact frontier $\partial \Omega$. -/
def IsCompactFrontierOpenDomain {N : ℕ} (Ω : Set ℝ^[N]) : Prop := IsOpen Ω ∧ IsCompact (frontier Ω)

/-- Definitional equality for `TauCeti.IsCompactFrontierOpenDomain`. -/
theorem isCompactFrontierOpenDomain_def {N : ℕ} (Ω : Set ℝ^[N]) :
    IsCompactFrontierOpenDomain Ω = (IsOpen Ω ∧ IsCompact (frontier Ω)) := by rfl

/-- Characterization of `TauCeti.IsCompactFrontierOpenDomain`: $\Omega$ is open and
$\partial \Omega$ is compact. -/
@[grind =] theorem isCompactFrontierOpenDomain_iff {N : ℕ} {Ω : Set ℝ^[N]} :
    IsCompactFrontierOpenDomain Ω ↔ IsOpen Ω ∧ IsCompact (frontier Ω) := by rfl

/-- An open domain with compact frontier is open. -/
theorem IsCompactFrontierOpenDomain.isOpen {N : ℕ} {Ω : Set ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain Ω) : IsOpen Ω := hΩ.1

/-- An open domain with compact frontier has compact topological frontier. -/
theorem IsCompactFrontierOpenDomain.isCompact_frontier {N : ℕ} {Ω : Set ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain Ω) : IsCompact (frontier Ω) := hΩ.2

/-- An open domain with compact frontier is Borel measurable. -/
theorem IsCompactFrontierOpenDomain.measurableSet {N : ℕ} {Ω : Set ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain Ω) : MeasurableSet Ω := hΩ.1.measurableSet

/-- Every exterior or whole-space domain has compact frontier. -/
theorem IsExteriorOrWholeDomain.isCompactFrontierOpenDomain {N : ℕ} {Ω : Set ℝ^[N]}
    (hΩ : IsExteriorOrWholeDomain Ω) : IsCompactFrontierOpenDomain Ω :=
  ⟨hΩ.isOpen, hΩ.isCompact_compl.of_isClosed_subset isClosed_frontier fun _ hx hxΩ ↦
    hx.2 (hΩ.isOpen.interior_eq.symm ▸ hxΩ)⟩

private def homeomorphFinOne : ℝ ≃ₜ ℝ^[1] :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph

private lemma isCompactFrontierOpenDomain_preimage_fin_one {s : Set ℝ} (hs : IsOpen s)
    (hf : IsCompact (frontier s)) : IsCompactFrontierOpenDomain {x : ℝ^[1] | x 0 ∈ s} := by
  have heq : {x : ℝ^[1] | x 0 ∈ s} = homeomorphFinOne '' s := by
    ext x; exact ⟨fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; rfl⟩, fun ⟨t, ht, htx⟩ ↦ htx ▸ ht⟩
  rw [heq]
  exact ⟨homeomorphFinOne.isOpenMap _ hs,
    homeomorphFinOne.image_frontier s ▸ hf.image homeomorphFinOne.continuous⟩

/-- In dimension $N = 1$, the open upper half-line $\{x \mid a < x_0\}$ has compact frontier. -/
theorem isCompactFrontierOpenDomain_fin_one_gt (a : ℝ) :
    IsCompactFrontierOpenDomain {x : ℝ^[1] | a < x 0} :=
  isCompactFrontierOpenDomain_preimage_fin_one isOpen_Ioi
    (frontier_Ioi (a := a) ▸ isCompact_singleton)

/-- In dimension $N = 1$, the open lower half-line $\{x \mid x_0 < a\}$ has compact frontier. -/
theorem isCompactFrontierOpenDomain_fin_one_lt (a : ℝ) :
    IsCompactFrontierOpenDomain {x : ℝ^[1] | x 0 < a} :=
  isCompactFrontierOpenDomain_preimage_fin_one isOpen_Iio
    (frontier_Iio (a := a) ▸ isCompact_singleton)

/-- For $N \ge 1$, no singleton $\{x_0\} \subseteq \mathbb{R}^N$ is an open domain with compact
frontier. -/
theorem not_isCompactFrontierOpenDomain_singleton {N : ℕ} (hN : 1 ≤ N) (x₀ : ℝ^[N]) :
    ¬ IsCompactFrontierOpenDomain ({x₀} : Set ℝ^[N]) := by
  rintro ⟨hopen, _⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ (mem_singleton x₀)
  let e₀ : ℝ^[N] := PiLp.single 2 ⟨0, hN⟩ (r / 2)
  have he₀_norm : ‖e₀‖ = r / 2 := by rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hmem : x₀ + e₀ ∈ ball x₀ r := by rw [mem_ball, dist_self_add_left, he₀_norm]; linarith
  have heq : e₀ = 0 := add_eq_left.mp (mem_singleton_iff.mp (hball hmem))
  linarith [show ‖e₀‖ = 0 by rw [heq, norm_zero]]

/-- The mass-critical ($L^2$-critical) focusing Schrödinger exponent $2_c(N) = 2 + \frac{4}{N}$. -/
def massCriticalExponent (N : ℕ) : ℝ := 2 + 4 / (N : ℝ)

/-- Definitional equality for `TauCeti.massCriticalExponent`. -/
theorem massCriticalExponent_def (N : ℕ) : massCriticalExponent N = 2 + 4 / (N : ℝ) := by rfl

/-- At $N = 0$, the mass-critical exponent equals $2$ by the division-by-zero convention. -/
@[simp] theorem massCriticalExponent_zero : massCriticalExponent 0 = 2 := by
  simp [massCriticalExponent]

/-- The mass-subcritical scaling exponent $s(N, p) = \frac{2}{N} \frac{p - 2}{2_c(N) - p}$. -/
def massSubcriticalScaleExp (N : ℕ) (p : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ((p - 2) / (massCriticalExponent N - p))

/-- Definitional equality for `TauCeti.massSubcriticalScaleExp`. -/
theorem massSubcriticalScaleExp_def (N : ℕ) (p : ℝ) :
    massSubcriticalScaleExp N p = (2 / (N : ℝ)) * ((p - 2) / (massCriticalExponent N - p)) := by rfl

/-- At $N = 0$, the mass-subcritical scaling exponent vanishes for every $p \in \mathbb{R}$. -/
@[simp] theorem massSubcriticalScaleExp_zero_left (p : ℝ) : massSubcriticalScaleExp 0 p = 0 := by
  simp [massSubcriticalScaleExp]

/-- At the mass-critical threshold $p = 2_c(N)$, the scaling exponent vanishes. -/
@[simp] theorem massSubcriticalScaleExp_self (N : ℕ) :
    massSubcriticalScaleExp N (massCriticalExponent N) = 0 := by simp [massSubcriticalScaleExp]

/-- For $N \ge 1$ and $p \ne 2_c(N)$, the denominator $4 - N(p - 2)$ is nonzero. -/
theorem four_sub_dim_mul_sub_two_ne_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : p ≠ massCriticalExponent N) : 4 - (N : ℝ) * (p - 2) ≠ 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact fun h0 ↦ hp (by rw [massCriticalExponent_def]; field_simp [hN0]; linarith)

/-- Rational formula $s(N, p) = \frac{2(p - 2)}{4 - N(p - 2)}$ for $N \ge 1$. -/
theorem massSubcriticalScaleExp_eq_div {N : ℕ} (hN : 1 ≤ N) (p : ℝ) :
    massSubcriticalScaleExp N p = 2 * (p - 2) / (4 - (N : ℝ) * (p - 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [massSubcriticalScaleExp_def, massCriticalExponent_def]
  have hden : 2 + 4 / (N : ℝ) - p = (4 - (N : ℝ) * (p - 2)) / (N : ℝ) := by
    field_simp [hN0]; ring
  rw [hden, div_div_eq_mul_div, mul_div_assoc']; field_simp [hN0]

/-- Rational identity $1 + s(N, p) = \frac{2p - N(p - 2)}{4 - N(p - 2)}$ for $p \ne 2_c(N)$. -/
theorem one_add_massSubcriticalScaleExp {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : p ≠ massCriticalExponent N) :
    1 + massSubcriticalScaleExp N p = (2 * p - (N : ℝ) * (p - 2)) / (4 - (N : ℝ) * (p - 2)) := by
  rw [massSubcriticalScaleExp_eq_div hN p, one_add_div (four_sub_dim_mul_sub_two_ne_zero hN hp)]
  congr 1; ring

/-- The Sobolev $H^1$-critical exponent $2^*(N) = \frac{2N}{N - 2}$. -/
def sobolevCriticalExp (N : ℕ) : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)

/-- Definitional equality for `TauCeti.sobolevCriticalExp`. -/
theorem sobolevCriticalExp_def (N : ℕ) : sobolevCriticalExp N = 2 * (N : ℝ) / ((N : ℝ) - 2) := by
  rfl

/-- At $N = 0$, `TauCeti.sobolevCriticalExp` equals $0$. -/
@[simp] theorem sobolevCriticalExp_zero : sobolevCriticalExp 0 = 0 := by simp [sobolevCriticalExp]

/-- At $N = 1$, `TauCeti.sobolevCriticalExp` equals $-2$. -/
@[simp] theorem sobolevCriticalExp_one : sobolevCriticalExp 1 = -2 := by
  norm_num [sobolevCriticalExp]

/-- At $N = 2$, `TauCeti.sobolevCriticalExp` equals $0$ by the division-by-zero convention. -/
@[simp] theorem sobolevCriticalExp_two : sobolevCriticalExp 2 = 0 := by
  norm_num [sobolevCriticalExp]

/-- For every $N \ge 1$, the mass-critical exponent satisfies $2 < 2_c(N)$. -/
theorem two_lt_massCriticalExponent {N : ℕ} (hN : 1 ≤ N) : 2 < massCriticalExponent N := by
  rw [massCriticalExponent_def]
  linarith [div_pos (by norm_num : (0 : ℝ) < 4) (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < N)]

/-- For every $N \ge 3$, $2_c(N) < 2^*(N)$. -/
theorem massCriticalExponent_lt_sobolevCriticalExp {N : ℕ} (hN : 3 ≤ N) :
    massCriticalExponent N < sobolevCriticalExp N := by
  rw [massCriticalExponent_def, sobolevCriticalExp_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ N from Nat.cast_le.mpr hN]
  rw [lt_div_iff₀ hN2_pos]
  have hmul : (2 + 4 / (N : ℝ)) * ((N : ℝ) - 2) = 2 * (N : ℝ) - 8 / (N : ℝ) := by
    field_simp [hN_pos.ne']; ring
  linarith [div_pos (by norm_num : (0 : ℝ) < 8) hN_pos]

/-- Mass-subcritical power regime $N \ge 1$ and $2 < p < 2 + \frac{4}{N}$. -/
def IsMassSubcritical (N : ℕ) (p : ℝ) : Prop := 1 ≤ N ∧ 2 < p ∧ p < massCriticalExponent N

/-- Definitional equality for `TauCeti.IsMassSubcritical`. -/
theorem isMassSubcritical_def (N : ℕ) (p : ℝ) :
    IsMassSubcritical N p = (1 ≤ N ∧ 2 < p ∧ p < massCriticalExponent N) := by rfl

/-- Characterization of `TauCeti.IsMassSubcritical`: $N \ge 1$ and $2 < p < 2_c(N)$. -/
@[grind =] theorem isMassSubcritical_iff {N : ℕ} {p : ℝ} :
    IsMassSubcritical N p ↔ 1 ≤ N ∧ 2 < p ∧ p < massCriticalExponent N := by rfl

/-- In the mass-subcritical regime, $4 - N(p - 2) > 0$. -/
theorem IsMassSubcritical.four_sub_dim_mul_sub_two_pos {N : ℕ} {p : ℝ}
    (h : IsMassSubcritical N p) : 0 < 4 - (N : ℝ) * (p - 2) := by
  rcases h with ⟨hN, _, hpc⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [massCriticalExponent_def] at hpc
  linarith [(lt_div_iff₀ hN_pos).mp (show p - 2 < 4 / (N : ℝ) by linarith)]

/-- In the mass-subcritical regime, $s(N, p) > 0$. -/
theorem IsMassSubcritical.massSubcriticalScaleExp_pos {N : ℕ} {p : ℝ}
    (h : IsMassSubcritical N p) : 0 < massSubcriticalScaleExp N p := by
  rcases h with ⟨hN, hp2, hpc⟩
  rw [massSubcriticalScaleExp_def]
  exact mul_pos (div_pos zero_lt_two (Nat.cast_pos.mpr (by omega)))
    (div_pos (sub_pos.mpr hp2) (sub_pos.mpr hpc))

/-- In the mass-subcritical regime, $\frac{1}{p - 2} - \frac{N - 1}{4} > 0$. -/
theorem IsMassSubcritical.inv_sub_two_sub_dim_div_four_pos {N : ℕ} {p : ℝ}
    (h : IsMassSubcritical N p) : 0 < 1 / (p - 2) - ((N : ℝ) - 1) / 4 := by
  have h4 := h.four_sub_dim_mul_sub_two_pos
  have hp_sub : 0 < p - 2 := sub_pos.mpr h.2.1
  rw [sub_pos, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hp_sub]; nlinarith

/-- For every $N \ge 1$, $p = 2 + \frac{2}{N}$ is mass-subcritical. -/
theorem isMassSubcritical_two_add_two_div {N : ℕ} (hN : 1 ≤ N) :
    IsMassSubcritical N (2 + 2 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine ⟨hN, by linarith [div_pos zero_lt_two hN_pos], ?_⟩
  rw [massCriticalExponent_def]
  linarith [div_lt_div_of_pos_right (by norm_num : (2 : ℝ) < 4) hN_pos]

/-- The endpoint $p = 2$ is never mass-subcritical. -/
theorem not_isMassSubcritical_two (N : ℕ) : ¬ IsMassSubcritical N 2 := by
  simp [isMassSubcritical_iff]

/-- No exponent $p \in \mathbb{R}$ is mass-subcritical in dimension $N = 0$. -/
theorem not_isMassSubcritical_zero (p : ℝ) : ¬ IsMassSubcritical 0 p := by
  simp [isMassSubcritical_iff]

/-- Energy-subcritical ($H^1$-subcritical) power regime: $N \ge 1$, $2 < p$, and
$p < \frac{2N}{N - 2}$ whenever $N \ge 3$. -/
def IsEnergySubcritical (N : ℕ) (p : ℝ) : Prop :=
  1 ≤ N ∧ 2 < p ∧ (3 ≤ N → p < sobolevCriticalExp N)

/-- Definitional equality for `TauCeti.IsEnergySubcritical`. -/
theorem isEnergySubcritical_def (N : ℕ) (p : ℝ) :
    IsEnergySubcritical N p = (1 ≤ N ∧ 2 < p ∧ (3 ≤ N → p < sobolevCriticalExp N)) := by rfl

/-- Characterization of `TauCeti.IsEnergySubcritical`: $N \ge 1$, $2 < p$, and
$p < 2^*(N)$ whenever $N \ge 3$. -/
@[grind =] theorem isEnergySubcritical_iff {N : ℕ} {p : ℝ} :
    IsEnergySubcritical N p ↔ 1 ≤ N ∧ 2 < p ∧ (3 ≤ N → p < sobolevCriticalExp N) := by rfl

/-- Every mass-subcritical pair $(N, p)$ is energy-subcritical. -/
theorem IsMassSubcritical.isEnergySubcritical {N : ℕ} {p : ℝ} (h : IsMassSubcritical N p) :
    IsEnergySubcritical N p :=
  ⟨h.1, h.2.1, fun hN3 ↦ h.2.2.trans (massCriticalExponent_lt_sobolevCriticalExp hN3)⟩

/-- For every $N \ge 1$, $p = 2 + \frac{2}{N}$ is energy-subcritical. -/
theorem isEnergySubcritical_two_add_two_div {N : ℕ} (hN : 1 ≤ N) :
    IsEnergySubcritical N (2 + 2 / (N : ℝ)) :=
  (isMassSubcritical_two_add_two_div hN).isEnergySubcritical

/-- The endpoint $p = 2$ is never energy-subcritical. -/
theorem not_isEnergySubcritical_two (N : ℕ) : ¬ IsEnergySubcritical N 2 := by
  simp [isEnergySubcritical_iff]

/-- No exponent $p \in \mathbb{R}$ is energy-subcritical in dimension $N = 0$. -/
theorem not_isEnergySubcritical_zero (p : ℝ) : ¬ IsEnergySubcritical 0 p := by
  simp [isEnergySubcritical_iff]

end DomainsAndExponents

end TauCeti
