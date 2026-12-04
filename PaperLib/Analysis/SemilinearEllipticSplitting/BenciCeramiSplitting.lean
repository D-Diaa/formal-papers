module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.ProfileSplitting

import PaperLib.Analysis.SemilinearEllipticSplitting.AutonomousGroundState
import PaperLib.Analysis.SemilinearEllipticSplitting.BubbleExtraction

/-!
# Benci--Cerami Profile-Splitting Theorem and Precompactness Corollaries

Pure-proof under standard Lean axioms of the Benci--Cerami / Struwe Palais--Smale
profile-splitting theorem for stationary
focusing nonlinear Schrödinger actions on open domains $\Omega \subseteq \mathbb{R}^N$ with compact
topological frontier $\partial \Omega$, together with its standard consequences (exterior,
whole-space, half-line, dual-norm, and Banach Fréchet specializations, negative-level exclusion,
and ground-state action quantization / sub-ground-state strong $H_0^1(\Omega)$ precompactness).

## Main declarations

* `TauCeti.benciCerami_profileSplitting`: theorem under standard Lean axioms establishing
  Benci--Cerami multi-bubble
  profile decomposition for every energy-subcritical weak Palais--Smale sequence at positive
  frequency $\lambda > 0$ on a compact-frontier open domain $\Omega \subseteq \mathbb{R}^N$ with an
  admissible potential $V$.
* `TauCeti.schrodingerAction_eq_of_isWeakSchrodingerSol`,
  `TauCeti.schrodingerAction_nonneg_of_isWeakSchrodingerSol`,
  `TauCeti.IsBenciCeramiDecompAt.level_nonneg`: proved under standard Lean axioms, Nehari action
  formula and nonnegativity.
* `TauCeti.benciCerami_profileSplitting_of_isExteriorOrWholeDomain`,
  `TauCeti.benciCerami_profileSplitting_fin_one_halfLine`: unconditional exterior, whole-space,
  and one-dimensional upper/lower half-line profile-splitting specializations.
* `TauCeti.benciCerami_profileSplitting_of_dual_tendsto_zero`,
  `TauCeti.benciCerami_profileSplitting_of_hasFDerivAt`: unconditional dual-operator and Banach
  Fréchet Palais--Smale profile-splitting specializations on compact-frontier domains.
* `TauCeti.not_isWeakPalaisSmaleSeq_of_level_neg`,
  `TauCeti.exists_groundStateAction_benciCerami_quantization`,
  `TauCeti.exists_subGroundState_tendsto_subseq`: negative-level exclusion, action quantization
  $c \ge E_\lambda(u_0) + h\,c_\infty(\lambda) \ge h\,c_\infty(\lambda) \ge 0$, and unconditional
  sub-ground-state strong $H_0^1(\Omega)$ precompactness.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric PaperLib Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Benci--Cerami profile-splitting theorem -/

section ProfileSplittingTheorem

/-- **Benci--Cerami Palais--Smale profile splitting** (Benci--Cerami 1987, *Arch. Ration. Mech.
Anal.* 99, 283--300, Lemma 3.1; Struwe 1984, *Math. Z.* 187, 511--517; Struwe 2008, *Variational
Methods*, Theorem III.3.1; Lions 1984): for every energy-subcritical pair $(N, p)$, open domain
$\Omega \subseteq \mathbb{R}^N$ with compact topological frontier $\partial \Omega$, frequency
$\lambda > 0$, level $c \in \mathbb{R}$, admissible potential $V : \mathbb{R}^N \to \mathbb{R}$ at
some $q \in [1, \infty]$, and weak Palais--Smale sequence $(u_n)_{n \in \mathbb{N}} \subset
H_0^1(\Omega)$ for $E_\lambda$ at level $c$, there exists a multi-bubble Benci--Cerami profile
decomposition of $(u_n)$ at level $c$. -/
theorem benciCerami_profileSplitting {N : ℕ} {Omega : Opens ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain (Omega : Set ℝ^[N])) {p : ℝ}
    (hp : IsEnergySubcritical N p) {lam : ℝ} (hlam : 0 < lam) {c : ℝ} {q : ℝ≥0∞}
    {V : ℝ^[N] → ℝ} (hV : IsAdmissiblePotential q V) {u : ℕ → H₀¹(Omega)}
    (hu : IsWeakPalaisSmaleSeq Omega p lam c V u) :
    HasBenciCeramiDecomp Omega p lam c V u :=
  benciCerami_profileSplitting_proof hΩ hp hlam hV hu

end ProfileSplittingTheorem

/-! ### Under standard Lean axioms, action nonnegativity helpers -/

section StandardAxiomsActionNonneg

/-- Under standard Lean axioms, action identity along the Nehari manifold: for every $p > 2$,
$\lambda \in
\mathbb{R}$, potential $V : \mathbb{R}^N \to \mathbb{R}$, and weak solution $u \in H_0^1(\Omega)$
of $-\Delta u + \lambda u + V u = |u|^{p-2} u$, one has
$E_\lambda(u) = \frac{p - 2}{2 p} \int_\Omega |u|^p \, dx$. -/
theorem schrodingerAction_eq_of_isWeakSchrodingerSol {N : ℕ} {Omega : Opens ℝ^[N]}
    {p lam : ℝ} (hp : 2 < p) {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)}
    (hsol : IsWeakSchrodingerSol Omega p lam V u) :
    schrodingerAction Omega p lam V u =
      ((p - 2) / (2 * p)) * ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  obtain ⟨_, _, hneh⟩ := hsol.nehari_eq hp
  rw [schrodingerAction_def, schrodingerEnergy_def]
  have hcoeff : (1 / 2 : ℝ) - 1 / p = (p - 2) / (2 * p) := by
    field_simp [hp0.ne']
  linear_combination (1 / 2 : ℝ) * hneh +
    (∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p) * hcoeff

/-- Under standard Lean axioms, action nonnegativity along the Nehari manifold: for every $p > 2$,
$\lambda \in
\mathbb{R}$, potential $V : \mathbb{R}^N \to \mathbb{R}$, and weak solution $u \in H_0^1(\Omega)$
of $-\Delta u + \lambda u + V u = |u|^{p-2} u$, one has $0 \le E_\lambda(u)$. -/
theorem schrodingerAction_nonneg_of_isWeakSchrodingerSol {N : ℕ} {Omega : Opens ℝ^[N]}
    {p lam : ℝ} (hp : 2 < p) {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)}
    (hsol : IsWeakSchrodingerSol Omega p lam V u) :
    0 ≤ schrodingerAction Omega p lam V u := by
  rw [schrodingerAction_eq_of_isWeakSchrodingerSol hp hsol]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hp.le) (by linarith))
    (setIntegral_nonneg Omega.isOpen.measurableSet fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- Under standard Lean axioms, level nonnegativity: whenever $p > 2$, any Benci--Cerami profile
decomposition of
$(u_n)$ at level $c$ forces $0 \le c$. -/
theorem IsBenciCeramiDecompAt.level_nonneg {N : ℕ} {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    (hp : 2 < p) {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {k : ℕ → ℕ} {u₀ : H₀¹(Omega)} {h : ℕ}
    {w : Fin h → H₀¹(⊤Ω[N])} {y : ℕ → Fin h → ℝ^[N]}
    (hdec : IsBenciCeramiDecompAt Omega p lam c V u k u₀ h w y) :
    0 ≤ c := by
  obtain ⟨_, hu₀, hw, _, _, _, hc, _⟩ := isBenciCeramiDecompAt_iff.mp hdec
  rw [hc]
  refine add_nonneg (schrodingerAction_nonneg_of_isWeakSchrodingerSol hp hu₀)
    (Finset.sum_nonneg fun j _ ↦ ?_)
  rw [← schrodingerAction_zero_pot]
  exact schrodingerAction_nonneg_of_isWeakSchrodingerSol hp (isAutonomousLimitSol_iff.mp (hw j).2)

end StandardAxiomsActionNonneg

/-! ### Unconditional profile-splitting corollaries and sub-threshold precompactness -/

section ProfileSplittingCorollaries

/-- Exterior-domain and whole-space specialization of `TauCeti.benciCerami_profileSplitting`. -/
theorem benciCerami_profileSplitting_of_isExteriorOrWholeDomain {N : ℕ} {Omega : Opens ℝ^[N]}
    (hΩ : IsExteriorOrWholeDomain (Omega : Set ℝ^[N])) {p : ℝ}
    (hp : IsEnergySubcritical N p) {lam : ℝ} (hlam : 0 < lam) {c : ℝ} {q : ℝ≥0∞}
    {V : ℝ^[N] → ℝ} (hV : IsAdmissiblePotential q V) {u : ℕ → H₀¹(Omega)}
    (hu : IsWeakPalaisSmaleSeq Omega p lam c V u) :
    HasBenciCeramiDecomp Omega p lam c V u :=
  benciCerami_profileSplitting hΩ.isCompactFrontierOpenDomain hp hlam hV hu

/-- One-dimensional upper and lower open half-line specialization of
`TauCeti.benciCerami_profileSplitting` on $\{x \in \mathbb{R}^1 \mid a < x_0\}$ and
$\{x \in \mathbb{R}^1 \mid x_0 < a\}$. -/
theorem benciCerami_profileSplitting_fin_one_halfLine (a : ℝ) {p : ℝ}
    (hp : IsEnergySubcritical 1 p) {lam : ℝ} (hlam : 0 < lam) {c : ℝ} {q : ℝ≥0∞}
    {V : ℝ^[1] → ℝ} (hV : IsAdmissiblePotential q V) :
    (∀ u : ℕ → H₀¹(⟨{x : ℝ^[1] | a < x 0}, (isCompactFrontierOpenDomain_fin_one_gt a).isOpen⟩),
      IsWeakPalaisSmaleSeq
        ⟨{x : ℝ^[1] | a < x 0}, (isCompactFrontierOpenDomain_fin_one_gt a).isOpen⟩ p lam c V u →
      HasBenciCeramiDecomp
        ⟨{x : ℝ^[1] | a < x 0}, (isCompactFrontierOpenDomain_fin_one_gt a).isOpen⟩ p lam c V u) ∧
    (∀ u : ℕ → H₀¹(⟨{x : ℝ^[1] | x 0 < a}, (isCompactFrontierOpenDomain_fin_one_lt a).isOpen⟩),
      IsWeakPalaisSmaleSeq
        ⟨{x : ℝ^[1] | x 0 < a}, (isCompactFrontierOpenDomain_fin_one_lt a).isOpen⟩ p lam c V u →
      HasBenciCeramiDecomp
        ⟨{x : ℝ^[1] | x 0 < a}, (isCompactFrontierOpenDomain_fin_one_lt a).isOpen⟩ p lam c V u) :=
  ⟨fun _ hu ↦ benciCerami_profileSplitting (isCompactFrontierOpenDomain_fin_one_gt a) hp hlam hV hu,
   fun _ hu ↦ benciCerami_profileSplitting (isCompactFrontierOpenDomain_fin_one_lt a) hp hlam hV hu⟩

/-- Unconditional dual-norm Benci--Cerami profile splitting (`L²`-inner-product form) on an open
domain $\Omega \subseteq \mathbb{R}^N$ with compact frontier. -/
theorem benciCerami_profileSplitting_of_dual_tendsto_zero {N : ℕ} {Omega : Opens ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain (Omega : Set ℝ^[N])) {p : ℝ}
    (hp : IsEnergySubcritical N p) {lam : ℝ} (hlam : 0 < lam) {c : ℝ} {q : ℝ≥0∞}
    {V : ℝ^[N] → ℝ} (hV : IsAdmissiblePotential q V) {u : ℕ → H₀¹(Omega)}
    {I' : H₀¹(Omega) → StrongDual ℝ H₀¹(Omega)}
    (hI' : ∀ w v : H₀¹(Omega),
      Integrable (fun x ↦ V x * W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (w : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
      I' w v = ⟪W1p.gradient (w : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
        lam * ⟪W1p.value (w : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
        (∫ x in Omega, V x * W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
        ∫ x in Omega, |W1p.value (w : H¹(Omega)) x| ^ (p - 2) *
          W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
    (hc : Tendsto (fun n ↦ schrodingerAction Omega p lam V (u n)) atTop (𝓝 c))
    (hnorm : Tendsto (fun n ↦ ‖I' (u n)‖) atTop (𝓝 0)) :
    HasBenciCeramiDecomp Omega p lam c V u :=
  benciCerami_profileSplitting hΩ hp hlam hV
    (isWeakPalaisSmaleSeq_of_dual_tendsto_zero hI' hc hnorm)

/-- Unconditional pointwise `HasFDerivAt` Benci--Cerami profile splitting on an open domain
$\Omega \subseteq \mathbb{R}^N$ with compact frontier. -/
theorem benciCerami_profileSplitting_of_hasFDerivAt {N : ℕ} {Omega : Opens ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain (Omega : Set ℝ^[N])) {p : ℝ}
    (hp : IsEnergySubcritical N p) {lam : ℝ} (hlam : 0 < lam) {c : ℝ} {q : ℝ≥0∞}
    {V : ℝ^[N] → ℝ} (hV : IsAdmissiblePotential q V) {u : ℕ → H₀¹(Omega)}
    {D : ℕ → StrongDual ℝ H₀¹(Omega)}
    (hD : ∀ n : ℕ, HasFDerivAt (schrodingerAction Omega p lam V) (D n) (u n))
    (hpair : ∀ (n : ℕ) (v : H₀¹(Omega)),
      Integrable (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
      D n v = ⟪W1p.gradient (u n : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
        lam * ⟪W1p.value (u n : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
        (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
        ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
          W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
    (hc : Tendsto (fun n ↦ schrodingerAction Omega p lam V (u n)) atTop (𝓝 c))
    (hnorm : Tendsto (fun n ↦ ‖D n‖) atTop (𝓝 0)) :
    HasBenciCeramiDecomp Omega p lam c V u :=
  benciCerami_profileSplitting hΩ hp hlam hV (isWeakPalaisSmaleSeq_of_hasFDerivAt hD hpair hc hnorm)

/-- Negative-level exclusion: on an open domain $\Omega \subseteq \mathbb{R}^N$ with compact
frontier, for energy-subcritical $(N, p)$, $\lambda > 0$, admissible $V$, and $c < 0$, no weak
Palais--Smale sequence for $E_\lambda$ at level $c$ exists in $H_0^1(\Omega)$. -/
theorem not_isWeakPalaisSmaleSeq_of_level_neg {N : ℕ} {Omega : Opens ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain (Omega : Set ℝ^[N])) {p : ℝ}
    (hp : IsEnergySubcritical N p) {lam : ℝ} (hlam : 0 < lam) {c : ℝ} (hc : c < 0)
    {q : ℝ≥0∞} {V : ℝ^[N] → ℝ} (hV : IsAdmissiblePotential q V) (u : ℕ → H₀¹(Omega)) :
    ¬ IsWeakPalaisSmaleSeq Omega p lam c V u := fun hu ↦ by
  obtain ⟨k, u₀, h, w, y, hdec⟩ :=
    hasBenciCeramiDecomp_iff.mp (benciCerami_profileSplitting hΩ hp hlam hV hu)
  have hnonneg : 0 ≤ c :=
    IsBenciCeramiDecompAt.level_nonneg (isEnergySubcritical_iff.mp hp).2.1 hdec
  linarith

/-- Action quantization and sub-ground-state zero-bubble collapse: for every energy-subcritical
pair $(N, p)$ and frequency $\lambda > 0$, there exists the exact autonomous fixed-frequency
ground-state action level $c_\infty(\lambda) = E_{\lambda,\infty}(w_\lambda) > 0$ minimizing
$E_{\lambda,\infty}$ on $\mathcal{N}_{\lambda,\infty}(\mathbb{R}^N)$ (attained by a nonzero
autonomous ground state $w_\lambda$) such that for every open domain
$\Omega \subseteq \mathbb{R}^N$, potential $V : \mathbb{R}^N \to \mathbb{R}$, level $c \in
\mathbb{R}$, sequence $(u_n) \subset H_0^1(\Omega)$, and Benci--Cerami profile decomposition
$(k, u_0, h, w, y)$:
(1) $E_\lambda(u_0) \ge 0$ and $E_{\lambda,\infty}(w_j) \ge c_\infty(\lambda)$ for all $j$;
(2) $c \ge E_\lambda(u_0) + h\,c_\infty(\lambda) \ge h\,c_\infty(\lambda) \ge 0$;
(3) whenever $c < E_\lambda(u_0) + c_\infty(\lambda)$ (in particular whenever
$c < c_\infty(\lambda)$), necessarily $h = 0$, $E_\lambda(u_0) = c$, and
$u_{k(n)} \to u_0$ strongly in $H_0^1(\Omega)$. -/
@[megatheorem_corollary]
theorem exists_groundStateAction_benciCerami_quantization {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) :
    ∃ c_inf : ℝ, 0 < c_inf ∧
      c_inf = sInf (autonomousAction ⊤Ω[N] p lam ''
        {v : H₀¹(⊤Ω[N]) | IsMassNehariMember ⊤Ω[N] p lam 0 v}) ∧
      (∃ w_gs : H₀¹(⊤Ω[N]),
        w_gs ≠ 0 ∧
        IsAutonomousLimitSol p lam w_gs ∧
        IsMassNehariMember ⊤Ω[N] p lam 0 w_gs ∧
        autonomousAction ⊤Ω[N] p lam w_gs = c_inf ∧
        ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
          c_inf ≤ autonomousAction ⊤Ω[N] p lam v) ∧
      ∀ {Omega : Opens ℝ^[N]} {c : ℝ} {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)}
        {k : ℕ → ℕ} {u₀ : H₀¹(Omega)} {h : ℕ} {w : Fin h → H₀¹(⊤Ω[N])}
        {y : ℕ → Fin h → ℝ^[N]},
        IsBenciCeramiDecompAt Omega p lam c V u k u₀ h w y →
        0 ≤ schrodingerAction Omega p lam V u₀ ∧
        (∀ j : Fin h, c_inf ≤ autonomousAction ⊤Ω[N] p lam (w j)) ∧
        schrodingerAction Omega p lam V u₀ + (h : ℝ) * c_inf ≤ c ∧
        (h : ℝ) * c_inf ≤ c ∧
        (c < schrodingerAction Omega p lam V u₀ + c_inf →
          h = 0 ∧ schrodingerAction Omega p lam V u₀ = c ∧ Tendsto (u ∘ k) atTop (𝓝 u₀)) ∧
        (c < c_inf →
          h = 0 ∧ schrodingerAction Omega p lam V u₀ = c ∧ Tendsto (u ∘ k) atTop (𝓝 u₀)) := by
  have hgs0 := exists_fixedFreq_nehari_action_lowerBound hp hlam
  obtain ⟨w_gs, _, hgs⟩ := hgs0
  have hw_ne : w_gs ≠ 0 := hgs.1
  have hw_sol_gs : IsAutonomousLimitSol p lam w_gs := hgs.2.2.1
  have hw_min_le : ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
      autonomousAction ⊤Ω[N] p lam w_gs ≤ autonomousAction ⊤Ω[N] p lam v :=
    fun v hv ↦ (hgs.2.2.2.2.2.2.1 v hv).1
  have hw_pos : 0 < autonomousAction ⊤Ω[N] p lam w_gs := hgs.2.2.2.2.2.2.2.2.1
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  obtain ⟨hV_gs, hp_gs, hneh_gs⟩ := (isAutonomousLimitSol_iff.mp hw_sol_gs).nehari_eq hp2
  have hw_gs_neh : IsMassNehariMember ⊤Ω[N] p lam 0 w_gs :=
    isMassNehariMember_iff.mpr ⟨hw_ne, hV_gs, hp_gs, hneh_gs⟩
  have hc_sInf : autonomousAction ⊤Ω[N] p lam w_gs =
      sInf (autonomousAction ⊤Ω[N] p lam ''
        {v : H₀¹(⊤Ω[N]) | IsMassNehariMember ⊤Ω[N] p lam 0 v}) := by
    refine (IsLeast.csInf_eq ?_).symm
    refine ⟨⟨w_gs, hw_gs_neh, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hw_min_le v hv
  refine ⟨autonomousAction ⊤Ω[N] p lam w_gs, hw_pos, hc_sInf,
    ⟨w_gs, hw_ne, hw_sol_gs, hw_gs_neh, rfl, hw_min_le⟩, ?_⟩
  intro Omega c V u k u₀ h w y hdec
  have hdec' := isBenciCeramiDecompAt_iff.mp hdec
  have hu₀_sol := hdec'.2.1
  have hw_sol := hdec'.2.2.1
  have hc_eq := hdec'.2.2.2.2.2.2.1
  have hu₀_nonneg : 0 ≤ schrodingerAction Omega p lam V u₀ :=
    schrodingerAction_nonneg_of_isWeakSchrodingerSol hp2 hu₀_sol
  have hw_ge : ∀ j : Fin h,
      autonomousAction ⊤Ω[N] p lam w_gs ≤ autonomousAction ⊤Ω[N] p lam (w j) := fun j ↦ by
    have hwj := hw_sol j
    obtain ⟨hV_int, hp_int, hneh⟩ := (isAutonomousLimitSol_iff.mp hwj.2).nehari_eq hp2
    exact hw_min_le (w j) (isMassNehariMember_iff.mpr ⟨hwj.1, hV_int, hp_int, hneh⟩)
  have hsum_ge : (h : ℝ) * autonomousAction ⊤Ω[N] p lam w_gs ≤
      ∑ j : Fin h, autonomousAction ⊤Ω[N] p lam (w j) := by
    calc
      (h : ℝ) * autonomousAction ⊤Ω[N] p lam w_gs
          = ∑ _j : Fin h, autonomousAction ⊤Ω[N] p lam w_gs := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin h, autonomousAction ⊤Ω[N] p lam (w j) :=
            Finset.sum_le_sum fun j _ ↦ hw_ge j
  have hquant : schrodingerAction Omega p lam V u₀ + (h : ℝ) * autonomousAction ⊤Ω[N] p lam w_gs ≤
      c := by
    linarith
  have hcollapse : c < schrodingerAction Omega p lam V u₀ + autonomousAction ⊤Ω[N] p lam w_gs →
      h = 0 ∧ schrodingerAction Omega p lam V u₀ = c ∧ Tendsto (u ∘ k) atTop (𝓝 u₀) := by
    intro hlt
    have hh_zero : h = 0 := by
      by_contra hh_ne
      have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hh_ne)
      have hmul : autonomousAction ⊤Ω[N] p lam w_gs ≤
          (h : ℝ) * autonomousAction ⊤Ω[N] p lam w_gs := by
        nlinarith
      linarith
    subst hh_zero
    have hc0 : schrodingerAction Omega p lam V u₀ = c := by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hc_eq.symm
    exact ⟨rfl, hc0, hdec.tendsto_subseq_of_zero_bubbles⟩
  exact ⟨hu₀_nonneg, hw_ge, hquant, by linarith, hcollapse, fun hlt ↦ hcollapse (by linarith)⟩

/-- Unconditional sub-ground-state strong $H_0^1(\Omega)$ precompactness: for every
energy-subcritical pair $(N, p)$ and frequency $\lambda > 0$, there exists the exact autonomous
fixed-frequency ground-state action threshold $c_\infty(\lambda) = E_{\lambda,\infty}(w_\lambda)$
($> 0$, minimizing $E_{\lambda,\infty}$ on $\mathcal{N}_{\lambda,\infty}(\mathbb{R}^N)$ and
attained by a nonzero autonomous ground state $w_\lambda$) such that on every open domain
$\Omega \subseteq \mathbb{R}^N$ with compact frontier and every admissible potential $V$, every
weak Palais--Smale sequence $(u_n) \subset H_0^1(\Omega)$ at level $c < c_\infty(\lambda)$ admits
a strictly increasing subsequence converging strongly in $H_0^1(\Omega)$ to a weak solution
$u_0 \in H_0^1(\Omega)$ with $E_\lambda(u_0) = c$. -/
@[megatheorem_corollary]
theorem exists_subGroundState_tendsto_subseq {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) :
    ∃ c_inf : ℝ, 0 < c_inf ∧
      c_inf = sInf (autonomousAction ⊤Ω[N] p lam ''
        {v : H₀¹(⊤Ω[N]) | IsMassNehariMember ⊤Ω[N] p lam 0 v}) ∧
      (∃ w_gs : H₀¹(⊤Ω[N]),
        w_gs ≠ 0 ∧
        IsAutonomousLimitSol p lam w_gs ∧
        IsMassNehariMember ⊤Ω[N] p lam 0 w_gs ∧
        autonomousAction ⊤Ω[N] p lam w_gs = c_inf ∧
        ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
          c_inf ≤ autonomousAction ⊤Ω[N] p lam v) ∧
      ∀ {Omega : Opens ℝ^[N]}, IsCompactFrontierOpenDomain (Omega : Set ℝ^[N]) →
        ∀ {c : ℝ}, c < c_inf →
          ∀ {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}, IsAdmissiblePotential q V →
            ∀ {u : ℕ → H₀¹(Omega)}, IsWeakPalaisSmaleSeq Omega p lam c V u →
              ∃ (k : ℕ → ℕ) (u₀ : H₀¹(Omega)),
                StrictMono k ∧
                IsWeakSchrodingerSol Omega p lam V u₀ ∧
                schrodingerAction Omega p lam V u₀ = c ∧
                Tendsto (u ∘ k) atTop (𝓝 u₀) := by
  have hq0 := exists_groundStateAction_benciCerami_quantization hp hlam
  obtain ⟨c_inf, hq⟩ := hq0
  refine ⟨c_inf, hq.1, hq.2.1, hq.2.2.1, ?_⟩
  intro Omega hΩ c hc q V hV u hu
  have hdec0 := hasBenciCeramiDecomp_iff.mp (benciCerami_profileSplitting hΩ hp hlam hV hu)
  obtain ⟨k, u₀, h, w, y, hdec⟩ := hdec0
  have hcol := (hq.2.2.2 hdec).2.2.2.2.2 hc
  have hdec' := isBenciCeramiDecompAt_iff.mp hdec
  exact ⟨k, u₀, hdec'.1, hdec'.2.1, hcol.2.1, hcol.2.2⟩

end ProfileSplittingCorollaries

end TauCeti
