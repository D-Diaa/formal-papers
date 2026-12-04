module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy
public import PaperLib.Analysis.Variational.Ekeland

/-!
# Admissible Potentials, Palais--Smale Sequences, and Benci--Cerami Profile Splitting

Admissible nonnegative potentials, weak-formulation Palais--Smale sequences, multi-bubble
Benci--Cerami profile decompositions, zero-bubble strong $H_0^1(\Omega)$ precompactness, and dual
and Banach Fréchet Palais--Smale bridges for stationary focusing nonlinear Schrödinger equations
$-\Delta u + \lambda u + V(x) u = |u|^{p-2} u$ on homogeneous Dirichlet Sobolev spaces
$H_0^1(\Omega) = W_0^{1,2}(\Omega)$.

## Main declarations

* `PaperLib.IsAdmissiblePotential`: nonnegative potentials $V \in L^q(\mathbb{R}^N)$ at admissible
  exponents $q \ge \max(N / 2, 1)$ ($q \ne 1$ when $N = 2$, and $V(x) \to 0$ as $\|x\| \to \infty$
  when $q = \infty$).
* `PaperLib.IsWeakPalaisSmaleSeq`: weak-formulation Palais--Smale sequences for
  `TauCeti.schrodingerAction` at level $c$ in $H_0^1(\Omega)$.
* `PaperLib.IsBenciCeramiDecompAt`, `PaperLib.HasBenciCeramiDecomp`: multi-bubble Benci--Cerami
  profile decompositions in $H^1(\mathbb{R}^N)$ with action and $L^2$-mass splitting.
* `PaperLib.IsBenciCeramiDecompAt.tendsto_norm_sub_zero_of_zero_bubbles`: unconditional strong
  $H_0^1(\Omega)$ convergence $u_{k(n)} \to u_0$ when the bubble count is $h = 0$.
* `PaperLib.isWeakPalaisSmaleSeq_of_dual_tendsto_zero`,
  `PaperLib.IsPalaisSmaleSeqAt.isWeakPalaisSmaleSeq`,
  `PaperLib.isWeakPalaisSmaleSeq_of_hasFDerivAt`: dual-operator and Banach Fréchet Palais--Smale
  bridges into `PaperLib.IsWeakPalaisSmaleSeq`.
-/

public section
noncomputable section

namespace PaperLib

open Bornology Filter _root_.MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Admissible potentials, weak Palais--Smale sequences, and Benci--Cerami decompositions -/

section Definitions

variable {N : ℕ}

/-- Admissible nonnegative potential $V : \mathbb{R}^N \to \mathbb{R}$ at exponent
$q \in [1, \infty]$: $q \ge \max(N / 2, 1)$, $q \ne 1$ when $N = 2$, $V \in L^q(\mathbb{R}^N)$,
$V \ge 0$ a.e. on $\mathbb{R}^N$, and $\lim_{\|x\| \to \infty} V(x) = 0$ when $q = \infty$. -/
def IsAdmissiblePotential (q : ℝ≥0∞) (V : ℝ^[N] → ℝ) : Prop :=
  max (ENNReal.ofReal ((N : ℝ) / 2)) 1 ≤ q ∧
    (N = 2 → q ≠ 1) ∧
    MemLp V q volume ∧
    (∀ᵐ x ∂volume, 0 ≤ V x) ∧
    (q = ⊤ → Tendsto V (cobounded ℝ^[N]) (𝓝 0))

/-- Characterization of an admissible nonnegative potential `PaperLib.IsAdmissiblePotential`. -/
@[grind =] theorem isAdmissiblePotential_iff {q : ℝ≥0∞} {V : ℝ^[N] → ℝ} :
    IsAdmissiblePotential q V ↔
      max (ENNReal.ofReal ((N : ℝ) / 2)) 1 ≤ q ∧
        (N = 2 → q ≠ 1) ∧
        MemLp V q volume ∧
        (∀ᵐ x ∂volume, 0 ≤ V x) ∧
        (q = ⊤ → Tendsto V (cobounded ℝ^[N]) (𝓝 0)) := by rfl

/-- The integrability exponent $q$ of an admissible potential satisfies $1 \le q$. -/
theorem IsAdmissiblePotential.one_le {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) : 1 ≤ q :=
  (le_max_right _ _).trans hV.1

/-- The integrability exponent $q$ of an admissible potential satisfies $N / 2 \le q$. -/
theorem IsAdmissiblePotential.ofReal_dim_div_two_le {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) : ENNReal.ofReal ((N : ℝ) / 2) ≤ q :=
  (le_max_left _ _).trans hV.1

/-- An admissible potential belongs to $L^q(\mathbb{R}^N)$. -/
theorem IsAdmissiblePotential.memLp {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) : MemLp V q volume :=
  hV.2.2.1

/-- An admissible potential is almost everywhere nonnegative on $\mathbb{R}^N$. -/
theorem IsAdmissiblePotential.ae_nonneg {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) : ∀ᵐ x ∂volume, 0 ≤ V x :=
  hV.2.2.2.1

/-- An admissible potential is almost everywhere nonnegative on every open subset
$\Omega \subseteq \mathbb{R}^N$. -/
theorem IsAdmissiblePotential.ae_nonneg_restrict {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) (Omega : Opens ℝ^[N]) :
    ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x :=
  ae_restrict_of_ae hV.ae_nonneg

/-- An admissible potential at $q = \infty$ vanishes along the cobounded filter on
$\mathbb{R}^N$. -/
theorem IsAdmissiblePotential.tendsto_cobounded {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) (hq : q = ⊤) :
    Tendsto V (cobounded ℝ^[N]) (𝓝 0) :=
  hV.2.2.2.2 hq

/-- Characterization of `PaperLib.IsAdmissiblePotential` expressing the $q = \infty$ decay condition
in explicit norm-coercive $\varepsilon$-$R$ form $\lim_{\|x\| \to \infty} V(x) = 0$. -/
theorem isAdmissiblePotential_iff_forall_norm_ge {q : ℝ≥0∞} {V : ℝ^[N] → ℝ} :
    IsAdmissiblePotential q V ↔
      max (ENNReal.ofReal ((N : ℝ) / 2)) 1 ≤ q ∧
        (N = 2 → q ≠ 1) ∧
        MemLp V q volume ∧
        (∀ᵐ x ∂volume, 0 ≤ V x) ∧
        (q = ⊤ → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : ℝ^[N], R ≤ ‖x‖ → |V x| < ε) := by
  rw [isAdmissiblePotential_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [(hasBasis_cobounded_norm (E := ℝ^[N])).tendsto_iff Metric.nhds_basis_ball]
  simp only [true_and, mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, sub_zero]

/-- Weak-formulation Palais--Smale sequence $(u_n)_{n \in \mathbb{N}} \subset H_0^1(\Omega)$ for
`TauCeti.schrodingerAction` at level $c \in \mathbb{R}$. -/
def IsWeakPalaisSmaleSeq (Omega : Opens ℝ^[N]) (p lam c : ℝ) (V : ℝ^[N] → ℝ)
    (u : ℕ → H₀¹(Omega)) : Prop :=
  Tendsto (fun n ↦ schrodingerAction Omega p lam V (u n)) atTop (𝓝 c) ∧
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (v : H₀¹(Omega)),
        Integrable (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
          (volume.restrict Omega) ∧
        Integrable (fun x ↦ |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
          W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
          (volume.restrict Omega) ∧
        |⟪W1p.gradient (u n : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
          lam * ⟪W1p.value (u n : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
          (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
          ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
            W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x| ≤ ε n * ‖v‖

/-- Characterization of a weak-formulation Palais--Smale sequence
`PaperLib.IsWeakPalaisSmaleSeq`. -/
@[grind =] theorem isWeakPalaisSmaleSeq_iff {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} :
    IsWeakPalaisSmaleSeq Omega p lam c V u ↔
      Tendsto (fun n ↦ schrodingerAction Omega p lam V (u n)) atTop (𝓝 c) ∧
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ (n : ℕ) (v : H₀¹(Omega)),
            Integrable (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x *
              W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
            Integrable (fun x ↦ |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
              W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
              (volume.restrict Omega) ∧
            |⟪W1p.gradient (u n : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
              lam * ⟪W1p.value (u n : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
              (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x *
                W1p.value (v : H¹(Omega)) x) -
              ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
                W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x| ≤ ε n * ‖v‖ := by
  rfl

private lemma weak_residual_eq_setIntegral (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ)
    (w v : H₀¹(Omega)) :
    ⟪W1p.gradient (w : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
        lam * ⟪W1p.value (w : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
        (∫ x in Omega, V x * W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
        (∫ x in Omega, |W1p.value (w : H¹(Omega)) x| ^ (p - 2) *
          W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) =
      (∫ x in Omega, ⟪W1p.gradient (w : H¹(Omega)) x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
        lam * (∫ x in Omega, W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) +
        (∫ x in Omega, V x * W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
        ∫ x in Omega, |W1p.value (w : H¹(Omega)) x| ^ (p - 2) *
          W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x := by
  rw [W1p.inner_gradient_eq_setIntegral, W1p.inner_value_eq_setIntegral]

/-- Explicit set-integral characterization of `PaperLib.IsWeakPalaisSmaleSeq` matching the
integral weak-residual pairing over $\Omega$. -/
theorem isWeakPalaisSmaleSeq_iff_setIntegral {Omega : Opens ℝ^[N]} {p lam c : ℝ} {V : ℝ^[N] → ℝ}
    {u : ℕ → H₀¹(Omega)} :
    IsWeakPalaisSmaleSeq Omega p lam c V u ↔
      Tendsto (fun n ↦ schrodingerAction Omega p lam V (u n)) atTop (𝓝 c) ∧
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ (n : ℕ) (v : H₀¹(Omega)),
            Integrable (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x *
              W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
            Integrable (fun x ↦ |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
              W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
              (volume.restrict Omega) ∧
            |(∫ x in Omega,
                ⟪W1p.gradient (u n : H¹(Omega)) x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
              lam * (∫ x in Omega,
                W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) +
              (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x *
                W1p.value (v : H¹(Omega)) x) -
              ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
                W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x| ≤ ε n * ‖v‖ := by
  rw [isWeakPalaisSmaleSeq_iff]
  refine and_congr_right fun _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
    forall₂_congr fun n v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [weak_residual_eq_setIntegral]

/-- The action values $E_\lambda(u_n)$ of a weak Palais--Smale sequence at level $c$ converge to
$c$. -/
theorem IsWeakPalaisSmaleSeq.tendsto_action {Omega : Opens ℝ^[N]} {p lam c : ℝ} {V : ℝ^[N] → ℝ}
    {u : ℕ → H₀¹(Omega)} (hu : IsWeakPalaisSmaleSeq Omega p lam c V u) :
    Tendsto (fun n ↦ schrodingerAction Omega p lam V (u n)) atTop (𝓝 c) :=
  hu.1

/-- The Palais--Smale energy level $c$ of a weak Palais--Smale sequence is unique. -/
theorem IsWeakPalaisSmaleSeq.level_unique {Omega : Opens ℝ^[N]} {p lam c₁ c₂ : ℝ} {V : ℝ^[N] → ℝ}
    {u : ℕ → H₀¹(Omega)} (h₁ : IsWeakPalaisSmaleSeq Omega p lam c₁ V u)
    (h₂ : IsWeakPalaisSmaleSeq Omega p lam c₂ V u) : c₁ = c₂ :=
  tendsto_nhds_unique h₁.1 h₂.1

/-- Multi-bubble Benci--Cerami profile decomposition of $(u_n)_{n \in \mathbb{N}} \subset
H_0^1(\Omega)$ for `TauCeti.schrodingerAction` at level $c$, along subsequence $k : \mathbb{N} \to
\mathbb{N}$, base solution $u_0 \in H_0^1(\Omega)$, bubble count $h \in \mathbb{N}$, autonomous
whole-space profiles $w : \mathrm{Fin}\, h \to H^1(\mathbb{R}^N)$, and receding centers
$y : \mathbb{N} \to \mathrm{Fin}\, h \to \mathbb{R}^N$. -/
def IsBenciCeramiDecompAt (Omega : Opens ℝ^[N]) (p lam c : ℝ) (V : ℝ^[N] → ℝ)
    (u : ℕ → H₀¹(Omega)) (k : ℕ → ℕ) (u₀ : H₀¹(Omega)) (h : ℕ) (w : Fin h → H₀¹(⊤Ω[N]))
    (y : ℕ → Fin h → ℝ^[N]) : Prop :=
  StrictMono k ∧
    IsWeakSchrodingerSol Omega p lam V u₀ ∧
    (∀ j : Fin h, w j ≠ 0 ∧ IsAutonomousLimitSol p lam (w j)) ∧
    (∀ j : Fin h, Tendsto (fun n ↦ ‖y n j‖) atTop atTop) ∧
    (∀ j ℓ : Fin h, j ≠ ℓ → Tendsto (fun n ↦ ‖y n j - y n ℓ‖) atTop atTop) ∧
    Tendsto (fun n ↦
      ‖W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ +
          ∑ j : Fin h, W1p0.translateUniv (y n j) (w j))‖) atTop (𝓝 0) ∧
    c = schrodingerAction Omega p lam V u₀ + ∑ j : Fin h, autonomousAction ⊤Ω[N] p lam (w j) ∧
    Tendsto (fun n ↦ ‖W1p.value (u (k n) : H¹(Omega))‖ ^ 2) atTop
      (𝓝 (‖W1p.value (u₀ : H¹(Omega))‖ ^ 2 +
        ∑ j : Fin h, ‖W1p.value (w j : H¹(⊤Ω[N]))‖ ^ 2))

/-- Characterization of a concrete multi-bubble Benci--Cerami profile decomposition
`PaperLib.IsBenciCeramiDecompAt`. -/
@[grind =] theorem isBenciCeramiDecompAt_iff {Omega : Opens ℝ^[N]} {p lam c : ℝ} {V : ℝ^[N] → ℝ}
    {u : ℕ → H₀¹(Omega)} {k : ℕ → ℕ} {u₀ : H₀¹(Omega)} {h : ℕ} {w : Fin h → H₀¹(⊤Ω[N])}
    {y : ℕ → Fin h → ℝ^[N]} :
    IsBenciCeramiDecompAt Omega p lam c V u k u₀ h w y ↔
      StrictMono k ∧
        IsWeakSchrodingerSol Omega p lam V u₀ ∧
        (∀ j : Fin h, w j ≠ 0 ∧ IsAutonomousLimitSol p lam (w j)) ∧
        (∀ j : Fin h, Tendsto (fun n ↦ ‖y n j‖) atTop atTop) ∧
        (∀ j ℓ : Fin h, j ≠ ℓ → Tendsto (fun n ↦ ‖y n j - y n ℓ‖) atTop atTop) ∧
        Tendsto (fun n ↦
          ‖W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
            (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ +
              ∑ j : Fin h, W1p0.translateUniv (y n j) (w j))‖) atTop (𝓝 0) ∧
        c = schrodingerAction Omega p lam V u₀ +
          ∑ j : Fin h, autonomousAction ⊤Ω[N] p lam (w j) ∧
        Tendsto (fun n ↦ ‖W1p.value (u (k n) : H¹(Omega))‖ ^ 2) atTop
          (𝓝 (‖W1p.value (u₀ : H¹(Omega))‖ ^ 2 +
            ∑ j : Fin h, ‖W1p.value (w j : H¹(⊤Ω[N]))‖ ^ 2)) := by
  rfl

/-- Existence of a multi-bubble Benci--Cerami profile decomposition of
$(u_n)_{n \in \mathbb{N}} \subset H_0^1(\Omega)$ for `TauCeti.schrodingerAction` at level $c$. -/
def HasBenciCeramiDecomp (Omega : Opens ℝ^[N]) (p lam c : ℝ) (V : ℝ^[N] → ℝ)
    (u : ℕ → H₀¹(Omega)) : Prop :=
  ∃ (k : ℕ → ℕ) (u₀ : H₀¹(Omega)) (h : ℕ) (w : Fin h → H₀¹(⊤Ω[N])) (y : ℕ → Fin h → ℝ^[N]),
    IsBenciCeramiDecompAt Omega p lam c V u k u₀ h w y

/-- Characterization of `PaperLib.HasBenciCeramiDecomp` as existence of data satisfying
`PaperLib.IsBenciCeramiDecompAt`. -/
@[grind =] theorem hasBenciCeramiDecomp_iff {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} :
    HasBenciCeramiDecomp Omega p lam c V u ↔
      ∃ (k : ℕ → ℕ) (u₀ : H₀¹(Omega)) (h : ℕ) (w : Fin h → H₀¹(⊤Ω[N]))
        (y : ℕ → Fin h → ℝ^[N]), IsBenciCeramiDecompAt Omega p lam c V u k u₀ h w y := by
  rfl

/-- Any concrete Benci--Cerami decomposition witnesses `PaperLib.HasBenciCeramiDecomp`. -/
theorem IsBenciCeramiDecompAt.hasBenciCeramiDecomp {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {k : ℕ → ℕ} {u₀ : H₀¹(Omega)} {h : ℕ}
    {w : Fin h → H₀¹(⊤Ω[N])} {y : ℕ → Fin h → ℝ^[N]}
    (hdec : IsBenciCeramiDecompAt Omega p lam c V u k u₀ h w y) :
    HasBenciCeramiDecomp Omega p lam c V u :=
  ⟨k, u₀, h, w, y, hdec⟩

end Definitions

/-! ### Witnesses, zero-bubble strong precompactness, and Palais--Smale bridges -/

section SplittingTheorems

variable {N : ℕ}

/-- The zero potential $V \equiv 0$ on $\mathbb{R}^N$ is admissible at $q = \infty$. -/
theorem isAdmissiblePotential_zero_top :
    IsAdmissiblePotential (N := N) ⊤ (0 : ℝ^[N] → ℝ) :=
  ⟨le_top, fun _ ↦ ENNReal.top_ne_one, MemLp.zero, Eventually.of_forall fun _ ↦ le_rfl,
    fun _ ↦ tendsto_const_nhds⟩

/-- For every $p > 0$, the zero sequence $u_n \equiv 0$ in $H_0^1(\Omega)$ is a weak Palais--Smale
sequence for `TauCeti.schrodingerAction` at level $0$. -/
theorem isWeakPalaisSmaleSeq_zero (Omega : Opens ℝ^[N]) {p : ℝ} (hp : 0 < p) (lam : ℝ)
    (V : ℝ^[N] → ℝ) :
    IsWeakPalaisSmaleSeq Omega p lam 0 V (fun _ ↦ 0) := by
  refine ⟨by simp [schrodingerAction_zero Omega hp lam V], fun _ ↦ 0, tendsto_const_nhds,
    fun _ v ↦ ?_⟩
  obtain ⟨hV_int, hp_int, heq⟩ :=
    isWeakSchrodingerSol_iff.mp (isWeakSchrodingerSol_zero Omega p lam V) v
  exact ⟨hV_int, hp_int, by rw [heq, sub_self, abs_zero, zero_mul]⟩

private lemma norm_extendByZeroL_sub_top {Omega : Opens ℝ^[N]} (u₁ u₂ : H₀¹(Omega)) :
    ‖W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₁ -
        W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₂‖ = ‖u₁ - u₂‖ := by
  rw [← map_sub, W1p0.norm_extendByZeroL (E := ℝ^[N]) (mu := volume) (p := 2)
    (le_top : Omega ≤ ⊤Ω[N]) (u₁ - u₂)]

/-- For every $p > 0$, the zero sequence $u_n \equiv 0$ in $H_0^1(\Omega)$ admits the zero-bubble
Benci--Cerami profile decomposition $k(n) = n$, $u_0 = 0$, $h = 0$ at level $0$. -/
theorem isBenciCeramiDecompAt_zero (Omega : Opens ℝ^[N]) {p : ℝ} (hp : 0 < p) (lam : ℝ)
    (V : ℝ^[N] → ℝ) (w : Fin 0 → H₀¹(⊤Ω[N])) (y : ℕ → Fin 0 → ℝ^[N]) :
    IsBenciCeramiDecompAt Omega p lam 0 V (fun _ ↦ 0) id 0 0 w y := by
  refine ⟨strictMono_id, isWeakSchrodingerSol_zero Omega p lam V, fun j ↦ Fin.elim0 j,
    fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ?_, ?_, ?_⟩
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_self, norm_zero]
    exact tendsto_const_nhds
  · simp [schrodingerAction_zero Omega hp lam V]
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact tendsto_const_nhds

/-- Existential form of `PaperLib.isBenciCeramiDecompAt_zero`: for $p > 0$, the zero sequence in
$H_0^1(\Omega)$ satisfies `PaperLib.HasBenciCeramiDecomp` at level $0$. -/
theorem hasBenciCeramiDecomp_zero (Omega : Opens ℝ^[N]) {p : ℝ} (hp : 0 < p) (lam : ℝ)
    (V : ℝ^[N] → ℝ) :
    HasBenciCeramiDecomp Omega p lam 0 V (fun _ ↦ 0) :=
  (isBenciCeramiDecompAt_zero Omega hp lam V Fin.elim0 (fun _ ↦ Fin.elim0)).hasBenciCeramiDecomp

/-- **Zero-bubble strong $H_0^1(\Omega)$ precompactness.** Unconditionally, any Benci--Cerami
profile decomposition of $(u_n)$ with bubble count $h = 0$ satisfies
$\lim_{n \to \infty} \|u_{k(n)} - u_0\|_{H_0^1(\Omega)} = 0$. -/
theorem IsBenciCeramiDecompAt.tendsto_norm_sub_zero_of_zero_bubbles {Omega : Opens ℝ^[N]}
    {p lam c : ℝ} {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {k : ℕ → ℕ} {u₀ : H₀¹(Omega)}
    {w : Fin 0 → H₀¹(⊤Ω[N])} {y : ℕ → Fin 0 → ℝ^[N]}
    (hdec : IsBenciCeramiDecompAt Omega p lam c V u k u₀ 0 w y) :
    Tendsto (fun n ↦ ‖u (k n) - u₀‖) atTop (𝓝 0) := by
  have hlim := hdec.2.2.2.2.2.1
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, norm_extendByZeroL_sub_top]
    using hlim

/-- Topological convergence form of
`PaperLib.IsBenciCeramiDecompAt.tendsto_norm_sub_zero_of_zero_bubbles`: when $h = 0$, the extracted
subsequence $u \circ k$ converges strongly to $u_0$ in $H_0^1(\Omega)$. -/
theorem IsBenciCeramiDecompAt.tendsto_subseq_of_zero_bubbles {Omega : Opens ℝ^[N]}
    {p lam c : ℝ} {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {k : ℕ → ℕ} {u₀ : H₀¹(Omega)}
    {w : Fin 0 → H₀¹(⊤Ω[N])} {y : ℕ → Fin 0 → ℝ^[N]}
    (hdec : IsBenciCeramiDecompAt Omega p lam c V u k u₀ 0 w y) :
    Tendsto (u ∘ k) atTop (𝓝 u₀) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr hdec.tendsto_norm_sub_zero_of_zero_bubbles

private lemma dual_residual_le_opNorm {Omega : Opens ℝ^[N]} {p lam : ℝ} {V : ℝ^[N] → ℝ}
    {L : StrongDual ℝ H₀¹(Omega)} {w v : H₀¹(Omega)}
    (hL : L v = ⟪W1p.gradient (w : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
      lam * ⟪W1p.value (w : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
      (∫ x in Omega, V x * W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
      ∫ x in Omega, |W1p.value (w : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) :
    |⟪W1p.gradient (w : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
      lam * ⟪W1p.value (w : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
      (∫ x in Omega, V x * W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
      ∫ x in Omega, |W1p.value (w : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x| ≤ ‖L‖ * ‖v‖ := by
  rw [← hL, ← Real.norm_eq_abs]
  exact L.le_opNorm v

/-- **Dual-operator Palais--Smale bridge (`L²`-inner-product form).** If
$I' : H_0^1(\Omega) \to (H_0^1(\Omega))^*$ represents the weak Schrödinger residual on
$H_0^1(\Omega)$, $E_\lambda(u_n) \to c$, and $\|I'(u_n)\|_{(H_0^1(\Omega))^*} \to 0$, then $(u_n)$
is a weak Palais--Smale sequence at level $c$. -/
theorem isWeakPalaisSmaleSeq_of_dual_tendsto_zero {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {I' : H₀¹(Omega) → StrongDual ℝ H₀¹(Omega)}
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
    IsWeakPalaisSmaleSeq Omega p lam c V u :=
  ⟨hc, fun n ↦ ‖I' (u n)‖, hnorm, fun n v ↦
    ⟨(hI' (u n) v).1, (hI' (u n) v).2.1, dual_residual_le_opNorm (hI' (u n) v).2.2⟩⟩

/-- **Dual-operator Palais--Smale bridge (set-integral form).** Set-integral counterpart of
`PaperLib.isWeakPalaisSmaleSeq_of_dual_tendsto_zero`. -/
theorem isWeakPalaisSmaleSeq_of_dual_setIntegral_tendsto_zero {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {I' : H₀¹(Omega) → StrongDual ℝ H₀¹(Omega)}
    (hI' : ∀ w v : H₀¹(Omega),
      Integrable (fun x ↦ V x * W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (w : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
      I' w v = (∫ x in Omega,
          ⟪W1p.gradient (w : H¹(Omega)) x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
        lam * (∫ x in Omega, W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) +
        (∫ x in Omega, V x * W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
        ∫ x in Omega, |W1p.value (w : H¹(Omega)) x| ^ (p - 2) *
          W1p.value (w : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
    (hc : Tendsto (fun n ↦ schrodingerAction Omega p lam V (u n)) atTop (𝓝 c))
    (hnorm : Tendsto (fun n ↦ ‖I' (u n)‖) atTop (𝓝 0)) :
    IsWeakPalaisSmaleSeq Omega p lam c V u :=
  isWeakPalaisSmaleSeq_of_dual_tendsto_zero
    (fun w v ↦ ⟨(hI' w v).1, (hI' w v).2.1,
      (hI' w v).2.2.trans (weak_residual_eq_setIntegral Omega p lam V w v).symm⟩) hc hnorm

/-- **Banach Fréchet Palais--Smale bridge (`L²`-inner-product form).** Every Banach-space
Palais--Smale sequence (`TauCeti.IsPalaisSmaleSeqAt`) for `TauCeti.schrodingerAction` at level $c$
whose Fréchet derivative `fderiv ℝ (schrodingerAction Omega p lam V) (u n)` realizes the weak
Schrödinger residual is a weak Palais--Smale sequence at level $c$. -/
theorem IsPalaisSmaleSeqAt.isWeakPalaisSmaleSeq {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)}
    (hps : IsPalaisSmaleSeqAt (schrodingerAction Omega p lam V) c u)
    (hdf : ∀ (n : ℕ) (v : H₀¹(Omega)),
      Integrable (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
      fderiv ℝ (schrodingerAction Omega p lam V) (u n) v =
        ⟪W1p.gradient (u n : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
          lam * ⟪W1p.value (u n : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
          (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
          ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
            W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) :
    IsWeakPalaisSmaleSeq Omega p lam c V u := by
  rw [isPalaisSmaleSeqAt_iff] at hps
  exact ⟨hps.1, fun n ↦ ‖fderiv ℝ (schrodingerAction Omega p lam V) (u n)‖, hps.2, fun n v ↦
    ⟨(hdf n v).1, (hdf n v).2.1, dual_residual_le_opNorm (hdf n v).2.2⟩⟩

/-- **Banach Fréchet Palais--Smale bridge (set-integral form).** Set-integral counterpart of
`PaperLib.IsPalaisSmaleSeqAt.isWeakPalaisSmaleSeq`. -/
theorem IsPalaisSmaleSeqAt.isWeakPalaisSmaleSeq_of_setIntegral {Omega : Opens ℝ^[N]}
    {p lam c : ℝ} {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)}
    (hps : IsPalaisSmaleSeqAt (schrodingerAction Omega p lam V) c u)
    (hdf : ∀ (n : ℕ) (v : H₀¹(Omega)),
      Integrable (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
      fderiv ℝ (schrodingerAction Omega p lam V) (u n) v =
        (∫ x in Omega,
            ⟪W1p.gradient (u n : H¹(Omega)) x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
          lam * (∫ x in Omega, W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) +
          (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
          ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
            W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) :
    IsWeakPalaisSmaleSeq Omega p lam c V u :=
  IsPalaisSmaleSeqAt.isWeakPalaisSmaleSeq hps fun n v ↦
    ⟨(hdf n v).1, (hdf n v).2.1,
      (hdf n v).2.2.trans (weak_residual_eq_setIntegral Omega p lam V (u n) v).symm⟩

/-- Pointwise `HasFDerivAt` formulation of the Banach Fréchet Palais--Smale bridge
(`L²`-inner-product form). -/
theorem isWeakPalaisSmaleSeq_of_hasFDerivAt {Omega : Opens ℝ^[N]} {p lam c : ℝ} {V : ℝ^[N] → ℝ}
    {u : ℕ → H₀¹(Omega)} {D : ℕ → StrongDual ℝ H₀¹(Omega)}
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
    IsWeakPalaisSmaleSeq Omega p lam c V u := by
  have hps : IsPalaisSmaleSeqAt (schrodingerAction Omega p lam V) c u := by
    rw [isPalaisSmaleSeqAt_iff]
    exact ⟨hc, hnorm.congr fun n ↦ congrArg norm (hD n).fderiv.symm⟩
  exact IsPalaisSmaleSeqAt.isWeakPalaisSmaleSeq hps fun n v ↦
    ⟨(hpair n v).1, (hpair n v).2.1, by rw [(hD n).fderiv]; exact (hpair n v).2.2⟩

/-- Pointwise `HasFDerivAt` formulation of the Banach Fréchet Palais--Smale bridge
(set-integral form). -/
theorem isWeakPalaisSmaleSeq_of_hasFDerivAt_setIntegral {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {D : ℕ → StrongDual ℝ H₀¹(Omega)}
    (hD : ∀ n : ℕ, HasFDerivAt (schrodingerAction Omega p lam V) (D n) (u n))
    (hpair : ∀ (n : ℕ) (v : H₀¹(Omega)),
      Integrable (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
      D n v = (∫ x in Omega,
          ⟪W1p.gradient (u n : H¹(Omega)) x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
        lam * (∫ x in Omega, W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) +
        (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) -
        ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
          W1p.value (u n : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
    (hc : Tendsto (fun n ↦ schrodingerAction Omega p lam V (u n)) atTop (𝓝 c))
    (hnorm : Tendsto (fun n ↦ ‖D n‖) atTop (𝓝 0)) :
    IsWeakPalaisSmaleSeq Omega p lam c V u :=
  isWeakPalaisSmaleSeq_of_hasFDerivAt hD
    (fun n v ↦ ⟨(hpair n v).1, (hpair n v).2.1,
      (hpair n v).2.2.trans (weak_residual_eq_setIntegral Omega p lam V (u n) v).symm⟩) hc hnorm

end SplittingTheorems

end PaperLib
