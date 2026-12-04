module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.Positivity

/-!
# Limited-Regularity Paradifferential Symbolic Calculus and Elliptic Bootstrap

This module formalizes Bony's limited-regularity paradifferential symbolic calculus on
extended-norm microlocal Sobolev scales, order-filtered bounded operator algebras, Poisson-bracket
commutator refinements, self-adjoint operator splittings, and paradifferential elliptic parametrix
inversion with arbitrary-order iterated bootstrap:

- `Microlocal.ExtendedSobolevScale`: extended-norm microlocal Sobolev scales
  $\|u\|_{H^s} \in [0, \infty]$ and wavefront sets $\mathrm{WF}^s(u) \subseteq \mathcal{P}$ on a
  complex module `Dist`, together with global Sobolev membership `MemExtendedSobolev`, Sobolev
  submodules `sobolevSubmodule`, and analytic-order operator submodules `boundedOpSubmodule`
  ($\mathcal{L}^\mu(\mathcal{D})$).
- `Microlocal.ParadiffCalculus` and `Microlocal.HasParadiffPoissonBracket`: limited-regularity
  ($\rho > 0$, $\rho_1 = \min(1, \rho)$) paradifferential symbolic calculi $(\Gamma^m_\rho,
  T^{(m)}, (\cdot)^*, \mathrm{ess\,supp})$, order-filtration composition laws, commutator gain,
  Poisson-bracket subprincipal commutator refinement for $\rho > 1$, and self-adjoint or
  skew-adjoint splittings (`symmetrizeOp`, `skewPartOp`).
- `Microlocal.IsLeftParametrixMod` and `Microlocal.IsRightParametrixMod`: paradifferential elliptic
  parametrix regularity, single-step $\theta$-gain bounds ($\theta \le \sigma$), arbitrary
  $t \ge 0$ iterated elliptic bootstrap ($\sigma > 0$), and microlocal elliptic cutoff regularity.

## Main declarations

- `Microlocal.ExtendedSobolevScale`, `Microlocal.ExtendedSobolevScale.MemExtendedSobolev`,
  `Microlocal.ExtendedSobolevScale.sobolevSubmodule`,
  `Microlocal.ExtendedSobolevScale.boundedOpSubmodule`: extended-norm microlocal Sobolev scales and
  order-filtered operator algebras $\mathcal{L}^\mu(\mathcal{D})$.
- `Microlocal.ParadiffCalculus`, `Microlocal.HasParadiffPoissonBracket`,
  `Microlocal.ParadiffCalculus.symmetrizeOp`, `Microlocal.ParadiffCalculus.skewPartOp`:
  paradifferential symbolic calculus of regularity $\rho > 0$, Poisson-bracket refinement, and
  self-adjoint splitting.
- `Microlocal.IsLeftParametrixMod`, `Microlocal.IsRightParametrixMod`,
  `Microlocal.IsLeftParametrixMod.elliptic_bound_single_step`,
  `Microlocal.IsLeftParametrixMod.elliptic_bootstrap`: paradifferential elliptic parametrix bounds
  and iterated arbitrary-gain bootstrap.
-/

public section

open scoped ENNReal NNReal

namespace Microlocal

/-! ### Extended-Norm Microlocal Sobolev Scales and Analytic-Order Operator Algebras -/

/-- Extended-norm microlocal Sobolev scale on a complex module `Dist` over a phase space `Phase`:
packages extended Sobolev gauges $\|u\|_{H^s} \in [0, \infty]$ and microlocal wavefront sets
$\mathrm{WF}^s(u) \subseteq \mathrm{Phase}$ ($s \in \mathbb{R}$) satisfying subadditivity, complex
homogeneity (with $0 \cdot \infty = 0$ in $\mathbb{R}_{\ge 0}\cup\{\infty\}$), order monotonicity,
wavefront subadditivity, and the global regularity equivalence
$\mathrm{WF}^s(u) = \emptyset \iff \|u\|_{H^s} < \infty$. -/
@[ext, grind ext]
structure ExtendedSobolevScale (Phase Dist : Type*) [AddCommGroup Dist] [Module ℂ Dist] where
  /-- Extended Sobolev gauge $\|u\|_{H^s} \in [0, \infty]$ at smoothness order $s$. -/
  eSobolevNorm : ℝ → Dist → ℝ≥0∞
  /-- Microlocal Sobolev wavefront set $\mathrm{WF}^s(u) \subseteq \mathrm{Phase}$. -/
  wavefrontSet : ℝ → Dist → Set Phase
  /-- Vanishing $\|0\|_{H^s} = 0$ of the extended Sobolev norm at zero. -/
  eSobolevNorm_zero : ∀ s : ℝ, eSobolevNorm s 0 = 0
  /-- Triangle inequality $\|u + v\|_{H^s} \le \|u\|_{H^s} + \|v\|_{H^s}$ in $[0, \infty]$. -/
  eSobolevNorm_add_le : ∀ (s : ℝ) (u v : Dist),
    eSobolevNorm s (u + v) ≤ eSobolevNorm s u + eSobolevNorm s v
  /-- Complex scalar homogeneity $\|c u\|_{H^s} = \|c\|_{\mathrm{e}} \|u\|_{H^s}$. -/
  eSobolevNorm_smul : ∀ (s : ℝ) (c : ℂ) (u : Dist),
    eSobolevNorm s (c • u) = ‖c‖ₑ * eSobolevNorm s u
  /-- Monotonicity $\|u\|_{H^{s_1}} \le \|u\|_{H^{s_2}}$ for $s_1 \le s_2$. -/
  eSobolevNorm_mono : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ ≤ s₂ → ∀ u : Dist, eSobolevNorm s₁ u ≤ eSobolevNorm s₂ u
  /-- Monotonicity $\mathrm{WF}^{s_1}(u) \subseteq \mathrm{WF}^{s_2}(u)$ for $s_1 \le s_2$. -/
  wavefrontSet_mono : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ ≤ s₂ → ∀ u : Dist, wavefrontSet s₁ u ⊆ wavefrontSet s₂ u
  /-- Vanishing $\mathrm{WF}^s(0) = \emptyset$ of the wavefront set of zero. -/
  wavefrontSet_zero : ∀ s : ℝ, wavefrontSet s 0 = ∅
  /-- Subadditivity $\mathrm{WF}^s(u + v) \subseteq \mathrm{WF}^s(u) \cup \mathrm{WF}^s(v)$. -/
  wavefrontSet_add_subset : ∀ (s : ℝ) (u v : Dist),
    wavefrontSet s (u + v) ⊆ wavefrontSet s u ∪ wavefrontSet s v
  /-- Scalar stability $\mathrm{WF}^s(c u) \subseteq \mathrm{WF}^s(u)$ for $c \in \mathbb{C}$. -/
  wavefrontSet_smul_subset : ∀ (s : ℝ) (c : ℂ) (u : Dist),
    wavefrontSet s (c • u) ⊆ wavefrontSet s u
  /-- Global regularity equivalence $\mathrm{WF}^s(u) = \emptyset \iff \|u\|_{H^s} \ne \infty$. -/
  wavefrontSet_eq_empty_iff : ∀ (s : ℝ) (u : Dist),
    wavefrontSet s u = ∅ ↔ eSobolevNorm s u ≠ ⊤

namespace ExtendedSobolevScale

section ScaleAPI

variable {Phase Dist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
  (S : ExtendedSobolevScale Phase Dist)

attribute [simp] eSobolevNorm_zero wavefrontSet_zero

/-- Negation invariance $\|-u\|_{H^s} = \|u\|_{H^s}$ of the extended Sobolev norm. -/
@[simp, grind =]
theorem eSobolevNorm_neg (s : ℝ) (u : Dist) : S.eSobolevNorm s (-u) = S.eSobolevNorm s u := by
  rw [← neg_one_smul ℂ u, S.eSobolevNorm_smul, eNorm_neg, eNorm_one, one_mul]

/-- Subadditivity $\|u - v\|_{H^s} \le \|u\|_{H^s} + \|v\|_{H^s}$ under subtraction. -/
theorem eSobolevNorm_sub_le (s : ℝ) (u v : Dist) :
    S.eSobolevNorm s (u - v) ≤ S.eSobolevNorm s u + S.eSobolevNorm s v := by
  rw [sub_eq_add_neg, ← S.eSobolevNorm_neg s v]; exact S.eSobolevNorm_add_le s u (-v)

/-- Negation invariance $\mathrm{WF}^s(-u) = \mathrm{WF}^s(u)$ of the wavefront set. -/
@[simp, grind =]
theorem wavefrontSet_neg (s : ℝ) (u : Dist) : S.wavefrontSet s (-u) = S.wavefrontSet s u := by
  refine Set.Subset.antisymm (by rw [← neg_one_smul ℂ u]; exact S.wavefrontSet_smul_subset s (-1) u)
    ?_
  conv_lhs => rw [← neg_neg u, ← neg_one_smul ℂ (-u)]
  exact S.wavefrontSet_smul_subset s (-1) (-u)

/-- Subadditivity $\mathrm{WF}^s(u - v) \subseteq \mathrm{WF}^s(u) \cup \mathrm{WF}^s(v)$ under
subtraction. -/
theorem wavefrontSet_sub_subset (s : ℝ) (u v : Dist) :
    S.wavefrontSet s (u - v) ⊆ S.wavefrontSet s u ∪ S.wavefrontSet s v := by
  rw [sub_eq_add_neg, ← S.wavefrontSet_neg s v]; exact S.wavefrontSet_add_subset s u (-v)

/-- Global Sobolev membership $u \in H^s(\mathcal{D})$, defined by finiteness
$\|u\|_{H^s} \ne \infty$ of the extended Sobolev gauge. -/
def MemExtendedSobolev (s : ℝ) (u : Dist) : Prop := S.eSobolevNorm s u ≠ ⊤

/-- Equivalence characterizing `MemExtendedSobolev` by finiteness of `eSobolevNorm`. -/
@[simp, grind =]
lemma memExtendedSobolev_iff (s : ℝ) (u : Dist) :
    S.MemExtendedSobolev s u ↔ S.eSobolevNorm s u ≠ ⊤ := Iff.rfl

/-- Definitional unfolding of `ExtendedSobolevScale.MemExtendedSobolev`. -/
lemma memExtendedSobolev_def (s : ℝ) (u : Dist) :
    S.MemExtendedSobolev s u = (S.eSobolevNorm s u ≠ ⊤) := by rfl

/-- Characterization of `MemExtendedSobolev` via emptiness of `wavefrontSet`. -/
theorem wavefrontSet_eq_empty_iff_memExtendedSobolev (s : ℝ) (u : Dist) :
    S.wavefrontSet s u = ∅ ↔ S.MemExtendedSobolev s u :=
  S.wavefrontSet_eq_empty_iff s u

/-- Order monotonicity of global Sobolev membership: $s_1 \le s_2$ and $u \in H^{s_2}$ imply
$u \in H^{s_1}$. -/
theorem memExtendedSobolev_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {u : Dist}
    (hu : S.MemExtendedSobolev s₂ u) : S.MemExtendedSobolev s₁ u :=
  ne_top_of_le_ne_top hu (S.eSobolevNorm_mono hs u)

/-- The $\mathbb{C}$-linear Sobolev submodule $H^s(\mathcal{D}) = \{u \in \mathcal{D} :
\|u\|_{H^s} < \infty\}$ at smoothness order $s \in \mathbb{R}$. -/
def sobolevSubmodule (s : ℝ) : Submodule ℂ Dist where
  carrier := {u : Dist | S.MemExtendedSobolev s u}
  zero_mem' := by simp [MemExtendedSobolev]
  add_mem' {u v} hu hv :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu, hv⟩) (S.eSobolevNorm_add_le s u v)
  smul_mem' c {u} hu := by
    rw [Set.mem_ofPred_eq, memExtendedSobolev_iff, S.eSobolevNorm_smul]
    exact ENNReal.mul_ne_top eNorm_ne_top hu

/-- Membership characterization for `ExtendedSobolevScale.sobolevSubmodule`. -/
@[simp, grind =]
lemma mem_sobolevSubmodule_iff (s : ℝ) (u : Dist) :
    u ∈ S.sobolevSubmodule s ↔ S.MemExtendedSobolev s u := Iff.rfl

/-- Carrier set equality for `ExtendedSobolevScale.sobolevSubmodule`. -/
lemma sobolevSubmodule_def (s : ℝ) :
    (S.sobolevSubmodule s : Set Dist) = {u : Dist | S.MemExtendedSobolev s u} := by rfl

/-- Antitonicity of Sobolev submodules: $s_1 \le s_2$ implies
$H^{s_2}(\mathcal{D}) \le H^{s_1}(\mathcal{D})$. -/
theorem sobolevSubmodule_anti {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    S.sobolevSubmodule s₂ ≤ S.sobolevSubmodule s₁ :=
  fun _ hu ↦ S.memExtendedSobolev_mono hs hu

/-- The $\mathbb{C}$-submodule $\mathcal{L}^\mu(\mathcal{D})$ of linear endomorphisms of `Dist` of
analytic order at most $\mu \in \mathbb{R}$, characterized by uniform $H^s \to H^{s - \mu}$
extended-norm boundedness and microlocality $\mathrm{WF}^{s - \mu}(R u) \subseteq \mathrm{WF}^s(u)$
across all $s \in \mathbb{R}$. -/
def boundedOpSubmodule (μ : ℝ) : Submodule ℂ (Dist →ₗ[ℂ] Dist) where
  carrier := {R : Dist →ₗ[ℂ] Dist | ∀ s : ℝ,
    (∃ C : ℝ≥0, ∀ u : Dist, S.eSobolevNorm (s - μ) (R u) ≤ C * S.eSobolevNorm s u) ∧
      ∀ u : Dist, S.wavefrontSet (s - μ) (R u) ⊆ S.wavefrontSet s u}
  zero_mem' _ := ⟨⟨0, fun _ ↦ by simp⟩, fun _ ↦ by simp⟩
  add_mem' {A B} hA hB s := by
    rcases hA s with ⟨⟨CA, hbA⟩, hwfA⟩; rcases hB s with ⟨⟨CB, hbB⟩, hwfB⟩
    refine ⟨⟨CA + CB, fun u ↦ ?_⟩, fun u ↦
      (S.wavefrontSet_add_subset (s - μ) (A u) (B u)).trans (Set.union_subset (hwfA u) (hwfB u))⟩
    calc S.eSobolevNorm (s - μ) ((A + B) u)
        ≤ S.eSobolevNorm (s - μ) (A u) + S.eSobolevNorm (s - μ) (B u) :=
          S.eSobolevNorm_add_le (s - μ) (A u) (B u)
      _ ≤ CA * S.eSobolevNorm s u + CB * S.eSobolevNorm s u := add_le_add (hbA u) (hbB u)
      _ = ↑(CA + CB) * S.eSobolevNorm s u := by rw [ENNReal.coe_add, add_mul]
  smul_mem' c {A} hA s := by
    rcases hA s with ⟨⟨CA, hbA⟩, hwfA⟩
    refine ⟨⟨‖c‖₊ * CA, fun u ↦ ?_⟩,
      fun u ↦ (S.wavefrontSet_smul_subset (s - μ) c (A u)).trans (hwfA u)⟩
    calc S.eSobolevNorm (s - μ) ((c • A) u)
        = ‖c‖ₑ * S.eSobolevNorm (s - μ) (A u) := S.eSobolevNorm_smul (s - μ) c (A u)
      _ ≤ ‖c‖ₑ * (CA * S.eSobolevNorm s u) := mul_le_mul_of_nonneg_left (hbA u) zero_le
      _ = ↑(‖c‖₊ * CA) * S.eSobolevNorm s u := by rw [ENNReal.coe_mul, ← mul_assoc, eNorm_eq_nnNorm]

/-- Membership characterization for the analytic-order submodule `boundedOpSubmodule`. -/
@[simp, grind =]
lemma mem_boundedOpSubmodule_iff (μ : ℝ) (R : Dist →ₗ[ℂ] Dist) :
    R ∈ S.boundedOpSubmodule μ ↔ ∀ s : ℝ,
      (∃ C : ℝ≥0, ∀ u : Dist, S.eSobolevNorm (s - μ) (R u) ≤ C * S.eSobolevNorm s u) ∧
        ∀ u : Dist, S.wavefrontSet (s - μ) (R u) ⊆ S.wavefrontSet s u := Iff.rfl

/-- Carrier set equality for `ExtendedSobolevScale.boundedOpSubmodule`. -/
lemma boundedOpSubmodule_def (μ : ℝ) :
    (S.boundedOpSubmodule μ : Set (Dist →ₗ[ℂ] Dist)) = {R : Dist →ₗ[ℂ] Dist | ∀ s : ℝ,
      (∃ C : ℝ≥0, ∀ u : Dist, S.eSobolevNorm (s - μ) (R u) ≤ C * S.eSobolevNorm s u) ∧
        ∀ u : Dist, S.wavefrontSet (s - μ) (R u) ⊆ S.wavefrontSet s u} := by rfl

/-- The identity endomorphism has analytic order at most $0$:
$\mathrm{Id}_{\mathcal{D}} \in \mathcal{L}^0(\mathcal{D})$. -/
theorem id_mem_boundedOpSubmodule : LinearMap.id ∈ S.boundedOpSubmodule 0 :=
  fun _ ↦ ⟨⟨1, fun _ ↦ by simp⟩, fun _ ↦ by simp⟩

/-- Order monotonicity of the bounded operator filtration: $\mu_1 \le \mu_2$ implies
$\mathcal{L}^{\mu_1}(\mathcal{D}) \le \mathcal{L}^{\mu_2}(\mathcal{D})$. -/
theorem boundedOpSubmodule_mono {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    S.boundedOpSubmodule μ₁ ≤ S.boundedOpSubmodule μ₂ := by
  intro R hR s; rcases hR s with ⟨⟨C, hb⟩, hwf⟩
  have hs : s - μ₂ ≤ s - μ₁ := by linarith
  exact ⟨⟨C, fun u ↦ (S.eSobolevNorm_mono hs (R u)).trans (hb u)⟩,
    fun u ↦ (S.wavefrontSet_mono hs (R u)).trans (hwf u)⟩

/-- Graded composition closure of analytic-order operators: if $A \in \mathcal{L}^{\mu_1}$ and
$B \in \mathcal{L}^{\mu_2}$, then $A \circ B \in \mathcal{L}^{\mu_1 + \mu_2}$. -/
theorem comp_mem_boundedOpSubmodule {μ₁ μ₂ : ℝ} {A B : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ S.boundedOpSubmodule μ₁) (hB : B ∈ S.boundedOpSubmodule μ₂) :
    A.comp B ∈ S.boundedOpSubmodule (μ₁ + μ₂) := by
  intro s
  rcases hA (s - μ₂) with ⟨⟨CA, hbA⟩, hwfA⟩; rcases hB s with ⟨⟨CB, hbB⟩, hwfB⟩
  have hsub : s - (μ₁ + μ₂) = s - μ₂ - μ₁ := by ring
  refine ⟨⟨CA * CB, fun u ↦ ?_⟩, fun u ↦ ?_⟩
  · rw [LinearMap.comp_apply, hsub]
    calc S.eSobolevNorm (s - μ₂ - μ₁) (A (B u))
        ≤ CA * S.eSobolevNorm (s - μ₂) (B u) := hbA (B u)
      _ ≤ CA * (CB * S.eSobolevNorm s u) := mul_le_mul_of_nonneg_left (hbB u) zero_le
      _ = ↑(CA * CB) * S.eSobolevNorm s u := by rw [ENNReal.coe_mul, mul_assoc]
  · rw [LinearMap.comp_apply, hsub]; exact (hwfA (B u)).trans (hwfB u)

/-- Mapping property on global Sobolev spaces: if $R \in \mathcal{L}^\mu(\mathcal{D})$ and
$u \in H^s(\mathcal{D})$, then $R u \in H^{s - \mu}(\mathcal{D})$. -/
theorem memExtendedSobolev_of_boundedOp {μ s : ℝ} {R : Dist →ₗ[ℂ] Dist}
    (hR : R ∈ S.boundedOpSubmodule μ) {u : Dist} (hu : S.MemExtendedSobolev s u) :
    S.MemExtendedSobolev (s - μ) (R u) := by
  rcases (hR s).1 with ⟨C, hb⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hu) (hb u)

end ScaleAPI

end ExtendedSobolevScale

/-! ### Limited-Regularity Paradifferential Symbolic Calculus and Poisson Refinement -/

/-- Limited-regularity paradifferential symbolic calculus of spatial regularity margin $\rho > 0$
(with $\rho_1 = \min(1, \rho)$) over an `ExtendedSobolevScale`: packages the order-graded symbol
submodules $\Gamma^m_\rho(\mathcal{P}) \subseteq \mathbb{C}^{\mathcal{P}}$, $\mathbb{C}$-linear
quantization maps $T^{(m)}$, conjugate-linear formal adjoint $A \mapsto A^*$, and essential-support
map $\mathrm{ess\,supp}$ together with principal composition, formal-adjoint, and microlocal
wavefront laws modulo $\mathcal{L}^{\bullet - \min(1, \rho)}(\mathcal{D})$. -/
@[ext, grind ext]
structure ParadiffCalculus (Phase Dist : Type*) [AddCommGroup Dist] [Module ℂ Dist]
    (S : ExtendedSobolevScale Phase Dist) (ρ : ℝ) where
  /-- Order-$m$ paradifferential symbol $\mathbb{C}$-submodule $\Gamma^m_\rho(\mathcal{P})$. -/
  symbolSubmodule : ℝ → Submodule ℂ (Phase → ℂ)
  /-- Order-$m$ $\mathbb{C}$-linear quantization map $T^{(m)}$. -/
  quantize : ℝ → (Phase → ℂ) →ₗ[ℂ] (Dist →ₗ[ℂ] Dist)
  /-- Conjugate-linear formal adjoint $A \mapsto A^*$ on endomorphisms of `Dist`. -/
  formalAdjoint : (Dist →ₗ[ℂ] Dist) →ₛₗ[starRingEnd ℂ] (Dist →ₗ[ℂ] Dist)
  /-- Essential support $\mathrm{ess\,supp}(a) \subseteq \mathrm{Phase}$ of a phase-space symbol. -/
  essSupp : (Phase → ℂ) → Set Phase
  /-- Strict positivity $\rho > 0$ of the spatial regularity margin. -/
  ρ_pos : 0 < ρ
  /-- Membership of the constant unit symbol $1$ in $\Gamma^0_\rho(\mathcal{P})$. -/
  one_mem_symbolSubmodule : (1 : Phase → ℂ) ∈ symbolSubmodule 0
  /-- Order monotonicity $\Gamma^{m_1}_\rho \le \Gamma^{m_2}_\rho$ for $m_1 \le m_2$. -/
  symbolSubmodule_mono : ∀ ⦃m₁ m₂ : ℝ⦄, m₁ ≤ m₂ → symbolSubmodule m₁ ≤ symbolSubmodule m₂
  /-- Closure of $\Gamma^m_\rho$ under pointwise complex conjugation $a \mapsto \overline{a}$. -/
  star_mem_symbolSubmodule : ∀ ⦃m : ℝ⦄ ⦃a : Phase → ℂ⦄,
    a ∈ symbolSubmodule m → star a ∈ symbolSubmodule m
  /-- Graded pointwise multiplication closure $\Gamma^{m_1}_\rho \cdot \Gamma^{m_2}_\rho
  \subseteq \Gamma^{m_1 + m_2}_\rho$. -/
  mul_mem_symbolSubmodule : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃a b : Phase → ℂ⦄,
    a ∈ symbolSubmodule m₁ → b ∈ symbolSubmodule m₂ → a * b ∈ symbolSubmodule (m₁ + m₂)
  /-- Analytic order boundedness $T^{(m)}(a) \in \mathcal{L}^m(\mathcal{D})$ for
  $a \in \Gamma^m_\rho(\mathcal{P})$. -/
  quantize_mem_boundedOpSubmodule : ∀ ⦃m : ℝ⦄ ⦃a : Phase → ℂ⦄,
    a ∈ symbolSubmodule m → quantize m a ∈ S.boundedOpSubmodule m
  /-- Quantization order-reindexing compatibility modulo $\mathcal{L}^{m - \min(1, \rho)}$. -/
  quantize_order_change_mem : ∀ ⦃m m' : ℝ⦄, m ≤ m' → ∀ ⦃a : Phase → ℂ⦄,
    a ∈ symbolSubmodule m → quantize m' a - quantize m a ∈ S.boundedOpSubmodule (m - min 1 ρ)
  /-- Unit quantization discrepancy $T^{(0)}(1) - \mathrm{Id} \in \mathcal{L}^{-\min(1, \rho)}$. -/
  quantize_one_sub_id_mem : quantize 0 1 - LinearMap.id ∈ S.boundedOpSubmodule (-min 1 ρ)
  /-- Principal symbolic composition modulo $\mathcal{L}^{m_1 + m_2 - \min(1, \rho)}$. -/
  comp_quantize_sub_mem : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃a b : Phase → ℂ⦄,
    a ∈ symbolSubmodule m₁ → b ∈ symbolSubmodule m₂ →
      (quantize m₁ a).comp (quantize m₂ b) - quantize (m₁ + m₂) (a * b) ∈
        S.boundedOpSubmodule (m₁ + m₂ - min 1 ρ)
  /-- Preservation of analytic order $\mathcal{L}^\mu(\mathcal{D})$ under `formalAdjoint`. -/
  formalAdjoint_mem_boundedOpSubmodule : ∀ ⦃μ : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄,
    A ∈ S.boundedOpSubmodule μ → formalAdjoint A ∈ S.boundedOpSubmodule μ
  /-- Involutivity $((T^{(m)}(a))^*)^* = T^{(m)}(a)$ on quantized paradifferential operators. -/
  formalAdjoint_involutive_quantize : ∀ ⦃m : ℝ⦄ ⦃a : Phase → ℂ⦄,
    a ∈ symbolSubmodule m → formalAdjoint (formalAdjoint (quantize m a)) = quantize m a
  /-- Reversal $(T^{(m_1)}(a) \circ T^{(m_2)}(b))^* = T^{(m_2)}(b)^* \circ T^{(m_1)}(a)^*$. -/
  formalAdjoint_comp_quantize : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃a b : Phase → ℂ⦄,
    a ∈ symbolSubmodule m₁ → b ∈ symbolSubmodule m₂ →
      formalAdjoint ((quantize m₁ a).comp (quantize m₂ b)) =
        (formalAdjoint (quantize m₂ b)).comp (formalAdjoint (quantize m₁ a))
  /-- Formal-adjoint quantization law $(T^{(m)}(a))^* - T^{(m)}(\overline{a}) \in
  \mathcal{L}^{m - \min(1, \rho)}$. -/
  formalAdjoint_quantize_sub_mem : ∀ ⦃m : ℝ⦄ ⦃a : Phase → ℂ⦄,
    a ∈ symbolSubmodule m →
      formalAdjoint (quantize m a) - quantize m (star a) ∈ S.boundedOpSubmodule (m - min 1 ρ)
  /-- Inclusion of pointwise support $\{q : a(q) \ne 0\}$ in $\mathrm{ess\,supp}(a)$. -/
  support_subset_essSupp : ∀ a : Phase → ℂ, {q : Phase | a q ≠ 0} ⊆ essSupp a
  /-- Submultiplicativity $\mathrm{ess\,supp}(a b) \subseteq \mathrm{ess\,supp}(a) \cap
  \mathrm{ess\,supp}(b)$. -/
  essSupp_mul_subset : ∀ a b : Phase → ℂ, essSupp (a * b) ⊆ essSupp a ∩ essSupp b
  /-- Essential-support microlocality $\mathrm{WF}^{s - m}(T^{(m)}(a) u) \subseteq
  \mathrm{WF}^s(u) \cap \mathrm{ess\,supp}(a)$. -/
  wavefrontSet_quantize_subset : ∀ ⦃m : ℝ⦄ ⦃a : Phase → ℂ⦄,
    a ∈ symbolSubmodule m → ∀ (s : ℝ) (u : Dist),
      S.wavefrontSet (s - m) (quantize m a u) ⊆ S.wavefrontSet s u ∩ essSupp a

/-- Poisson-bracket commutator refinement on a `ParadiffCalculus` when $\rho > 1$: equips the
calculus with an antisymmetric $\mathbb{C}$-bilinear Poisson bracket $\{\cdot, \cdot\}$ and
$\mathbb{C}$-linear subprincipal quantization maps $T^{(k)}_{\mathrm{sub}}$ refining the commutator
$i [T^{(m_1)}(a), T^{(m_2)}(b)]$ modulo $\mathcal{L}^{m_1 + m_2 - \min(2, \rho)}(\mathcal{D})$. -/
class HasParadiffPoissonBracket {Phase Dist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
    {S : ExtendedSobolevScale Phase Dist} {ρ : ℝ} (C : ParadiffCalculus Phase Dist S ρ)
    (bracket : (Phase → ℂ) →ₗ[ℂ] (Phase → ℂ) →ₗ[ℂ] (Phase → ℂ))
    (subQuantize : ℝ → (Phase → ℂ) →ₗ[ℂ] (Dist →ₗ[ℂ] Dist)) : Prop where
  /-- Super-unit spatial regularity margin $\rho > 1$. -/
  one_lt_ρ : 1 < ρ
  /-- Antisymmetry $\{b, a\} = -\{a, b\}$ of the symbol Poisson bracket. -/
  bracket_swap : ∀ a b : Phase → ℂ, bracket b a = -bracket a b
  /-- Subprincipal quantization boundedness in $\mathcal{L}^{m_1 + m_2 - 1}(\mathcal{D})$. -/
  subQuantize_bracket_mem : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃a b : Phase → ℂ⦄,
    a ∈ C.symbolSubmodule m₁ → b ∈ C.symbolSubmodule m₂ →
      subQuantize (m₁ + m₂ - 1) (bracket a b) ∈ S.boundedOpSubmodule (m₁ + m₂ - 1)
  /-- Subprincipal commutator expansion modulo $\mathcal{L}^{m_1 + m_2 - \min(2, \rho)}$. -/
  comm_sub_subQuantize_mem : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃a b : Phase → ℂ⦄,
    a ∈ C.symbolSubmodule m₁ → b ∈ C.symbolSubmodule m₂ →
      Complex.I • ((C.quantize m₁ a).comp (C.quantize m₂ b) -
          (C.quantize m₂ b).comp (C.quantize m₁ a)) -
        subQuantize (m₁ + m₂ - 1) (bracket a b) ∈
          S.boundedOpSubmodule (m₁ + m₂ - min 2 ρ)

namespace ParadiffCalculus

section CalculusLaws

variable {Phase Dist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
  {S : ExtendedSobolevScale Phase Dist} {ρ : ℝ} (C : ParadiffCalculus Phase Dist S ρ)

include C in
/-- Positivity $\min(1, \rho) > 0$ of the principal symbolic gain $\rho_1 = \min(1, \rho)$. -/
theorem min_one_ρ_pos : 0 < min 1 ρ := lt_min zero_lt_one C.ρ_pos

include C in
/-- Positivity $\min(2, \rho) > 0$ of the subprincipal gain margin. -/
theorem min_two_ρ_pos : 0 < min 2 ρ := lt_min zero_lt_two C.ρ_pos

/-- Commutator gain in a limited-regularity paradifferential calculus: for
$a \in \Gamma^{m_1}_\rho$ and $b \in \Gamma^{m_2}_\rho$, the commutator
$[T^{(m_1)}(a), T^{(m_2)}(b)]$ belongs to $\mathcal{L}^{m_1 + m_2 - \min(1, \rho)}(\mathcal{D})$. -/
theorem comm_quantize_mem {m₁ m₂ : ℝ} {a b : Phase → ℂ}
    (ha : a ∈ C.symbolSubmodule m₁) (hb : b ∈ C.symbolSubmodule m₂) :
    (C.quantize m₁ a).comp (C.quantize m₂ b) - (C.quantize m₂ b).comp (C.quantize m₁ a) ∈
      S.boundedOpSubmodule (m₁ + m₂ - min 1 ρ) := by
  have h1 := C.comp_quantize_sub_mem ha hb
  have h2 : (C.quantize m₂ b).comp (C.quantize m₁ a) - C.quantize (m₁ + m₂) (a * b) ∈
      S.boundedOpSubmodule (m₁ + m₂ - min 1 ρ) := by
    simpa only [add_comm m₂ m₁, mul_comm b a] using C.comp_quantize_sub_mem hb ha
  simpa only [sub_sub_sub_cancel_right] using
    (S.boundedOpSubmodule (m₁ + m₂ - min 1 ρ)).sub_mem h1 h2

/-- Improved order-$(m_1 + m_2 - \min(2, \rho))$ commutator gain for Poisson-commuting symbols
($\{a, b\} = 0$) under a `HasParadiffPoissonBracket` refinement ($\rho > 1$). -/
theorem comm_quantize_mem_of_bracket_eq_zero
    {bracket : (Phase → ℂ) →ₗ[ℂ] (Phase → ℂ) →ₗ[ℂ] (Phase → ℂ)}
    {subQuantize : ℝ → (Phase → ℂ) →ₗ[ℂ] (Dist →ₗ[ℂ] Dist)}
    [HasParadiffPoissonBracket C bracket subQuantize]
    {m₁ m₂ : ℝ} {a b : Phase → ℂ}
    (ha : a ∈ C.symbolSubmodule m₁) (hb : b ∈ C.symbolSubmodule m₂) (hbr : bracket a b = 0) :
    (C.quantize m₁ a).comp (C.quantize m₂ b) - (C.quantize m₂ b).comp (C.quantize m₁ a) ∈
      S.boundedOpSubmodule (m₁ + m₂ - min 2 ρ) := by
  have hcomm := HasParadiffPoissonBracket.comm_sub_subQuantize_mem (C := C)
    (bracket := bracket) (subQuantize := subQuantize) ha hb
  rw [hbr, map_zero, sub_zero] at hcomm
  have hsmul := (S.boundedOpSubmodule (m₁ + m₂ - min 2 ρ)).smul_mem (-Complex.I) hcomm
  have hI : (-Complex.I) * Complex.I = 1 := by simp
  simpa only [smul_smul, hI, one_smul] using hsmul

/-- Symmetrized paradifferential operator $S_a := \frac{1}{2}(T^{(m)}(a) + T^{(m)}(a)^*)$. -/
noncomputable def symmetrizeOp (m : ℝ) (a : Phase → ℂ) : Dist →ₗ[ℂ] Dist :=
  ((2 : ℂ)⁻¹) • (C.quantize m a + C.formalAdjoint (C.quantize m a))

/-- Pointwise evaluation of the symmetrized paradifferential operator `symmetrizeOp`. -/
@[simp, grind =]
lemma symmetrizeOp_apply (m : ℝ) (a : Phase → ℂ) (u : Dist) :
    C.symmetrizeOp m a u =
      ((2 : ℂ)⁻¹) • (C.quantize m a u + C.formalAdjoint (C.quantize m a) u) := by
  simp [symmetrizeOp]

/-- Definitional unfolding of `ParadiffCalculus.symmetrizeOp`. -/
lemma symmetrizeOp_def (m : ℝ) (a : Phase → ℂ) :
    C.symmetrizeOp m a = ((2 : ℂ)⁻¹) • (C.quantize m a + C.formalAdjoint (C.quantize m a)) := by rfl

/-- Skew-adjoint discrepancy $\frac{1}{2}(T^{(m)}(a) - T^{(m)}(a)^*)$ of $T^{(m)}(a)$. -/
noncomputable def skewPartOp (m : ℝ) (a : Phase → ℂ) : Dist →ₗ[ℂ] Dist :=
  ((2 : ℂ)⁻¹) • (C.quantize m a - C.formalAdjoint (C.quantize m a))

/-- Pointwise evaluation of the skew-adjoint discrepancy operator `skewPartOp`. -/
@[simp, grind =]
lemma skewPartOp_apply (m : ℝ) (a : Phase → ℂ) (u : Dist) :
    C.skewPartOp m a u =
      ((2 : ℂ)⁻¹) • (C.quantize m a u - C.formalAdjoint (C.quantize m a) u) := by
  simp [skewPartOp]

/-- Definitional unfolding of `ParadiffCalculus.skewPartOp`. -/
lemma skewPartOp_def (m : ℝ) (a : Phase → ℂ) :
    C.skewPartOp m a = ((2 : ℂ)⁻¹) • (C.quantize m a - C.formalAdjoint (C.quantize m a)) := by rfl

/-- Exact self-adjoint + skew-adjoint decomposition
$T^{(m)}(a) = S_a + \frac{1}{2}(T^{(m)}(a) - T^{(m)}(a)^*)$. -/
theorem symmetrizeOp_add_skewPartOp (m : ℝ) (a : Phase → ℂ) :
    C.symmetrizeOp m a + C.skewPartOp m a = C.quantize m a := by
  ext u
  rw [LinearMap.add_apply, symmetrizeOp_apply, skewPartOp_apply, ← smul_add, add_add_sub_cancel,
    ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Order-$m$ boundedness $S_a \in \mathcal{L}^m(\mathcal{D})$ of `symmetrizeOp` for
$a \in \Gamma^m_\rho$. -/
theorem symmetrizeOp_mem_boundedOpSubmodule {m : ℝ} {a : Phase → ℂ}
    (ha : a ∈ C.symbolSubmodule m) : C.symmetrizeOp m a ∈ S.boundedOpSubmodule m := by
  have hT := C.quantize_mem_boundedOpSubmodule ha
  exact (S.boundedOpSubmodule m).smul_mem ((2 : ℂ)⁻¹)
    ((S.boundedOpSubmodule m).add_mem hT (C.formalAdjoint_mem_boundedOpSubmodule hT))

/-- Exact formal self-adjointness $S_a^* = S_a$ of `symmetrizeOp` for $a \in \Gamma^m_\rho$. -/
theorem formalAdjoint_symmetrizeOp {m : ℝ} {a : Phase → ℂ}
    (ha : a ∈ C.symbolSubmodule m) : C.formalAdjoint (C.symmetrizeOp m a) = C.symmetrizeOp m a := by
  rw [symmetrizeOp_def, map_smulₛₗ, map_add, C.formalAdjoint_involutive_quantize ha, add_comm]
  have hconj : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [hconj]

/-- For a real-valued symbol $a \in \Gamma^m_\rho$ ($\overline{a} = a$), the symmetrized operator
satisfies $S_a - T^{(m)}(a) \in \mathcal{L}^{m - \min(1, \rho)}(\mathcal{D})$. -/
theorem symmetrizeOp_sub_quantize_mem {m : ℝ} {a : Phase → ℂ}
    (ha : a ∈ C.symbolSubmodule m) (hreal : star a = a) :
    C.symmetrizeOp m a - C.quantize m a ∈ S.boundedOpSubmodule (m - min 1 ρ) := by
  have hadj : C.formalAdjoint (C.quantize m a) - C.quantize m a ∈
      S.boundedOpSubmodule (m - min 1 ρ) := by
    simpa only [hreal] using C.formalAdjoint_quantize_sub_mem ha
  have heq : C.symmetrizeOp m a - C.quantize m a =
      ((2 : ℂ)⁻¹) • (C.formalAdjoint (C.quantize m a) - C.quantize m a) := by
    ext u; rw [LinearMap.sub_apply, symmetrizeOp_apply, LinearMap.smul_apply, LinearMap.sub_apply]
    calc ((2 : ℂ)⁻¹) • (C.quantize m a u + C.formalAdjoint (C.quantize m a) u) - C.quantize m a u
        = ((2 : ℂ)⁻¹) • (C.quantize m a u + C.formalAdjoint (C.quantize m a) u) -
            ((2 : ℂ)⁻¹) • ((2 : ℂ) • C.quantize m a u) := by
              rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = ((2 : ℂ)⁻¹) • (C.formalAdjoint (C.quantize m a) u - C.quantize m a u) := by
            rw [← smul_sub, two_smul]; congr 1; abel
  rw [heq]; exact (S.boundedOpSubmodule (m - min 1 ρ)).smul_mem ((2 : ℂ)⁻¹) hadj

/-- For a real-valued symbol $a \in \Gamma^m_\rho$ ($\overline{a} = a$), the skew-adjoint
discrepancy $\frac{1}{2}(T^{(m)}(a) - T^{(m)}(a)^*)$ lies in
$\mathcal{L}^{m - \min(1, \rho)}(\mathcal{D})$. -/
theorem skewPartOp_mem {m : ℝ} {a : Phase → ℂ}
    (ha : a ∈ C.symbolSubmodule m) (hreal : star a = a) :
    C.skewPartOp m a ∈ S.boundedOpSubmodule (m - min 1 ρ) := by
  have hadj : C.formalAdjoint (C.quantize m a) - C.quantize m a ∈
      S.boundedOpSubmodule (m - min 1 ρ) := by
    simpa only [hreal] using C.formalAdjoint_quantize_sub_mem ha
  have hneg : C.quantize m a - C.formalAdjoint (C.quantize m a) ∈
      S.boundedOpSubmodule (m - min 1 ρ) := by
    simpa only [neg_sub] using (S.boundedOpSubmodule (m - min 1 ρ)).neg_mem hadj
  exact (S.boundedOpSubmodule (m - min 1 ρ)).smul_mem ((2 : ℂ)⁻¹) hneg

end CalculusLaws

end ParadiffCalculus

/-! ### Paradifferential Elliptic Parametrix, Iterated Bootstrap, and Microlocal Cutoff -/

section EllipticParametrix

variable {Phase Dist : Type*} [AddCommGroup Dist] [Module ℂ Dist]

/-- Left paradifferential parametrix relation modulo order $-\sigma$: $P \in \mathcal{L}^m$,
$Q \in \mathcal{L}^{-m}$, and $Q \circ P - \mathrm{Id}_{\mathcal{D}} \in \mathcal{L}^{-\sigma}$. -/
def IsLeftParametrixMod (S : ExtendedSobolevScale Phase Dist) (m σ : ℝ)
    (P Q : Dist →ₗ[ℂ] Dist) : Prop :=
  P ∈ S.boundedOpSubmodule m ∧ Q ∈ S.boundedOpSubmodule (-m) ∧
    Q.comp P - LinearMap.id ∈ S.boundedOpSubmodule (-σ)

/-- Equivalence expanding `IsLeftParametrixMod` into its order-boundedness and remainder
conditions. -/
@[simp, grind =]
lemma isLeftParametrixMod_iff (S : ExtendedSobolevScale Phase Dist) (m σ : ℝ)
    (P Q : Dist →ₗ[ℂ] Dist) :
    IsLeftParametrixMod S m σ P Q ↔
      P ∈ S.boundedOpSubmodule m ∧ Q ∈ S.boundedOpSubmodule (-m) ∧
        Q.comp P - LinearMap.id ∈ S.boundedOpSubmodule (-σ) := Iff.rfl

/-- Definitional unfolding of `IsLeftParametrixMod`. -/
lemma isLeftParametrixMod_def (S : ExtendedSobolevScale Phase Dist) (m σ : ℝ)
    (P Q : Dist →ₗ[ℂ] Dist) :
    IsLeftParametrixMod S m σ P Q =
      (P ∈ S.boundedOpSubmodule m ∧ Q ∈ S.boundedOpSubmodule (-m) ∧
        Q.comp P - LinearMap.id ∈ S.boundedOpSubmodule (-σ)) := by rfl

/-- Right paradifferential parametrix relation modulo order $-\sigma$: $P \in \mathcal{L}^m$,
$Q \in \mathcal{L}^{-m}$, and $P \circ Q - \mathrm{Id}_{\mathcal{D}} \in \mathcal{L}^{-\sigma}$. -/
def IsRightParametrixMod (S : ExtendedSobolevScale Phase Dist) (m σ : ℝ)
    (P Q : Dist →ₗ[ℂ] Dist) : Prop :=
  P ∈ S.boundedOpSubmodule m ∧ Q ∈ S.boundedOpSubmodule (-m) ∧
    P.comp Q - LinearMap.id ∈ S.boundedOpSubmodule (-σ)

/-- Equivalence expanding `IsRightParametrixMod` into its order-boundedness and remainder
conditions. -/
@[simp, grind =]
lemma isRightParametrixMod_iff (S : ExtendedSobolevScale Phase Dist) (m σ : ℝ)
    (P Q : Dist →ₗ[ℂ] Dist) :
    IsRightParametrixMod S m σ P Q ↔
      P ∈ S.boundedOpSubmodule m ∧ Q ∈ S.boundedOpSubmodule (-m) ∧
        P.comp Q - LinearMap.id ∈ S.boundedOpSubmodule (-σ) := Iff.rfl

/-- Definitional unfolding of `IsRightParametrixMod`. -/
lemma isRightParametrixMod_def (S : ExtendedSobolevScale Phase Dist) (m σ : ℝ)
    (P Q : Dist →ₗ[ℂ] Dist) :
    IsRightParametrixMod S m σ P Q =
      (P ∈ S.boundedOpSubmodule m ∧ Q ∈ S.boundedOpSubmodule (-m) ∧
        P.comp Q - LinearMap.id ∈ S.boundedOpSubmodule (-σ)) := by rfl

/-- Symbolic elliptic inversion yields a left parametrix modulo $-\min(1, \rho)$: if
$p \in \Gamma^m_\rho$ and $q \in \Gamma^{-m}_\rho$ satisfy $q p = 1$, then $T^{(-m)}(q)$ is a left
parametrix of $T^{(m)}(p)$ modulo order $-\min(1, \rho)$. -/
theorem ParadiffCalculus.isLeftParametrixMod_quantize
    {S : ExtendedSobolevScale Phase Dist} {ρ : ℝ} (C : ParadiffCalculus Phase Dist S ρ)
    {m : ℝ} {p q : Phase → ℂ} (hp : p ∈ C.symbolSubmodule m) (hq : q ∈ C.symbolSubmodule (-m))
    (hqp : q * p = 1) :
    IsLeftParametrixMod S m (min 1 ρ) (C.quantize m p) (C.quantize (-m) q) := by
  refine ⟨C.quantize_mem_boundedOpSubmodule hp, C.quantize_mem_boundedOpSubmodule hq, ?_⟩
  have hcomp : (C.quantize (-m) q).comp (C.quantize m p) - C.quantize 0 1 ∈
      S.boundedOpSubmodule (-min 1 ρ) := by
    simpa only [neg_add_cancel, zero_sub, hqp] using C.comp_quantize_sub_mem hq hp
  simpa only [sub_add_sub_cancel] using
    (S.boundedOpSubmodule (-min 1 ρ)).add_mem hcomp C.quantize_one_sub_id_mem

/-- Symbolic elliptic inversion yields a right parametrix modulo $-\min(1, \rho)$: if
$p \in \Gamma^m_\rho$ and $q \in \Gamma^{-m}_\rho$ satisfy $q p = 1$, then $T^{(-m)}(q)$ is a right
parametrix of $T^{(m)}(p)$ modulo order $-\min(1, \rho)$. -/
theorem ParadiffCalculus.isRightParametrixMod_quantize
    {S : ExtendedSobolevScale Phase Dist} {ρ : ℝ} (C : ParadiffCalculus Phase Dist S ρ)
    {m : ℝ} {p q : Phase → ℂ} (hp : p ∈ C.symbolSubmodule m) (hq : q ∈ C.symbolSubmodule (-m))
    (hqp : q * p = 1) :
    IsRightParametrixMod S m (min 1 ρ) (C.quantize m p) (C.quantize (-m) q) := by
  refine ⟨C.quantize_mem_boundedOpSubmodule hp, C.quantize_mem_boundedOpSubmodule hq, ?_⟩
  have hpq : p * q = 1 := by rw [mul_comm, hqp]
  have hcomp : (C.quantize m p).comp (C.quantize (-m) q) - C.quantize 0 1 ∈
      S.boundedOpSubmodule (-min 1 ρ) := by
    simpa only [add_neg_cancel, zero_sub, hpq] using C.comp_quantize_sub_mem hp hq
  simpa only [sub_add_sub_cancel] using
    (S.boundedOpSubmodule (-min 1 ρ)).add_mem hcomp C.quantize_one_sub_id_mem

private lemma eSobolevNorm_decomp_bound {S : ExtendedSobolevScale Phase Dist}
    {s₁ s₂ s₃ : ℝ} {A R : Dist →ₗ[ℂ] Dist} {CA CR : ℝ≥0}
    (hbA : ∀ v : Dist, S.eSobolevNorm s₁ (A v) ≤ CA * S.eSobolevNorm s₂ v)
    (hbR : ∀ u : Dist, S.eSobolevNorm s₁ (R u) ≤ CR * S.eSobolevNorm s₃ u) (v u : Dist) :
    S.eSobolevNorm s₁ (A v + R u) ≤ ↑(CA + CR) * (S.eSobolevNorm s₂ v + S.eSobolevNorm s₃ u) := by
  calc S.eSobolevNorm s₁ (A v + R u)
      ≤ S.eSobolevNorm s₁ (A v) + S.eSobolevNorm s₁ (R u) := S.eSobolevNorm_add_le s₁ (A v) (R u)
    _ ≤ CA * S.eSobolevNorm s₂ v + CR * S.eSobolevNorm s₃ u := add_le_add (hbA v) (hbR u)
    _ ≤ ↑(CA + CR) * S.eSobolevNorm s₂ v + ↑(CA + CR) * S.eSobolevNorm s₃ u :=
        add_le_add (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr le_self_add) zero_le)
          (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr le_add_self) zero_le)
    _ = ↑(CA + CR) * (S.eSobolevNorm s₂ v + S.eSobolevNorm s₃ u) := (mul_add _ _ _).symm

/-- Single-step paradifferential elliptic regularity ($\theta \le \sigma$): if $P$ admits a left
parametrix $Q$ modulo $-\sigma$, then
$\|u\|_{H^{s + \theta}} \le C (\|P u\|_{H^{s + \theta - m}} + \|u\|_{H^s})$ and
$\mathrm{WF}^{s + \theta}(u) \subseteq \mathrm{WF}^{s + \theta - m}(P u) \cup \mathrm{WF}^s(u)$. -/
theorem IsLeftParametrixMod.elliptic_bound_single_step
    {S : ExtendedSobolevScale Phase Dist} {m σ : ℝ} {P Q : Dist →ₗ[ℂ] Dist}
    (hPQ : IsLeftParametrixMod S m σ P Q) (s : ℝ) {θ : ℝ} (hθ : θ ≤ σ) :
    (∃ C : ℝ≥0, ∀ u : Dist,
      S.eSobolevNorm (s + θ) u ≤ C * (S.eSobolevNorm (s + θ - m) (P u) + S.eSobolevNorm s u)) ∧
      ∀ u : Dist, S.wavefrontSet (s + θ) u ⊆
        S.wavefrontSet (s + θ - m) (P u) ∪ S.wavefrontSet s u := by
  rcases hPQ with ⟨_, hQ, hrem⟩
  let R : Dist →ₗ[ℂ] Dist := LinearMap.id - Q.comp P
  have hR_σ : R ∈ S.boundedOpSubmodule (-σ) := by
    have hmem := (S.boundedOpSubmodule (-σ)).neg_mem hrem; simpa only [R, neg_sub] using hmem
  have hR_θ := S.boundedOpSubmodule_mono (neg_le_neg hθ) hR_σ
  rcases hQ (s + θ - m) with ⟨⟨CQ, hbQ⟩, hwfQ⟩; rcases hR_θ s with ⟨⟨CR, hbR⟩, hwfR⟩
  have hordQ : s + θ - m - -m = s + θ := by ring
  have hordR : s - -θ = s + θ := by ring
  have hu_decomp (u : Dist) : u = Q (P u) + R u := by simp [R, add_sub_cancel]
  refine ⟨⟨CQ + CR, fun u ↦ ?_⟩, fun u ↦ ?_⟩
  · conv_lhs => rw [hu_decomp u]
    exact eSobolevNorm_decomp_bound (fun v ↦ by simpa only [hordQ] using hbQ v)
      (fun w ↦ by simpa only [hordR] using hbR w) (P u) u
  · conv_lhs => rw [hu_decomp u]
    refine (S.wavefrontSet_add_subset (s + θ) (Q (P u)) (R u)).trans (Set.union_subset ?_ ?_)
    · exact Set.Subset.trans (by simpa only [hordQ] using hwfQ (P u)) Set.subset_union_left
    · exact Set.Subset.trans (by simpa only [hordR] using hwfR u) Set.subset_union_right

/-- Iterated arbitrary-gain paradifferential elliptic bootstrap: if $P$ admits a left parametrix $Q$
modulo $-\sigma$ with $\sigma > 0$, then for every $s \in \mathbb{R}$ and every gain $t \ge 0$
there exists $C \in \mathbb{R}_{\ge 0}$ such that $\|u\|_{H^{s + t}} \le C (\|P u\|_{H^{s + t - m}}
+ \|u\|_{H^s})$ and $\mathrm{WF}^{s + t}(u) \subseteq \mathrm{WF}^{s + t - m}(P u) \cup
\mathrm{WF}^s(u)$ for all $u \in \mathcal{D}$. -/
theorem IsLeftParametrixMod.elliptic_bootstrap
    {S : ExtendedSobolevScale Phase Dist} {m σ : ℝ} {P Q : Dist →ₗ[ℂ] Dist}
    (hPQ : IsLeftParametrixMod S m σ P Q) (hσ : 0 < σ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∃ C : ℝ≥0, ∀ u : Dist,
      S.eSobolevNorm (s + t) u ≤ C * (S.eSobolevNorm (s + t - m) (P u) + S.eSobolevNorm s u)) ∧
      ∀ u : Dist, S.wavefrontSet (s + t) u ⊆
        S.wavefrontSet (s + t - m) (P u) ∪ S.wavefrontSet s u := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / σ)
  let k : ℕ := n + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let δ : ℝ := t / (k : ℝ)
  have hδ_nonneg : 0 ≤ δ := div_nonneg ht hk_pos.le
  have hδ_le_σ : δ ≤ σ := (div_le_iff₀ hk_pos).mpr
    ((div_lt_iff₀' hσ).mp (hn.trans (by exact_mod_cast Nat.lt_succ_self n))).le
  have hind : ∀ j : ℕ, j ≤ k →
      (∃ C : ℝ≥0, ∀ u : Dist,
        S.eSobolevNorm (s + (j : ℝ) * δ) u ≤
          C * (S.eSobolevNorm (s + t - m) (P u) + S.eSobolevNorm s u)) ∧
        ∀ u : Dist, S.wavefrontSet (s + (j : ℝ) * δ) u ⊆
          S.wavefrontSet (s + t - m) (P u) ∪ S.wavefrontSet s u := by
    intro j; induction j with
    | zero => intro _; exact ⟨⟨1, fun _ ↦ by simp⟩, fun _ ↦ by simp⟩
    | succ j ih =>
      intro hjk
      rcases ih (Nat.le_of_succ_le hjk) with ⟨⟨Cj, hbj⟩, hwfj⟩
      rcases hPQ.elliptic_bound_single_step (s + (j : ℝ) * δ) hδ_le_σ with ⟨⟨C1, hb1⟩, hwf1⟩
      have hstep_eq : s + ((j + 1 : ℕ) : ℝ) * δ = s + (j : ℝ) * δ + δ := by push_cast; ring
      have hle_t : s + (j : ℝ) * δ + δ - m ≤ s + t - m := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
        have h2 := mul_le_mul_of_nonneg_right h1 hδ_nonneg
        have hkδ : (k : ℝ) * δ = t := mul_div_cancel₀ t hk_pos.ne'
        linarith [hstep_eq]
      refine ⟨⟨C1 * (1 + Cj), fun u ↦ ?_⟩, fun u ↦ ?_⟩
      · rw [hstep_eq]
        calc S.eSobolevNorm (s + (j : ℝ) * δ + δ) u
            ≤ C1 * (S.eSobolevNorm (s + (j : ℝ) * δ + δ - m) (P u) +
                S.eSobolevNorm (s + (j : ℝ) * δ) u) := hb1 u
          _ ≤ C1 * (S.eSobolevNorm (s + t - m) (P u) +
                Cj * (S.eSobolevNorm (s + t - m) (P u) + S.eSobolevNorm s u)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (S.eSobolevNorm_mono hle_t (P u)) (hbj u)) zero_le
          _ ≤ C1 * ((1 + ↑Cj) * (S.eSobolevNorm (s + t - m) (P u) + S.eSobolevNorm s u)) := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              rw [add_mul, one_mul]; exact add_le_add le_self_add le_rfl
          _ = ↑(C1 * (1 + Cj)) * (S.eSobolevNorm (s + t - m) (P u) + S.eSobolevNorm s u) := by
              rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, mul_assoc]
      · rw [hstep_eq]
        exact (hwf1 u).trans
          (Set.union_subset ((S.wavefrontSet_mono hle_t (P u)).trans Set.subset_union_left)
            (hwfj u))
  have hkδ : (k : ℝ) * δ = t := mul_div_cancel₀ t hk_pos.ne'
  simpa only [hkδ] using hind k le_rfl

/-- Global Sobolev transfer by iterated paradifferential elliptic bootstrap: if $P$ admits a left
parametrix modulo $-\sigma$ ($\sigma > 0$), $u \in H^s$, and $P u \in H^{s + t - m}$ ($t \ge 0$),
then $u \in H^{s + t}$. -/
theorem IsLeftParametrixMod.memExtendedSobolev_of_bootstrap
    {S : ExtendedSobolevScale Phase Dist} {m σ : ℝ} {P Q : Dist →ₗ[ℂ] Dist}
    (hPQ : IsLeftParametrixMod S m σ P Q) (hσ : 0 < σ) {s t : ℝ} (ht : 0 ≤ t) {u : Dist}
    (hPu : S.MemExtendedSobolev (s + t - m) (P u)) (hu : S.MemExtendedSobolev s u) :
    S.MemExtendedSobolev (s + t) u := by
  rcases (hPQ.elliptic_bootstrap hσ s ht).1 with ⟨C, hb⟩
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hPu, hu⟩)) (hb u)

/-- Symbolic microlocal cutoff remainder: if $p \in \Gamma^m_\rho$, $q \in \Gamma^{-m}_\rho$, and
$\chi \in \Gamma^0_\rho$ satisfy $q p = \chi$, then $T^{(-m)}(q) \circ T^{(m)}(p) - T^{(0)}(\chi)
\in \mathcal{L}^{-\min(1, \rho)}(\mathcal{D})$. -/
theorem ParadiffCalculus.microlocal_cutoff_sub_mem
    {S : ExtendedSobolevScale Phase Dist} {ρ : ℝ} (C : ParadiffCalculus Phase Dist S ρ)
    {m : ℝ} {p q χ : Phase → ℂ} (hp : p ∈ C.symbolSubmodule m) (hq : q ∈ C.symbolSubmodule (-m))
    (hqp : q * p = χ) :
    (C.quantize (-m) q).comp (C.quantize m p) - C.quantize 0 χ ∈
      S.boundedOpSubmodule (-min 1 ρ) := by
  simpa only [neg_add_cancel, zero_sub, hqp] using C.comp_quantize_sub_mem hq hp

/-- Quantitative and wavefront microlocal elliptic cutoff regularity: if $p \in \Gamma^m_\rho$ and
$q \in \Gamma^{-m}_\rho$ satisfy $q p = \chi$, then for every $s \in \mathbb{R}$ and
$\theta \le \min(1, \rho)$, $\|T^{(0)}(\chi) u\|_{H^{s + \theta}} \le K (\|T^{(m)}(p)
u\|_{H^{s + \theta - m}} + \|u\|_{H^s})$ and $\mathrm{WF}^{s + \theta}(T^{(0)}(\chi) u) \subseteq
(\mathrm{WF}^{s + \theta - m}(T^{(m)}(p) u) \cap \mathrm{ess\,supp}(q)) \cup \mathrm{WF}^s(u)$. -/
theorem ParadiffCalculus.microlocal_cutoff_regularity
    {S : ExtendedSobolevScale Phase Dist} {ρ : ℝ} (C : ParadiffCalculus Phase Dist S ρ)
    {m : ℝ} {p q χ : Phase → ℂ} (hp : p ∈ C.symbolSubmodule m) (hq : q ∈ C.symbolSubmodule (-m))
    (hqp : q * p = χ) (s : ℝ) {θ : ℝ} (hθ : θ ≤ min 1 ρ) :
    (∃ K : ℝ≥0, ∀ u : Dist,
      S.eSobolevNorm (s + θ) (C.quantize 0 χ u) ≤
        K * (S.eSobolevNorm (s + θ - m) (C.quantize m p u) + S.eSobolevNorm s u)) ∧
      ∀ u : Dist, S.wavefrontSet (s + θ) (C.quantize 0 χ u) ⊆
        (S.wavefrontSet (s + θ - m) (C.quantize m p u) ∩ C.essSupp q) ∪ S.wavefrontSet s u := by
  let R : Dist →ₗ[ℂ] Dist := C.quantize 0 χ - (C.quantize (-m) q).comp (C.quantize m p)
  have hR_min : R ∈ S.boundedOpSubmodule (-min 1 ρ) := by
    have hmem := (S.boundedOpSubmodule (-min 1 ρ)).neg_mem (C.microlocal_cutoff_sub_mem hp hq hqp)
    simpa only [R, neg_sub] using hmem
  have hR_θ := S.boundedOpSubmodule_mono (neg_le_neg hθ) hR_min
  rcases (C.quantize_mem_boundedOpSubmodule hq) (s + θ - m) with ⟨⟨CQ, hbQ⟩, _⟩
  rcases hR_θ s with ⟨⟨CR, hbR⟩, hwfR⟩
  have hordQ : s + θ - m - -m = s + θ := by ring
  have hordR : s - -θ = s + θ := by ring
  have hdecomp (u : Dist) : C.quantize 0 χ u = C.quantize (-m) q (C.quantize m p u) + R u := by
    simp [R]
  refine ⟨⟨CQ + CR, fun u ↦ ?_⟩, fun u ↦ ?_⟩
  · rw [hdecomp u]
    exact eSobolevNorm_decomp_bound (fun v ↦ by simpa only [hordQ] using hbQ v)
      (fun w ↦ by simpa only [hordR] using hbR w) (C.quantize m p u) u
  · rw [hdecomp u]
    refine (S.wavefrontSet_add_subset (s + θ) _ _).trans (Set.union_subset ?_ ?_)
    · have hwfQ := C.wavefrontSet_quantize_subset hq (s + θ - m) (C.quantize m p u)
      rw [hordQ] at hwfQ; exact hwfQ.trans Set.subset_union_left
    · exact Set.Subset.trans (by simpa only [hordR] using hwfR u) Set.subset_union_right

end EllipticParametrix

end Microlocal
