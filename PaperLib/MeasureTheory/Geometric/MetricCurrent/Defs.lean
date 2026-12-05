module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.Lipschitz
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Ambrosio–Kirchheim Metric Differential Forms and Metric Currents

This module formalizes $k$-dimensional and $1$-dimensional metric differential forms
`PaperLib.MeasureTheory.MetricForm` ($\mathcal{D}^k(E)$) and
`PaperLib.MeasureTheory.MetricForm1` ($\mathcal{D}^1(E)$), exterior differentials,
mass-dominating Borel measures, Ambrosio–Kirchheim metric currents
`PaperLib.MeasureTheory.MetricCurrent` ($\mathcal{M}_k(E)$) and
`PaperLib.MeasureTheory.MetricCurrent1` ($\mathcal{M}_1(E)$) with their real module structures,
boundary operators, boundaryless $1$-currents, the Dirac $0$-current, and mass-admissible form
sequences.

## Main definitions

- `PaperLib.MeasureTheory.MetricForm`, `PaperLib.MeasureTheory.MetricForm1`: metric differential
  $k$-forms $\mathcal{D}^k(E)$ and $1$-forms $\mathcal{D}^1(E)$ on a pseudometric space $E$.
- `PaperLib.MeasureTheory.MetricForm.extDeriv`, `PaperLib.MeasureTheory.extDeriv1`: formal
  exterior differentials on metric forms.
- `PaperLib.MeasureTheory.IsMassDominatingMeasure`,
  `PaperLib.MeasureTheory.IsMassDominatingMeasure1`: mass-domination predicates for finite Borel
  measures.
- `PaperLib.MeasureTheory.MetricCurrent`, `PaperLib.MeasureTheory.MetricCurrent1`:
  Ambrosio–Kirchheim $k$-currents $\mathcal{M}_k(E)$ and $1$-currents $\mathcal{M}_1(E)$.
- `PaperLib.MeasureTheory.MetricCurrent.boundary`,
  `PaperLib.MeasureTheory.MetricCurrent1.boundary`,
  `PaperLib.MeasureTheory.MetricCurrent1.IsBoundaryless`: boundary operators and boundaryless
  $1$-currents.
- `PaperLib.MeasureTheory.diracZeroCurrent`, `PaperLib.MeasureTheory.IsAdmissibleMassSeq`: the
  Dirac $0$-current on $\mathbb{R}$ and mass-admissible sequences of metric $1$-forms.

## Main results

- `PaperLib.MeasureTheory.MetricForm1.equivMetricForm`,
  `PaperLib.MeasureTheory.MetricCurrent1.equivMetricCurrent`: canonical identifications between
  $1$-forms/$1$-currents and the $k = 1$ specializations.
- Real vector space structure (`AddCommGroup`, `Module ℝ`) on
  `PaperLib.MeasureTheory.MetricCurrent1` and subspace closure of boundaryless $1$-currents.
- `PaperLib.MeasureTheory.isAdmissibleMassSeq_iff_real`: equivalence between extended-real and
  real summability formulations of mass-admissible form sequences.

## References

- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. **185** (2000),
  no. 1, 1–80, <https://doi.org/10.1007/bf02392711>.
- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996,
  <https://doi.org/10.1007/978-3-642-62010-2>.
-/

namespace PaperLib.MeasureTheory

public section

open Set
open _root_.MeasureTheory
open scoped ENNReal Topology

section MetricForms

variable {E : Type*} [PseudoMetricSpace E]

/-- Updating one coordinate of a tuple of Lipschitz functions by a Lipschitz function yields a
tuple of Lipschitz functions. -/
lemma isLip_update {k : ℕ} {π : Fin k → E → ℝ} (hπ : ∀ j : Fin k, IsLip (π j))
    (i : Fin k) {g : E → ℝ} (hg : IsLip g) :
    ∀ j : Fin k, IsLip (Function.update π i g j) := fun j ↦ by
  by_cases hj : j = i
  · subst hj; simpa using hg
  · simpa [hj] using hπ j

variable (E) in
/-- A $k$-dimensional metric differential form $\omega = (f, \pi_1, \dots, \pi_k) \in
\mathcal{D}^k(E)$ consists of $f \in \mathrm{Lip}_b(E, \mathbb{R})$ and
$\pi_1, \dots, \pi_k \in \mathrm{Lip}(E, \mathbb{R})$. -/
@[ext]
structure MetricForm (k : ℕ) where
  /-- The bounded Lipschitz coefficient function $f \in \mathrm{Lip}_b(E, \mathbb{R})$. -/
  f : E → ℝ
  /-- Proof that $f$ is bounded and Lipschitz. -/
  hf : IsBoundedLip f
  /-- The $k$-tuple of Lipschitz functions $\pi_i \in \mathrm{Lip}(E, \mathbb{R})$. -/
  π : Fin k → E → ℝ
  /-- Proof that each $\pi_i$ is Lipschitz. -/
  hπ : ∀ i : Fin k, IsLip (π i)

variable (E) in
/-- A $1$-dimensional metric differential form $\omega = (f, \pi) \in \mathcal{D}^1(E)$ consists of
$f \in \mathrm{Lip}_b(E, \mathbb{R})$ and $\pi \in \mathrm{Lip}(E, \mathbb{R})$. -/
@[ext]
structure MetricForm1 where
  /-- The bounded Lipschitz coefficient function $f \in \mathrm{Lip}_b(E, \mathbb{R})$. -/
  f : E → ℝ
  /-- Proof that $f$ is bounded and Lipschitz. -/
  hf : IsBoundedLip f
  /-- The Lipschitz argument $\pi \in \mathrm{Lip}(E, \mathbb{R})$. -/
  π : E → ℝ
  /-- Proof that $\pi$ is Lipschitz. -/
  hπ : IsLip π

/-- Convert a $1$-form in `MetricForm1 E` to `MetricForm E 1`. -/
@[expose] def MetricForm1.toMetricForm (ω : MetricForm1 E) : MetricForm E 1 :=
  ⟨ω.f, ω.hf, fun _ ↦ ω.π, fun _ ↦ ω.hπ⟩

/-- Convert a $1$-form in `MetricForm E 1` to `MetricForm1 E`. -/
@[expose] def MetricForm.toMetricForm1 (ω : MetricForm E 1) : MetricForm1 E :=
  ⟨ω.f, ω.hf, ω.π 0, ω.hπ 0⟩

/-- Canonical equivalence between `MetricForm1 E` and `MetricForm E 1`. -/
@[expose] def MetricForm1.equivMetricForm : MetricForm1 E ≃ MetricForm E 1 where
  toFun := MetricForm1.toMetricForm
  invFun := MetricForm.toMetricForm1
  left_inv _ := rfl
  right_inv ω := MetricForm.ext rfl <| funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl

/-- The metric exterior derivative $d : \mathcal{D}^k(E) \to \mathcal{D}^{k+1}(E)$ defined by
$d(f, \pi_1, \dots, \pi_k) := (1, f, \pi_1, \dots, \pi_k)$. -/
@[expose] def MetricForm.extDeriv {k : ℕ} (ω : MetricForm E k) : MetricForm E (k + 1) :=
  ⟨fun _ ↦ 1, isBoundedLip_const 1, Fin.cons ω.f ω.π, Fin.cases ω.hf.isLip ω.hπ⟩

@[simp]
lemma MetricForm.extDeriv_f {k : ℕ} (ω : MetricForm E k) : ω.extDeriv.f = fun _ ↦ 1 := rfl

@[simp]
lemma MetricForm.extDeriv_π_zero {k : ℕ} (ω : MetricForm E k) : ω.extDeriv.π 0 = ω.f := rfl

@[simp]
lemma MetricForm.extDeriv_π_succ {k : ℕ} (ω : MetricForm E k) (i : Fin k) :
    ω.extDeriv.π i.succ = ω.π i := rfl

/-- The metric exterior derivative $df = (1, f) \in \mathcal{D}^1(E)$ of a $0$-form
$f \in \mathrm{Lip}_b(E, \mathbb{R})$. -/
@[expose] def extDeriv1 (f : E → ℝ) (hf : IsBoundedLip f) : MetricForm1 E :=
  ⟨fun _ ↦ 1, isBoundedLip_const 1, f, hf.isLip⟩

@[simp]
lemma extDeriv1_f (f : E → ℝ) (hf : IsBoundedLip f) : (extDeriv1 f hf).f = fun _ ↦ 1 := rfl

@[simp]
lemma extDeriv1_π (f : E → ℝ) (hf : IsBoundedLip f) : (extDeriv1 f hf).π = f := rfl

/-- The identically zero $k$-dimensional metric form $(0, 0, \dots, 0) \in \mathcal{D}^k(E)$. -/
@[expose] def MetricForm.zero (k : ℕ) : MetricForm E k :=
  ⟨0, isBoundedLip_zero, fun _ ↦ 0, fun _ ↦ isLip_zero⟩

/-- The identically zero $1$-dimensional metric form $(0, 0) \in \mathcal{D}^1(E)$. -/
@[expose] def MetricForm1.zero : MetricForm1 E := ⟨0, isBoundedLip_zero, 0, isLip_zero⟩

@[simp] lemma MetricForm1.zero_f : (MetricForm1.zero : MetricForm1 E).f = 0 := rfl

@[simp] lemma MetricForm1.zero_π : (MetricForm1.zero : MetricForm1 E).π = 0 := rfl

end MetricForms

section MetricCurrentsDef

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- A finite Borel measure $\mu$ on $E$ dominates a $k$-dimensional functional
$T : \mathcal{D}^k(E) \to \mathbb{R}$ if
$|T(f, \pi_1, \dots, \pi_k)| \le \prod_{i=1}^k \mathrm{Lip}(\pi_i) \int_E |f| \, d\mu$
for every $(f, \pi_1, \dots, \pi_k) \in \mathcal{D}^k(E)$. -/
@[expose] def IsMassDominatingMeasure {k : ℕ} (T : MetricForm E k → ℝ) (μ : Measure E) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ ω : MetricForm E k, |T ω| ≤ (∏ i : Fin k, lipConst (ω.π i)) * ∫ x, |ω.f x| ∂μ

lemma isMassDominatingMeasure_iff {k : ℕ} {T : MetricForm E k → ℝ} {μ : Measure E} :
    IsMassDominatingMeasure T μ ↔
      IsFiniteMeasure μ ∧
        ∀ ω : MetricForm E k, |T ω| ≤ (∏ i : Fin k, lipConst (ω.π i)) * ∫ x, |ω.f x| ∂μ :=
  Iff.rfl

/-- A finite Borel measure $\mu$ on $E$ dominates a $1$-dimensional functional
$T : \mathcal{D}^1(E) \to \mathbb{R}$ if
$|T(f, \pi)| \le \mathrm{Lip}(\pi) \int_E |f| \, d\mu$ for every $(f, \pi) \in \mathcal{D}^1(E)$. -/
@[expose] def IsMassDominatingMeasure1 (T : MetricForm1 E → ℝ) (μ : Measure E) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ ω : MetricForm1 E, |T ω| ≤ lipConst ω.π * ∫ x, |ω.f x| ∂μ

lemma isMassDominatingMeasure1_iff {T : MetricForm1 E → ℝ} {μ : Measure E} :
    IsMassDominatingMeasure1 T μ ↔
      IsFiniteMeasure μ ∧ ∀ ω : MetricForm1 E, |T ω| ≤ lipConst ω.π * ∫ x, |ω.f x| ∂μ :=
  Iff.rfl

/-- Non-vacuity witness: the zero measure dominates the zero $k$-dimensional functional. -/
theorem isMassDominatingMeasure_zero (k : ℕ) :
    IsMassDominatingMeasure (fun _ : MetricForm E k ↦ (0 : ℝ)) (0 : Measure E) :=
  ⟨inferInstance, fun _ ↦ by simp⟩

/-- Non-tautology witness: the constant functional $1$ is not dominated by the zero measure. -/
theorem not_isMassDominatingMeasure_const_one (k : ℕ) :
    ¬ IsMassDominatingMeasure (fun _ : MetricForm E k ↦ (1 : ℝ)) (0 : Measure E) := by
  intro h; have h1 := h.2 (MetricForm.zero k)
  simp only [abs_one, integral_zero_measure, mul_zero] at h1; linarith

/-- Non-vacuity witness: the zero measure dominates the zero $1$-dimensional functional. -/
theorem isMassDominatingMeasure1_zero :
    IsMassDominatingMeasure1 (fun _ : MetricForm1 E ↦ (0 : ℝ)) (0 : Measure E) :=
  ⟨inferInstance, fun _ ↦ by simp⟩

/-- Non-tautology witness: the constant functional $1$ is not dominated by the zero measure. -/
theorem not_isMassDominatingMeasure1_const_one :
    ¬ IsMassDominatingMeasure1 (fun _ : MetricForm1 E ↦ (1 : ℝ)) (0 : Measure E) := by
  intro h; have h1 := h.2 MetricForm1.zero
  simp only [abs_one, integral_zero_measure, mul_zero] at h1; linarith

variable (E) in
/-- A real $k$-dimensional metric current $T \in \mathcal{M}_k(E)$ in the sense of Ambrosio and
Kirchheim: a multilinear functional on $\mathcal{D}^k(E)$ satisfying continuity under pointwise
convergence of $\pi_i^n \to \pi_i$ with uniformly bounded Lipschitz constants, locality when some
$\pi_i$ is constant on $\{x : f(x) \ne 0\}$, and domination by a finite Borel measure. -/
structure MetricCurrent (k : ℕ) where
  /-- The underlying functional $\omega \mapsto T(\omega)$ on $\mathcal{D}^k(E)$. -/
  toFun : MetricForm E k → ℝ
  /-- Additivity in the first argument $f \in \mathrm{Lip}_b(E, \mathbb{R})$. -/
  map_add_left : ∀ (f₁ f₂ : E → ℝ) (hf₁ : IsBoundedLip f₁) (hf₂ : IsBoundedLip f₂)
    (π : Fin k → E → ℝ) (hπ : ∀ i : Fin k, IsLip (π i)),
      toFun ⟨fun x ↦ f₁ x + f₂ x, hf₁.add hf₂, π, hπ⟩ =
        toFun ⟨f₁, hf₁, π, hπ⟩ + toFun ⟨f₂, hf₂, π, hπ⟩
  /-- Scalar homogeneity in the first argument $f \in \mathrm{Lip}_b(E, \mathbb{R})$. -/
  map_smul_left : ∀ (c : ℝ) (ω : MetricForm E k),
    toFun ⟨fun x ↦ c * ω.f x, ω.hf.smul c, ω.π, ω.hπ⟩ = c * toFun ω
  /-- Additivity in each Lipschitz argument $\pi_i \in \mathrm{Lip}(E, \mathbb{R})$. -/
  map_add_right : ∀ (ω : MetricForm E k) (i : Fin k) (π' : E → ℝ) (hπ' : IsLip π'),
    toFun ⟨ω.f, ω.hf, Function.update ω.π i (fun x ↦ ω.π i x + π' x),
        isLip_update ω.hπ i ((ω.hπ i).add hπ')⟩ =
      toFun ω + toFun ⟨ω.f, ω.hf, Function.update ω.π i π', isLip_update ω.hπ i hπ'⟩
  /-- Scalar homogeneity in each Lipschitz argument $\pi_i \in \mathrm{Lip}(E, \mathbb{R})$. -/
  map_smul_right : ∀ (c : ℝ) (ω : MetricForm E k) (i : Fin k),
    toFun ⟨ω.f, ω.hf, Function.update ω.π i (fun x ↦ c * ω.π i x),
        isLip_update ω.hπ i ((ω.hπ i).smul c)⟩ =
      c * toFun ω
  /-- Continuity under pointwise convergence $\pi_i^n \to \pi_i$ with uniformly bounded Lipschitz
  constants $\mathrm{Lip}(\pi_i^n) \le C$. -/
  continuous_of_tendsto : ∀ (f : E → ℝ) (hf : IsBoundedLip f)
    (πs : ℕ → Fin k → E → ℝ) (hπs : ∀ n i, IsLip (πs n i))
    (π : Fin k → E → ℝ) (hπ : ∀ i, IsLip (π i)) (C : ℝ),
      (∀ n i, lipConst (πs n i) ≤ C) →
      (∀ i x, Filter.Tendsto (fun n ↦ πs n i x) Filter.atTop (nhds (π i x))) →
        Filter.Tendsto (fun n ↦ toFun ⟨f, hf, πs n, hπs n⟩) Filter.atTop
          (nhds (toFun ⟨f, hf, π, hπ⟩))
  /-- Locality: $T(f, \pi_1, \dots, \pi_k) = 0$ if some $\pi_i$ is constant on
  $\{x : f(x) \ne 0\}$. -/
  locality : ∀ (ω : MetricForm E k) (i : Fin k) (c : ℝ),
    (∀ x : E, ω.f x ≠ 0 → ω.π i x = c) → toFun ω = 0
  /-- Existence of a finite Borel measure $\mu$ dominating $T$. -/
  exists_massDominatingMeasure : ∃ μ : Measure E, IsMassDominatingMeasure toFun μ

instance {k : ℕ} : CoeFun (MetricCurrent E k) (fun _ ↦ MetricForm E k → ℝ) :=
  ⟨MetricCurrent.toFun⟩

@[ext]
lemma MetricCurrent.ext {k : ℕ} {T₁ T₂ : MetricCurrent E k}
    (h : ∀ ω : MetricForm E k, T₁ ω = T₂ ω) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; exact funext h

/-- The boundary $\partial T : \mathcal{D}^k(E) \to \mathbb{R}$ of a $(k+1)$-dimensional metric
current $T \in \mathcal{M}_{k+1}(E)$, given by $\partial T(\omega) := T(d\omega)$. -/
@[expose] def MetricCurrent.boundary {k : ℕ} (T : MetricCurrent E (k + 1)) (ω : MetricForm E k) :
    ℝ :=
  T ω.extDeriv

@[simp]
lemma MetricCurrent.boundary_apply {k : ℕ} (T : MetricCurrent E (k + 1)) (ω : MetricForm E k) :
    T.boundary ω = T ω.extDeriv := rfl

variable (E) in
/-- A real $1$-dimensional metric current $T \in \mathcal{M}_1(E)$ in the sense of Ambrosio and
Kirchheim: a bilinear functional on $\mathcal{D}^1(E)$ satisfying continuity under pointwise
convergence of $\pi_n \to \pi$ with uniformly bounded Lipschitz constants, locality when $\pi$ is
constant on $\{x : f(x) \ne 0\}$, and domination by a finite Borel measure. -/
structure MetricCurrent1 where
  /-- The underlying bilinear functional $\omega \mapsto T(\omega)$ on $\mathcal{D}^1(E)$. -/
  toFun : MetricForm1 E → ℝ
  /-- Additivity in the first argument $f \in \mathrm{Lip}_b(E, \mathbb{R})$. -/
  map_add_left : ∀ (f₁ f₂ : E → ℝ) (hf₁ : IsBoundedLip f₁) (hf₂ : IsBoundedLip f₂)
    (π : E → ℝ) (hπ : IsLip π),
      toFun ⟨fun x ↦ f₁ x + f₂ x, hf₁.add hf₂, π, hπ⟩ =
        toFun ⟨f₁, hf₁, π, hπ⟩ + toFun ⟨f₂, hf₂, π, hπ⟩
  /-- Scalar homogeneity in the first argument $f \in \mathrm{Lip}_b(E, \mathbb{R})$. -/
  map_smul_left : ∀ (c : ℝ) (ω : MetricForm1 E),
    toFun ⟨fun x ↦ c * ω.f x, ω.hf.smul c, ω.π, ω.hπ⟩ = c * toFun ω
  /-- Additivity in the second argument $\pi \in \mathrm{Lip}(E, \mathbb{R})$. -/
  map_add_right : ∀ (f : E → ℝ) (hf : IsBoundedLip f)
    (π₁ π₂ : E → ℝ) (hπ₁ : IsLip π₁) (hπ₂ : IsLip π₂),
      toFun ⟨f, hf, fun x ↦ π₁ x + π₂ x, hπ₁.add hπ₂⟩ =
        toFun ⟨f, hf, π₁, hπ₁⟩ + toFun ⟨f, hf, π₂, hπ₂⟩
  /-- Scalar homogeneity in the second argument $\pi \in \mathrm{Lip}(E, \mathbb{R})$. -/
  map_smul_right : ∀ (c : ℝ) (ω : MetricForm1 E),
    toFun ⟨ω.f, ω.hf, fun x ↦ c * ω.π x, ω.hπ.smul c⟩ = c * toFun ω
  /-- Continuity under pointwise convergence $\pi_n \to \pi$ with uniformly bounded Lipschitz
  constants $\mathrm{Lip}(\pi_n) \le C$. -/
  continuous_of_tendsto : ∀ (f : E → ℝ) (hf : IsBoundedLip f)
    (πs : ℕ → E → ℝ) (hπs : ∀ n, IsLip (πs n)) (π : E → ℝ) (hπ : IsLip π) (C : ℝ),
      (∀ n, lipConst (πs n) ≤ C) →
      (∀ x, Filter.Tendsto (fun n ↦ πs n x) Filter.atTop (nhds (π x))) →
        Filter.Tendsto (fun n ↦ toFun ⟨f, hf, πs n, hπs n⟩) Filter.atTop
          (nhds (toFun ⟨f, hf, π, hπ⟩))
  /-- Locality: $T(f, \pi) = 0$ if $\pi$ is constant on $\{x : f(x) \ne 0\}$. -/
  locality : ∀ (ω : MetricForm1 E) (c : ℝ), (∀ x : E, ω.f x ≠ 0 → ω.π x = c) → toFun ω = 0
  /-- Existence of a finite Borel measure $\mu$ dominating $T$. -/
  exists_massDominatingMeasure : ∃ μ : Measure E, IsMassDominatingMeasure1 toFun μ

instance : CoeFun (MetricCurrent1 E) (fun _ ↦ MetricForm1 E → ℝ) :=
  ⟨MetricCurrent1.toFun⟩

@[ext]
lemma MetricCurrent1.ext {T₁ T₂ : MetricCurrent1 E}
    (h : ∀ ω : MetricForm1 E, T₁ ω = T₂ ω) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; exact funext h

/-- Convert a $1$-current in `MetricCurrent1 E` to `MetricCurrent E 1`. -/
@[expose] def MetricCurrent1.toMetricCurrent (T : MetricCurrent1 E) : MetricCurrent E 1 where
  toFun ω := T ω.toMetricForm1
  map_add_left f₁ f₂ hf₁ hf₂ π hπ := T.map_add_left f₁ f₂ hf₁ hf₂ (π 0) (hπ 0)
  map_smul_left c ω := T.map_smul_left c ω.toMetricForm1
  map_add_right ω i π' hπ' := by
    simpa [MetricForm.toMetricForm1, Subsingleton.elim i 0] using
      T.map_add_right ω.f ω.hf (ω.π 0) π' (ω.hπ 0) hπ'
  map_smul_right c ω i := by
    simpa [MetricForm.toMetricForm1, Subsingleton.elim i 0] using T.map_smul_right c ω.toMetricForm1
  continuous_of_tendsto f hf πs hπs π hπ C hC htend :=
    T.continuous_of_tendsto f hf (fun n ↦ πs n 0) (fun n ↦ hπs n 0) (π 0) (hπ 0) C
      (fun n ↦ hC n 0) (htend 0)
  locality ω i c hloc := by
    rw [Subsingleton.elim i 0] at hloc; exact T.locality ω.toMetricForm1 c hloc
  exists_massDominatingMeasure := by
    rcases T.exists_massDominatingMeasure with ⟨μ, hfin, hμ⟩
    exact ⟨μ, hfin, fun ω ↦ by rw [Fin.prod_univ_one]; exact hμ ω.toMetricForm1⟩

/-- Convert a $1$-current in `MetricCurrent E 1` to `MetricCurrent1 E`. -/
@[expose] def MetricCurrent.toMetricCurrent1 (S : MetricCurrent E 1) : MetricCurrent1 E where
  toFun ω := S ω.toMetricForm
  map_add_left f₁ f₂ hf₁ hf₂ π hπ := S.map_add_left f₁ f₂ hf₁ hf₂ (fun _ ↦ π) (fun _ ↦ hπ)
  map_smul_left c ω := S.map_smul_left c ω.toMetricForm
  map_add_right f hf π₁ π₂ hπ₁ hπ₂ := by
    have h1 := S.map_add_right ⟨f, hf, fun _ ↦ π₁, fun _ ↦ hπ₁⟩ 0 π₂ hπ₂
    have heq1 : (⟨f, hf, Function.update (fun _ : Fin 1 ↦ π₁) 0 (fun x ↦ π₁ x + π₂ x),
        isLip_update (fun _ ↦ hπ₁) 0 (hπ₁.add hπ₂)⟩ : MetricForm E 1) =
        ⟨f, hf, fun _ x ↦ π₁ x + π₂ x, fun _ ↦ hπ₁.add hπ₂⟩ :=
      MetricForm.ext rfl <| funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    have heq2 : (⟨f, hf, Function.update (fun _ : Fin 1 ↦ π₁) 0 π₂,
        isLip_update (fun _ ↦ hπ₁) 0 hπ₂⟩ : MetricForm E 1) =
        ⟨f, hf, fun _ ↦ π₂, fun _ ↦ hπ₂⟩ :=
      MetricForm.ext rfl <| funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rwa [heq1, heq2] at h1
  map_smul_right c ω := by
    have h1 := S.map_smul_right c ω.toMetricForm 0
    have heq : (⟨ω.toMetricForm.f, ω.toMetricForm.hf,
        Function.update ω.toMetricForm.π 0 (fun x ↦ c * ω.toMetricForm.π 0 x),
        isLip_update ω.toMetricForm.hπ 0 ((ω.toMetricForm.hπ 0).smul c)⟩ : MetricForm E 1) =
        MetricForm1.toMetricForm ⟨ω.f, ω.hf, fun x ↦ c * ω.π x, ω.hπ.smul c⟩ :=
      MetricForm.ext rfl <| funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rwa [heq] at h1
  continuous_of_tendsto f hf πs hπs π hπ C hC htend :=
    S.continuous_of_tendsto f hf (fun n _ ↦ πs n) (fun n _ ↦ hπs n) (fun _ ↦ π) (fun _ ↦ hπ) C
      (fun n _ ↦ hC n) (fun _ ↦ htend)
  locality ω c hloc := S.locality ω.toMetricForm 0 c hloc
  exists_massDominatingMeasure := by
    rcases S.exists_massDominatingMeasure with ⟨μ, hfin, hμ⟩
    refine ⟨μ, hfin, fun ω ↦ ?_⟩
    have h1 := hμ ω.toMetricForm; rw [Fin.prod_univ_one] at h1; exact h1

/-- Canonical equivalence between `MetricCurrent1 E` and `MetricCurrent E 1`. -/
@[expose] def MetricCurrent1.equivMetricCurrent : MetricCurrent1 E ≃ MetricCurrent E 1 where
  toFun := MetricCurrent1.toMetricCurrent
  invFun := MetricCurrent.toMetricCurrent1
  left_inv _ := rfl
  right_inv S := MetricCurrent.ext fun ω ↦ congrArg S (MetricForm1.equivMetricForm.right_inv ω)

lemma MetricCurrent1.map_zero_left (T : MetricCurrent1 E) {π : E → ℝ} (hπ : IsLip π) :
    T ⟨0, isBoundedLip_zero, π, hπ⟩ = 0 := by
  have heq : (⟨fun x ↦ (0 : ℝ) * (0 : E → ℝ) x, isBoundedLip_zero.smul 0, π, hπ⟩ : MetricForm1 E) =
      ⟨0, isBoundedLip_zero, π, hπ⟩ := MetricForm1.ext (funext fun _ ↦ by simp) rfl
  rw [← heq, T.map_smul_left 0 ⟨0, isBoundedLip_zero, π, hπ⟩, zero_mul]

@[simp]
lemma MetricCurrent1.apply_zero_form (T : MetricCurrent1 E) : T MetricForm1.zero = 0 :=
  T.map_zero_left isLip_zero

lemma MetricCurrent1.map_sub_left (T : MetricCurrent1 E)
    {f₁ f₂ : E → ℝ} (hf₁ : IsBoundedLip f₁) (hf₂ : IsBoundedLip f₂) {π : E → ℝ} (hπ : IsLip π) :
    T ⟨fun x ↦ f₁ x - f₂ x, hf₁.sub hf₂, π, hπ⟩ =
      T ⟨f₁, hf₁, π, hπ⟩ - T ⟨f₂, hf₂, π, hπ⟩ := by
  have heq : (⟨fun x ↦ f₁ x - f₂ x, hf₁.sub hf₂, π, hπ⟩ : MetricForm1 E) =
      ⟨fun x ↦ f₁ x + (-1 : ℝ) * f₂ x, hf₁.add (hf₂.smul (-1)), π, hπ⟩ :=
    MetricForm1.ext (funext fun _ ↦ by ring) rfl
  rw [heq, T.map_add_left _ _ hf₁ (hf₂.smul (-1)) π hπ, T.map_smul_left (-1) ⟨f₂, hf₂, π, hπ⟩]
  ring

lemma MetricCurrent1.map_finset_sum_left {ι : Type*} (T : MetricCurrent1 E)
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ j, IsBoundedLip (f j))
    {π : E → ℝ} (hπ : IsLip π) (hsum : IsBoundedLip (fun x ↦ ∑ j ∈ s, f j x)) :
    T ⟨fun x ↦ ∑ j ∈ s, f j x, hsum, π, hπ⟩ = ∑ j ∈ s, T ⟨f j, hf j, π, hπ⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⟨fun x ↦ ∑ j ∈ (∅ : Finset ι), f j x, hsum, π, hπ⟩ : MetricForm1 E) =
        ⟨0, isBoundedLip_zero, π, hπ⟩ from MetricForm1.ext (funext fun _ ↦ by simp) rfl,
      T.map_zero_left hπ, Finset.sum_empty]
  | @insert a s ha ih =>
    have hsum_s : IsBoundedLip (fun x ↦ ∑ j ∈ s, f j x) := by
      rw [show (fun x ↦ ∑ j ∈ s, f j x) = fun x ↦ (∑ j ∈ insert a s, f j x) - f a x from
        funext fun x ↦ by rw [Finset.sum_insert ha]; ring]
      exact hsum.sub (hf a)
    rw [show (⟨fun x ↦ ∑ j ∈ insert a s, f j x, hsum, π, hπ⟩ : MetricForm1 E) =
        ⟨fun x ↦ f a x + ∑ j ∈ s, f j x, (hf a).add hsum_s, π, hπ⟩ from
        MetricForm1.ext (funext fun x ↦ Finset.sum_insert ha) rfl,
      T.map_add_left _ _ (hf a) hsum_s π hπ, ih hsum_s, Finset.sum_insert ha]

lemma MetricCurrent1.map_const_right (T : MetricCurrent1 E) {f : E → ℝ} (hf : IsBoundedLip f)
    (c : ℝ) : T ⟨f, hf, fun _ ↦ c, isLip_const c⟩ = 0 :=
  T.locality ⟨f, hf, fun _ ↦ c, isLip_const c⟩ c fun _ _ ↦ rfl

lemma MetricCurrent1.map_zero_right (T : MetricCurrent1 E) {f : E → ℝ} (hf : IsBoundedLip f) :
    T ⟨f, hf, 0, isLip_zero⟩ = 0 := T.map_const_right hf 0

lemma MetricCurrent1.locality_of_const_on_open (T : MetricCurrent1 E) (ω : MetricForm1 E)
    {U : Set E} (hsub : {x : E | ω.f x ≠ 0} ⊆ U) (c : ℝ) (hconst : ∀ x ∈ U, ω.π x = c) :
    T ω = 0 := T.locality ω c fun x hx ↦ hconst x (hsub hx)

/-- The absolute value of a bounded Lipschitz function is integrable with respect to any finite
Borel measure. -/
lemma integrable_abs_of_isBoundedLip [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : IsBoundedLip f) : Integrable (fun x ↦ |f x|) μ :=
  (integrable_const (supNorm f)).mono' hf.continuous.abs.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact hf.abs_le_supNorm x)

instance : Zero (MetricCurrent1 E) where
  zero :=
    { toFun := fun _ ↦ 0
      map_add_left := fun _ _ _ _ _ _ ↦ by simp
      map_smul_left := fun _ _ ↦ by simp
      map_add_right := fun _ _ _ _ _ _ ↦ by simp
      map_smul_right := fun _ _ ↦ by simp
      continuous_of_tendsto := fun _ _ _ _ _ _ _ _ _ ↦ tendsto_const_nhds
      locality := fun _ _ _ ↦ rfl
      exists_massDominatingMeasure := ⟨0, isMassDominatingMeasure1_zero⟩ }

@[simp]
lemma MetricCurrent1.zero_apply (ω : MetricForm1 E) : (0 : MetricCurrent1 E) ω = 0 := rfl

instance [BorelSpace E] : Add (MetricCurrent1 E) where
  add T₁ T₂ :=
    { toFun := fun ω ↦ T₁ ω + T₂ ω
      map_add_left := fun f₁ f₂ hf₁ hf₂ π hπ ↦ by
        rw [T₁.map_add_left f₁ f₂ hf₁ hf₂ π hπ, T₂.map_add_left f₁ f₂ hf₁ hf₂ π hπ]; ring
      map_smul_left := fun c ω ↦ by rw [T₁.map_smul_left c ω, T₂.map_smul_left c ω]; ring
      map_add_right := fun f hf π₁ π₂ hπ₁ hπ₂ ↦ by
        rw [T₁.map_add_right f hf π₁ π₂ hπ₁ hπ₂, T₂.map_add_right f hf π₁ π₂ hπ₁ hπ₂]; ring
      map_smul_right := fun c ω ↦ by rw [T₁.map_smul_right c ω, T₂.map_smul_right c ω]; ring
      continuous_of_tendsto := fun f hf πs hπs π hπ C hC htend ↦
        (T₁.continuous_of_tendsto f hf πs hπs π hπ C hC htend).add
          (T₂.continuous_of_tendsto f hf πs hπs π hπ C hC htend)
      locality := fun ω c hloc ↦ by rw [T₁.locality ω c hloc, T₂.locality ω c hloc, add_zero]
      exists_massDominatingMeasure := by
        rcases T₁.exists_massDominatingMeasure with ⟨μ₁, hμ₁_fin, hμ₁⟩
        rcases T₂.exists_massDominatingMeasure with ⟨μ₂, hμ₂_fin, hμ₂⟩
        refine ⟨μ₁ + μ₂, inferInstance, fun ω ↦ ?_⟩
        calc |T₁ ω + T₂ ω| ≤ |T₁ ω| + |T₂ ω| := abs_add_le _ _
          _ ≤ lipConst ω.π * ∫ x, |ω.f x| ∂μ₁ + lipConst ω.π * ∫ x, |ω.f x| ∂μ₂ :=
              add_le_add (hμ₁ ω) (hμ₂ ω)
          _ = lipConst ω.π * ∫ x, |ω.f x| ∂(μ₁ + μ₂) := by
              rw [← mul_add, integral_add_measure (integrable_abs_of_isBoundedLip μ₁ ω.hf)
                (integrable_abs_of_isBoundedLip μ₂ ω.hf)] }

@[simp]
lemma MetricCurrent1.add_apply [BorelSpace E] (T₁ T₂ : MetricCurrent1 E) (ω : MetricForm1 E) :
    (T₁ + T₂) ω = T₁ ω + T₂ ω := rfl

instance : SMul ℝ (MetricCurrent1 E) where
  smul c T :=
    { toFun := fun ω ↦ c * T ω
      map_add_left := fun f₁ f₂ hf₁ hf₂ π hπ ↦ by rw [T.map_add_left f₁ f₂ hf₁ hf₂ π hπ]; ring
      map_smul_left := fun a ω ↦ by rw [T.map_smul_left a ω]; ring
      map_add_right := fun f hf π₁ π₂ hπ₁ hπ₂ ↦ by rw [T.map_add_right f hf π₁ π₂ hπ₁ hπ₂]; ring
      map_smul_right := fun a ω ↦ by rw [T.map_smul_right a ω]; ring
      continuous_of_tendsto := fun f hf πs hπs π hπ C hC htend ↦
        tendsto_const_nhds.mul (T.continuous_of_tendsto f hf πs hπs π hπ C hC htend)
      locality := fun ω a hloc ↦ by rw [T.locality ω a hloc, mul_zero]
      exists_massDominatingMeasure := by
        rcases T.exists_massDominatingMeasure with ⟨μ, hμ_fin, hμ⟩
        refine ⟨ENNReal.ofReal |c| • μ, ⟨by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩, fun ω ↦ ?_⟩
        rw [abs_mul, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg c), smul_eq_mul]
        calc |c| * |T ω| ≤ |c| * (lipConst ω.π * ∫ x, |ω.f x| ∂μ) :=
              mul_le_mul_of_nonneg_left (hμ ω) (abs_nonneg c)
          _ = lipConst ω.π * (|c| * ∫ x, |ω.f x| ∂μ) := by ring }

@[simp]
lemma MetricCurrent1.smul_apply (c : ℝ) (T : MetricCurrent1 E) (ω : MetricForm1 E) :
    (c • T) ω = c * T ω := rfl

instance : Neg (MetricCurrent1 E) := ⟨fun T ↦ (-1 : ℝ) • T⟩

@[simp]
lemma MetricCurrent1.neg_apply (T : MetricCurrent1 E) (ω : MetricForm1 E) : (-T) ω = -T ω := by
  change ((-1 : ℝ) • T) ω = -T ω; simp

instance [BorelSpace E] : Sub (MetricCurrent1 E) := ⟨fun T₁ T₂ ↦ T₁ + (-T₂)⟩

@[simp]
lemma MetricCurrent1.sub_apply [BorelSpace E] (T₁ T₂ : MetricCurrent1 E) (ω : MetricForm1 E) :
    (T₁ - T₂) ω = T₁ ω - T₂ ω := by
  change (T₁ + (-T₂)) ω = T₁ ω - T₂ ω; simp [sub_eq_add_neg]

instance [BorelSpace E] : AddCommGroup (MetricCurrent1 E) where
  add_assoc _ _ _ := by ext ω; simp [add_assoc]
  zero_add _ := by ext ω; simp
  add_zero _ := by ext ω; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext ω; simp
  add_comm _ _ := by ext ω; simp [add_comm]
  sub_eq_add_neg _ _ := rfl

instance [BorelSpace E] : Module ℝ (MetricCurrent1 E) where
  one_smul _ := by ext ω; simp
  mul_smul _ _ _ := by ext ω; simp [mul_assoc]
  smul_zero _ := by ext ω; simp
  smul_add _ _ _ := by ext ω; simp [mul_add]
  add_smul _ _ _ := by ext ω; simp [add_mul]
  zero_smul _ := by ext ω; simp

@[simp]
lemma MetricCurrent1.finset_sum_apply [BorelSpace E] {ι : Type*} (s : Finset ι)
    (g : ι → MetricCurrent1 E) (ω : MetricForm1 E) :
    (∑ i ∈ s, g i) ω = ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- The boundary operator $\partial T$ of a $1$-dimensional metric current evaluated on a $0$-form
$f \in \mathrm{Lip}_b(E, \mathbb{R})$, defined by $\partial T(f) := T(1, f)$. -/
@[expose] def MetricCurrent1.boundary (T : MetricCurrent1 E) (f : E → ℝ) (hf : IsBoundedLip f) :
    ℝ :=
  T (extDeriv1 f hf)

@[simp]
lemma MetricCurrent1.boundary_apply (T : MetricCurrent1 E) (f : E → ℝ) (hf : IsBoundedLip f) :
    T.boundary f hf = T (extDeriv1 f hf) := rfl

/-- A $1$-dimensional metric current $T \in \mathcal{M}_1(E)$ is boundaryless ($\partial T = 0$) if
$\partial T(f) = T(1, f) = 0$ for every $f \in \mathrm{Lip}_b(E, \mathbb{R})$. -/
@[expose] def MetricCurrent1.IsBoundaryless (T : MetricCurrent1 E) : Prop :=
  ∀ (f : E → ℝ) (hf : IsBoundedLip f), T.boundary f hf = 0

lemma MetricCurrent1.isBoundaryless_iff {T : MetricCurrent1 E} :
    T.IsBoundaryless ↔ ∀ (f : E → ℝ) (hf : IsBoundedLip f), T.boundary f hf = 0 := Iff.rfl

/-- Non-vacuity witness: the zero $1$-current is boundaryless. -/
theorem MetricCurrent1.isBoundaryless_zero : (0 : MetricCurrent1 E).IsBoundaryless := fun _ _ ↦ rfl

lemma MetricCurrent1.IsBoundaryless.add [BorelSpace E] {T₁ T₂ : MetricCurrent1 E}
    (h₁ : T₁.IsBoundaryless) (h₂ : T₂.IsBoundaryless) : (T₁ + T₂).IsBoundaryless := fun f hf ↦ by
  rw [boundary_apply, add_apply, ← boundary_apply, ← boundary_apply, h₁ f hf, h₂ f hf, add_zero]

lemma MetricCurrent1.IsBoundaryless.smul {T : MetricCurrent1 E} (c : ℝ) (hT : T.IsBoundaryless) :
    (c • T).IsBoundaryless := fun f hf ↦ by
  rw [boundary_apply, smul_apply, ← boundary_apply, hT f hf, mul_zero]

lemma MetricCurrent1.IsBoundaryless.neg {T : MetricCurrent1 E} (hT : T.IsBoundaryless) :
    (-T).IsBoundaryless := hT.smul (-1)

lemma MetricCurrent1.IsBoundaryless.finset_sum [BorelSpace E] {ι : Type*} (s : Finset ι)
    {g : ι → MetricCurrent1 E} (hg : ∀ i ∈ s, (g i).IsBoundaryless) :
    (∑ i ∈ s, g i).IsBoundaryless := fun f hf ↦ by
  rw [boundary_apply, finset_sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ hg i hi f hf

/-- The Dirac $0$-current $\delta_0 \in \mathcal{M}_0(\mathbb{R})$, dominated by
`Measure.dirac 0`. -/
@[expose] noncomputable def diracZeroCurrent : MetricCurrent ℝ 0 where
  toFun ω := ω.f 0
  map_add_left _ _ _ _ _ _ := rfl
  map_smul_left _ _ := rfl
  map_add_right _ i _ _ := Fin.elim0 i
  map_smul_right _ _ i := Fin.elim0 i
  continuous_of_tendsto _ _ _ _ _ _ _ _ _ := tendsto_const_nhds
  locality _ i _ _ := Fin.elim0 i
  exists_massDominatingMeasure :=
    ⟨Measure.dirac 0, inferInstance, fun ω ↦ by simp [integral_dirac]⟩

@[simp]
lemma diracZeroCurrent_apply (ω : MetricForm ℝ 0) : diracZeroCurrent ω = ω.f 0 := rfl

end MetricCurrentsDef

section AdmissibleSeq

variable {E : Type*} [PseudoMetricSpace E]

/-- A sequence $\omega : \mathbb{N} \to \mathcal{D}^1(E)$ is admissible for the Ambrosio–Kirchheim
total mass supremum if $\mathrm{Lip}(\omega_p.\pi) \le 1$ for all $p$ and
$\sum_{p=0}^\infty |\omega_p.f(x)| \le 1$ in $\mathbb{R}_{\ge 0}^\infty$ for every $x \in E$. -/
@[expose] def IsAdmissibleMassSeq (ω : ℕ → MetricForm1 E) : Prop :=
  (∀ p : ℕ, lipConst (ω p).π ≤ 1) ∧ (∀ x : E, (∑' p : ℕ, ENNReal.ofReal |(ω p).f x|) ≤ 1)

lemma isAdmissibleMassSeq_iff_real (ω : ℕ → MetricForm1 E) :
    IsAdmissibleMassSeq ω ↔
      (∀ p : ℕ, lipConst (ω p).π ≤ 1) ∧
        ∀ x : E, Summable (fun p : ℕ ↦ |(ω p).f x|) ∧ (∑' p : ℕ, |(ω p).f x|) ≤ 1 := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun ⟨hsum, hle⟩ ↦ ?_⟩
  · have hsum : Summable (fun p : ℕ ↦ |(ω p).f x|) :=
      (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h)).congr
        fun p ↦ ENNReal.toReal_ofReal (abs_nonneg _)
    refine ⟨hsum, ?_⟩
    rw [← ENNReal.ofReal_le_one, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum]
    exact h
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum]
    exact ENNReal.ofReal_le_one.mpr hle

/-- Non-vacuity witness: the identically zero sequence is admissible. -/
theorem isAdmissibleMassSeq_zero :
    IsAdmissibleMassSeq (fun _ : ℕ ↦ (MetricForm1.zero : MetricForm1 E)) :=
  ⟨fun _ ↦ by simp [MetricForm1.zero], fun _ ↦ by simp [MetricForm1.zero]⟩

/-- Non-tautology witness: the constant sequence $(1, 0)$ is not admissible on $\mathbb{R}$. -/
theorem not_isAdmissibleMassSeq_const_one :
    ¬ IsAdmissibleMassSeq
        (fun _ : ℕ ↦ (⟨fun _ : ℝ ↦ 1, isBoundedLip_const 1, 0, isLip_zero⟩ : MetricForm1 ℝ)) := by
  intro h
  have hsum := ((isAdmissibleMassSeq_iff_real _).mp h).2 0
  simp only [abs_one] at hsum
  exact absurd hsum.1 (mt Summable.tendsto_atTop_zero (by simp))

lemma isAdmissibleMassSeq_single {ω₀ : MetricForm1 E}
    (hπ : lipConst ω₀.π ≤ 1) (hf : ∀ x : E, |ω₀.f x| ≤ 1) :
    IsAdmissibleMassSeq (fun n ↦ if n = 0 then ω₀ else MetricForm1.zero) := by
  refine ⟨fun p ↦ ?_, fun x ↦ ?_⟩
  · by_cases hp : p = 0 <;> simp [hp, MetricForm1.zero, hπ]
  · rw [tsum_eq_single 0 (fun p hp ↦ by simp [hp, MetricForm1.zero])]
    simpa using ENNReal.ofReal_le_one.mpr (hf x)

end AdmissibleSeq

end

end PaperLib.MeasureTheory
