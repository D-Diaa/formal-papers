module

public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Cones of Rank $k$, $k$-Solidity, Complementation, Probes, and Quadratic Cones

This module develops the geometric and spectral-linear-algebraic foundations of Fusco–Oliva and
Krasnosel'skiĭ cones of rank $k$ for monotone smooth dynamical systems:

- cones of rank $k$ (`Dynamics.IsKCone`), $k$-solid cones (`Dynamics.IsKSolid`), $k$-complemented
  cones (`Dynamics.IsComplementedCone`), punctured $k$-probes (`Dynamics.IsKProbe`), affine probe
  translates and balls (`Dynamics.probeTranslate`, `Dynamics.probeBall`), and pointwise and setwise
  cone orderings (`Dynamics.ConeOrdered`, `Dynamics.ConeStronglyOrdered`, `Dynamics.SetConeOrdered`,
  `Dynamics.SetConeStronglyOrdered`);
- structural properties of $k$-cones (`Dynamics.IsKCone.zero_mem`, `Dynamics.IsKCone.neg_mem`,
  `Dynamics.IsKCone.smul_mem_interior`, `Dynamics.IsKCone.le_finrank`), punctured-origin exclusion
  for $k < \dim_{\mathbb{R}} E$ (`Dynamics.IsKCone.zero_notMem_interior_of_lt`,
  `Dynamics.IsKCone.not_exists_submodule_subset_interior_of_lt`), full-rank rigidity
  (`Dynamics.isKCone_finrank_iff`, `Dynamics.isKSolid_univ`, `Dynamics.isComplementedCone_univ`),
  and Hausdorff separation of strongly cone-ordered points
  (`Dynamics.exists_disjoint_open_setConeStronglyOrdered`);
- symmetric quadratic cones $C^-(Q) = \{x \in \mathbb{R}^n \mid \langle x, Q x\rangle \le 0\}$
  (`Dynamics.quadraticCone`) and the spectral signature theorem showing via the real spectral
  theorem and Grassmann's dimension formula that every nonsingular real symmetric $n \times n$
  matrix $Q$ with $k$ strictly negative and $n - k$ strictly positive eigenvalues defines a
  $k$-complemented, $k$-solid cone of rank $k$ (`Dynamics.isKCone_quadraticCone`,
  `Dynamics.isKSolid_quadraticCone`, `Dynamics.isComplementedCone_quadraticCone`,
  `Dynamics.interior_quadraticCone_eq_of_lt`).

## Main declarations

- `Dynamics.IsKCone`, `Dynamics.isKCone_iff_of_finiteDimensional`,
  `Dynamics.sSup_finrank_eq_of_isKCone`: Fusco–Oliva cones of rank $k$ and finite-dimensional
  supremum characterization.
- `Dynamics.IsKSolid`, `Dynamics.IsComplementedCone`, `Dynamics.IsKProbe`,
  `Dynamics.probeTranslate`, `Dynamics.probeBall`: $k$-solid cones, $k$-complemented cones,
  $k$-probes, affine probe translates, and probe balls.
- `Dynamics.ConeOrdered`, `Dynamics.ConeStronglyOrdered`, `Dynamics.SetConeOrdered`,
  `Dynamics.SetConeStronglyOrdered`: pointwise and setwise cone orderings and strong orderings.
- `Dynamics.IsKCone.zero_notMem_interior_of_lt`, `Dynamics.isKCone_finrank_iff`,
  `Dynamics.exists_disjoint_open_setConeStronglyOrdered`: punctured-origin obstruction, full-rank
  rigidity, and separated strongly ordered open neighborhoods.
- `Dynamics.quadraticCone`, `Dynamics.subset_interior_quadraticCone`,
  `Dynamics.interior_quadraticCone_eq_of_lt`, `Dynamics.eigenvalues_ne_zero_of_card_neg_pos`,
  `Dynamics.isUnit_det_of_card_neg_pos`, `Dynamics.card_pos_eigenvalues_of_isUnit_det`,
  `Dynamics.isKCone_quadraticCone`, `Dynamics.isKSolid_quadraticCone`,
  `Dynamics.isComplementedCone_quadraticCone`, `Dynamics.mem_quadraticCone_diagonal_iff`,
  `Dynamics.card_eigenvalues_diagonal`, `Dynamics.isKCone_quadraticCone_diagonal`,
  `Dynamics.isKSolid_quadraticCone_diagonal`, `Dynamics.isComplementedCone_quadraticCone_diagonal`:
  spectral signature theorem for symmetric and diagonal quadratic cones.
- `Dynamics.isKSolid_quadraticCone_fin3_rank2`, `Dynamics.isKSolid_quadraticCone_fin3_rank1`:
  concrete complemented $2$-solid and $1$-solid quadratic cones in $\mathbb{R}^3$.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace Dynamics

/-! ### 1. Cones of rank $k$, solidity, complementation, probes, and cone orderings -/

/-- A subset $C$ of a real normed space $E$ is a *cone of rank $k$* (or *$k$-cone*) if $k \ge 1$,
$C$ is closed and invariant under real scalar multiplication, $C$ contains a $k$-dimensional linear
subspace, and every finite-dimensional linear subspace contained in $C$ has dimension at most
$k$. -/
def IsKCone (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) : Prop :=
  1 ≤ k ∧ IsClosed C ∧ (∀ v ∈ C, ∀ l : ℝ, l • v ∈ C) ∧
    (∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ (W : Set E) ⊆ C ∧ Module.finrank ℝ W = k) ∧
    ∀ W : Submodule ℝ E, Module.Finite ℝ W → (W : Set E) ⊆ C → Module.finrank ℝ W ≤ k

theorem isKCone_def (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) :
    IsKCone k C ↔ 1 ≤ k ∧ IsClosed C ∧ (∀ v ∈ C, ∀ l : ℝ, l • v ∈ C) ∧
      (∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ (W : Set E) ⊆ C ∧ Module.finrank ℝ W = k) ∧
      ∀ W : Submodule ℝ E, Module.Finite ℝ W → (W : Set E) ⊆ C → Module.finrank ℝ W ≤ k := Iff.rfl

@[simp, grind =]
theorem isKCone_iff {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} :
    IsKCone k C ↔ 1 ≤ k ∧ IsClosed C ∧ (∀ v ∈ C, ∀ l : ℝ, l • v ∈ C) ∧
      (∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ (W : Set E) ⊆ C ∧ Module.finrank ℝ W = k) ∧
      ∀ W : Submodule ℝ E, Module.Finite ℝ W → (W : Set E) ⊆ C → Module.finrank ℝ W ≤ k := Iff.rfl

/-- A subset $C$ of a real normed space $E$ is *$k$-solid* if $C$ is a $k$-cone and contains a
$k$-dimensional linear subspace $W$ whose nonzero vectors lie in $\mathrm{int}(C)$. -/
def IsKSolid (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) : Prop :=
  IsKCone k C ∧ ∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ Module.finrank ℝ W = k ∧
    ((W : Set E) \ {0}) ⊆ interior C

theorem isKSolid_def (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) :
    IsKSolid k C ↔ IsKCone k C ∧ ∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ Module.finrank ℝ W = k ∧
      ((W : Set E) \ {0}) ⊆ interior C := Iff.rfl

@[simp, grind =]
theorem isKSolid_iff {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} :
    IsKSolid k C ↔ IsKCone k C ∧ ∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ Module.finrank ℝ W = k ∧
      ((W : Set E) \ {0}) ⊆ interior C := Iff.rfl

/-- On a finite-dimensional real normed space $E$, a subset $C \subseteq E$ is *$k$-complemented*
if there exists a linear subspace $H^c \le E$ of codimension $k$
($\dim_{\mathbb{R}} H^c + k = \dim_{\mathbb{R}} E$) such that $H^c \cap C = \{0\}$. -/
def IsComplementedCone (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) : Prop :=
  FiniteDimensional ℝ E ∧
    ∃ Hc : Submodule ℝ E, Module.finrank ℝ Hc + k = Module.finrank ℝ E ∧ (Hc : Set E) ∩ C = {0}

theorem isComplementedCone_def (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) :
    IsComplementedCone k C ↔ FiniteDimensional ℝ E ∧ ∃ Hc : Submodule ℝ E,
      Module.finrank ℝ Hc + k = Module.finrank ℝ E ∧ (Hc : Set E) ∩ C = {0} := Iff.rfl

@[simp, grind =]
theorem isComplementedCone_iff {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} :
    IsComplementedCone k C ↔ ∃ Hc : Submodule ℝ E,
      Module.finrank ℝ Hc + k = Module.finrank ℝ E ∧ (Hc : Set E) ∩ C = {0} := by
  simp [IsComplementedCone, ‹FiniteDimensional ℝ E›]

/-- A linear subspace $P \le E$ is a *$k$-probe* for $C \subseteq E$ if $P$ is finite-dimensional
of dimension $k$ and $P \setminus \{0\} \subseteq \mathrm{int}(C)$. -/
def IsKProbe (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E)
    (P : Submodule ℝ E) : Prop :=
  Module.Finite ℝ P ∧ Module.finrank ℝ P = k ∧ ((P : Set E) \ {0}) ⊆ interior C

theorem isKProbe_def (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E)
    (P : Submodule ℝ E) :
    IsKProbe k C P ↔ Module.Finite ℝ P ∧ Module.finrank ℝ P = k ∧
      ((P : Set E) \ {0}) ⊆ interior C := Iff.rfl

@[simp, grind =]
theorem isKProbe_iff {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {P : Submodule ℝ E} :
    IsKProbe k C P ↔ Module.Finite ℝ P ∧ Module.finrank ℝ P = k ∧
      ((P : Set E) \ {0}) ⊆ interior C := Iff.rfl

/-- The affine probe translate $P_x = x + P$ of a real submodule $P \le E$ through $x \in E$. -/
def probeTranslate {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Submodule ℝ E) (x : E) : Set E :=
  (x + ·) '' (P : Set E)

theorem probeTranslate_def {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Submodule ℝ E) (x : E) :
    probeTranslate P x = (x + ·) '' (P : Set E) := rfl

@[simp, grind =]
theorem mem_probeTranslate_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Submodule ℝ E}
    {x y : E} : y ∈ probeTranslate P x ↔ y - x ∈ P := by
  rw [probeTranslate_def]
  exact ⟨fun ⟨v, hv, h⟩ ↦ by simpa [← h] using hv, fun hy ↦ ⟨y - x, hy, add_sub_cancel x y⟩⟩

theorem self_mem_probeTranslate {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Submodule ℝ E)
    (x : E) : x ∈ probeTranslate P x := by simp

/-- Two affine probe translates $P_x$ and $P_y$ coincide if and only if $x - y \in P$. -/
theorem probeTranslate_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Submodule ℝ E}
    {x y : E} : probeTranslate P x = probeTranslate P y ↔ x - y ∈ P := by
  refine ⟨fun h ↦ mem_probeTranslate_iff.mp (h ▸ self_mem_probeTranslate P x), fun hxy ↦ ?_⟩
  ext z
  simp only [mem_probeTranslate_iff]
  exact ⟨fun hzx ↦ by simpa [sub_add_sub_cancel] using P.add_mem hzx hxy,
    fun hzy ↦ by simpa [sub_sub_sub_cancel_right] using P.sub_mem hzy hxy⟩

/-- The probe $\varepsilon$-ball $B^P(x, \varepsilon) = P_x \cap B(x, \varepsilon)$ around $x \in E$
along a submodule $P \le E$. -/
def probeBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (P : Submodule ℝ E) (x : E)
    (ε : ℝ) : Set E :=
  probeTranslate P x ∩ Metric.ball x ε

theorem probeBall_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (P : Submodule ℝ E)
    (x : E) (ε : ℝ) : probeBall P x ε = probeTranslate P x ∩ Metric.ball x ε := rfl

@[simp, grind =]
theorem mem_probeBall_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Submodule ℝ E} {x y : E} {ε : ℝ} :
    y ∈ probeBall P x ε ↔ y - x ∈ P ∧ dist y x < ε := by
  rw [probeBall_def, mem_inter_iff, mem_probeTranslate_iff, Metric.mem_ball]

/-- The center $x$ belongs to the probe ball $B^P(x, \varepsilon)$ whenever $\varepsilon > 0$. -/
theorem self_mem_probeBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Submodule ℝ E) (x : E) {ε : ℝ} (hε : 0 < ε) : x ∈ probeBall P x ε := by simp [hε]

/-- Pointwise cone ordering $x \sim_C y$, defined by $x - y \in C$. -/
def ConeOrdered {E : Type*} [Sub E] (C : Set E) (x y : E) : Prop := x - y ∈ C

theorem coneOrdered_def {E : Type*} [Sub E] (C : Set E) (x y : E) :
    ConeOrdered C x y ↔ x - y ∈ C := Iff.rfl

@[simp, grind =]
theorem coneOrdered_iff {E : Type*} [Sub E] {C : Set E} {x y : E} :
    ConeOrdered C x y ↔ x - y ∈ C := Iff.rfl

/-- Pointwise strong cone ordering $x \approx_C y$, defined by $x - y \in \mathrm{int}(C)$. -/
def ConeStronglyOrdered {E : Type*} [TopologicalSpace E] [Sub E] (C : Set E) (x y : E) : Prop :=
  x - y ∈ interior C

theorem coneStronglyOrdered_def {E : Type*} [TopologicalSpace E] [Sub E] (C : Set E) (x y : E) :
    ConeStronglyOrdered C x y ↔ x - y ∈ interior C := Iff.rfl

@[simp, grind =]
theorem coneStronglyOrdered_iff {E : Type*} [TopologicalSpace E] [Sub E] {C : Set E} {x y : E} :
    ConeStronglyOrdered C x y ↔ x - y ∈ interior C := Iff.rfl

/-- Strong cone ordering implies cone ordering. -/
theorem ConeStronglyOrdered.coneOrdered {E : Type*} [TopologicalSpace E] [Sub E] {C : Set E}
    {x y : E} (h : ConeStronglyOrdered C x y) : ConeOrdered C x y := interior_subset h

/-- Setwise cone ordering: $U$ and $V$ are $C$-ordered if $x - y \in C$ for all $x \in U$ and
$y \in V$. -/
def SetConeOrdered {E : Type*} [Sub E] (C U V : Set E) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, ConeOrdered C x y

theorem setConeOrdered_def {E : Type*} [Sub E] (C U V : Set E) :
    SetConeOrdered C U V ↔ ∀ x ∈ U, ∀ y ∈ V, ConeOrdered C x y := Iff.rfl

@[simp, grind =]
theorem setConeOrdered_iff {E : Type*} [Sub E] {C U V : Set E} :
    SetConeOrdered C U V ↔ ∀ x ∈ U, ∀ y ∈ V, ConeOrdered C x y := Iff.rfl

/-- Setwise strong cone ordering $U \approx_C V$: $x - y \in \mathrm{int}(C)$ for all $x \in U$
and $y \in V$. -/
def SetConeStronglyOrdered {E : Type*} [TopologicalSpace E] [Sub E] (C U V : Set E) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, ConeStronglyOrdered C x y

theorem setConeStronglyOrdered_def {E : Type*} [TopologicalSpace E] [Sub E] (C U V : Set E) :
    SetConeStronglyOrdered C U V ↔ ∀ x ∈ U, ∀ y ∈ V, ConeStronglyOrdered C x y := Iff.rfl

@[simp, grind =]
theorem setConeStronglyOrdered_iff {E : Type*} [TopologicalSpace E] [Sub E] {C U V : Set E} :
    SetConeStronglyOrdered C U V ↔ ∀ x ∈ U, ∀ y ∈ V, ConeStronglyOrdered C x y := Iff.rfl

/-- Setwise strong cone ordering implies setwise cone ordering. -/
theorem SetConeStronglyOrdered.setConeOrdered {E : Type*} [TopologicalSpace E] [Sub E]
    {C U V : Set E} (h : SetConeStronglyOrdered C U V) : SetConeOrdered C U V :=
  fun x hx y hy ↦ (h x hx y hy).coneOrdered

/-- The quadratic cone $C^-(Q) = \{x \in \mathbb{R}^n \mid \langle x, Q x\rangle \le 0\}$ associated
with an $n \times n$ real matrix $Q$ on $\mathbb{R}^n$. -/
def quadraticCone {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x (Matrix.toEuclideanLin Q x) ≤ 0}

theorem quadraticCone_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadraticCone Q = {x | inner ℝ x (Matrix.toEuclideanLin Q x) ≤ 0} := rfl

@[simp, grind =]
theorem mem_quadraticCone_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ quadraticCone Q ↔ inner ℝ x (Matrix.toEuclideanLin Q x) ≤ 0 := Iff.rfl

/-! ### 2. Structural geometry of $k$-cones, finite-dimensional rigidity, and $k$-probes -/

section NormedConeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {C : Set E}

/-- Every $k$-cone has rank $k \ge 1$. -/
theorem IsKCone.one_le (hC : IsKCone k C) : 1 ≤ k := hC.1

/-- Every $k$-cone is closed in $E$. -/
theorem IsKCone.isClosed (hC : IsKCone k C) : IsClosed C := hC.2.1

/-- Every $k$-cone is invariant under real scalar multiplication. -/
theorem IsKCone.smul_mem (hC : IsKCone k C) {v : E} (hv : v ∈ C) (l : ℝ) : l • v ∈ C :=
  hC.2.2.1 v hv l

/-- Every $k$-cone contains the origin $0 \in E$. -/
theorem IsKCone.zero_mem (hC : IsKCone k C) : (0 : E) ∈ C :=
  let ⟨W, _, hWC, _⟩ := hC.2.2.2.1; hWC W.zero_mem

/-- Every $k$-cone is symmetric around the origin ($v \in C \implies -v \in C$). -/
theorem IsKCone.neg_mem (hC : IsKCone k C) {v : E} (hv : v ∈ C) : -v ∈ C := by
  simpa using hC.smul_mem hv (-1 : ℝ)

/-- Negation invariance $-C = C$ for a $k$-cone $C$. -/
theorem IsKCone.neg_eq (hC : IsKCone k C) : -C = C :=
  ext fun _ ↦ ⟨fun hv ↦ by simpa using hC.neg_mem hv, fun hv ↦ by simpa using hC.neg_mem hv⟩

/-- Symmetry of pointwise cone ordering $x \sim_C y \iff y \sim_C x$ for a $k$-cone $C$. -/
theorem IsKCone.coneOrdered_comm (hC : IsKCone k C) {x y : E} :
    ConeOrdered C x y ↔ ConeOrdered C y x :=
  ⟨fun h ↦ by simpa [neg_sub] using hC.neg_mem h, fun h ↦ by simpa [neg_sub] using hC.neg_mem h⟩

/-- Nonzero scalar multiplication preserves the interior $\mathrm{int}(C)$ of a $k$-cone $C$. -/
theorem IsKCone.smul_mem_interior (hC : IsKCone k C) {v : E} (hv : v ∈ interior C) {l : ℝ}
    (hl : l ≠ 0) : l • v ∈ interior C := by
  refine mem_interior.mpr ⟨(fun u : E ↦ l⁻¹ • u) ⁻¹' interior C, fun u hu ↦ ?_,
    isOpen_interior.preimage (continuous_const_smul l⁻¹), by simpa [inv_smul_smul₀ hl] using hv⟩
  simpa [smul_inv_smul₀ hl] using hC.smul_mem (interior_subset hu) l

/-- Negation preserves the interior $\mathrm{int}(C)$ of a $k$-cone $C$. -/
theorem IsKCone.neg_mem_interior (hC : IsKCone k C) {v : E} (hv : v ∈ interior C) :
    -v ∈ interior C := by
  simpa using hC.smul_mem_interior hv (neg_ne_zero.mpr one_ne_zero)

/-- Nonzero scalar invariance $l \cdot \mathrm{int}(C) = \mathrm{int}(C)$ for a $k$-cone $C$. -/
theorem IsKCone.smul_interior_eq (hC : IsKCone k C) {l : ℝ} (hl : l ≠ 0) :
    l • interior C = interior C :=
  ext fun v ↦ ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hC.smul_mem_interior hu hl,
    fun hv ↦ ⟨l⁻¹ • v, hC.smul_mem_interior hv (inv_ne_zero hl), smul_inv_smul₀ hl v⟩⟩

/-- Symmetry of pointwise strong cone ordering $x \approx_C y \iff y \approx_C x$ for a $k$-cone
$C$. -/
theorem IsKCone.coneStronglyOrdered_comm (hC : IsKCone k C) {x y : E} :
    ConeStronglyOrdered C x y ↔ ConeStronglyOrdered C y x :=
  ⟨fun h ↦ by simpa [neg_sub] using hC.neg_mem_interior h,
    fun h ↦ by simpa [neg_sub] using hC.neg_mem_interior h⟩

/-- Every $k$-solid cone is a $k$-cone. -/
theorem IsKSolid.isKCone (hC : IsKSolid k C) : IsKCone k C := hC.1

/-- Every $k$-solid cone admits a $k$-probe subspace $P \le E$. -/
theorem IsKSolid.exists_isKProbe (hC : IsKSolid k C) : ∃ P : Submodule ℝ E, IsKProbe k C P :=
  let ⟨W, hfin, hdim, hsub⟩ := hC.2; ⟨W, hfin, hdim, hsub⟩

/-- Characterization of $k$-solidity via existence of a $k$-probe. -/
theorem isKSolid_iff_exists_isKProbe :
    IsKSolid k C ↔ IsKCone k C ∧ ∃ P : Submodule ℝ E, IsKProbe k C P := by
  simp [isKSolid_iff, isKProbe_iff]

/-- Every $k$-probe is finite-dimensional over $\mathbb{R}$. -/
theorem IsKProbe.finite {P : Submodule ℝ E} (hP : IsKProbe k C P) : Module.Finite ℝ P := hP.1

/-- Every $k$-probe has real dimension $k$. -/
theorem IsKProbe.finrank_eq {P : Submodule ℝ E} (hP : IsKProbe k C P) : Module.finrank ℝ P = k :=
  hP.2.1

/-- Every nonzero vector of a $k$-probe for $C$ belongs to $\mathrm{int}(C)$. -/
theorem IsKProbe.diff_zero_subset_interior {P : Submodule ℝ E} (hP : IsKProbe k C P) :
    ((P : Set E) \ {0}) ⊆ interior C := hP.2.2

/-- Every $k$-probe $P$ for $C$ satisfies $P \subseteq \mathrm{int}(C) \cup \{0\}$. -/
theorem IsKProbe.subset_interior_union_zero {P : Submodule ℝ E} (hP : IsKProbe k C P) :
    (P : Set E) ⊆ interior C ∪ {0} := by
  intro v hv
  by_cases hv0 : v = 0
  · exact Or.inr hv0
  · exact Or.inl (hP.2.2 ⟨hv, hv0⟩)

/-- Every $k$-probe $P$ for a $k$-cone $C$ is contained in $C$. -/
theorem IsKProbe.subset_of_isKCone {P : Submodule ℝ E} (hP : IsKProbe k C P) (hC : IsKCone k C) :
    (P : Set E) ⊆ C := by
  intro v hv
  by_cases hv0 : v = 0
  · exact hv0 ▸ hC.zero_mem
  · exact interior_subset (hP.2.2 ⟨hv, hv0⟩)

/-- Every point $y \in P_x \setminus \{x\}$ on the affine translate of a $k$-probe $P$ through $x$
is strongly $C$-ordered with $x$ ($y \approx_C x$). -/
theorem IsKProbe.coneStronglyOrdered_of_mem_probeTranslate_of_ne {P : Submodule ℝ E}
    (hP : IsKProbe k C P) {x y : E} (hy : y ∈ probeTranslate P x) (hne : y ≠ x) :
    ConeStronglyOrdered C y x :=
  hP.2.2 ⟨mem_probeTranslate_iff.mp hy, sub_ne_zero.mpr hne⟩

/-- Every point $y \in P_x \setminus \{x\}$ on the affine translate of a $k$-probe $P$ through $x$
is $C$-ordered with $x$ ($y \sim_C x$). -/
theorem IsKProbe.coneOrdered_of_mem_probeTranslate_of_ne {P : Submodule ℝ E} (hP : IsKProbe k C P)
    {x y : E} (hy : y ∈ probeTranslate P x) (hne : y ≠ x) :
    ConeOrdered C y x :=
  (hP.coneStronglyOrdered_of_mem_probeTranslate_of_ne hy hne).coneOrdered

/-- For any subset $C \subseteq E$ containing $0$, the set of dimensions of linear subspaces
contained in $C$ is nonempty. -/
theorem nonempty_finrank_submodule_subset (h0 : (0 : E) ∈ C) :
    {Module.finrank ℝ W | (W : Submodule ℝ E) (_ : (W : Set E) ⊆ C)}.Nonempty :=
  ⟨Module.finrank ℝ (⊥ : Submodule ℝ E), ⊥, by simpa using h0, rfl⟩

private lemma eq_univ_of_zero_mem_interior_of_smul (h0 : (0 : E) ∈ interior C)
    (hsmul : ∀ v ∈ C, ∀ l : ℝ, l • v ∈ C) :
    C = Set.univ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  ext v
  simp only [mem_univ, iff_true]
  set δ : ℝ := r / (2 * (‖v‖ + 1))
  have hdenom : 0 < 2 * (‖v‖ + 1) := by positivity
  have hδ : 0 < δ := div_pos hr hdenom
  have hnorm : ‖δ • v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le, div_mul_eq_mul_div, div_lt_iff₀ hdenom]
    have hv : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
    nlinarith
  have hδv : δ • v ∈ C := hball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm)
  simpa [inv_smul_smul₀ hδ.ne'] using hsmul (δ • v) hδv δ⁻¹

end NormedConeGeometry

section SeparatedStronglyOrdered

/-- If $p \neq q$ satisfy $p \approx_C q$ in a Hausdorff topological space with continuous
subtraction, there exist disjoint open neighborhoods $U$ of $p$ and $V$ of $q$ with
$U \approx_C V$. -/
theorem exists_disjoint_open_setConeStronglyOrdered {E : Type*} [TopologicalSpace E] [Sub E]
    [ContinuousSub E] [T2Space E] {C : Set E} {p q : E} (hpq : p ≠ q)
    (hord : ConeStronglyOrdered C p q) :
    ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V ∧
      SetConeStronglyOrdered C U V := by
  obtain ⟨U₁, V₁, hU₁, hV₁, hp₁, hq₁, hdisj⟩ := t2_separation hpq
  have hopen_sub : IsOpen ((fun xy : E × E ↦ xy.1 - xy.2) ⁻¹' interior C) :=
    isOpen_interior.preimage continuous_sub
  obtain ⟨U₂, V₂, hU₂, hV₂, hp₂, hq₂, hprod⟩ := isOpen_prod_iff.mp hopen_sub p q hord
  refine ⟨U₁ ∩ U₂, V₁ ∩ V₂, hU₁.inter hU₂, hV₁.inter hV₂, ⟨hp₁, hp₂⟩, ⟨hq₁, hq₂⟩,
    hdisj.mono inter_subset_left inter_subset_left, ?_⟩
  intro x hx y hy
  exact hprod (mk_mem_prod hx.2 hy.2)

end SeparatedStronglyOrdered

section FiniteDimensionalCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {C : Set E}

/-- Finite-dimensional characterization of `IsKCone`, dropping the automatic `Module.Finite ℝ W`
conditions. -/
theorem isKCone_iff_of_finiteDimensional :
    IsKCone k C ↔ 1 ≤ k ∧ IsClosed C ∧ (∀ v ∈ C, ∀ l : ℝ, l • v ∈ C) ∧
      (∃ W : Submodule ℝ E, (W : Set E) ⊆ C ∧ Module.finrank ℝ W = k) ∧
      ∀ W : Submodule ℝ E, (W : Set E) ⊆ C → Module.finrank ℝ W ≤ k := by
  rw [isKCone_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨⟨W, _, hWC, hdim⟩, hmax⟩ ↦ ⟨⟨W, hWC, hdim⟩, fun V hVC ↦ hmax V inferInstance hVC⟩,
     fun ⟨⟨W, hWC, hdim⟩, hmax⟩ ↦ ⟨⟨W, inferInstance, hWC, hdim⟩, fun V _ hVC ↦ hmax V hVC⟩⟩

/-- Finite-dimensional characterization of `IsKSolid`, dropping the automatic `Module.Finite ℝ W`
condition. -/
theorem isKSolid_iff_of_finiteDimensional :
    IsKSolid k C ↔ IsKCone k C ∧
      ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧ ((W : Set E) \ {0}) ⊆ interior C := by
  rw [isKSolid_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨W, _, hdim, hsub⟩ ↦ ⟨W, hdim, hsub⟩,
    fun ⟨W, hdim, hsub⟩ ↦ ⟨W, inferInstance, hdim, hsub⟩⟩

/-- Finite-dimensional characterization of `IsKProbe`, dropping the automatic `Module.Finite ℝ P`
condition. -/
theorem isKProbe_iff_of_finiteDimensional {P : Submodule ℝ E} :
    IsKProbe k C P ↔ Module.finrank ℝ P = k ∧ ((P : Set E) \ {0}) ⊆ interior C := by
  rw [isKProbe_iff]
  exact ⟨fun ⟨_, hdim, hsub⟩ ↦ ⟨hdim, hsub⟩, fun ⟨hdim, hsub⟩ ↦ ⟨inferInstance, hdim, hsub⟩⟩

/-- On a finite-dimensional real normed space $E$, the set of dimensions of linear subspaces
contained in any $C \subseteq E$ is bounded above by $\dim_{\mathbb{R}} E$. -/
theorem bddAbove_finrank_submodule_subset (C : Set E) :
    BddAbove {Module.finrank ℝ W | (W : Submodule ℝ E) (_ : (W : Set E) ⊆ C)} :=
  ⟨Module.finrank ℝ E, fun _ ⟨W, _, h⟩ ↦ h ▸ Submodule.finrank_le W⟩

/-- On a finite-dimensional real normed space $E$, the supremum of $\dim_{\mathbb{R}} W$ over all
linear subspaces $W \le E$ contained in a $k$-cone $C$ equals $k$. -/
theorem sSup_finrank_eq_of_isKCone (hC : IsKCone k C) :
    sSup {Module.finrank ℝ W | (W : Submodule ℝ E) (_ : (W : Set E) ⊆ C)} = k := by
  obtain ⟨_, _, _, ⟨W₀, hW₀C, hW₀k⟩, hmax⟩ := isKCone_iff_of_finiteDimensional.mp hC
  refine le_antisymm (csSup_le (nonempty_finrank_submodule_subset hC.zero_mem)
    fun _ ⟨W, hWC, h⟩ ↦ h ▸ hmax W hWC) ?_
  exact hW₀k ▸ le_csSup (bddAbove_finrank_submodule_subset C) ⟨W₀, hW₀C, rfl⟩

/-- Every $k$-cone in a finite-dimensional real normed space $E$ satisfies
$k \le \dim_{\mathbb{R}} E$. -/
theorem IsKCone.le_finrank (hC : IsKCone k C) : k ≤ Module.finrank ℝ E :=
  let ⟨W, _, _, hWk⟩ := hC.2.2.2.1; hWk ▸ Submodule.finrank_le W

/-- **Punctured-origin obstruction**: if $C \subseteq E$ is a $k$-cone with
$k < \dim_{\mathbb{R}} E$, then $0 \notin \mathrm{int}(C)$. -/
theorem IsKCone.zero_notMem_interior_of_lt (hC : IsKCone k C) (hk : k < Module.finrank ℝ E) :
    (0 : E) ∉ interior C := by
  intro h0
  have htop : ((⊤ : Submodule ℝ E) : Set E) ⊆ C := by
    rw [eq_univ_of_zero_mem_interior_of_smul h0 fun v hv l ↦ hC.smul_mem hv l]; exact subset_univ _
  have hle := hC.2.2.2.2 ⊤ inferInstance htop
  rw [finrank_top ℝ E] at hle; omega

/-- If $C \subseteq E$ is a $k$-cone with $k < \dim_{\mathbb{R}} E$, then no linear subspace
$P \le E$ satisfies $P \subseteq \mathrm{int}(C)$. -/
theorem IsKCone.not_exists_submodule_subset_interior_of_lt (hC : IsKCone k C)
    (hk : k < Module.finrank ℝ E) : ¬ ∃ P : Submodule ℝ E, (P : Set E) ⊆ interior C :=
  fun ⟨P, hP⟩ ↦ hC.zero_notMem_interior_of_lt hk (hP P.zero_mem)

/-- **Full-rank rigidity**: $C \subseteq E$ is a $(\dim_{\mathbb{R}} E)$-cone if and only if
$\dim_{\mathbb{R}} E \ge 1$ and $C = E$. -/
theorem isKCone_finrank_iff :
    IsKCone (Module.finrank ℝ E) C ↔ 1 ≤ Module.finrank ℝ E ∧ C = Set.univ := by
  refine ⟨fun hC ↦ ?_, fun ⟨h1, h⟩ ↦ h ▸ isKCone_iff_of_finiteDimensional.mpr
    ⟨h1, isClosed_univ, fun _ _ _ ↦ trivial, ⟨⊤, subset_univ _, finrank_top ℝ E⟩,
      fun W _ ↦ Submodule.finrank_le W⟩⟩
  obtain ⟨h1, _, _, ⟨W, hWC, hWdim⟩, _⟩ := isKCone_iff_of_finiteDimensional.mp hC
  rw [Submodule.eq_top_of_finrank_eq hWdim, Submodule.top_coe] at hWC
  exact ⟨h1, eq_univ_of_univ_subset hWC⟩

/-- On a finite-dimensional real normed space $E$ with $\dim_{\mathbb{R}} E \ge 1$, the whole space
$E$ is a $(\dim_{\mathbb{R}} E)$-solid cone. -/
theorem isKSolid_univ (h : 1 ≤ Module.finrank ℝ E) :
    IsKSolid (Module.finrank ℝ E) (Set.univ : Set E) :=
  isKSolid_iff_of_finiteDimensional.mpr ⟨isKCone_finrank_iff.mpr ⟨h, rfl⟩, ⊤, finrank_top ℝ E,
    by rw [interior_univ]; exact subset_univ _⟩

/-- On any finite-dimensional real normed space $E$, the whole space $E$ is
$(\dim_{\mathbb{R}} E)$-complemented (witnessed by $H^c = \{0\}$). -/
theorem isComplementedCone_univ : IsComplementedCone (Module.finrank ℝ E) (Set.univ : Set E) :=
  ⟨inferInstance, ⊥, by simp, by ext; simp⟩

end FiniteDimensionalCone

/-! ### 3. Spectral signature theorem for symmetric quadratic cones -/

section QuadraticCone

variable {n k : ℕ}

private lemma continuous_quadraticForm (Q : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x (Matrix.toEuclideanLin Q x)) :=
  continuous_id.inner (Matrix.toEuclideanLin Q).continuous_of_finiteDimensional

/-- For every real $n \times n$ matrix $Q$, the quadratic cone $C^-(Q)$ is closed in
$\mathbb{R}^n$. -/
theorem isClosed_quadraticCone (Q : Matrix (Fin n) (Fin n) ℝ) : IsClosed (quadraticCone Q) :=
  isClosed_le (continuous_quadraticForm Q) continuous_const

/-- For every real $n \times n$ matrix $Q$, the quadratic cone $C^-(Q)$ is invariant under real
scalar multiplication. -/
theorem smul_mem_quadraticCone {Q : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ quadraticCone Q) (l : ℝ) :
    l • x ∈ quadraticCone Q := by
  rw [mem_quadraticCone_iff, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← sq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) hx

/-- For every real $n \times n$ matrix $Q$, the strict sublevel locus
$\{x \in \mathbb{R}^n \mid \langle x, Q x\rangle < 0\}$ is contained in
$\mathrm{int}(C^-(Q))$. -/
theorem subset_interior_quadraticCone (Q : Matrix (Fin n) (Fin n) ℝ) :
    {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (Matrix.toEuclideanLin Q x) < 0} ⊆
      interior (quadraticCone Q) :=
  interior_maximal (fun _ hx ↦ mem_quadraticCone_iff.mpr (le_of_lt hx))
    (isOpen_lt (continuous_quadraticForm Q) continuous_const)

/-- If a real symmetric $n \times n$ matrix $Q$ has $k$ strictly negative and $n - k$ strictly
positive eigenvalues ($k \le n$), then every eigenvalue of $Q$ is nonzero. -/
theorem eigenvalues_ne_zero_of_card_neg_pos {Q : Matrix (Fin n) (Fin n) ℝ} (hkn : k ≤ n)
    (hQ : Q.IsHermitian) (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k)
    (hpos : Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = n - k) (i : Fin n) :
    hQ.eigenvalues i ≠ 0 := by
  set sNeg : Finset (Fin n) := Finset.univ.filter (fun j ↦ hQ.eigenvalues j < 0)
  set sPos : Finset (Fin n) := Finset.univ.filter (fun j ↦ 0 < hQ.eigenvalues j)
  have hcardNeg : sNeg.card = k := by simpa [sNeg, Fintype.card_subtype] using hneg
  have hcardPos : sPos.card = n - k := by simpa [sPos, Fintype.card_subtype] using hpos
  have hdisj : Disjoint sNeg sPos :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : sNeg ∪ sPos = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hcardNeg, hcardPos, Fintype.card_fin,
      Nat.add_sub_of_le hkn]
  have hmem : i ∈ sNeg ∪ sPos := hunion ▸ Finset.mem_univ i
  rcases Finset.mem_union.mp hmem with hi | hi
  · exact (Finset.mem_filter.mp hi).2.ne
  · exact (Finset.mem_filter.mp hi).2.ne'

/-- If a real symmetric $n \times n$ matrix $Q$ has $k$ strictly negative and $n - k$ strictly
positive eigenvalues ($k \le n$), then $\det Q$ is a unit (i.e., $Q$ is nonsingular). -/
theorem isUnit_det_of_card_neg_pos {Q : Matrix (Fin n) (Fin n) ℝ} (hkn : k ≤ n)
    (hQ : Q.IsHermitian) (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k)
    (hpos : Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = n - k) :
    IsUnit Q.det := by
  rw [isUnit_iff_ne_zero, hQ.det_eq_prod_eigenvalues]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    eigenvalues_ne_zero_of_card_neg_pos hkn hQ hneg hpos i

/-- If $Q$ is a nonsingular real symmetric $n \times n$ matrix with $k$ strictly negative
eigenvalues, then $k \le n$ and $Q$ has $n - k$ strictly positive eigenvalues. -/
theorem card_pos_eigenvalues_of_isUnit_det {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (hdet : IsUnit Q.det) (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k) :
    Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = n - k := by
  have hdet_ne : Q.det ≠ 0 := IsUnit.ne_zero hdet
  rw [hQ.det_eq_prod_eigenvalues] at hdet_ne
  have hne : ∀ i : Fin n, hQ.eigenvalues i ≠ 0 := fun i ↦
    (Finset.prod_ne_zero_iff.mp hdet_ne) i (Finset.mem_univ i)
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ 0 < hQ.eigenvalues i) =
      Finset.univ.filter (fun i : Fin n ↦ ¬ hQ.eigenvalues i < 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hne i).symm⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n ↦ hQ.eigenvalues i < 0)
  rw [Fintype.card_subtype] at hneg ⊢
  rw [hfilt]
  rw [Finset.card_fin] at hsum
  omega

private lemma toEuclideanLin_eigenvectorBasis {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (i : Fin n) :
    Matrix.toEuclideanLin Q (hQ.eigenvectorBasis i) =
      hQ.eigenvalues i • hQ.eigenvectorBasis i := by
  ext j
  simpa [Matrix.toLpLin_apply] using congrFun (hQ.mulVec_eigenvectorBasis i) j

private lemma inner_toEuclideanLin_eq_sum {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin Q x) =
      ∑ i : Fin n, hQ.eigenvalues i * inner ℝ (hQ.eigenvectorBasis i) x ^ 2 := by
  let b := hQ.eigenvectorBasis
  have hx : Matrix.toEuclideanLin Q x =
      ∑ i : Fin n, (hQ.eigenvalues i * inner ℝ (b i) x) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis hQ i, smul_smul, mul_comm]
  rw [hx, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm x (b i)]
  ring

private noncomputable def eigenSubspace {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (p : ℝ → Prop) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun i : {j : Fin n // p (hQ.eigenvalues j)} ↦
    hQ.eigenvectorBasis i.1)

private lemma finrank_eigenSubspace {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (p : ℝ → Prop) [DecidablePred p] :
    Module.finrank ℝ (eigenSubspace hQ p) =
      Fintype.card {j : Fin n // p (hQ.eigenvalues j)} := by
  have hli : LinearIndependent ℝ (fun i : {j : Fin n // p (hQ.eigenvalues j)} ↦
      hQ.eigenvectorBasis i.1) :=
    hQ.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  exact finrank_span_eq_card hli

private lemma inner_eigenvectorBasis_eq_zero_of_mem_eigenSubspace {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {p : ℝ → Prop} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ eigenSubspace hQ p) {j : Fin n} (hj : ¬ p (hQ.eigenvalues j)) :
    inner ℝ (hQ.eigenvectorBasis j) w = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
    exact hQ.eigenvectorBasis.orthonormal.2 hij
  · exact inner_zero_right _
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [real_inner_smul_right, hx, mul_zero]

private lemma exists_inner_eigenvectorBasis_ne_zero {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∃ i₀ : Fin n, inner ℝ (hQ.eigenvectorBasis i₀) x ≠ 0 := by
  by_contra! hzero
  apply hx
  rw [← hQ.eigenvectorBasis.sum_repr' x]
  simp [hzero]

private lemma inner_neg_of_mem_negEigenSubspace {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ eigenSubspace hQ (· < 0)) (hw0 : w ≠ 0) :
    inner ℝ w (Matrix.toEuclideanLin Q w) < 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_inner_eigenvectorBasis_ne_zero hQ hw0
  have hi₀_neg : hQ.eigenvalues i₀ < 0 := by
    by_contra hnot
    exact hi₀ (inner_eigenvectorBasis_eq_zero_of_mem_eigenSubspace hQ hw hnot)
  rw [inner_toEuclideanLin_eq_sum hQ w, ← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun i _ ↦ ?_)
    ⟨i₀, Finset.mem_univ i₀, neg_pos.mpr (mul_neg_of_neg_of_pos hi₀_neg (sq_pos_of_ne_zero hi₀))⟩
  by_cases hi : hQ.eigenvalues i < 0
  · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _))
  · simp [inner_eigenvectorBasis_eq_zero_of_mem_eigenSubspace hQ hw hi]

private lemma inner_pos_of_mem_posEigenSubspace {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ eigenSubspace hQ (0 < ·)) (hu0 : u ≠ 0) :
    0 < inner ℝ u (Matrix.toEuclideanLin Q u) := by
  obtain ⟨i₀, hi₀⟩ := exists_inner_eigenvectorBasis_ne_zero hQ hu0
  have hi₀_pos : 0 < hQ.eigenvalues i₀ := by
    by_contra hnot
    exact hi₀ (inner_eigenvectorBasis_eq_zero_of_mem_eigenSubspace hQ hu hnot)
  rw [inner_toEuclideanLin_eq_sum hQ u]
  refine Finset.sum_pos' (fun i _ ↦ ?_)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_pos (sq_pos_of_ne_zero hi₀)⟩
  by_cases hi : 0 < hQ.eigenvalues i
  · exact mul_nonneg hi.le (sq_nonneg _)
  · simp [inner_eigenvectorBasis_eq_zero_of_mem_eigenSubspace hQ hu hi]

private lemma posEigenSubspace_inter_quadraticCone {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) :
    (eigenSubspace hQ (0 < ·) : Set (EuclideanSpace ℝ (Fin n))) ∩ quadraticCone Q = {0} := by
  ext u
  simp only [mem_inter_iff, SetLike.mem_coe, mem_quadraticCone_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hu, hle⟩
    by_contra hu0
    exact (not_lt_of_ge hle) (inner_pos_of_mem_posEigenSubspace hQ hu hu0)
  · rintro rfl
    exact ⟨Submodule.zero_mem _, by simp⟩

/-- **Spectral signature theorem (complementation)**: if a real symmetric $n \times n$ matrix $Q$
has $n - k$ strictly positive eigenvalues ($k \le n$), then $C^-(Q)$ is $k$-complemented in
$\mathbb{R}^n$. -/
theorem isComplementedCone_quadraticCone {Q : Matrix (Fin n) (Fin n) ℝ} (hkn : k ≤ n)
    (hQ : Q.IsHermitian) (hpos : Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = n - k) :
    IsComplementedCone k (quadraticCone Q) := by
  refine ⟨inferInstance, eigenSubspace hQ (0 < ·), ?_, posEigenSubspace_inter_quadraticCone hQ⟩
  rw [finrank_eigenSubspace hQ (0 < ·), hpos, finrank_euclideanSpace_fin]
  omega

/-- **Spectral signature theorem ($k$-cone)**: if $1 \le k \le n$ and a real symmetric $n \times n$
matrix $Q$ has $k$ strictly negative and $n - k$ strictly positive eigenvalues, then $C^-(Q)$ is a
cone of rank $k$ in $\mathbb{R}^n$. -/
theorem isKCone_quadraticCone {Q : Matrix (Fin n) (Fin n) ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hQ : Q.IsHermitian) (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k)
    (hpos : Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = n - k) :
    IsKCone k (quadraticCone Q) := by
  refine isKCone_iff_of_finiteDimensional.mpr
    ⟨hk1, isClosed_quadraticCone Q, fun _ hx l ↦ smul_mem_quadraticCone hx l, ?_, ?_⟩
  · refine ⟨eigenSubspace hQ (· < 0), ?_, ?_⟩
    · intro w hw
      rw [mem_quadraticCone_iff]
      by_cases hw0 : w = 0
      · simp [hw0]
      · exact (inner_neg_of_mem_negEigenSubspace hQ hw hw0).le
    · rw [finrank_eigenSubspace hQ (· < 0), hneg]
  · intro W hWC
    set Hpos := eigenSubspace hQ (0 < ·)
    have hinf : W ⊓ Hpos = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hx_mem : x ∈ (Hpos : Set (EuclideanSpace ℝ (Fin n))) ∩ quadraticCone Q :=
        ⟨hx.2, hWC hx.1⟩
      rwa [posEigenSubspace_inter_quadraticCone hQ, mem_singleton_iff] at hx_mem
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W Hpos
    have hsup_le : Module.finrank ℝ ↥(W ⊔ Hpos) ≤ n := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (W ⊔ Hpos)
    have hHpos : Module.finrank ℝ Hpos = n - k := by
      rw [finrank_eigenSubspace hQ (0 < ·), hpos]
    rw [hinf, finrank_bot, add_zero, hHpos] at hgrass
    omega

/-- **Spectral signature theorem ($k$-solidity)**: if $1 \le k \le n$ and a real symmetric
$n \times n$ matrix $Q$ has $k$ strictly negative and $n - k$ strictly positive eigenvalues, then
$C^-(Q)$ is a $k$-solid cone in $\mathbb{R}^n$. -/
theorem isKSolid_quadraticCone {Q : Matrix (Fin n) (Fin n) ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hQ : Q.IsHermitian) (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k)
    (hpos : Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = n - k) :
    IsKSolid k (quadraticCone Q) := by
  refine isKSolid_iff_of_finiteDimensional.mpr
    ⟨isKCone_quadraticCone hk1 hkn hQ hneg hpos, eigenSubspace hQ (· < 0), ?_, ?_⟩
  · rw [finrank_eigenSubspace hQ (· < 0), hneg]
  · rintro w ⟨hw, hw0⟩
    exact subset_interior_quadraticCone Q (inner_neg_of_mem_negEigenSubspace hQ hw hw0)

/-- **Spectral signature theorem (exact interior for $k < n$)**: when $k < n$ and the real
symmetric $n \times n$ matrix $Q$ has $k$ strictly negative and $n - k$ strictly positive
eigenvalues, $\mathrm{int}(C^-(Q)) = \{x \in \mathbb{R}^n \mid \langle x, Q x\rangle < 0\}$. -/
theorem interior_quadraticCone_eq_of_lt {Q : Matrix (Fin n) (Fin n) ℝ} (hkn : k < n)
    (hQ : Q.IsHermitian) (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k)
    (hpos : Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = n - k) :
    interior (quadraticCone Q) =
      {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (Matrix.toEuclideanLin Q x) < 0} := by
  apply Subset.antisymm _ (subset_interior_quadraticCone Q)
  intro x hx
  have hx_le : inner ℝ x (Matrix.toEuclideanLin Q x) ≤ 0 := interior_subset hx
  refine lt_of_le_of_ne hx_le fun hx_eq ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  by_cases hx0 : x = 0
  · subst hx0
    have hcard_pos : 0 < Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} := by omega
    obtain ⟨⟨i₀, hi₀⟩⟩ := Fintype.card_pos_iff.mp hcard_pos
    set δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    set v : EuclideanSpace ℝ (Fin n) := δ • hQ.eigenvectorBasis i₀
    have hv_ball : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.le,
        hQ.eigenvectorBasis.orthonormal.1 i₀, mul_one]
      exact half_lt_self hr
    have hv_le : inner ℝ v (Matrix.toEuclideanLin Q v) ≤ 0 := hball hv_ball
    have hv_pos : 0 < inner ℝ v (Matrix.toEuclideanLin Q v) := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right,
        toEuclideanLin_eigenvectorBasis hQ i₀, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hQ.eigenvectorBasis.orthonormal.1 i₀]
      positivity
    exact (not_lt_of_ge hv_le) hv_pos
  · let y : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Q x
    have hy0 : y ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := exists_inner_eigenvectorBasis_ne_zero hQ hx0
      intro hy_zero
      have hsymm : (Matrix.toEuclideanLin Q).IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ
      have hbi : inner ℝ (hQ.eigenvectorBasis i₀) y =
          hQ.eigenvalues i₀ * inner ℝ (hQ.eigenvectorBasis i₀) x := by
        calc inner ℝ (hQ.eigenvectorBasis i₀) (Matrix.toEuclideanLin Q x)
            = inner ℝ (Matrix.toEuclideanLin Q (hQ.eigenvectorBasis i₀)) x :=
              (hsymm (hQ.eigenvectorBasis i₀) x).symm
          _ = hQ.eigenvalues i₀ * inner ℝ (hQ.eigenvectorBasis i₀) x := by
              rw [toEuclideanLin_eigenvectorBasis hQ i₀, real_inner_smul_left]
      rw [hy_zero, inner_zero_right] at hbi
      exact mul_ne_zero (eigenvalues_ne_zero_of_card_neg_pos hkn.le hQ hneg hpos i₀) hi₀ hbi.symm
    have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let z : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Q y
    set δ : ℝ := min (r / (2 * ‖y‖)) (‖y‖ ^ 2 / (|inner ℝ y z| + 1))
    have h1_pos : 0 < r / (2 * ‖y‖) := div_pos hr (by positivity)
    have h2_pos : 0 < ‖y‖ ^ 2 / (|inner ℝ y z| + 1) :=
      div_pos (sq_pos_of_pos hy_norm) (by positivity)
    have hδ : 0 < δ := lt_min h1_pos h2_pos
    have hball_mem : x + δ • y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ.le]
      have hle : δ * ‖y‖ ≤ (r / (2 * ‖y‖)) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hy_norm.le
      have hlt : (r / (2 * ‖y‖)) * ‖y‖ < r := by
        have h2y : (r / (2 * ‖y‖)) * ‖y‖ = r / 2 := by
          field_simp [hy_norm.ne']
        rw [h2y]
        exact half_lt_self hr
      exact lt_of_le_of_lt hle hlt
    have hpert_le : inner ℝ (x + δ • y) (Matrix.toEuclideanLin Q (x + δ • y)) ≤ 0 :=
      hball hball_mem
    have hsymm : (Matrix.toEuclideanLin Q).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ
    have hxz : inner ℝ x z = ‖y‖ ^ 2 := by
      calc inner ℝ x (Matrix.toEuclideanLin Q y)
          = inner ℝ (Matrix.toEuclideanLin Q x) y := (hsymm x y).symm
        _ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
    have hexpand : inner ℝ (x + δ • y) (Matrix.toEuclideanLin Q (x + δ • y)) =
        δ * (2 * ‖y‖ ^ 2 + δ * inner ℝ y z) := by
      have hmap : Matrix.toEuclideanLin Q (x + δ • y) = y + δ • z := by
        rw [map_add, map_smul]
      rw [hmap, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hx_eq, hxz,
        real_inner_self_eq_norm_sq]
      ring
    have habs : δ * |inner ℝ y z| < ‖y‖ ^ 2 := by
      have hle : δ * |inner ℝ y z| ≤ (‖y‖ ^ 2 / (|inner ℝ y z| + 1)) * |inner ℝ y z| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      have hlt : (‖y‖ ^ 2 / (|inner ℝ y z| + 1)) * |inner ℝ y z| < ‖y‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [sq_pos_of_pos hy_norm, abs_nonneg (inner ℝ y z)]
      exact lt_of_le_of_lt hle hlt
    have hlow : -‖y‖ ^ 2 < δ * inner ℝ y z := by
      have hneg_le : -(δ * |inner ℝ y z|) ≤ δ * inner ℝ y z := by
        simpa [abs_mul, abs_of_pos hδ] using neg_abs_le (δ * inner ℝ y z)
      linarith
    have hpert_pos : 0 < inner ℝ (x + δ • y) (Matrix.toEuclideanLin Q (x + δ • y)) := by
      rw [hexpand]
      exact mul_pos hδ (by nlinarith [sq_pos_of_pos hy_norm])
    exact (not_lt_of_ge hpert_le) hpert_pos

private lemma le_of_card_neg_eigenvalues {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k) :
    k ≤ n := by
  simpa [hneg, Fintype.card_fin] using
    Fintype.card_subtype_le (fun i : Fin n ↦ hQ.eigenvalues i < 0)

/-- Nonsingular determinant wrapper for `isComplementedCone_quadraticCone`: if $Q$ is a real
symmetric matrix with $\det Q \neq 0$ and $k$ strictly negative eigenvalues, then $C^-(Q)$ is
$k$-complemented. -/
theorem isComplementedCone_quadraticCone_of_isUnit_det {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (hdet : IsUnit Q.det)
    (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k) :
    IsComplementedCone k (quadraticCone Q) :=
  isComplementedCone_quadraticCone (le_of_card_neg_eigenvalues hQ hneg) hQ
    (card_pos_eigenvalues_of_isUnit_det hQ hdet hneg)

/-- Nonsingular determinant wrapper for `isKCone_quadraticCone`: if $1 \le k$ and $Q$ is a real
symmetric matrix with $\det Q \neq 0$ and $k$ strictly negative eigenvalues, then $C^-(Q)$ is a
$k$-cone. -/
theorem isKCone_quadraticCone_of_isUnit_det {Q : Matrix (Fin n) (Fin n) ℝ} (hk1 : 1 ≤ k)
    (hQ : Q.IsHermitian) (hdet : IsUnit Q.det)
    (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k) :
    IsKCone k (quadraticCone Q) :=
  isKCone_quadraticCone hk1 (le_of_card_neg_eigenvalues hQ hneg) hQ hneg
    (card_pos_eigenvalues_of_isUnit_det hQ hdet hneg)

/-- Nonsingular determinant wrapper for `isKSolid_quadraticCone`: if $1 \le k$ and $Q$ is a real
symmetric matrix with $\det Q \neq 0$ and $k$ strictly negative eigenvalues, then $C^-(Q)$ is a
$k$-solid cone. -/
theorem isKSolid_quadraticCone_of_isUnit_det {Q : Matrix (Fin n) (Fin n) ℝ} (hk1 : 1 ≤ k)
    (hQ : Q.IsHermitian) (hdet : IsUnit Q.det)
    (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k) :
    IsKSolid k (quadraticCone Q) :=
  isKSolid_quadraticCone hk1 (le_of_card_neg_eigenvalues hQ hneg) hQ hneg
    (card_pos_eigenvalues_of_isUnit_det hQ hdet hneg)

/-- Nonsingular determinant wrapper for `interior_quadraticCone_eq_of_lt`: if $k < n$ and $Q$ is a
real symmetric matrix with $\det Q \neq 0$ and $k$ strictly negative eigenvalues, then
$\mathrm{int}(C^-(Q)) = \{x \in \mathbb{R}^n \mid \langle x, Q x\rangle < 0\}$. -/
theorem interior_quadraticCone_eq_of_lt_of_isUnit_det {Q : Matrix (Fin n) (Fin n) ℝ} (hkn : k < n)
    (hQ : Q.IsHermitian) (hdet : IsUnit Q.det)
    (hneg : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = k) :
    interior (quadraticCone Q) =
      {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (Matrix.toEuclideanLin Q x) < 0} :=
  interior_quadraticCone_eq_of_lt hkn hQ hneg (card_pos_eigenvalues_of_isUnit_det hQ hdet hneg)

/-! ### 4. Diagonal quadratic cones and concrete $\mathbb{R}^3$ witnesses -/

/-- Explicit coordinate formula for membership in the diagonal quadratic cone
$C^-(\mathrm{diag}(d))$. -/
theorem mem_quadraticCone_diagonal_iff {d : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ quadraticCone (Matrix.diagonal d) ↔ ∑ i : Fin n, d i * (x i) ^ 2 ≤ 0 := by
  rw [mem_quadraticCone_iff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hsum : star x.ofLp ⬝ᵥ (Matrix.toEuclideanLin (Matrix.diagonal d) x).ofLp =
      ∑ i : Fin n, d i * (x i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change x i * (d i * x i) = d i * (x i) ^ 2
    ring
  rw [hsum]

/-- For a real diagonal matrix $\mathrm{diag}(d)$, the multiplicity of eigenvalues satisfying any
predicate $p$ equals the number of diagonal entries $d_i$ satisfying $p$. -/
theorem card_eigenvalues_diagonal (d : Fin n → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    Fintype.card {i : Fin n // p ((Matrix.isHermitian_diagonal d).eigenvalues i)} =
      Fintype.card {i : Fin n // p (d i)} := by
  let hD := Matrix.isHermitian_diagonal d
  have hroots1 : (Matrix.diagonal d).charpoly.roots =
      Multiset.map hD.eigenvalues Finset.univ.val := by
    simpa using hD.roots_charpoly_eq_eigenvalues
  have hroots2 : (Matrix.diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hcard := congrArg (fun m : Multiset ℝ ↦ (m.filter p).card) (hroots1.symm.trans hroots2)
  rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_map, Multiset.card_map] at hcard
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
    Finset.filter_val, Finset.filter_val]
  exact hcard

private lemma isUnit_det_diagonal_of_ne_zero {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal d).det := by
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

/-- If $d : \mathrm{Fin}\,n \to \mathbb{R}$ has all nonzero entries and $k \ge 1$ strictly negative
entries, then $C^-(\mathrm{diag}(d))$ is a $k$-solid cone in $\mathbb{R}^n$. -/
theorem isKSolid_quadraticCone_diagonal {d : Fin n → ℝ} (hk1 : 1 ≤ k) (hd : ∀ i, d i ≠ 0)
    (hneg : Fintype.card {i : Fin n // d i < 0} = k) :
    IsKSolid k (quadraticCone (Matrix.diagonal d)) :=
  isKSolid_quadraticCone_of_isUnit_det hk1 (Matrix.isHermitian_diagonal d)
    (isUnit_det_diagonal_of_ne_zero hd) ((card_eigenvalues_diagonal d (· < 0)).trans hneg)

/-- If $d : \mathrm{Fin}\,n \to \mathbb{R}$ has all nonzero entries and $k \ge 1$ strictly negative
entries, then $C^-(\mathrm{diag}(d))$ is a $k$-cone in $\mathbb{R}^n$. -/
theorem isKCone_quadraticCone_diagonal {d : Fin n → ℝ} (hk1 : 1 ≤ k) (hd : ∀ i, d i ≠ 0)
    (hneg : Fintype.card {i : Fin n // d i < 0} = k) :
    IsKCone k (quadraticCone (Matrix.diagonal d)) :=
  (isKSolid_quadraticCone_diagonal hk1 hd hneg).isKCone

/-- If $d : \mathrm{Fin}\,n \to \mathbb{R}$ has all nonzero entries and $k$ strictly negative
entries, then $C^-(\mathrm{diag}(d))$ is $k$-complemented in $\mathbb{R}^n$. -/
theorem isComplementedCone_quadraticCone_diagonal {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0)
    (hneg : Fintype.card {i : Fin n // d i < 0} = k) :
    IsComplementedCone k (quadraticCone (Matrix.diagonal d)) :=
  isComplementedCone_quadraticCone_of_isUnit_det (Matrix.isHermitian_diagonal d)
    (isUnit_det_diagonal_of_ne_zero hd) ((card_eigenvalues_diagonal d (· < 0)).trans hneg)

private lemma card_neg_fin3_rank2 :
    Fintype.card {i : Fin 3 // (![(-1 : ℝ), -1, 1] : Fin 3 → ℝ) i < 0} = 2 := by
  have h : Finset.univ.filter (fun i : Fin 3 ↦ (![(-1 : ℝ), -1, 1] : Fin 3 → ℝ) i < 0) = {0, 1} :=
    by ext i; fin_cases i <;> simp
  rw [Fintype.card_subtype, h]; decide

private lemma ne_zero_fin3_rank2 (i : Fin 3) : (![(-1 : ℝ), -1, 1] : Fin 3 → ℝ) i ≠ 0 := by
  fin_cases i <;> simp

/-- Concrete witness in $\mathbb{R}^3$: $Q = \mathrm{diag}(-1, -1, 1)$ defines a complemented
$2$-solid $2$-cone in $\mathbb{R}^3$ with $0 \notin \mathrm{int}(C^-(Q))$. -/
theorem isKSolid_quadraticCone_fin3_rank2 :
    IsKCone 2 (quadraticCone (Matrix.diagonal ![-1, -1, 1])) ∧
      IsKSolid 2 (quadraticCone (Matrix.diagonal ![-1, -1, 1])) ∧
      IsComplementedCone 2 (quadraticCone (Matrix.diagonal ![-1, -1, 1])) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ interior (quadraticCone (Matrix.diagonal ![-1, -1, 1])) := by
  have hsolid := isKSolid_quadraticCone_diagonal (by omega) ne_zero_fin3_rank2 card_neg_fin3_rank2
  exact ⟨hsolid.isKCone, hsolid,
    isComplementedCone_quadraticCone_diagonal ne_zero_fin3_rank2 card_neg_fin3_rank2,
    hsolid.isKCone.zero_notMem_interior_of_lt (by simp)⟩

private lemma card_neg_fin3_rank1 :
    Fintype.card {i : Fin 3 // (![(1 : ℝ), 1, -1] : Fin 3 → ℝ) i < 0} = 1 := by
  have h : Finset.univ.filter (fun i : Fin 3 ↦ (![(1 : ℝ), 1, -1] : Fin 3 → ℝ) i < 0) = {2} :=
    by ext i; fin_cases i <;> simp
  rw [Fintype.card_subtype, h]; decide

private lemma ne_zero_fin3_rank1 (i : Fin 3) : (![(1 : ℝ), 1, -1] : Fin 3 → ℝ) i ≠ 0 := by
  fin_cases i <;> simp

/-- Concrete witness in $\mathbb{R}^3$: $Q = \mathrm{diag}(1, 1, -1)$ defines a complemented
$1$-solid $1$-cone in $\mathbb{R}^3$ with $0 \notin \mathrm{int}(C^-(Q))$. -/
theorem isKSolid_quadraticCone_fin3_rank1 :
    IsKCone 1 (quadraticCone (Matrix.diagonal ![1, 1, -1])) ∧
      IsKSolid 1 (quadraticCone (Matrix.diagonal ![1, 1, -1])) ∧
      IsComplementedCone 1 (quadraticCone (Matrix.diagonal ![1, 1, -1])) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ interior (quadraticCone (Matrix.diagonal ![1, 1, -1])) := by
  have hsolid := isKSolid_quadraticCone_diagonal (by omega) ne_zero_fin3_rank1 card_neg_fin3_rank1
  exact ⟨hsolid.isKCone, hsolid,
    isComplementedCone_quadraticCone_diagonal ne_zero_fin3_rank1 card_neg_fin3_rank1,
    hsolid.isKCone.zero_notMem_interior_of_lt (by simp)⟩

end QuadraticCone

end Dynamics

