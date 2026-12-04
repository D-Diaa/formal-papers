module

public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic

import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Normal States, State $L^2$-Seminorms, and Ultraweak Closures on von Neumann Algebras

This module develops the GNS $L^2$-seminorm associated with a positive linear functional on a
$C^*$-algebra, the ultraweak closure operator and Banach–Alaoglu compactness properties on concrete
von Neumann algebras, normal states and separating families of normal states, ultraweak convergence
criteria from state $L^2$-seminorms, $\sigma$-finiteness (countable decomposability) of von Neumann
algebras, and explicit examples and non-examples on the diagonal algebra on $\mathbb{C}^2$.

Declarations are placed in the `PositiveLinearMap` and `VonNeumannAlgebra` namespaces so that
dot-notation projections and predicates remain ergonomic on positive linear functionals and
concrete von Neumann algebras.

## Main declarations

* **Positive functional scaling, averages, and $L^2$-seminorm** (`namespace PositiveLinearMap`):
  `PositiveLinearMap.nnrealSMul`, `PositiveLinearMap.finsetAvg`, `PositiveLinearMap.l2Seminorm`,
  `PositiveLinearMap.inner_toGNS`, `PositiveLinearMap.l2Seminorm_eq_norm_toGNS`,
  `PositiveLinearMap.l2Seminorm_sq`, `PositiveLinearMap.l2Seminorm_add_le`,
  `PositiveLinearMap.l2Seminorm_sub_le`, `PositiveLinearMap.norm_map_star_mul_le_l2Seminorm`,
  `PositiveLinearMap.l2Seminorm_le_sqrt_map_one_mul_norm`,
  `PositiveLinearMap.l2Seminorm_eq_zero_iff_of_isFaithful`.
* **Ultraweak closure and boundedness** (`namespace VonNeumannAlgebra`):
  `VonNeumannAlgebra.ultraweakClosure`, `VonNeumannAlgebra.image_ultraweakOfCLM_ultraweakClosure`,
  `VonNeumannAlgebra.ultraweakClosure_idem`, `VonNeumannAlgebra.closure_subset_ultraweakClosure`,
  `VonNeumannAlgebra.convex_ultraweakClosure`,
  `VonNeumannAlgebra.isCompact_image_ultraweakOfCLM_inter_closedBall`,
  `VonNeumannAlgebra.isBounded_ultraweakClosure`,
  `VonNeumannAlgebra.exists_ultrafilter_tendsto_ultraweak_of_isBounded`.
* **Normal states, separating families, and $\sigma$-finiteness** (`namespace VonNeumannAlgebra`):
  `VonNeumannAlgebra.IsNormalState`, `VonNeumannAlgebra.vectorPositiveLinearMap`,
  `VonNeumannAlgebra.isFaithful_vectorPositiveLinearMap_iff`,
  `VonNeumannAlgebra.isNormalState_vectorPositiveLinearMap`,
  `VonNeumannAlgebra.exists_isNormalState`, `VonNeumannAlgebra.isNormalState_finsetAvg`,
  `VonNeumannAlgebra.IsSeparatingNormalStates`,
  `VonNeumannAlgebra.isSeparatingNormalStates_setOf_isNormalState`,
  `VonNeumannAlgebra.isSeparatingNormalStates_singleton_of_isFaithful`,
  `VonNeumannAlgebra.tendsto_ultraweak_of_tendsto_l2Seminorm_zero`,
  `VonNeumannAlgebra.mem_ultraweakClosure_of_tendsto_l2Seminorm_zero`,
  `VonNeumannAlgebra.IsSigmaFinite`, `VonNeumannAlgebra.IsSigmaFinite.of_isFaithful`,
  `VonNeumannAlgebra.IsSigmaFinite.of_exists_faithful_isNormalState`.

## Source correspondence

* Literature: M. Takesaki, *Theory of Operator Algebras I*, Springer (1979), Chapter II (§2–§3) and
  Chapter III (§2).
-/

public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace NNReal

/-! ### Part 1: Scaling, Finite Averages, and State $L^2$-Seminorm -/

namespace PositiveLinearMap

section ScalingAndAverage

private lemma sum_positiveLinearMap_apply {A : Type*} [AddCommMonoid A] [PartialOrder A]
    [Module ℂ A] {ι : Type*} (s : Finset ι) (f : ι → A →ₚ[ℂ] ℂ) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma complex_ofReal_nnreal_mul_nonneg (c : ℝ≥0) {z : ℂ} (hz : 0 ≤ z) :
    0 ≤ (c : ℂ) * z := by
  rw [Complex.nonneg_iff] at hz ⊢
  have him : z.im = 0 := hz.2.symm
  refine ⟨?_, ?_⟩
  · simpa [Complex.mul_re, him] using mul_nonneg c.2 hz.1
  · simp [Complex.mul_im, him]

variable {A : Type*} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [Module ℂ A]

/-- Nonnegative real scalar multiple $(c \cdot \psi)(x) = c \psi(x)$ of a positive
$\mathbb{C}$-linear functional $\psi : A \to_{\mathrm{p}} \mathbb{C}$. -/
def nnrealSMul (c : ℝ≥0) (ψ : A →ₚ[ℂ] ℂ) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ((c : ℂ) • ψ.toLinearMap) fun _ hx ↦
    complex_ofReal_nnreal_mul_nonneg c (ψ.map_nonneg hx)

/-- Underlying linear map of `PositiveLinearMap.nnrealSMul`. -/
@[simp]
theorem toLinearMap_nnrealSMul (c : ℝ≥0) (ψ : A →ₚ[ℂ] ℂ) :
    (nnrealSMul c ψ).toLinearMap = (c : ℂ) • ψ.toLinearMap := by rfl

@[simp, grind =]
theorem nnrealSMul_apply (c : ℝ≥0) (ψ : A →ₚ[ℂ] ℂ) (x : A) :
    nnrealSMul c ψ x = (c : ℂ) * ψ x := by rfl

/-- Uniform average $|F|^{-1} \sum_{\varphi \in F} \varphi$ of a finite set $F$ of positive
$\mathbb{C}$-linear functionals on $A$ (vanishing when $F = \emptyset$). -/
noncomputable def finsetAvg (F : Finset (A →ₚ[ℂ] ℂ)) : A →ₚ[ℂ] ℂ :=
  nnrealSMul (F.card : ℝ≥0)⁻¹ (∑ φ ∈ F, φ)

/-- Definitional unfolding of `PositiveLinearMap.finsetAvg`. -/
theorem finsetAvg_def (F : Finset (A →ₚ[ℂ] ℂ)) :
    finsetAvg F = nnrealSMul (F.card : ℝ≥0)⁻¹ (∑ φ ∈ F, φ) := by rfl

@[simp, grind =]
theorem finsetAvg_apply (F : Finset (A →ₚ[ℂ] ℂ)) (x : A) :
    finsetAvg F x = (F.card : ℂ)⁻¹ * ∑ φ ∈ F, φ x := by
  rw [finsetAvg_def, nnrealSMul_apply, sum_positiveLinearMap_apply]
  simp

end ScalingAndAverage

section L2Seminorm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- The GNS $L^2$-seminorm $\|x\|_{2,\psi} = \sqrt{\mathrm{Re}\,\psi(x^* x)}$ induced by a positive
$\mathbb{C}$-linear functional $\psi : A \to_{\mathrm{p}} \mathbb{C}$ on a $C^*$-algebra $A$. -/
noncomputable def l2Seminorm (ψ : A →ₚ[ℂ] ℂ) (x : A) : ℝ :=
  Real.sqrt (ψ (star x * x)).re

/-- Definitional unfolding of `PositiveLinearMap.l2Seminorm`. -/
theorem l2Seminorm_def (ψ : A →ₚ[ℂ] ℂ) (x : A) :
    ψ.l2Seminorm x = Real.sqrt (ψ (star x * x)).re := by rfl

@[simp]
theorem l2Seminorm_nonneg (ψ : A →ₚ[ℂ] ℂ) (x : A) : 0 ≤ ψ.l2Seminorm x :=
  Real.sqrt_nonneg _

@[simp]
theorem l2Seminorm_zero (ψ : A →ₚ[ℂ] ℂ) : ψ.l2Seminorm 0 = 0 := by
  simp [l2Seminorm_def]

@[simp]
theorem l2Seminorm_neg (ψ : A →ₚ[ℂ] ℂ) (x : A) : ψ.l2Seminorm (-x) = ψ.l2Seminorm x := by
  simp [l2Seminorm_def]

/-- For a state (`ψ 1 = 1`), the unit element has $L^2$-seminorm $1$. -/
theorem l2Seminorm_one {ψ : A →ₚ[ℂ] ℂ} (hψ : ψ 1 = 1) : ψ.l2Seminorm 1 = 1 := by
  simp [l2Seminorm_def, hψ]

/-- Symmetry $\|x - y\|_{2,\psi} = \|y - x\|_{2,\psi}$ of the $L^2$-seminorm distance. -/
theorem l2Seminorm_sub_comm (ψ : A →ₚ[ℂ] ℂ) (x y : A) :
    ψ.l2Seminorm (x - y) = ψ.l2Seminorm (y - x) := by
  rw [← neg_sub y x, l2Seminorm_neg]

variable [StarOrderedRing A]

private lemma gnsStarAlgHom_apply_gnsVector_eq_toGNS (ψ : A →ₚ[ℂ] ℂ) (x : A) :
    ψ.gnsStarAlgHom x ψ.gnsVector = ψ.toGNS x := by
  simp [PositiveLinearMap.toGNS_apply]

private lemma gnsStarAlgHom_apply_toGNS_eq (ψ : A →ₚ[ℂ] ℂ) (a x : A) :
    ψ.gnsStarAlgHom a (ψ.toGNS x) = ψ.toGNS (a * x) := by
  simp [PositiveLinearMap.toGNS_apply]

/-- The GNS Hilbert-space inner product of `ψ.toGNS y` and `ψ.toGNS x` equals `ψ (star y * x)`. -/
theorem inner_toGNS (ψ : A →ₚ[ℂ] ℂ) (y x : A) :
    ⟪ψ.toGNS y, ψ.toGNS x⟫_ℂ = ψ (star y * x) := by
  rw [← gnsStarAlgHom_apply_gnsVector_eq_toGNS ψ y,
    ← gnsStarAlgHom_apply_gnsVector_eq_toGNS ψ x]
  exact ψ.inner_gnsStarAlgHom_gnsVector y x

private lemma norm_toGNS_sq_eq_re (ψ : A →ₚ[ℂ] ℂ) (x : A) :
    ‖ψ.toGNS x‖ ^ 2 = (ψ (star x * x)).re := by
  have h : ((‖ψ.toGNS x‖ ^ 2 : ℝ) : ℂ) = ψ (star x * x) := by
    rw [← inner_toGNS ψ x x, inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow ‖ψ.toGNS x‖ 2
  have hre := congrArg Complex.re h
  rwa [Complex.ofReal_re] at hre

/-- The state $L^2$-seminorm agrees with the norm of the GNS image `ψ.toGNS x`. -/
theorem l2Seminorm_eq_norm_toGNS (ψ : A →ₚ[ℂ] ℂ) (x : A) :
    ψ.l2Seminorm x = ‖ψ.toGNS x‖ := by
  rw [l2Seminorm_def, ← norm_toGNS_sq_eq_re, Real.sqrt_sq (norm_nonneg _)]

/-- Squared $L^2$-seminorm identity $\|x\|_{2,\psi}^2 = \mathrm{Re}\,\psi(x^* x)$. -/
theorem l2Seminorm_sq (ψ : A →ₚ[ℂ] ℂ) (x : A) :
    ψ.l2Seminorm x ^ 2 = (ψ (star x * x)).re := by
  rw [l2Seminorm_eq_norm_toGNS, norm_toGNS_sq_eq_re]

@[simp]
theorem l2Seminorm_smul (ψ : A →ₚ[ℂ] ℂ) (c : ℂ) (x : A) :
    ψ.l2Seminorm (c • x) = ‖c‖ * ψ.l2Seminorm x := by
  rw [l2Seminorm_eq_norm_toGNS, l2Seminorm_eq_norm_toGNS, map_smul, norm_smul]

/-- Triangle inequality $\|x + y\|_{2,\psi} \le \|x\|_{2,\psi} + \|y\|_{2,\psi}$. -/
theorem l2Seminorm_add_le (ψ : A →ₚ[ℂ] ℂ) (x y : A) :
    ψ.l2Seminorm (x + y) ≤ ψ.l2Seminorm x + ψ.l2Seminorm y := by
  rw [l2Seminorm_eq_norm_toGNS, l2Seminorm_eq_norm_toGNS, l2Seminorm_eq_norm_toGNS, map_add]
  exact norm_add_le _ _

/-- Difference triangle inequality $\|x - y\|_{2,\psi} \le \|x\|_{2,\psi} + \|y\|_{2,\psi}$. -/
theorem l2Seminorm_sub_le (ψ : A →ₚ[ℂ] ℂ) (x y : A) :
    ψ.l2Seminorm (x - y) ≤ ψ.l2Seminorm x + ψ.l2Seminorm y := by
  rw [l2Seminorm_eq_norm_toGNS, l2Seminorm_eq_norm_toGNS, l2Seminorm_eq_norm_toGNS, map_sub]
  exact norm_sub_le _ _

/-- Reverse triangle inequality
$\bigl|\|x\|_{2,\psi} - \|y\|_{2,\psi}\bigr| \le \|x - y\|_{2,\psi}$. -/
theorem abs_l2Seminorm_sub_l2Seminorm_le (ψ : A →ₚ[ℂ] ℂ) (x y : A) :
    |ψ.l2Seminorm x - ψ.l2Seminorm y| ≤ ψ.l2Seminorm (x - y) := by
  rw [l2Seminorm_eq_norm_toGNS, l2Seminorm_eq_norm_toGNS, l2Seminorm_eq_norm_toGNS, map_sub]
  exact abs_norm_sub_norm_le _ _

/-- Cauchy–Schwarz inequality $|\psi(y^* x)| \le \|y\|_{2,\psi} \|x\|_{2,\psi}$ for a positive
linear functional $\psi$. -/
theorem norm_map_star_mul_le_l2Seminorm (ψ : A →ₚ[ℂ] ℂ) (y x : A) :
    ‖ψ (star y * x)‖ ≤ ψ.l2Seminorm y * ψ.l2Seminorm x := by
  rw [← inner_toGNS ψ y x, l2Seminorm_eq_norm_toGNS, l2Seminorm_eq_norm_toGNS]
  exact norm_inner_le_norm _ _

/-- Bound $|\psi(x)| \le \sqrt{\mathrm{Re}\,\psi(1)}\,\|x\|_{2,\psi}$ obtained by setting $y = 1$ in
Cauchy–Schwarz. -/
theorem norm_map_le_sqrt_map_one_mul_l2Seminorm (ψ : A →ₚ[ℂ] ℂ) (x : A) :
    ‖ψ x‖ ≤ Real.sqrt (ψ 1).re * ψ.l2Seminorm x := by
  simpa [l2Seminorm_def] using norm_map_star_mul_le_l2Seminorm ψ 1 x

/-- For a state (`ψ 1 = 1`), $|\psi(x)| \le \|x\|_{2,\psi}$. -/
theorem norm_map_le_l2Seminorm {ψ : A →ₚ[ℂ] ℂ} (hψ : ψ 1 = 1) (x : A) :
    ‖ψ x‖ ≤ ψ.l2Seminorm x := by
  simpa [hψ] using norm_map_le_sqrt_map_one_mul_l2Seminorm ψ x

/-- Left-multiplication $C^*$-bound $\|a x\|_{2,\psi} \le \|a\| \|x\|_{2,\psi}$. -/
theorem l2Seminorm_mul_left_le (ψ : A →ₚ[ℂ] ℂ) (a x : A) :
    ψ.l2Seminorm (a * x) ≤ ‖a‖ * ψ.l2Seminorm x := by
  rw [l2Seminorm_eq_norm_toGNS, l2Seminorm_eq_norm_toGNS, ← gnsStarAlgHom_apply_toGNS_eq]
  exact ((ψ.gnsStarAlgHom a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ a) (norm_nonneg _))

/-- Operator-norm dominance $\|x\|_{2,\psi} \le \sqrt{\mathrm{Re}\,\psi(1)}\,\|x\|$. -/
theorem l2Seminorm_le_sqrt_map_one_mul_norm (ψ : A →ₚ[ℂ] ℂ) (x : A) :
    ψ.l2Seminorm x ≤ Real.sqrt (ψ 1).re * ‖x‖ := by
  have h1 : ψ.l2Seminorm 1 = Real.sqrt (ψ 1).re := by simp [l2Seminorm_def]
  calc ψ.l2Seminorm x = ψ.l2Seminorm (x * 1) := by rw [mul_one]
    _ ≤ ‖x‖ * ψ.l2Seminorm 1 := l2Seminorm_mul_left_le ψ x 1
    _ = Real.sqrt (ψ 1).re * ‖x‖ := by rw [h1, mul_comm]

/-- For a state (`ψ 1 = 1`), the $L^2$-seminorm is dominated by the $C^*$-norm:
$\|x\|_{2,\psi} \le \|x\|$. -/
theorem l2Seminorm_le_norm {ψ : A →ₚ[ℂ] ℂ} (hψ : ψ 1 = 1) (x : A) :
    ψ.l2Seminorm x ≤ ‖x‖ := by
  simpa [hψ] using l2Seminorm_le_sqrt_map_one_mul_norm ψ x

/-- Under a faithful positive functional $\psi$, $\|x\|_{2,\psi} = 0$ if and only if $x = 0$. -/
theorem l2Seminorm_eq_zero_iff_of_isFaithful {ψ : A →ₚ[ℂ] ℂ} (hψ : ψ.IsFaithful) (x : A) :
    ψ.l2Seminorm x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ hψ x ?_, fun hx ↦ by simp [hx]⟩
  have hre : (ψ (star x * x)).re = 0 := by
    rw [← l2Seminorm_sq, hx, sq, mul_zero]
  have hpos : 0 ≤ ψ (star x * x) := ψ.map_nonneg (star_mul_self_nonneg x)
  rw [Complex.nonneg_iff] at hpos
  exact Complex.ext (by simpa using hre) (by simpa using hpos.2.symm)

end L2Seminorm

end PositiveLinearMap

/-! ### Part 2: Ultraweak Closure and Boundedness on `VonNeumannAlgebra H` -/

namespace VonNeumannAlgebra

section UltraweakClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **ultraweak closure** of a subset $S \subseteq M$ of a concrete von Neumann algebra
$M \subseteq \mathcal{B}(H)$, defined as the set of operators in $M$ whose image in the ultraweak
operator topology lies in the closure of the image of $S$. -/
def ultraweakClosure (M : VonNeumannAlgebra H) (S : Set M) : Set M :=
  {x : M | TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H) ∈
    closure ((fun y : M ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) '' S)}

/-- Definitional unfolding of `VonNeumannAlgebra.ultraweakClosure`. -/
theorem ultraweakClosure_def (M : VonNeumannAlgebra H) (S : Set M) :
    M.ultraweakClosure S =
      {x : M | TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H) ∈
        closure ((fun y : M ↦
          TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) '' S)} := by rfl

/-- Membership characterization for `VonNeumannAlgebra.ultraweakClosure`. -/
theorem mem_ultraweakClosure_iff {M : VonNeumannAlgebra H} {S : Set M} {x : M} :
    x ∈ M.ultraweakClosure S ↔
      TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H) ∈
        closure ((fun y : M ↦
          TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) '' S) := Iff.rfl

/-- Every subset $S \subseteq M$ is contained in its ultraweak closure. -/
theorem subset_ultraweakClosure (M : VonNeumannAlgebra H) (S : Set M) :
    S ⊆ M.ultraweakClosure S :=
  fun x hx ↦ subset_closure ⟨x, hx, rfl⟩

/-- Monotonicity of `VonNeumannAlgebra.ultraweakClosure` under set inclusion. -/
theorem ultraweakClosure_mono {M : VonNeumannAlgebra H} {S₁ S₂ : Set M} (h : S₁ ⊆ S₂) :
    M.ultraweakClosure S₁ ⊆ M.ultraweakClosure S₂ :=
  fun _ hx ↦ closure_mono (Set.image_mono h) hx

/-- Because $M$ is ultraweakly closed in $\mathcal{B}(H)$, the ambient ultraweak closure of the
image of $S \subseteq M$ coincides with the image of `M.ultraweakClosure S`. -/
theorem image_ultraweakOfCLM_ultraweakClosure (M : VonNeumannAlgebra H) (S : Set M) :
    (fun y : M ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) ''
        M.ultraweakClosure S =
      closure ((fun y : M ↦
        TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) '' S) := by
  ext A
  refine ⟨?_, fun hA ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · have hsub : (fun y : M ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) '' S ⊆
        TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (M : Set (H →L[ℂ] H)) := by
      rintro _ ⟨y, _, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    obtain ⟨T, hTM, rfl⟩ := closure_minimal hsub M.isClosed_image_ultraweakOfCLM hA
    exact ⟨⟨T, hTM⟩, hA, rfl⟩

/-- Idempotence of the ultraweak closure operator on `M`. -/
theorem ultraweakClosure_idem (M : VonNeumannAlgebra H) (S : Set M) :
    M.ultraweakClosure (M.ultraweakClosure S) = M.ultraweakClosure S := by
  ext x
  rw [mem_ultraweakClosure_iff, image_ultraweakOfCLM_ultraweakClosure, closure_closure,
    mem_ultraweakClosure_iff]

@[simp]
theorem ultraweakClosure_empty (M : VonNeumannAlgebra H) :
    M.ultraweakClosure ∅ = ∅ := by
  ext x
  simp [mem_ultraweakClosure_iff]

@[simp]
theorem ultraweakClosure_univ (M : VonNeumannAlgebra H) :
    M.ultraweakClosure Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (M.subset_ultraweakClosure Set.univ)

/-- The operator-norm closure of $S \subseteq M$ is contained in `M.ultraweakClosure S`. -/
theorem closure_subset_ultraweakClosure (M : VonNeumannAlgebra H) (S : Set M) :
    closure S ⊆ M.ultraweakClosure S := by
  have hcont : Continuous (fun y : M ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) :=
    TauCeti.ContinuousLinearMapUltraweak.continuous_ofCLM.comp continuous_subtype_val
  intro x hx
  exact image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩

/-- The ultraweak closure of a real-convex subset $S \subseteq M$ is real-convex. -/
theorem convex_ultraweakClosure {M : VonNeumannAlgebra H} {S : Set M} (hS : Convex ℝ S) :
    Convex ℝ (M.ultraweakClosure S) := by
  intro x hx y hy a b ha hb hab
  rw [mem_ultraweakClosure_iff] at hx hy ⊢
  set c : M → TauCeti.ContinuousLinearMapUltraweak ℂ H H :=
    fun z ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (z : H →L[ℂ] H)
  let g : TauCeti.ContinuousLinearMapUltraweak ℂ H H ×
      TauCeti.ContinuousLinearMapUltraweak ℂ H H →
      TauCeti.ContinuousLinearMapUltraweak ℂ H H :=
    fun p ↦ (a : ℂ) • p.1 + (b : ℂ) • p.2
  have hg : Continuous g := by fun_prop
  have hprod : (c x, c y) ∈ closure ((c '' S) ×ˢ (c '' S)) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  have himg : g (c x, c y) ∈ closure (g '' ((c '' S) ×ˢ (c '' S))) :=
    image_closure_subset_closure_image hg ⟨(c x, c y), hprod, rfl⟩
  have hsub : g '' ((c '' S) ×ˢ (c '' S)) ⊆ c '' S := by
    rintro _ ⟨⟨_, _⟩, ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, rfl⟩⟩, rfl⟩
    refine ⟨a • s₁ + b • s₂, hS hs₁ hs₂ ha hb hab, ?_⟩
    apply TauCeti.ContinuousLinearMapUltraweak.toCLM_injective
    simp [c, g]
  have hmem := closure_mono hsub himg
  have heq : g (c x, c y) = c (a • x + b • y) := by
    apply TauCeti.ContinuousLinearMapUltraweak.toCLM_injective
    simp [c, g]
  rwa [heq] at hmem

/-- Every closed operator-norm ball in a concrete von Neumann algebra is compact in the ultraweak
operator topology (ultraweak Banach–Alaoglu compactness). -/
theorem isCompact_image_ultraweakOfCLM_inter_closedBall (M : VonNeumannAlgebra H)
    (A : H →L[ℂ] H) (r : ℝ) :
    IsCompact (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall A r)) := by
  set K : Set (TauCeti.ContinuousLinearMapUltraweak ℂ H H) :=
    TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall A r)
  have hbound : ∀ B ∈ K, ‖B.toCLM‖ ≤ max r 0 + ‖A‖ := by
    rintro _ ⟨T, ⟨_, hT⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hT
    calc ‖T‖ = ‖(T - A) + A‖ := by rw [sub_add_cancel]
      _ ≤ ‖T - A‖ + ‖A‖ := norm_add_le _ _
      _ ≤ max r 0 + ‖A‖ := add_le_add (hT.trans (le_max_left r 0)) le_rfl
  let g := K.domRestrict fun B : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦
    ContinuousLinearMapWOT.ofCLM B.toCLM
  have hg : IsInducing g :=
    TauCeti.ContinuousLinearMapUltraweak.isInducing_restrict_toWOT hbound
  rw [isCompact_iff_isCompact_univ, hg.isCompact_iff]
  have himg : g '' Set.univ =
      ContinuousLinearMapWOT.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall A r) := by
    ext W
    simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, K, g, Set.domRestrict_apply]
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
      exact ⟨T, hT, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM T, ⟨T, hT, rfl⟩, rfl⟩
  rw [himg]
  exact M.isCompact_image_ofCLM_inter_closedBall A r

/-- Operator-norm boundedness is preserved under `VonNeumannAlgebra.ultraweakClosure`. -/
theorem isBounded_ultraweakClosure {M : VonNeumannAlgebra H} {S : Set M}
    (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (M.ultraweakClosure S) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : M)
  set K : Set (TauCeti.ContinuousLinearMapUltraweak ℂ H H) :=
    TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 R)
  have hK : IsClosed K := (M.isCompact_image_ultraweakOfCLM_inter_closedBall 0 R).isClosed
  have hsub : (fun y : M ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) '' S ⊆
      K := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y.1, ⟨y.2, ?_⟩, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      Metric.mem_closedBall.mp (hR hy)
  refine Metric.isBounded_closedBall (x := (0 : M)) (r := R) |>.subset fun x hx ↦ ?_
  obtain ⟨T, ⟨_, hTR⟩, hTx⟩ := closure_minimal hsub hK hx
  have hTeq : T = (x : H →L[ℂ] H) :=
    congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hTx
  subst hTeq
  simpa [Metric.mem_closedBall, dist_zero_right] using hTR

/-- Every operator-norm bounded net in $S \subseteq M$ along a nontrivial filter $l$ admits an
ultrafilter refinement $U \le l$ converging ultraweakly to an element $w \in M$ belonging to
`M.ultraweakClosure S`. -/
theorem exists_ultrafilter_tendsto_ultraweak_of_isBounded {M : VonNeumannAlgebra H}
    {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → M} {S : Set M}
    (hz : ∀ i, z i ∈ S) (hS : Bornology.IsBounded S) :
    ∃ (w : M) (U : Filter ι), U.NeBot ∧ U ≤ l ∧ w ∈ M.ultraweakClosure S ∧
      Tendsto (fun i ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (z i : H →L[ℂ] H)) U
        (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (w : H →L[ℂ] H))) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : M)
  set f : M → TauCeti.ContinuousLinearMapUltraweak ℂ H H :=
    fun y ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)
  set K : Set (TauCeti.ContinuousLinearMapUltraweak ℂ H H) :=
    TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 R)
  have hK : IsCompact K := M.isCompact_image_ultraweakOfCLM_inter_closedBall 0 R
  have hsub : f '' S ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y.1, ⟨y.2, ?_⟩, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      Metric.mem_closedBall.mp (hR hy)
  have hcomp : IsCompact (closure (f '' S)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  let U₀ : Ultrafilter ι := Ultrafilter.of l
  have hmem : closure (f '' S) ∈ U₀.map (f ∘ z) :=
    Filter.mem_map.mpr (Filter.Eventually.of_forall fun i ↦ subset_closure ⟨z i, hz i, rfl⟩)
  obtain ⟨B, hB, hlim⟩ := hcomp.ultrafilter_le_nhds' (U₀.map (f ∘ z)) hmem
  rw [← M.image_ultraweakOfCLM_ultraweakClosure S] at hB
  obtain ⟨w, hw, rfl⟩ := hB
  exact ⟨w, (U₀ : Filter ι), U₀.neBot, Ultrafilter.of_le l, hw, hlim⟩

end UltraweakClosure

/-! ### Part 3: Normal States, Separating Families, and $\sigma$-Finiteness -/

section NormalStates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive linear functional $\psi : M \to_{\mathrm{p}} \mathbb{C}$ on a concrete von Neumann
algebra $M \subseteq \mathcal{B}(H)$ is a **normal state** if $\psi(1) = 1$ and $\psi$ is
continuous with respect to the subspace ultraweak operator topology on $M$. -/
def IsNormalState (M : VonNeumannAlgebra H) (ψ : M →ₚ[ℂ] ℂ) : Prop :=
  ψ 1 = 1 ∧ Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H H // A.toCLM ∈ M} ↦
    ψ ⟨x.1.toCLM, x.2⟩

/-- Definitional unfolding of `VonNeumannAlgebra.IsNormalState`. -/
theorem isNormalState_def (M : VonNeumannAlgebra H) (ψ : M →ₚ[ℂ] ℂ) :
    M.IsNormalState ψ =
      (ψ 1 = 1 ∧
        Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H H // A.toCLM ∈ M} ↦
          ψ ⟨x.1.toCLM, x.2⟩) := by rfl

/-- Characterization of `VonNeumannAlgebra.IsNormalState`. -/
theorem isNormalState_iff {M : VonNeumannAlgebra H} {ψ : M →ₚ[ℂ] ℂ} :
    M.IsNormalState ψ ↔
      ψ 1 = 1 ∧
        Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H H // A.toCLM ∈ M} ↦
          ψ ⟨x.1.toCLM, x.2⟩ := Iff.rfl

/-- Unitality $\psi(1) = 1$ of a normal state $\psi$. -/
theorem IsNormalState.map_one {M : VonNeumannAlgebra H} {ψ : M →ₚ[ℂ] ℂ}
    (hψ : M.IsNormalState ψ) : ψ 1 = 1 := hψ.1

/-- Ultraweak continuity of a normal state $\psi$. -/
theorem IsNormalState.continuous {M : VonNeumannAlgebra H} {ψ : M →ₚ[ℂ] ℂ}
    (hψ : M.IsNormalState ψ) :
    Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H H // A.toCLM ∈ M} ↦
      ψ ⟨x.1.toCLM, x.2⟩ := hψ.2

/-- If $\psi$ is a normal state on $M$ and $z_i \to w$ ultraweakly along a filter $l$, then
$\psi(z_i) \to \psi(w)$ along $l$. -/
theorem IsNormalState.tendsto_of_ultraweak {M : VonNeumannAlgebra H} {ψ : M →ₚ[ℂ] ℂ}
    (hψ : M.IsNormalState ψ) {ι : Type*} {l : Filter ι} {z : ι → M} {w : M}
    (hz : Tendsto (fun i ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (z i : H →L[ℂ] H)) l
      (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (w : H →L[ℂ] H)))) :
    Tendsto (fun i ↦ ψ (z i)) l (𝓝 (ψ w)) := by
  have hsub : Tendsto
      (fun i ↦ (⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (z i : H →L[ℂ] H), (z i).2⟩ :
        {A : TauCeti.ContinuousLinearMapUltraweak ℂ H H // A.toCLM ∈ M})) l
      (𝓝 ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (w : H →L[ℂ] H), w.2⟩) :=
    tendsto_subtype_rng.mpr hz
  exact (hψ.continuous.tendsto _).comp hsub

/-- Pulling back a normal state along an ultraweakly continuous unital positive linear map between
concrete von Neumann algebras produces a normal state. -/
theorem IsNormalState.comp_positiveLinearMap {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H}
    {N : VonNeumannAlgebra K} {ψ : N →ₚ[ℂ] ℂ} (hψ : N.IsNormalState ψ)
    (Φ : M →ₚ[ℂ] N) (hΦ1 : Φ 1 = 1) (hΦ : IsUltraweakContinuous Φ) :
    M.IsNormalState (ψ.comp Φ) := by
  refine ⟨?_, ?_⟩
  · change ψ (Φ 1) = 1
    rw [hΦ1, hψ.map_one]
  · rw [isUltraweakContinuous_iff] at hΦ
    exact hψ.continuous.comp (hΦ.subtype_mk fun x ↦ (Φ ⟨x.1.toCLM, x.2⟩).2)

/-- The vector positive linear functional $\omega_\xi(x) = \langle \xi, x \xi \rangle$ on a
concrete von Neumann algebra $M \subseteq \mathcal{B}(H)$ associated with $\xi \in H$. -/
noncomputable def vectorPositiveLinearMap (M : VonNeumannAlgebra H) (ξ : H) : M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ
      map_add' := fun x y ↦ by
        change ⟪ξ, (x.1 + y.1) ξ⟫_ℂ = _
        rw [add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        change ⟪ξ, (c • x.1) ξ⟫_ℂ = c * _
        rw [smul_apply, inner_smul_right] }
    fun _ hx ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr hx)).inner_nonneg_right ξ

/-- Definitional unfolding of `VonNeumannAlgebra.vectorPositiveLinearMap`. -/
theorem vectorPositiveLinearMap_def (M : VonNeumannAlgebra H) (ξ : H) :
    (M.vectorPositiveLinearMap ξ : M → ℂ) = fun x : M ↦ ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ := by rfl

@[simp, grind =]
theorem vectorPositiveLinearMap_apply (M : VonNeumannAlgebra H) (ξ : H) (x : M) :
    M.vectorPositiveLinearMap ξ x = ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ := by rfl

/-- On $x^* x$, the vector functional evaluates to $\|x \xi\|^2$. -/
theorem vectorPositiveLinearMap_star_mul_self (M : VonNeumannAlgebra H) (ξ : H) (x : M) :
    M.vectorPositiveLinearMap ξ (star x * x) = (‖(x : H →L[ℂ] H) ξ‖ : ℂ) ^ 2 := by
  rw [vectorPositiveLinearMap_apply]
  change ⟪ξ, (star x.1 * x.1) ξ⟫_ℂ = _
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

/-- A vector functional $\omega_\xi$ on $M$ is faithful if and only if $\xi$ is a separating vector
for $M$. -/
theorem isFaithful_vectorPositiveLinearMap_iff {M : VonNeumannAlgebra H} {ξ : H} :
    (M.vectorPositiveLinearMap ξ).IsFaithful ↔ M.IsSeparatingVector ξ := by
  rw [PositiveLinearMap.isFaithful_iff, isSeparatingVector_iff]
  constructor
  · intro h T hTM hTξ
    have hx : (⟨T, hTM⟩ : M) = 0 := by
      apply h ⟨T, hTM⟩
      rw [vectorPositiveLinearMap_star_mul_self]
      simp [hTξ]
    exact congrArg Subtype.val hx
  · intro h x hx
    rw [vectorPositiveLinearMap_star_mul_self, pow_eq_zero_iff two_ne_zero,
      Complex.ofReal_eq_zero, norm_eq_zero] at hx
    exact Subtype.ext (h x.2 hx)

private lemma continuous_vectorFunctional_ultraweak (ξ : H) :
    Continuous fun A : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦ ⟪ξ, A.toCLM ξ⟫_ℂ :=
  ContinuousLinearMapWOT.continuous_inner_apply
    TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT ξ ξ

/-- For every unit vector $\xi \in H$ ($\|\xi\| = 1$), the vector functional $\omega_\xi$ is a
normal state on $M$. -/
theorem isNormalState_vectorPositiveLinearMap {M : VonNeumannAlgebra H} {ξ : H}
    (hξ : ‖ξ‖ = 1) :
    M.IsNormalState (M.vectorPositiveLinearMap ξ) := by
  refine ⟨?_, ?_⟩
  · rw [vectorPositiveLinearMap_apply]
    change ⟪ξ, (1 : H →L[ℂ] H) ξ⟫_ℂ = 1
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]
    simp
  · exact (continuous_vectorFunctional_ultraweak ξ).comp continuous_subtype_val

/-- Every concrete von Neumann algebra on a nontrivial Hilbert space admits a normal state. -/
theorem exists_isNormalState [Nontrivial H] (M : VonNeumannAlgebra H) :
    ∃ ψ : M →ₚ[ℂ] ℂ, M.IsNormalState ψ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨M.vectorPositiveLinearMap ((‖v‖ : ℂ)⁻¹ • v),
    isNormalState_vectorPositiveLinearMap ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hnorm]

private lemma continuous_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The uniform average `PositiveLinearMap.finsetAvg F` of a nonempty finite set $F$ of normal
states on $M$ is again a normal state on $M$. -/
theorem isNormalState_finsetAvg {M : VonNeumannAlgebra H} {F : Finset (M →ₚ[ℂ] ℂ)}
    (hF : F.Nonempty) (hnorm : ∀ φ ∈ F, M.IsNormalState φ) :
    M.IsNormalState (PositiveLinearMap.finsetAvg F) := by
  refine ⟨?_, ?_⟩
  · rw [PositiveLinearMap.finsetAvg_apply]
    have hsum : ∑ φ ∈ F, φ 1 = (F.card : ℂ) := by
      calc ∑ φ ∈ F, φ 1 = ∑ _φ ∈ F, (1 : ℂ) :=
            Finset.sum_congr rfl fun φ hφ ↦ (hnorm φ hφ).map_one
        _ = (F.card : ℂ) := by simp
    have hcard : (F.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_pos.ne'
    rw [hsum, inv_mul_cancel₀ hcard]
  · simp_rw [PositiveLinearMap.finsetAvg_apply]
    exact continuous_const.mul (continuous_sum_finset F fun φ hφ ↦ (hnorm φ hφ).continuous)

/-- A family $W$ of positive linear functionals on $M$ is a **separating family of normal states**
if every $\psi \in W$ is a normal state on $M$ and $\psi(x^* x) = 0$ for all $\psi \in W$ implies
$x = 0$. -/
def IsSeparatingNormalStates (M : VonNeumannAlgebra H) (W : Set (M →ₚ[ℂ] ℂ)) : Prop :=
  (∀ ψ ∈ W, M.IsNormalState ψ) ∧ ∀ x : M, (∀ ψ ∈ W, ψ (star x * x) = 0) → x = 0

/-- Definitional unfolding of `VonNeumannAlgebra.IsSeparatingNormalStates`. -/
theorem isSeparatingNormalStates_def (M : VonNeumannAlgebra H) (W : Set (M →ₚ[ℂ] ℂ)) :
    M.IsSeparatingNormalStates W =
      ((∀ ψ ∈ W, M.IsNormalState ψ) ∧ ∀ x : M, (∀ ψ ∈ W, ψ (star x * x) = 0) → x = 0) := by
  rfl

/-- Characterization of `VonNeumannAlgebra.IsSeparatingNormalStates`. -/
theorem isSeparatingNormalStates_iff {M : VonNeumannAlgebra H} {W : Set (M →ₚ[ℂ] ℂ)} :
    M.IsSeparatingNormalStates W ↔
      (∀ ψ ∈ W, M.IsNormalState ψ) ∧ ∀ x : M, (∀ ψ ∈ W, ψ (star x * x) = 0) → x = 0 := Iff.rfl

/-- Every member of a separating family of normal states is a normal state. -/
theorem IsSeparatingNormalStates.isNormalState {M : VonNeumannAlgebra H}
    {W : Set (M →ₚ[ℂ] ℂ)} (hW : M.IsSeparatingNormalStates W) {ψ : M →ₚ[ℂ] ℂ}
    (hψ : ψ ∈ W) : M.IsNormalState ψ :=
  hW.1 ψ hψ

/-- Separation property of `IsSeparatingNormalStates`. -/
theorem IsSeparatingNormalStates.eq_zero_of_forall_map_star_mul_self
    {M : VonNeumannAlgebra H} {W : Set (M →ₚ[ℂ] ℂ)} (hW : M.IsSeparatingNormalStates W)
    {x : M} (hx : ∀ ψ ∈ W, ψ (star x * x) = 0) : x = 0 :=
  hW.2 x hx

/-- Enlarging a separating family of normal states within the set of normal states preserves
separation. -/
theorem IsSeparatingNormalStates.mono {M : VonNeumannAlgebra H}
    {W₁ W₂ : Set (M →ₚ[ℂ] ℂ)} (hW₁ : M.IsSeparatingNormalStates W₁) (hsub : W₁ ⊆ W₂)
    (hW₂ : ∀ ψ ∈ W₂, M.IsNormalState ψ) :
    M.IsSeparatingNormalStates W₂ :=
  ⟨hW₂, fun x hx ↦ hW₁.2 x fun ψ hψ ↦ hx ψ (hsub hψ)⟩

/-- On every concrete von Neumann algebra $M \subseteq \mathcal{B}(H)$, the set of all normal states
on $M$ is separating. -/
theorem isSeparatingNormalStates_setOf_isNormalState (M : VonNeumannAlgebra H) :
    M.IsSeparatingNormalStates {ψ : M →ₚ[ℂ] ℂ | M.IsNormalState ψ} := by
  refine ⟨fun _ hψ ↦ hψ, fun x hx ↦ ?_⟩
  ext v
  by_contra hv
  have hv0 : v ≠ 0 := fun h0 ↦ hv (by simp [h0])
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let ξ : H := (‖v‖ : ℂ)⁻¹ • v
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hnorm]
  have h0 := hx (M.vectorPositiveLinearMap ξ) (isNormalState_vectorPositiveLinearMap hξ)
  rw [vectorPositiveLinearMap_star_mul_self, pow_eq_zero_iff two_ne_zero,
    Complex.ofReal_eq_zero, norm_eq_zero] at h0
  have hxv : (x : H →L[ℂ] H) v = 0 := by
    calc (x : H →L[ℂ] H) v = (‖v‖ : ℂ) • (x : H →L[ℂ] H) ξ := by
          rw [map_smul, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm), one_smul]
      _ = 0 := by rw [h0, smul_zero]
  exact hv hxv

/-- A singleton $\{\psi\}$ consisting of a faithful normal state $\psi$ is a separating family of
normal states on $M$. -/
theorem isSeparatingNormalStates_singleton_of_isFaithful {M : VonNeumannAlgebra H}
    {ψ : M →ₚ[ℂ] ℂ} (hnorm : M.IsNormalState ψ) (hfaith : ψ.IsFaithful) :
    M.IsSeparatingNormalStates {ψ} :=
  ⟨by rintro _ rfl; exact hnorm, fun x hx ↦ hfaith x (hx ψ rfl)⟩

/-- If $W$ is a separating family of normal states on $M$, $S \subseteq M$ is operator-norm bounded,
$z_i \in S$ for all $i$, and $\|x - z_i\|_{2,\psi} \to 0$ along $l$ for every $\psi \in W$, then
$z_i \to x$ in the ultraweak operator topology along $l$. -/
theorem tendsto_ultraweak_of_tendsto_l2Seminorm_zero {M : VonNeumannAlgebra H}
    {W : Set (M →ₚ[ℂ] ℂ)} (hW : M.IsSeparatingNormalStates W) {S : Set M}
    (hS : Bornology.IsBounded S) {x : M} {ι : Type*} {l : Filter ι} {z : ι → M}
    (hz : ∀ i, z i ∈ S)
    (hl2 : ∀ ψ ∈ W, Tendsto (fun i ↦ ψ.l2Seminorm (x - z i)) l (𝓝 0)) :
    Tendsto (fun i ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (z i : H →L[ℂ] H)) l
      (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H))) := by
  set f : M → TauCeti.ContinuousLinearMapUltraweak ℂ H H :=
    fun y ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨V, hV, hVmem⟩ := hnot
  let l' : Filter ι := l ⊓ 𝓟 {i | f (z i) ∉ V}
  have hl' : l'.NeBot := Filter.inf_principal_neBot_iff.mpr fun A hAl ↦ by
    by_contra hemp
    refine hVmem (Filter.mem_of_superset hAl fun i hi ↦ ?_)
    by_contra hni
    exact hemp ⟨i, hi, hni⟩
  obtain ⟨w, U, hUne, hUle, _, hUw⟩ :=
    exists_ultrafilter_tendsto_ultraweak_of_isBounded (l := l') hz hS
  have hUl : U ≤ l := hUle.trans inf_le_left
  have hw_eq : w = x := by
    suffices hsub0 : w - x = 0 from sub_eq_zero.mp hsub0
    refine hW.eq_zero_of_forall_map_star_mul_self fun ψ hψ ↦ ?_
    have hψnorm : M.IsNormalState ψ := hW.isNormalState hψ
    have hmul_uw : IsUltraweakContinuous (fun y : M ↦ star (w - x) * (w - y)) :=
      IsUltraweakContinuous.const_mul (star (w - x))
        ((IsUltraweakContinuous.sub (f := fun _ : M ↦ w) (g := id)
          (by rw [isUltraweakContinuous_iff]; exact continuous_const)
          (isUltraweakContinuous_id M)))
    have hlim1 : Tendsto (fun i ↦ ψ (star (w - x) * (w - z i))) U (𝓝 0) := by
      have h0 : ψ (star (w - x) * (w - w)) = 0 := by simp
      rw [← h0]
      exact hψnorm.tendsto_of_ultraweak (hmul_uw.tendsto hUw)
    have hlim2 : Tendsto (fun i ↦ ψ (star (w - x) * (z i - x))) U (𝓝 0) := by
      refine squeeze_zero_norm
        (fun i ↦ ψ.norm_map_star_mul_le_l2Seminorm (w - x) (z i - x)) ?_
      have hl2U : Tendsto (fun i ↦ ψ.l2Seminorm (z i - x)) U (𝓝 0) := by
        simp_rw [PositiveLinearMap.l2Seminorm_sub_comm ψ (z _) x]
        exact (hl2 ψ hψ).mono_left hUl
      simpa [mul_zero] using tendsto_const_nhds.mul hl2U
    have hsum : Tendsto (fun _ : ι ↦ ψ (star (w - x) * (w - x))) U (𝓝 0) := by
      have h12 := hlim1.add hlim2
      rw [add_zero] at h12
      refine h12.congr fun i ↦ ?_
      rw [← map_add, ← mul_add, sub_add_sub_cancel]
    exact tendsto_nhds_unique (l := U) tendsto_const_nhds hsum
  subst hw_eq
  have hVU : {i | f (z i) ∈ V} ∈ U := hUw hV
  have hVcU : {i | f (z i) ∉ V} ∈ U :=
    hUle (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  obtain ⟨i, hi1, hi2⟩ := U.nonempty_of_mem (Filter.inter_mem hVU hVcU)
  exact hi2 hi1

/-- **State $L^2$-convergence criterion for ultraweak closure**: if $W$ is a separating family of
normal states on $M$, $S \subseteq M$ is operator-norm bounded, and a net $(z_i)$ in $S$ along a
nontrivial filter $l$ satisfies $\|x - z_i\|_{2,\psi} \to 0$ for every $\psi \in W$, then
`x ∈ M.ultraweakClosure S`. -/
theorem mem_ultraweakClosure_of_tendsto_l2Seminorm_zero {M : VonNeumannAlgebra H}
    {W : Set (M →ₚ[ℂ] ℂ)} (hW : M.IsSeparatingNormalStates W) {S : Set M}
    (hS : Bornology.IsBounded S) {x : M} {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → M}
    (hz : ∀ i, z i ∈ S)
    (hl2 : ∀ ψ ∈ W, Tendsto (fun i ↦ ψ.l2Seminorm (x - z i)) l (𝓝 0)) :
    x ∈ M.ultraweakClosure S :=
  mem_closure_of_tendsto
    (tendsto_ultraweak_of_tendsto_l2Seminorm_zero hW hS hz hl2)
    (Filter.Eventually.of_forall fun i ↦ ⟨z i, hz i, rfl⟩)

/-! ### $\sigma$-Finite (Countably Decomposable) von Neumann Algebras -/

/-- A concrete von Neumann algebra $M \subseteq \mathcal{B}(H)$ is **$\sigma$-finite** (or
*countably decomposable*) if every family of pairwise orthogonal nonzero projections in $M$ is
countable. -/
def IsSigmaFinite (M : VonNeumannAlgebra H) : Prop :=
  ∀ S : Set M, (∀ p ∈ S, IsStarProjection p ∧ p ≠ 0) →
    S.Pairwise (fun p q ↦ p * q = 0) → S.Countable

/-- Definitional unfolding of `VonNeumannAlgebra.IsSigmaFinite`. -/
theorem isSigmaFinite_def (M : VonNeumannAlgebra H) :
    M.IsSigmaFinite =
      ∀ S : Set M, (∀ p ∈ S, IsStarProjection p ∧ p ≠ 0) →
        S.Pairwise (fun p q ↦ p * q = 0) → S.Countable := by rfl

/-- Characterization of `VonNeumannAlgebra.IsSigmaFinite`. -/
theorem isSigmaFinite_iff {M : VonNeumannAlgebra H} :
    M.IsSigmaFinite ↔
      ∀ S : Set M, (∀ p ∈ S, IsStarProjection p ∧ p ≠ 0) →
        S.Pairwise (fun p q ↦ p * q = 0) → S.Countable := Iff.rfl

private lemma isStarProjection_finset_sum {M : VonNeumannAlgebra H} {S : Set M}
    (hproj : ∀ p ∈ S, IsStarProjection p) (horth : S.Pairwise (fun p q ↦ p * q = 0))
    {F : Finset M} (hFS : (F : Set M) ⊆ S) :
    IsStarProjection (∑ p ∈ F, p) := by
  classical
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single p]
    · exact (hproj p (hFS hp)).isIdempotentElem
    · intro q hq hqp
      exact horth (hFS hp) (hFS hq) hqp.symm
    · intro hp'
      exact absurd hp hp'
  · rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun p hp ↦ (hproj p (hFS hp)).isSelfAdjoint

private lemma le_one_of_isStarProjection {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) : p ≤ 1 := by
  have h1p : IsStarProjection (1 - p) := hp.one_sub
  have hnonneg : 0 ≤ (1 - p : M) := by
    have hsq : star (1 - p) * (1 - p) = 1 - p := by
      rw [h1p.isSelfAdjoint.star_eq, h1p.isIdempotentElem.eq]
    rw [← hsq]
    exact star_mul_self_nonneg (1 - p)
  exact sub_nonneg.mp hnonneg

/-- Any concrete von Neumann algebra admitting a faithful positive linear functional is
$\sigma$-finite. -/
theorem IsSigmaFinite.of_isFaithful {M : VonNeumannAlgebra H} {ψ : M →ₚ[ℂ] ℂ}
    (hfaith : ψ.IsFaithful) : M.IsSigmaFinite := by
  classical
  intro S hS horth
  have hproj : ∀ p ∈ S, IsStarProjection p := fun p hp ↦ (hS p hp).1
  have hpos_re : ∀ p ∈ S, 0 < (ψ p).re := fun p hp ↦ by
    obtain ⟨hpp, hp0⟩ := hS p hp
    have hsp : star p * p = p := by
      rw [hpp.isSelfAdjoint.star_eq, hpp.isIdempotentElem.eq]
    have hnonneg : 0 ≤ ψ p := by
      rw [← hsp]
      exact ψ.map_nonneg (star_mul_self_nonneg p)
    rw [Complex.nonneg_iff] at hnonneg
    refine lt_of_le_of_ne hnonneg.1 fun hre0 ↦ hp0 (hfaith p ?_)
    rw [hsp]
    exact Complex.ext (by simpa using hre0.symm) (by simpa using hnonneg.2.symm)
  let level : ℕ → Set M := fun n ↦ {p ∈ S | ((n : ℝ) + 1)⁻¹ ≤ (ψ p).re}
  have hfin : ∀ n : ℕ, (level n).Finite := fun n ↦ by
    by_contra hinf
    let K : ℕ := Nat.floor ((ψ 1).re * ((n : ℝ) + 1)) + 1
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf K
    have hFS : (F : Set M) ⊆ S := fun p hp ↦ (hFsub hp).1
    have hsum_proj : IsStarProjection (∑ p ∈ F, p) :=
      isStarProjection_finset_sum hproj horth hFS
    have hsum_le : (∑ p ∈ F, (ψ p).re) ≤ (ψ 1).re := by
      have hle_c : ψ (∑ p ∈ F, p) ≤ ψ 1 :=
        OrderHomClass.mono ψ (le_one_of_isStarProjection hsum_proj)
      have hre_le : (ψ (∑ p ∈ F, p)).re ≤ (ψ 1).re := by
        rw [← sub_nonneg] at hle_c ⊢
        simpa using (Complex.nonneg_iff.mp hle_c).1
      rwa [map_sum, Complex.re_sum] at hre_le
    have hlow : (F.card : ℝ) * ((n : ℝ) + 1)⁻¹ ≤ ∑ p ∈ F, (ψ p).re := by
      calc (F.card : ℝ) * ((n : ℝ) + 1)⁻¹
          = ∑ _p ∈ F, ((n : ℝ) + 1)⁻¹ := by simp [mul_comm]
        _ ≤ ∑ p ∈ F, (ψ p).re := Finset.sum_le_sum fun p hp ↦ (hFsub hp).2
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have hcard_le : (K : ℝ) ≤ (ψ 1).re * ((n : ℝ) + 1) := by
      calc (K : ℝ) = (F.card : ℝ) * ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) := by
            rw [← hFcard, inv_mul_cancel_right₀ hn_pos.ne']
        _ ≤ (ψ 1).re * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (hlow.trans hsum_le) hn_pos.le
    have hgt : (ψ 1).re * ((n : ℝ) + 1) < (K : ℝ) := by
      dsimp [K]
      push_cast
      exact Nat.lt_floor_add_one _
    linarith
  have hcover : S ⊆ ⋃ n : ℕ, level n := fun p hp ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos_re p hp)
    refine Set.mem_iUnion.mpr ⟨n, hp, ?_⟩
    simpa [one_div] using hn.le
  exact (Set.countable_iUnion fun n ↦ (hfin n).countable).mono hcover

/-- Every concrete von Neumann algebra admitting a faithful normal state is $\sigma$-finite. -/
theorem IsSigmaFinite.of_exists_faithful_isNormalState {M : VonNeumannAlgebra H}
    (h : ∃ ψ : M →ₚ[ℂ] ℂ, M.IsNormalState ψ ∧ ψ.IsFaithful) : M.IsSigmaFinite := by
  obtain ⟨ψ, _, hfaith⟩ := h
  exact IsSigmaFinite.of_isFaithful hfaith

end NormalStates

/-! ### Part 4: Examples and Non-Examples on `diagVonNeumannAlgebra` -/

section DiagExamples

private noncomputable def diagOnesUnitVec : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 ![(1 : ℂ), 1]

private lemma norm_diagOnesUnitVec : ‖diagOnesUnitVec‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![(1 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hnorm : ‖(WithLp.toLp 2 ![(1 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ = Real.sqrt 2 := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [diagOnesUnitVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg 2), hnorm]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- The faithful normal state $\omega_{(1/\sqrt{2}, 1/\sqrt{2})}$ on `diagVonNeumannAlgebra`. -/
noncomputable def diagFullNormalState : diagVonNeumannAlgebra →ₚ[ℂ] ℂ :=
  diagVonNeumannAlgebra.vectorPositiveLinearMap diagOnesUnitVec

/-- `diagFullNormalState` is a faithful normal state on `diagVonNeumannAlgebra`, its singleton is a
separating family of normal states, and `diagVonNeumannAlgebra` is nontrivial and
$\sigma$-finite. -/
theorem isNormalState_and_isFaithful_diagFullNormalState :
    Nontrivial diagVonNeumannAlgebra ∧
      diagVonNeumannAlgebra.IsNormalState diagFullNormalState ∧
      diagFullNormalState.IsFaithful ∧
      diagVonNeumannAlgebra.IsSeparatingNormalStates {diagFullNormalState} ∧
      diagVonNeumannAlgebra.IsSigmaFinite := by
  have hnt : Nontrivial diagVonNeumannAlgebra := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single 0 1) 0) (congrArg Subtype.val h10)
    simp at hv
  have hnorm : diagVonNeumannAlgebra.IsNormalState diagFullNormalState :=
    isNormalState_vectorPositiveLinearMap norm_diagOnesUnitVec
  have hfaith : diagFullNormalState.IsFaithful := by
    rw [diagFullNormalState, isFaithful_vectorPositiveLinearMap_iff, isSeparatingVector_iff]
    intro T hTM hT0
    have hc : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hones : T (WithLp.toLp 2 ![(1 : ℂ), 1]) = 0 := by
      rw [diagOnesUnitVec, map_smul, smul_eq_zero] at hT0
      exact hT0.resolve_left hc
    exact isCyclicVector_and_isSeparatingVector_diagVonNeumannAlgebra_ones.2 hTM hones
  exact ⟨hnt, hnorm, hfaith, isSeparatingNormalStates_singleton_of_isFaithful hnorm hfaith,
    IsSigmaFinite.of_exists_faithful_isNormalState ⟨diagFullNormalState, hnorm, hfaith⟩⟩

/-- The coordinate vector state $\omega_{e_0}$ on `diagVonNeumannAlgebra` is a normal state
that is neither faithful nor a singleton separating family. -/
theorem isNormalState_and_not_isFaithful_diagCoordZero :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let ψ₀ := diagVonNeumannAlgebra.vectorPositiveLinearMap e₀
    diagVonNeumannAlgebra.IsNormalState ψ₀ ∧ ¬ ψ₀.IsFaithful ∧
      ¬ diagVonNeumannAlgebra.IsSeparatingNormalStates {ψ₀} := by
  intro e₀ ψ₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm : diagVonNeumannAlgebra.IsNormalState ψ₀ :=
    isNormalState_vectorPositiveLinearMap he₀
  have hnfaith : ¬ ψ₀.IsFaithful := by
    rw [isFaithful_vectorPositiveLinearMap_iff]
    exact not_isCyclicVector_and_not_isSeparatingVector_diagVonNeumannAlgebra_single.2
  refine ⟨hnorm, hnfaith, fun hsep ↦ hnfaith fun x hx ↦ ?_⟩
  exact hsep.eq_zero_of_forall_map_star_mul_self fun _ hmem ↦ hmem ▸ hx

/-- Separation without individual faithfulness: the two coordinate vector states $\omega_{e_0}$ and
$\omega_{e_1}$ on `diagVonNeumannAlgebra` are individually non-faithful normal states whose pair
$\{\omega_{e_0}, \omega_{e_1}\}$ forms a separating family of normal states. -/
theorem isSeparatingNormalStates_diagCoordPair :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let ψ₀ := diagVonNeumannAlgebra.vectorPositiveLinearMap e₀
    let ψ₁ := diagVonNeumannAlgebra.vectorPositiveLinearMap e₁
    ¬ ψ₀.IsFaithful ∧ ¬ ψ₁.IsFaithful ∧
      diagVonNeumannAlgebra.IsSeparatingNormalStates {ψ₀, ψ₁} := by
  intro e₀ e₁ ψ₀ ψ₁
  have hn₀ : ¬ ψ₀.IsFaithful := isNormalState_and_not_isFaithful_diagCoordZero.2.1
  have hn₁ : ¬ ψ₁.IsFaithful := by
    intro hfaith
    let p₀ : diagVonNeumannAlgebra := ⟨diagTwoStarAlgHom ![1, 0], by
      rw [mem_diagVonNeumannAlgebra_iff]
      exact ⟨![1, 0], diagTwoStarAlgHom_apply ![1, 0]⟩⟩
    have hp₀_zero : p₀ = 0 := by
      apply hfaith p₀
      rw [vectorPositiveLinearMap_star_mul_self]
      have happ : p₀.1 e₁ = 0 := by
        ext i
        rw [diagTwoStarAlgHom_apply]
        fin_cases i <;> simp [e₁]
      simp [happ]
    have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T e₀ 0) (congrArg Subtype.val hp₀_zero)
    rw [diagTwoStarAlgHom_apply] at hv
    simp [e₀] at hv
  have hnorm₀ : diagVonNeumannAlgebra.IsNormalState ψ₀ :=
    isNormalState_vectorPositiveLinearMap (by simp [e₀])
  have hnorm₁ : diagVonNeumannAlgebra.IsNormalState ψ₁ :=
    isNormalState_vectorPositiveLinearMap (by simp [e₁])
  refine ⟨hn₀, hn₁, ?_⟩
  refine ⟨?_, fun x hx ↦ ?_⟩
  · intro ψ hψ
    rcases hψ with rfl | rfl
    · exact hnorm₀
    · exact hnorm₁
  · have hx₀ : x.1 e₀ = 0 := by
      have h0 := hx ψ₀ (Set.mem_insert _ _)
      rwa [vectorPositiveLinearMap_star_mul_self, pow_eq_zero_iff two_ne_zero,
        Complex.ofReal_eq_zero, norm_eq_zero] at h0
    have hx₁ : x.1 e₁ = 0 := by
      have h1 := hx ψ₁ (Set.mem_insert_of_mem _ rfl)
      rwa [vectorPositiveLinearMap_star_mul_self, pow_eq_zero_iff two_ne_zero,
        Complex.ofReal_eq_zero, norm_eq_zero] at h1
    obtain ⟨d, hd⟩ := mem_diagVonNeumannAlgebra_iff.mp x.2
    have hd0 : d 0 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hx₀
      simpa [hd e₀ 0, e₀] using h
    have hd1 : d 1 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hx₁
      simpa [hd e₁ 1, e₁] using h
    ext v i
    rw [hd v i]
    fin_cases i <;> simp [hd0, hd1]

end DiagExamples

end VonNeumannAlgebra
