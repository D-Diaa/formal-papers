module

public import PaperLib.Analysis.LocallyConvex.GateauxFrechetHolomorphy
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import PaperLib.Analysis.LocallyConvex.Reflexive
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Symmetric Tensor $R$-Seminorms and Dual Polynomial Evaluation on Locally Convex Spaces

This module develops the topological-algebraic spine underlying $R$-topologies on tensor and
symmetric algebras over locally convex spaces and their canonical realization as bounded Fréchet
holomorphic functions on the strong dual:

* Factorial $R$-weights `LocallyConvex.rWeight R c n = c ^ n * (n! : ℝ) ^ R`, their positivity,
  monotonicity in the growth parameter $R$ (`T ≤ R`) and scale $c$, exact multiplicativity at
  $R = 0$, and weighted finite graded seminorm sums `LocallyConvex.gradedRSeminormVal`.
* Iterated projective tensor powers `LocallyConvex.IteratedTensorPower` and their projective power
  seminorms `Seminorm.iteratedProjectivePower`, proving the factorizing-tensor identity
  `Seminorm.iteratedProjectivePower_pureTensor`: $p^n(v_1 \otimes \dots \otimes v_n) =
  \prod_{i=1}^n p(v_i)$, as well as iterated injective tensor power comparison
  $p_\varepsilon^n \le p_\pi^n$.
* Canonical dual polynomial evaluation `LocallyConvex.dualEvalAlgHom`
  ($\iota : \mathrm{Sym}^\bullet(V) \to (V'_\beta \to \mathbb{C})$), point-evaluation characters
  `LocallyConvex.dualEvalChar` ($\delta_\varphi$), injectivity of the linear embedding on Hausdorff
  locally convex spaces, and `LocallyConvex.isBoundedLCFrechetHolomorphicOn_dualEvalAlgHom` showing
  $\iota(x) \in \mathcal{H}_\beta(V'_\beta, \mathbb{C})$ for all $x \in \mathrm{Sym}^\bullet(V)$.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u

namespace LocallyConvex

/-! ### 1. Factorial $R$-weights and graded $R$-seminorms -/

/-- Factorial growth weight $w_{R, c}(n) = c^n \cdot (n!)^R$ governing the $R$-topology on graded
tensor and symmetric algebras. -/
def rWeight (R c : ℝ) (n : ℕ) : ℝ :=
  c ^ n * (n.factorial : ℝ) ^ R

theorem rWeight_def (R c : ℝ) (n : ℕ) :
    rWeight R c n = c ^ n * (n.factorial : ℝ) ^ R := by
  rfl

@[simp]
theorem rWeight_zero_deg (R c : ℝ) :
    rWeight R c 0 = 1 := by
  simp [rWeight]

@[simp]
theorem rWeight_zero_param (c : ℝ) (n : ℕ) :
    rWeight 0 c n = c ^ n := by
  simp [rWeight]

theorem rWeight_one_param (c : ℝ) (n : ℕ) :
    rWeight 1 c n = c ^ n * (n.factorial : ℝ) := by
  simp [rWeight]

theorem rWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (R : ℝ) (n : ℕ) :
    0 ≤ rWeight R c n :=
  mul_nonneg (pow_nonneg hc n) (Real.rpow_nonneg (Nat.cast_nonneg _) R)

/-- Monotonicity of $R$-weights in the factorial exponent: for $c \ge 0$ and $T \le R$,
$w_{T, c}(n) \le w_{R, c}(n)$ because $n! \ge 1$ for every $n \in \mathbb{N}$. -/
theorem rWeight_mono_param {T R c : ℝ} (hc : 0 ≤ c) (hTR : T ≤ R) (n : ℕ) :
    rWeight T c n ≤ rWeight R c n := by
  have hfact_one : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hfact_one hTR) (pow_nonneg hc n)

/-- Monotonicity of $R$-weights in the geometric scale $c$: for $0 \le c_1 \le c_2$,
$w_{R, c_1}(n) \le w_{R, c_2}(n)$. -/
theorem rWeight_mono_scale {R c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) (n : ℕ) :
    rWeight R c₁ n ≤ rWeight R c₂ n :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₁ hc n) (Real.rpow_nonneg (Nat.cast_nonneg _) R)

/-- Exact multiplicativity of the $0$-weight: $w_{0, c}(m + n) = w_{0, c}(m) \cdot w_{0, c}(n)$. -/
theorem rWeight_zero_add (c : ℝ) (m n : ℕ) :
    rWeight 0 c (m + n) = rWeight 0 c m * rWeight 0 c n := by
  simp [rWeight, pow_add]

/-- Weighted $R$-sum $\sum_{n=0}^d c^n (n!)^R a_n$ of a graded sequence up to degree $d$. -/
def gradedRSeminormVal (R c : ℝ) (d : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (d + 1), rWeight R c n * a n

theorem gradedRSeminormVal_def (R c : ℝ) (d : ℕ) (a : ℕ → ℝ) :
    gradedRSeminormVal R c d a = ∑ n ∈ Finset.range (d + 1), rWeight R c n * a n := by
  rfl

theorem gradedRSeminormVal_nonneg {c : ℝ} (hc : 0 ≤ c) (R : ℝ) (d : ℕ)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    0 ≤ gradedRSeminormVal R c d a :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (rWeight_nonneg hc R n) (ha n)

/-- Continuous-inclusion inequality for $R$-seminorms: if $T \le R$, $c \ge 0$, and $a_n \ge 0$,
then `gradedRSeminormVal T c d a ≤ gradedRSeminormVal R c d a`. -/
theorem gradedRSeminormVal_mono_param {T R c : ℝ} (hc : 0 ≤ c) (hTR : T ≤ R) (d : ℕ)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    gradedRSeminormVal T c d a ≤ gradedRSeminormVal R c d a := by
  refine Finset.sum_le_sum fun n _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (rWeight_mono_param hc hTR n) (ha n)

/-! ### 2. Iterated projective and injective tensor power seminorms -/

/-- Bundled carrier and module structure for the $n$-fold algebraic tensor power $V^{\otimes n}$. -/
def iteratedTensorPowerCarrier (𝕜 V : Type u) [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V] :
    ℕ → Σ (W : Type u) (inst : AddCommGroup W), @Module 𝕜 W _ inst.toAddCommMonoid
  | 0 => ⟨𝕜, inferInstance, inferInstance⟩
  | n + 1 =>
    let prev := iteratedTensorPowerCarrier 𝕜 V n
    let _ : AddCommGroup prev.1 := prev.2.1
    let _ : Module 𝕜 prev.1 := prev.2.2
    ⟨V ⊗[𝕜] prev.1, inferInstance, inferInstance⟩

/-- Recursive $n$-fold algebraic tensor power $V^{\otimes n}$ over $\mathbb{K}$ with
$V^{\otimes 0} = \mathbb{K}$ and $V^{\otimes (n+1)} = V \otimes_{\mathbb{K}} V^{\otimes n}$. -/
abbrev IteratedTensorPower (𝕜 V : Type u) [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (n : ℕ) : Type u :=
  (iteratedTensorPowerCarrier 𝕜 V n).1

instance instAddCommGroupIteratedTensorPower (𝕜 V : Type u) [CommRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (n : ℕ) : AddCommGroup (IteratedTensorPower 𝕜 V n) :=
  (iteratedTensorPowerCarrier 𝕜 V n).2.1

instance instModuleIteratedTensorPower (𝕜 V : Type u) [CommRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (n : ℕ) : Module 𝕜 (IteratedTensorPower 𝕜 V n) :=
  (iteratedTensorPowerCarrier 𝕜 V n).2.2

/-- Factorizing pure tensor $v_0 \otimes \dots \otimes v_{n-1} \in V^{\otimes n}$. -/
def iteratedPureTensor {𝕜 V : Type u} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V] :
    ∀ {n : ℕ}, (Fin n → V) → IteratedTensorPower 𝕜 V n
  | 0, _ => (1 : 𝕜)
  | _ + 1, v => v 0 ⊗ₜ[𝕜] iteratedPureTensor (Fin.tail v)

@[simp]
theorem iteratedPureTensor_zero {𝕜 V : Type u} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (v : Fin 0 → V) :
    iteratedPureTensor (𝕜 := 𝕜) v = (1 : 𝕜) := by
  rfl

@[simp]
theorem iteratedPureTensor_succ {𝕜 V : Type u} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {n : ℕ} (v : Fin (n + 1) → V) :
    iteratedPureTensor (𝕜 := 𝕜) v = v 0 ⊗ₜ[𝕜] iteratedPureTensor (𝕜 := 𝕜) (Fin.tail v) := by
  rfl

end LocallyConvex

namespace Seminorm

section TensorPowers

variable {𝕜 V : Type u} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The $n$-th projective tensor power seminorm $p_\pi^n$ on
`LocallyConvex.IteratedTensorPower 𝕜 V n`. -/
def iteratedProjectivePower (p : Seminorm 𝕜 V) :
    ∀ n : ℕ, Seminorm 𝕜 (LocallyConvex.IteratedTensorPower 𝕜 V n)
  | 0 => normSeminorm 𝕜 𝕜
  | n + 1 => p.projectiveTensor (p.iteratedProjectivePower n)

/-- The $n$-th injective tensor power seminorm $p_\varepsilon^n$ on
`LocallyConvex.IteratedTensorPower 𝕜 V n`. -/
def iteratedInjectivePower (p : Seminorm 𝕜 V) :
    ∀ n : ℕ, Seminorm 𝕜 (LocallyConvex.IteratedTensorPower 𝕜 V n)
  | 0 => normSeminorm 𝕜 𝕜
  | n + 1 => p.injectiveTensor (p.iteratedInjectivePower n)

@[simp]
theorem iteratedProjectivePower_zero (p : Seminorm 𝕜 V) (c : 𝕜) :
    p.iteratedProjectivePower 0 c = ‖c‖ := by
  rfl

@[simp]
theorem iteratedInjectivePower_zero (p : Seminorm 𝕜 V) (c : 𝕜) :
    p.iteratedInjectivePower 0 c = ‖c‖ := by
  rfl

/-- On any factorizing pure tensor $v_0 \otimes \dots \otimes v_{n-1}$, both the projective and
injective tensor power seminorms evaluate to $\prod_{i=0}^{n-1} p(v_i)$. -/
theorem iteratedProjectivePower_pureTensor (p : Seminorm 𝕜 V) :
    ∀ {n : ℕ} (v : Fin n → V),
      p.iteratedProjectivePower n (LocallyConvex.iteratedPureTensor v) = ∏ i : Fin n, p (v i)
  | 0, _ => by
    change ‖(1 : 𝕜)‖ = ∏ _ : Fin 0, p _
    simp
  | n + 1, v => by
    change (p.projectiveTensor (p.iteratedProjectivePower n))
        (v 0 ⊗ₜ[𝕜] LocallyConvex.iteratedPureTensor (Fin.tail v)) =
      ∏ i : Fin (n + 1), p (v i)
    rw [Seminorm.projectiveTensor_tmul, iteratedProjectivePower_pureTensor p (Fin.tail v),
      Fin.prod_univ_succ]
    rfl

theorem iteratedInjectivePower_pureTensor (p : Seminorm 𝕜 V) :
    ∀ {n : ℕ} (v : Fin n → V),
      p.iteratedInjectivePower n (LocallyConvex.iteratedPureTensor v) = ∏ i : Fin n, p (v i)
  | 0, _ => by
    change ‖(1 : 𝕜)‖ = ∏ _ : Fin 0, p _
    simp
  | n + 1, v => by
    change (p.injectiveTensor (p.iteratedInjectivePower n))
        (v 0 ⊗ₜ[𝕜] LocallyConvex.iteratedPureTensor (Fin.tail v)) =
      ∏ i : Fin (n + 1), p (v i)
    rw [Seminorm.injectiveTensor_tmul, iteratedInjectivePower_pureTensor p (Fin.tail v),
      Fin.prod_univ_succ]
    rfl

/-- Dominance of projective over injective tensor power seminorms:
$p_\varepsilon^n \le p_\pi^n$ for all $n \in \mathbb{N}$. -/
theorem iteratedInjectivePower_le_iteratedProjectivePower (p : Seminorm 𝕜 V) :
    ∀ n : ℕ, p.iteratedInjectivePower n ≤ p.iteratedProjectivePower n
  | 0 => le_rfl
  | n + 1 =>
    (Seminorm.injectiveTensor_mono le_rfl
      (iteratedInjectivePower_le_iteratedProjectivePower p n)).trans
      (Seminorm.injectiveTensor_le_projectiveTensor p (p.iteratedProjectivePower n))

end TensorPowers

end Seminorm

namespace LocallyConvex

/-! ### 3. Dual polynomial evaluation $\iota : \mathrm{Sym}^\bullet(V) \to \mathcal{H}_\beta$ -/

section DualEvaluation

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Canonical $\mathbb{C}$-linear map $V \to (V' \to \mathbb{C})$ sending $v \in V$ to evaluation
$\varphi \mapsto \varphi(v)$. -/
def dualEvalLinear : V →ₗ[ℂ] (StrongDual ℂ V → ℂ) where
  toFun v φ := φ v
  map_add' u v := by
    ext φ
    exact φ.map_add u v
  map_smul' c v := by
    ext φ
    exact φ.map_smul c v

@[simp]
theorem dualEvalLinear_apply (v : V) (φ : StrongDual ℂ V) :
    dualEvalLinear V v φ = φ v := by
  rfl

/-- Canonical algebra homomorphism $\iota : \mathrm{Sym}^\bullet(V) \to (V' \to \mathbb{C})$ viewing
symmetric tensors over $V$ as polynomial functions on the topological dual $V'$. -/
def dualEvalAlgHom : SymmetricAlgebra ℂ V →ₐ[ℂ] (StrongDual ℂ V → ℂ) :=
  SymmetricAlgebra.lift (dualEvalLinear V)

theorem dualEvalAlgHom_def :
    dualEvalAlgHom V = SymmetricAlgebra.lift (dualEvalLinear V) := by
  rfl

@[simp]
theorem dualEvalAlgHom_ι (v : V) (φ : StrongDual ℂ V) :
    dualEvalAlgHom V (SymmetricAlgebra.ι ℂ V v) φ = φ v := by
  change (SymmetricAlgebra.lift (dualEvalLinear V) (SymmetricAlgebra.ι ℂ V v)) φ = φ v
  rw [SymmetricAlgebra.lift_ι_apply]
  rfl

@[simp]
theorem dualEvalAlgHom_algebraMap (z : ℂ) (φ : StrongDual ℂ V) :
    dualEvalAlgHom V (algebraMap ℂ (SymmetricAlgebra ℂ V) z) φ = z := by
  rw [AlgHom.commutes]
  rfl

variable {V}

/-- Evaluation character $\delta_\varphi : \mathrm{Sym}^\bullet(V) \to \mathbb{C}$ associated to a
continuous linear functional $\varphi \in V'$. -/
def dualEvalChar (φ : StrongDual ℂ V) : SymmetricAlgebra ℂ V →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : StrongDual ℂ V ↦ ℂ) φ).comp (dualEvalAlgHom V)

@[simp]
theorem dualEvalChar_apply (φ : StrongDual ℂ V) (x : SymmetricAlgebra ℂ V) :
    dualEvalChar φ x = dualEvalAlgHom V x φ := by
  rfl

theorem dualEvalChar_ι (φ : StrongDual ℂ V) (v : V) :
    dualEvalChar φ (SymmetricAlgebra.ι ℂ V v) = φ v :=
  dualEvalAlgHom_ι V v φ

/-- On a Hausdorff locally convex $\mathbb{C}$-space $V$, the degree-1 dual evaluation map
`dualEvalLinear V` is injective. -/
theorem dualEvalLinear_injective_of_locallyConvex
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [LocallyConvexSpace ℝ V] [T1Space V] :
    Function.Injective (dualEvalLinear V) := by
  intro u v huv
  apply StrongDual.canonicalEval_injective_of_locallyConvex (𝕜 := ℂ) (E := V)
  ext φ
  exact congr_fun huv φ

/-- **Tensors as bounded Fréchet holomorphic functions on the strong dual**: for every topological
$\mathbb{C}$-vector space $V$ with continuous scalar multiplication and every element
$x \in \mathrm{Sym}^\bullet(V)$, the dual polynomial $\iota(x) : V'_\beta \to \mathbb{C}$ is
bounded Fréchet holomorphic on all of $V'_\beta$. -/
theorem isBoundedLCFrechetHolomorphicOn_dualEvalAlgHom [ContinuousSMul ℂ V]
    (x : SymmetricAlgebra ℂ V) :
    IsBoundedLCFrechetHolomorphicOn (dualEvalAlgHom V x) (Set.univ : Set (StrongDual ℂ V)) := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap z =>
    have heq : dualEvalAlgHom V (algebraMap ℂ (SymmetricAlgebra ℂ V) z) = fun _ ↦ z := by
      ext φ
      exact dualEvalAlgHom_algebraMap V z φ
    rw [heq]
    exact isBoundedLCFrechetHolomorphicOn_const isOpen_univ z
  | ι v =>
    let evL : StrongDual ℂ V →L[ℂ] ℂ := StrongDual.canonicalEval ℂ V v
    have heq : dualEvalAlgHom V (SymmetricAlgebra.ι ℂ V v) = evL := by
      ext φ
      exact dualEvalAlgHom_ι V v φ
    rw [heq]
    exact isBoundedLCFrechetHolomorphicOn_continuousLinearMap evL isOpen_univ
  | mul a b ha hb =>
    rw [map_mul]
    exact ha.mul_complex hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add hb

end DualEvaluation

end LocallyConvex
