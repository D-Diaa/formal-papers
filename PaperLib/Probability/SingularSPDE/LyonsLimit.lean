module

public import PaperLib.Probability.RoughPath.Sewing
public import PaperLib.Probability.SingularSPDE.RoughVariation

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Probability.SingularSPDE.RoughPathComplete

/-!
# Lyons's Universal Limit Theorem for Geometric Rough Paths

Formalizes classical rough differential equations, Lyons's Universal Limit Theorem
(`lyons_universal_limit_theorem`, Lyons 1998, *Rev. Mat. Iberoam.* 14(2), Theorem 4.1.1), the
Itô–Lyons solution map and Wong–Zakai convergence corollary, explicit base cases (additive RDEs
for all $p \ge 1$, the `RoughPath.youngIntegral` bridge via
`PaperLib.Probability.RoughPath.Sewing`, and scalar linear RDEs), and sharpness counterexamples
(Lyons's rotating plane wave and Peano non-uniqueness for $\gamma = 1/2 < 1$).

## Main declarations

- `ProbabilityTheory.IsClassicalRDESolution`, `ProbabilityTheory.lyons_universal_limit_theorem`,
  `ProbabilityTheory.itoLyonsMap`, `ProbabilityTheory.itoLyonsMap_continuous`,
  `ProbabilityTheory.itoLyonsMap_smooth_eq`, `ProbabilityTheory.itoLyonsMap_lipschitzOn_ball`,
  `ProbabilityTheory.eq_itoLyonsMap_of_continuous_of_smooth_eq`,
  `ProbabilityTheory.tendsto_itoLyonsMap_of_smoothApproximation`: Lyons's Universal Limit Theorem
  and Wong–Zakai convergence.
- `ProbabilityTheory.tensorLinearMap`, `ProbabilityTheory.pRoughPathLinearMap`,
  `ProbabilityTheory.geometricPRoughPathLinearMap`,
  `ProbabilityTheory.classicalRDE_eq_youngIntegral`, `ProbabilityTheory.scalarLinearVF`,
  `ProbabilityTheory.existsUnique_scalarLinearRDE_exp`, `ProbabilityTheory.scalarLinearSolMap`:
  explicit base cases (additive RDEs, Young integral bridge, and scalar linear RDEs).
- `ProbabilityTheory.rotatingWave`, `ProbabilityTheory.rotatingAreaVF`,
  `ProbabilityTheory.isLipGamma_rotatingAreaVF`, `ProbabilityTheory.rotatingWaveSol`,
  `ProbabilityTheory.tendsto_rotatingWave_levyArea`,
  `ProbabilityTheory.lyons_rotatingPlaneWave_supNorm_discontinuity`,
  `ProbabilityTheory.not_exists_continuous_supNorm_itoMap`, `ProbabilityTheory.peanoSqrtVF`,
  `ProbabilityTheory.exists_nonunique_rde_of_lipGamma_lt_one`: sharpness counterexamples.

## References

- T. J. Lyons, *Differential equations driven by rough signals*, *Rev. Mat. Iberoam.* 14(2)
  (1998), 215–310.
- T. Lyons and Z. Qian, *System Control and Rough Paths*, Oxford Univ. Press, 2002.
- T. J. Lyons, M. Caruana, and T. Lévy, *Differential Equations Driven by Rough Paths*, Springer,
  2007.
- P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  Univ. Press, 2010.
-/

public section

open Filter Finset MeasureTheory Real
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Classical RDE solutions and Lyons's Universal Limit Theorem -/

section LyonsUniversalLimit

/-- A $C^1$ path $y : \mathbb{R} \to \mathbb{R}^e$ solves the classical controlled ODE
$\mathrm{d}y = V(y)\,\mathrm{d}x$ on $[a, b]$ with $y(a) = y_0$. -/
@[expose] def IsClassicalRDESolution {d e : ℕ} (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (a b : ℝ) (y₀ : Fin e → ℝ) (y : ℝ → Fin e → ℝ) : Prop :=
  ContDiff ℝ 1 y ∧ y a = y₀ ∧ ∀ t ∈ Set.Icc a b, deriv y t = V (y t) (deriv x t)

/-- Definitional unfolding of `IsClassicalRDESolution`. -/
lemma isClassicalRDESolution_def {d e : ℕ} (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (a b : ℝ) (y₀ : Fin e → ℝ) (y : ℝ → Fin e → ℝ) :
    IsClassicalRDESolution V x a b y₀ y =
      (ContDiff ℝ 1 y ∧ y a = y₀ ∧ ∀ t ∈ Set.Icc a b, deriv y t = V (y t) (deriv x t)) := rfl

/-- Characterization of `IsClassicalRDESolution` by $C^1$ regularity, initial value, and ODE. -/
theorem isClassicalRDESolution_iff {d e : ℕ} {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)}
    {x : ℝ → Fin d → ℝ} {a b : ℝ} {y₀ : Fin e → ℝ} {y : ℝ → Fin e → ℝ} :
    IsClassicalRDESolution V x a b y₀ y ↔
      ContDiff ℝ 1 y ∧ y a = y₀ ∧ ∀ t ∈ Set.Icc a b, deriv y t = V (y t) (deriv x t) := Iff.rfl

/-- Example showing `IsClassicalRDESolution` is not vacuous on $[0, 1]$. -/
theorem exists_not_isClassicalRDESolution_nontrivial :
    ∃ y : ℝ → Fin 1 → ℝ, ¬ IsClassicalRDESolution (d := 1) (e := 1) 0 0 0 1 0 y :=
  ⟨fun _ _ ↦ 1, fun h ↦ by have h0 := congrFun h.2.1 0; norm_num at h0⟩

/-- **Lyons's Universal Limit Theorem** (Lyons 1998, *Rev. Mat. Iberoam.* 14(2), Theorem 4.1.1):
for $1 \le p < \gamma$ and $V \in \mathrm{Lip}(\gamma)$, every smooth driver admits a classical
RDE solution on $[a, b]$ and the Itô–Lyons map extends uniquely to a continuous map
$\Phi : \mathbb{R}^e \times \mathscr{C}^p_g([a, b], \mathbb{R}^d) \to
  \mathscr{C}^p_g([a, b], \mathbb{R}^e)$
that is Lipschitz on every bounded $p$-variation ball. -/
theorem lyons_universal_limit_theorem {d e : ℕ} {p γ M a b : ℝ} (hp : 1 ≤ p) (hγ : p < γ)
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V) :
    (∀ (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ), ContDiff ℝ 1 x →
      ∃ y : ℝ → Fin e → ℝ, IsClassicalRDESolution V x a b y₀ y) ∧
    ∃! Φ : (Fin e → ℝ) × GeometricPRoughPath d hp a b → GeometricPRoughPath e hp a b,
      Continuous Φ ∧
      (∀ (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x)
        (y : ℝ → Fin e → ℝ) (hy : IsClassicalRDESolution V x a b y₀ y),
        Φ (y₀, smoothGeometricPRoughPath hp a b x hx) = smoothGeometricPRoughPath hp a b y hy.1) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
        ∀ p₁ p₂ : (Fin e → ℝ) × GeometricPRoughPath d hp a b,
          dist p₁.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
          dist p₂.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
          dist (Φ p₁) (Φ p₂) ≤ L * (‖p₁.1 - p₂.1‖ + dist p₁.2 p₂.2)) :=
  lyons_universal_limit_theorem_proof hp hγ V hV

section Corollaries
variable {d e : ℕ} {p γ M : ℝ}

section FixedInterval
variable (hp : 1 ≤ p) (hγ : p < γ) (a b : ℝ)
  (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V)

/-- Canonical **Itô–Lyons solution map** associated to $V \in \mathrm{Lip}(\gamma)$. -/
noncomputable def itoLyonsMap :
    (Fin e → ℝ) × GeometricPRoughPath d hp a b → GeometricPRoughPath e hp a b :=
  (lyons_universal_limit_theorem (a := a) (b := b) hp hγ V hV).2.choose

/-- Definitional unfolding of `itoLyonsMap`. -/
lemma itoLyonsMap_def :
    itoLyonsMap hp hγ a b V hV =
      (lyons_universal_limit_theorem (a := a) (b := b) hp hγ V hV).2.choose := by rfl

/-- Continuity of `itoLyonsMap` in the $p$-variation topology. -/
theorem itoLyonsMap_continuous : Continuous (itoLyonsMap hp hγ a b V hV) :=
  (lyons_universal_limit_theorem (a := a) (b := b) hp hγ V hV).2.choose_spec.1.1

/-- On $C^1$ drivers, `itoLyonsMap` reproduces the signature of every classical RDE solution. -/
theorem itoLyonsMap_smooth_eq (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x)
    (y : ℝ → Fin e → ℝ) (hy : IsClassicalRDESolution V x a b y₀ y) :
    itoLyonsMap hp hγ a b V hV (y₀, smoothGeometricPRoughPath hp a b x hx) =
      smoothGeometricPRoughPath hp a b y hy.1 :=
  (lyons_universal_limit_theorem (a := a) (b := b) hp hγ V hV).2.choose_spec.1.2.1 y₀ x hx y hy

/-- Local Lipschitz continuity of `itoLyonsMap` on every bounded $p$-variation ball. -/
theorem itoLyonsMap_lipschitzOn_ball {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p₁ p₂ : (Fin e → ℝ) × GeometricPRoughPath d hp a b,
      dist p₁.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
      dist p₂.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
      dist (itoLyonsMap hp hγ a b V hV p₁) (itoLyonsMap hp hγ a b V hV p₂) ≤
        L * (‖p₁.1 - p₂.1‖ + dist p₁.2 p₂.2) :=
  (lyons_universal_limit_theorem (a := a) (b := b) hp hγ V hV).2.choose_spec.1.2.2 R hR

/-- Uniqueness of continuous extension of the Itô–Lyons map from smooth drivers. -/
theorem eq_itoLyonsMap_of_continuous_of_smooth_eq
    {Ψ : (Fin e → ℝ) × GeometricPRoughPath d hp a b → GeometricPRoughPath e hp a b}
    (hΨ_cont : Continuous Ψ)
    (hΨ_smooth : ∀ (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x)
      (y : ℝ → Fin e → ℝ) (hy : IsClassicalRDESolution V x a b y₀ y),
      Ψ (y₀, smoothGeometricPRoughPath hp a b x hx) = smoothGeometricPRoughPath hp a b y hy.1) :
    Ψ = itoLyonsMap hp hγ a b V hV := by
  have hS_dense : Dense { X : GeometricPRoughPath d hp a b |
      ∃ (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x), X = smoothGeometricPRoughPath hp a b x hx } :=
    fun X ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp X.2 ε hε
      exact ⟨smoothGeometricPRoughPath hp a b x hx, ⟨x, hx, rfl⟩, hdist⟩
  funext q
  refine ((isClosed_eq hΨ_cont (itoLyonsMap_continuous hp hγ a b V hV)).closure_subset_iff.mpr
    fun ⟨y₀, X⟩ ⟨_, x, hx, hX⟩ ↦ ?_) ((dense_univ.prod hS_dense) q)
  dsimp only at hX
  obtain ⟨y, hy⟩ := (lyons_universal_limit_theorem (a := a) (b := b) hp hγ V hV).1 y₀ x hx
  rw [Set.mem_ofPred_eq, hX, hΨ_smooth y₀ x hx y hy,
    itoLyonsMap_smooth_eq hp hγ a b V hV y₀ x hx y hy]

end FixedInterval

/-- **Wong–Zakai approximation theorem**: convergence of smooth drivers in $p$-variation and
$y_{0, n} \to y_0$ implies convergence of classical RDE solutions to `itoLyonsMap` in $p$-variation
and uniformly at level $1$ on $[a, b]$. -/
theorem tendsto_itoLyonsMap_of_smoothApproximation (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ}
    (hab : a ≤ b) (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V)
    {y₀ : Fin e → ℝ} {X : GeometricPRoughPath d hp a b}
    {y₀n : ℕ → Fin e → ℝ} {xn : ℕ → ℝ → Fin d → ℝ} (hxn : ∀ n, ContDiff ℝ 1 (xn n))
    {yn : ℕ → ℝ → Fin e → ℝ} (hyn : ∀ n, IsClassicalRDESolution V (xn n) a b (y₀n n) (yn n))
    (hy₀ : Tendsto y₀n atTop (𝓝 y₀))
    (hX : Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (xn n) (hxn n)) atTop (𝓝 X)) :
    Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (yn n) (hyn n).1) atTop
        (𝓝 (itoLyonsMap hp hγ a b V hV (y₀, X))) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : Set.Icc a b,
        ‖yn n t.1 - (y₀ + fun j ↦ (itoLyonsMap hp hγ a b V hV (y₀, X)).1.toFun
          ⟨a, le_rfl, hab⟩ t ⟨1, Nat.succ_lt_succ (Nat.floor_pos.mpr hp)⟩ (fun _ ↦ j))‖ < ε := by
  set Y := itoLyonsMap hp hγ a b V hV (y₀, X)
  have htend : Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (yn n) (hyn n).1) atTop (𝓝 Y) :=
    ((itoLyonsMap_continuous hp hγ a b V hV).continuousAt.tendsto.comp
      (hy₀.prodMk_nhds hX)).congr fun n ↦
      itoLyonsMap_smooth_eq hp hγ a b V hV (y₀n n) (xn n) (hxn n) (yn n) (hyn n)
  refine ⟨htend, fun ε hε ↦ ?_⟩
  have h1 : ∀ᶠ n in atTop, ‖y₀n n - y₀‖ < ε / 2 := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hy₀ (ε / 2) (half_pos hε)
  filter_upwards [h1, Metric.tendsto_nhds.mp htend (ε / 2) (half_pos hε)] with n hn1 hn2 t
  let k1 : Fin (⌊p⌋₊ + 1) := ⟨1, Nat.succ_lt_succ (Nat.floor_pos.mpr hp)⟩
  let Zn := smoothPRoughPath hp a b (yn n) (hyn n).1
  have hle : ‖Zn.toFun ⟨a, le_rfl, hab⟩ t k1 - Y.1.toFun ⟨a, le_rfl, hab⟩ t k1‖ₑ ≤
      ePVarDist p Zn.toFun Y.1.toFun := by
    rw [ePVarDist_def]
    exact (enorm_le_ePVar_of_le (zero_lt_one.trans_le (one_le_div_of_le_floor (k := k1) hp le_rfl))
      (fun s u ↦ Zn.toFun s u k1 - Y.1.toFun s u k1) t.2.1).trans
      (Finset.single_le_sum (f := fun k : Fin (⌊p⌋₊ + 1) ↦
        ePVar (p / (k.1 : ℝ)) (fun s u ↦ Zn.toFun s u k - Y.1.toFun s u k))
        (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ k1, le_rfl⟩))
  have hnorm : ‖Zn.toFun ⟨a, le_rfl, hab⟩ t k1 - Y.1.toFun ⟨a, le_rfl, hab⟩ t k1‖ ≤
      dist (smoothGeometricPRoughPath hp a b (yn n) (hyn n).1) Y := by
    rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono (ePVarDist_lt_top hp Zn.hasFinitePVar Y.1.hasFinitePVar).ne hle
  have hinc : ‖(fun j ↦ yn n t.1 j - yn n a j) -
      (fun j ↦ Y.1.toFun ⟨a, le_rfl, hab⟩ t k1 (fun _ ↦ j))‖ ≤
      dist (smoothGeometricPRoughPath hp a b (yn n) (hyn n).1) Y := by
    refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_).trans hnorm
    have hlv : Zn.toFun ⟨a, le_rfl, hab⟩ t k1 (fun _ ↦ j) = yn n t.1 j - yn n a j :=
      smoothSignatureLevel_one (hyn n).1 a t.1 (fun _ ↦ j)
    simpa only [Pi.sub_apply, Real.norm_eq_abs, hlv] using
      norm_le_pi_norm (Zn.toFun ⟨a, le_rfl, hab⟩ t k1 - Y.1.toFun ⟨a, le_rfl, hab⟩ t k1) (fun _ ↦ j)
  rw [show yn n t.1 - (y₀ + fun j ↦ Y.1.toFun ⟨a, le_rfl, hab⟩ t k1 (fun _ ↦ j)) =
      (y₀n n - y₀) + ((fun j ↦ yn n t.1 j - yn n a j) -
        (fun j ↦ Y.1.toFun ⟨a, le_rfl, hab⟩ t k1 (fun _ ↦ j))) from funext fun j ↦ by
      have ha := congrFun (hyn n).2.1 j; simp only [Pi.add_apply, Pi.sub_apply]; linarith]
  exact ((norm_add_le _ _).trans (by gcongr)).trans_lt (by linarith)

end Corollaries
end LyonsUniversalLimit

/-! ### Explicit base cases: additive RDEs, Young integral bridge, and scalar linear RDEs -/

section ExplicitBaseCases

section LinearPushforward
variable {d e N : ℕ}

/-- Algebra homomorphism $T^{(N)}(A) : T^{(N)}(\mathbb{R}^d) \to T^{(N)}(\mathbb{R}^e)$
induced by $A : \mathbb{R}^d \to \mathbb{R}^e$. -/
def tensorLinearMap (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (u : TruncatedTensor d N) :
    TruncatedTensor e N :=
  fun k w ↦ ∑ σ : Fin k.1 → Fin d, (∏ r : Fin k.1, A (Pi.single (σ r) 1) (w r)) * u k σ

/-- Definitional unfolding of `tensorLinearMap`. -/
lemma tensorLinearMap_def (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (u : TruncatedTensor d N) :
    tensorLinearMap A u = fun k w ↦
      ∑ σ : Fin k.1 → Fin d, (∏ r : Fin k.1, A (Pi.single (σ r) 1) (w r)) * u k σ := by rfl

/-- Coordinate evaluation of `tensorLinearMap A u` at level $k$ and word $w$. -/
@[simp, grind =]
theorem tensorLinearMap_apply (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (u : TruncatedTensor d N)
    (k : Fin (N + 1)) (w : Fin k.1 → Fin e) : tensorLinearMap A u k w =
      ∑ σ : Fin k.1 → Fin d, (∏ r : Fin k.1, A (Pi.single (σ r) 1) (w r)) * u k σ := by rfl

private lemma clm_apply_eq_sum_single (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (v : Fin d → ℝ) (j : Fin e) : A v j = ∑ i : Fin d, A (Pi.single i 1) j * v i := by
  have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) :=
    funext fun r ↦ by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `tensorLinearMap A` preserves `tensorMul` on $T^{(N)}(\mathbb{R}^d)$. -/
theorem tensorLinearMap_mul (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (u v : TruncatedTensor d N) :
    tensorLinearMap A (tensorMul u v) = tensorMul (tensorLinearMap A u) (tensorLinearMap A v) := by
  funext k w
  rw [tensorLinearMap_apply, tensorMul_apply]; simp_rw [tensorMul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tensorLinearMap_apply, tensorLinearMap_apply, Finset.sum_mul_sum]
  let eSplit : (Fin j.1 → Fin d) × (Fin (k.1 - j.1) → Fin d) ≃ (Fin k.1 → Fin d) :=
    { toFun := fun p r ↦ if hr : r.1 < j.1 then p.1 ⟨r.1, hr⟩ else p.2 ⟨r.1 - j.1, by omega⟩
      invFun := fun σ ↦ (fun r ↦ σ ⟨r.1, by omega⟩, fun r ↦ σ ⟨j.1 + r.1, by omega⟩)
      left_inv := fun ⟨_, _⟩ ↦ by ext r <;> simp [r.2, show ¬ j.1 + r.1 < j.1 by omega]
      right_inv := fun σ ↦ funext fun r ↦ by
        by_cases hr : r.1 < j.1
        · simp [hr]
        · simp [hr, show j.1 + (r.1 - j.1) = r.1 by omega] }
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  let eFin : Fin j.1 ⊕ Fin (k.1 - j.1) ≃ Fin k.1 :=
    { toFun := Sum.elim (fun r ↦ ⟨r.1, by omega⟩) (fun r ↦ ⟨j.1 + r.1, by omega⟩)
      invFun := fun r ↦
        if hr : r.1 < j.1 then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r.1 - j.1, by omega⟩
      left_inv := fun s ↦ by cases s <;> simp [*, show ¬ j.1 + _ < j.1 by omega]
      right_inv := fun r ↦ by
        by_cases hr : r.1 < j.1
        · simp [hr]
        · simp [hr, show j.1 + (r.1 - j.1) = r.1 by omega] }
  have hprod : (∏ r : Fin k.1, A (Pi.single (eSplit (σ₁, σ₂) r) 1) (w r)) =
      (∏ r : Fin j.1, A (Pi.single (σ₁ r) 1) (w ⟨r.1, by omega⟩)) *
        (∏ r : Fin (k.1 - j.1), A (Pi.single (σ₂ r) 1) (w ⟨j.1 + r.1, by omega⟩)) := by
    rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]; congr 1
    · exact Finset.prod_congr rfl fun r _ ↦ by simp [eFin, eSplit, r.2]
    · exact Finset.prod_congr rfl fun r _ ↦ by simp [eFin, eSplit, show ¬ j.1 + r.1 < j.1 by omega]
  have h1 : (fun i : Fin j.1 ↦ eSplit (σ₁, σ₂) ⟨i.1, by omega⟩) = σ₁ :=
    funext fun i ↦ by simp [eSplit, i.2]
  have h2 : (fun i : Fin (k.1 - j.1) ↦ eSplit (σ₁, σ₂) ⟨j.1 + i.1, by omega⟩) = σ₂ :=
    funext fun i ↦ by simp [eSplit, show ¬ j.1 + i.1 < j.1 by omega]
  rw [hprod, h1, h2]; ring

/-- Operator-norm bound for `tensorLinearMap A` at level $k$. -/
theorem norm_tensorLinearMap_sub_le (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (u v : TruncatedTensor d N) (k : Fin (N + 1)) :
    ‖tensorLinearMap A u k - tensorLinearMap A v k‖ ≤ ((d : ℝ) * ‖A‖) ^ k.1 * ‖u k - v k‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
  rw [Pi.sub_apply, tensorLinearMap_apply, tensorLinearMap_apply, ← Finset.sum_sub_distrib,
    Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ ‖A‖ ^ k.1 * ‖u k - v k‖) fun σ _ ↦ ?_).trans_eq
      (by simp [mul_pow, mul_assoc])
  rw [← mul_sub, abs_mul, Finset.abs_prod]
  have h1 : ∏ r : Fin k.1, |A (Pi.single (σ r) 1) (w r)| ≤ ‖A‖ ^ k.1 := by
    calc ∏ r : Fin k.1, |A (Pi.single (σ r) 1) (w r)| ≤ ∏ _r : Fin k.1, ‖A‖ := by
          gcongr with r
          have hs : ‖Pi.single (M := fun _ : Fin d ↦ ℝ) (σ r) (1 : ℝ)‖ ≤ 1 :=
            (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
              by_cases hi : i = σ r <;> simp [hi]
          exact (norm_le_pi_norm (A (Pi.single (σ r) 1)) (w r)).trans
            ((A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg A) hs))
      _ = ‖A‖ ^ k.1 := by simp
  exact mul_le_mul h1 (norm_le_pi_norm (u k - v k) σ) (abs_nonneg _) (pow_nonneg (norm_nonneg A) _)

variable {p : ℝ} {hp : 1 ≤ p} {a b : ℝ}

/-- Pushforward of a $p$-rough path by a constant linear map $A : \mathbb{R}^d \to \mathbb{R}^e$
(additive RDEs for all $p \ge 1$). -/
noncomputable def pRoughPathLinearMap (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (X : PRoughPath d hp a b) : PRoughPath e hp a b :=
  ⟨fun s t ↦ tensorLinearMap A (X.toFun s t), ⟨⟨fun s t ↦ funext fun w ↦ by
      change ∑ σ : Fin 0 → Fin d,
          (∏ r : Fin 0, A (Pi.single (σ r) 1) (w r)) * X.toFun s t 0 σ = 1
      simp [X.hasFinitePVar.1.1 s t],
      fun s u t ↦ by rw [← tensorLinearMap_mul, X.hasFinitePVar.1.2 s u t]⟩, fun k hk ↦ by
    have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk)
    refine lt_of_le_of_lt (ePVar_le_mul_ePVar hq (ENNReal.ofReal (((d : ℝ) * ‖A‖) ^ k.1))
      (X := fun s t ↦ X.toFun s t k) (Y := fun s t ↦ tensorLinearMap A (X.toFun s t) k)
      fun s t _ ↦ ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (X.hasFinitePVar.2 k hk))
    have h0 := norm_tensorLinearMap_sub_le A (X.toFun s t) (fun _ _ ↦ 0) k
    have hz : tensorLinearMap A (fun _ _ ↦ 0) k = 0 :=
      funext fun _ ↦ by simp [tensorLinearMap_apply]
    have hz2 : (fun _ : Fin k.1 → Fin d ↦ (0 : ℝ)) = 0 := rfl
    rw [hz, hz2, sub_zero, sub_zero] at h0
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
    exact ENNReal.ofReal_le_ofReal h0⟩⟩

/-- Definitional unfolding of `pRoughPathLinearMap`. -/
lemma pRoughPathLinearMap_def (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (X : PRoughPath d hp a b) :
    (pRoughPathLinearMap A X).toFun = fun s t ↦ tensorLinearMap A (X.toFun s t) := by rfl

/-- Underlying truncated tensor map of `pRoughPathLinearMap A X`. -/
@[simp, grind =]
theorem pRoughPathLinearMap_toFun (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (X : PRoughPath d hp a b) :
    (pRoughPathLinearMap A X).toFun = fun s t ↦ tensorLinearMap A (X.toFun s t) := by rfl

/-- Global Lipschitz bound for `pRoughPathLinearMap A` for all $p \ge 1$. -/
theorem dist_pRoughPathLinearMap_le (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (X Y : PRoughPath d hp a b) :
    dist (pRoughPathLinearMap A X) (pRoughPathLinearMap A Y) ≤
      max 1 (((d : ℝ) * ‖A‖) ^ ⌊p⌋₊) * dist X Y := by
  set M := max (1 : ℝ) (((d : ℝ) * ‖A‖) ^ ⌊p⌋₊)
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hpow : ∀ k : Fin (⌊p⌋₊ + 1), ((d : ℝ) * ‖A‖) ^ k.1 ≤ M := fun k ↦ by
    by_cases h1 : (d : ℝ) * ‖A‖ ≤ 1
    · exact (pow_le_one₀ (by positivity) h1).trans (le_max_left _ _)
    · push Not at h1
      exact (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp k.2)).trans (le_max_right _ _)
  have hed : ePVarDist p (pRoughPathLinearMap A X).toFun (pRoughPathLinearMap A Y).toFun ≤
      ENNReal.ofReal M * ePVarDist p X.toFun Y.toFun := by
    rw [ePVarDist_def, ePVarDist_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ePVar_le_mul_ePVar
      (zero_lt_one.trans_le (one_le_div_of_le_floor hp (Finset.mem_filter.mp hk).2))
      (ENNReal.ofReal M) fun s t _ ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM_nn]
        exact ENNReal.ofReal_le_ofReal <|
          (norm_tensorLinearMap_sub_le A (X.toFun s t) (Y.toFun s t) k).trans
            (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _))
  rw [dist_pRoughPath_eq, dist_pRoughPath_eq]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ePVarDist_lt_top hp X.hasFinitePVar Y.hasFinitePVar).ne) hed).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn])

private lemma deriv_add_clm_sub (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) {x : ℝ → Fin d → ℝ}
    (hx : ContDiff ℝ 1 x) (y₀ : Fin e → ℝ) (a u : ℝ) :
    deriv (fun r ↦ y₀ + A (x r - x a)) u = A (deriv x u) :=
  ((A.hasFDerivAt.comp_hasDerivAt u ((hx.differentiable one_ne_zero u).hasDerivAt.sub_const
    (x a))).const_add y₀).deriv

private lemma smoothSignatureLevel_linear_comp (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (y₀ : Fin e → ℝ) (a : ℝ) (k : ℕ) (s t : ℝ)
    (w : Fin k → Fin e) :
    smoothSignatureLevel (fun r ↦ y₀ + A (x r - x a)) k s t w =
      ∑ σ : Fin k → Fin d,
        (∏ r : Fin k, A (Pi.single (σ r) 1) (w r)) * smoothSignatureLevel x k s t σ := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [smoothSignatureLevel_succ]
    have hint_eq : ∀ u,
        smoothSignatureLevel (fun r ↦ y₀ + A (x r - x a)) k s u (fun i ↦ w i.castSucc) *
            deriv (fun r ↦ y₀ + A (x r - x a)) u (w (Fin.last k)) =
          ∑ σ : Fin (k + 1) → Fin d, (∏ r : Fin (k + 1), A (Pi.single (σ r) 1) (w r)) *
            (smoothSignatureLevel x k s u (fun i ↦ σ i.castSucc) *
              deriv x u (σ (Fin.last k))) := fun u ↦ by
      rw [ih u (fun i ↦ w i.castSucc), deriv_add_clm_sub A hx y₀ a u,
        clm_apply_eq_sum_single A (deriv x u), Finset.sum_mul_sum]
      let eSnoc : (Fin k → Fin d) × Fin d ≃ (Fin (k + 1) → Fin d) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun σ ↦ (fun i ↦ σ i.castSucc, σ (Fin.last k))
          left_inv := fun ⟨_, _⟩ ↦ by ext j <;> simp [Fin.snoc]
          right_inv := fun σ ↦ funext fun r ↦
            Fin.lastCases (by simp [Fin.snoc]) (fun i ↦ by simp [Fin.snoc]) r }
      rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.prod_univ_castSucc]; simp [eSnoc, Fin.snoc]; ring
    simp_rw [hint_eq]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [intervalIntegral.integral_const_mul, smoothSignatureLevel_succ]
    · exact fun σ _ ↦ (continuous_const.mul ((continuous_smoothSignatureLevel hx k s _).mul
        ((continuous_apply _).comp (hx.continuous_deriv le_rfl)))).intervalIntegrable s t

/-- **Additive RDE pushforward for all $p \ge 1$**: `pRoughPathLinearMap A` preserves
$\mathscr{C}^p_g([a, b])$, is globally Lipschitz, and agrees with $y(t) = y_0 + A(x(t) - x(a))$
on every $C^1$ driver $x$. -/
noncomputable def geometricPRoughPathLinearMap (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (X : GeometricPRoughPath d hp a b) : GeometricPRoughPath e hp a b :=
  ⟨pRoughPathLinearMap A X.1, by
    let M : NNReal := ⟨max 1 (((d : ℝ) * ‖A‖) ^ ⌊p⌋₊), le_trans zero_le_one (le_max_left _ _)⟩
    have hcont : Continuous (pRoughPathLinearMap (hp := hp) (a := a) (b := b) A) :=
      (LipschitzWith.of_dist_le_mul (K := M) (dist_pRoughPathLinearMap_le A)).continuous
    refine (closure_mono fun Z hZ ↦ ?_) ((image_closure_subset_closure_image hcont) ⟨X.1, X.2, rfl⟩)
    rcases hZ with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨fun r ↦ A (x r - x a), A.contDiff.comp (hx.sub contDiff_const), PRoughPath.ext ?_⟩
    funext s t k w
    simpa [pRoughPathLinearMap_toFun, smoothPRoughPath_toFun, tensorLinearMap_apply] using
      (smoothSignatureLevel_linear_comp A hx 0 a k.1 s.1 t.1 w).symm⟩

/-- Definitional unfolding of `geometricPRoughPathLinearMap`. -/
lemma geometricPRoughPathLinearMap_def (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (X : GeometricPRoughPath d hp a b) :
    (geometricPRoughPathLinearMap A X).1 = pRoughPathLinearMap A X.1 := by rfl

/-- Underlying `PRoughPath` of `geometricPRoughPathLinearMap A X`. -/
@[simp, grind =]
theorem geometricPRoughPathLinearMap_coe (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (X : GeometricPRoughPath d hp a b) :
    (geometricPRoughPathLinearMap A X).1 = pRoughPathLinearMap A X.1 := by rfl

/-- Global Lipschitz continuity of `geometricPRoughPathLinearMap A`. -/
theorem dist_geometricPRoughPathLinearMap_le (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (X Y : GeometricPRoughPath d hp a b) :
    dist (geometricPRoughPathLinearMap A X) (geometricPRoughPathLinearMap A Y) ≤
      max 1 (((d : ℝ) * ‖A‖) ^ ⌊p⌋₊) * dist X Y := dist_pRoughPathLinearMap_le A X.1 Y.1

/-- On every $C^1$ driver $x$, `geometricPRoughPathLinearMap A` reproduces the signature of
$y(t) = y_0 + A(x(t) - x(a))$. -/
theorem geometricPRoughPathLinearMap_smooth_eq (a b : ℝ) (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x) :
    let y : ℝ → Fin e → ℝ := fun r ↦ y₀ + A (x r - x a)
    ∃ hy : IsClassicalRDESolution (fun _ ↦ A) x a b y₀ y,
      geometricPRoughPathLinearMap A (smoothGeometricPRoughPath hp a b x hx) =
        smoothGeometricPRoughPath hp a b y hy.1 := by
  intro y
  refine ⟨⟨contDiff_const.add (A.contDiff.comp (hx.sub contDiff_const)), by simp [y],
    fun t _ ↦ deriv_add_clm_sub A hx y₀ a t⟩, Subtype.ext (PRoughPath.ext ?_)⟩
  funext s t k w; exact (smoothSignatureLevel_linear_comp A hx y₀ a k.1 s.1 t.1 w).symm

end LinearPushforward

/-- **Young integral bridge**: for $V \in \mathrm{Lip}(\gamma)$ ($\gamma > 0$) and a $C^1$ driver
$x$, every classical RDE solution satisfies $y(t) - y(s) = \int_s^t V(y(r))\,\mathrm{d}x(r)$
(using `RoughPath.youngIntegral` from `PaperLib.Probability.RoughPath.Sewing`) on
$a \le s \le t \le b$. -/
theorem classicalRDE_eq_youngIntegral {d e : ℕ} {γ M a b : ℝ}
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} (hV : IsLipGamma γ M V)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) {y₀ : Fin e → ℝ} {y : ℝ → Fin e → ℝ}
    (hy : IsClassicalRDESolution V x a b y₀ y) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) : y t - y s = RoughPath.youngIntegral (fun r ↦ V (y r)) x (s, t) := by
  have hVy_cont : ContinuousOn (fun r ↦ V (y r)) (Set.Icc a b) :=
    (hV.2.2.1.continuous.comp hy.1.continuous).continuousOn
  rw [RoughPath.youngIntegral_eq_intervalIntegral hVy_cont
    (fun r _ ↦ (hx.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt)
    (hx.continuous_deriv le_rfl).continuousOn
    ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩]
  have hint : ∫ r in s..t, V (y r) (deriv x r) = ∫ r in s..t, deriv y r :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le hst] at hr; exact (hy.2.2 r ⟨hs.trans hr.1, hr.2.trans ht⟩).symm
  rw [hint]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ (hy.1.differentiable one_ne_zero r).hasDerivAt)
    ((hy.1.continuous_deriv le_rfl).intervalIntegrable s t)).symm

/-- Scalar linear vector field $V_\lambda(y)(v) = (\lambda y_0) v$ on $\mathbb{R}$. -/
def scalarLinearVF (lam : ℝ) (y : Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  (lam * y 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)

/-- Definitional unfolding of `scalarLinearVF`. -/
lemma scalarLinearVF_def (lam : ℝ) (y : Fin 1 → ℝ) :
    scalarLinearVF lam y = (lam * y 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by rfl

/-- Evaluation of `scalarLinearVF lam y` on tangent vector $v$. -/
@[simp, grind =]
theorem scalarLinearVF_apply (lam : ℝ) (y v : Fin 1 → ℝ) :
    scalarLinearVF lam y v = (lam * y 0) • v := by rfl

/-- **Scalar linear RDE existence and uniqueness**: for $d = e = 1$,
$y(t) = y_0 \exp(\lambda(x(t) - x(a)))$ is the unique classical RDE solution on $[a, b]$. -/
theorem existsUnique_scalarLinearRDE_exp (lam : ℝ) {a b : ℝ} (y₀ : Fin 1 → ℝ)
    {x : ℝ → Fin 1 → ℝ} (hx : ContDiff ℝ 1 x) :
    let y : ℝ → Fin 1 → ℝ := fun t _ ↦ y₀ 0 * Real.exp (lam * (x t 0 - x a 0))
    IsClassicalRDESolution (scalarLinearVF lam) x a b y₀ y ∧
      ∀ z : ℝ → Fin 1 → ℝ, IsClassicalRDESolution (scalarLinearVF lam) x a b y₀ z →
        ∀ t ∈ Set.Icc a b, z t = y t := by
  intro y
  refine ⟨⟨contDiff_pi.mpr fun _ ↦ contDiff_const.mul
      ((contDiff_const.mul ((contDiff_pi.mp hx 0).sub contDiff_const)).exp),
    by funext i; fin_cases i; simp [y], fun t _ ↦ (hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      exact ((((hasDerivAt_coord_of_contDiff hx 0 t).sub_const (x a 0)).const_mul lam).exp.const_mul
        (y₀ 0)).congr_deriv (by simp [y]; ring)).deriv⟩, fun z hz t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun r ↦ z r 0 * Real.exp (-lam * (x r 0 - x a 0))
  have hg_hd : ∀ r ∈ Set.uIcc a t, HasDerivAt g 0 r := fun r hr ↦ by
    rw [Set.uIcc_of_le ht.1] at hr
    have hzr : HasDerivAt (fun u ↦ z u 0) (lam * z r 0 * deriv x r 0) r := by
      have h := hasDerivAt_coord_of_contDiff hz.1 0 r
      rw [hz.2.2 r ⟨hr.1, hr.2.trans ht.2⟩] at h
      simpa only [scalarLinearVF_apply, Pi.smul_apply, smul_eq_mul] using h
    exact (hzr.mul (((hasDerivAt_coord_of_contDiff hx 0 r).sub_const (x a 0)).const_mul
      (-lam)).exp).congr_deriv (by ring)
  have hgt : g t - g a = 0 := by
    simpa only [intervalIntegral.integral_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hg_hd intervalIntegrable_const).symm
  have hga : g a = y₀ 0 := by simp [g, hz.2.1]
  have hgt_eq : z t 0 * Real.exp (-lam * (x t 0 - x a 0)) = y₀ 0 := by linarith
  funext i; fin_cases i
  calc z t 0 = z t 0 * Real.exp (-lam * (x t 0 - x a 0)) * Real.exp (lam * (x t 0 - x a 0)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ = y t 0 := by rw [hgt_eq]

/-- Continuous supremum-norm solution map for the scalar linear RDE on $[a, b]$. -/
noncomputable def scalarLinearSolMap (lam : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (Fin 1 → ℝ) × C(Set.Icc a b, Fin 1 → ℝ) → C(Set.Icc a b, Fin 1 → ℝ) := fun p ↦
  ⟨fun t _ ↦ p.1 0 * Real.exp (lam * (p.2 t 0 - p.2 ⟨a, le_rfl, hab⟩ 0)),
    continuous_pi fun _ ↦ continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (((continuous_apply 0).comp p.2.continuous).sub continuous_const)))⟩

/-- Definitional unfolding of `scalarLinearSolMap`. -/
lemma scalarLinearSolMap_def (lam : ℝ) {a b : ℝ} (hab : a ≤ b)
    (p : (Fin 1 → ℝ) × C(Set.Icc a b, Fin 1 → ℝ)) (t : Set.Icc a b) (i : Fin 1) :
    scalarLinearSolMap lam hab p t i =
      p.1 0 * Real.exp (lam * (p.2 t 0 - p.2 ⟨a, le_rfl, hab⟩ 0)) := by rfl

/-- Evaluation of `scalarLinearSolMap` at time $t$ and coordinate $i$. -/
@[simp, grind =]
theorem scalarLinearSolMap_apply (lam : ℝ) {a b : ℝ} (hab : a ≤ b)
    (p : (Fin 1 → ℝ) × C(Set.Icc a b, Fin 1 → ℝ)) (t : Set.Icc a b) (i : Fin 1) :
    scalarLinearSolMap lam hab p t i =
      p.1 0 * Real.exp (lam * (p.2 t 0 - p.2 ⟨a, le_rfl, hab⟩ 0)) := by rfl

/-- Supremum-norm continuity of `scalarLinearSolMap` in `(y₀, x)`. -/
theorem continuous_scalarLinearSolMap (lam : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Continuous (scalarLinearSolMap lam hab) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun _ ↦ ?_)
  have hc0 : Continuous (fun q : ((Fin 1 → ℝ) × C(Set.Icc a b, Fin 1 → ℝ)) × Set.Icc a b ↦
      q.1.1 0) := (continuous_apply 0).comp (continuous_fst.comp continuous_fst)
  have hc1 : Continuous (fun q : ((Fin 1 → ℝ) × C(Set.Icc a b, Fin 1 → ℝ)) × Set.Icc a b ↦
      q.1.2 q.2 0) := (continuous_apply 0).comp
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hc2 : Continuous (fun q : ((Fin 1 → ℝ) × C(Set.Icc a b, Fin 1 → ℝ)) × Set.Icc a b ↦
      q.1.2 ⟨a, le_rfl, hab⟩ 0) := (continuous_apply 0).comp
    ((continuous_eval_const (⟨a, le_rfl, hab⟩ : Set.Icc a b)).comp
      (continuous_snd.comp continuous_fst))
  exact hc0.mul (Real.continuous_exp.comp (continuous_const.mul (hc1.sub hc2)))

end ExplicitBaseCases

/-! ### Sharpness counterexamples -/

section StandardAxiomsSharpness

/-- **Lyons's rotating plane wave** on $[0, 1]$:
$x_n(t) = \bigl(\frac{\cos((n+1)^2 t) - 1}{n+1}, \frac{\sin((n+1)^2 t)}{n+1}\bigr)$. -/
noncomputable def rotatingWave (n : ℕ) (t : ℝ) : Fin 2 → ℝ :=
  ![(Real.cos (((n + 1 : ℝ) ^ 2) * t) - 1) / (n + 1 : ℝ),
    Real.sin (((n + 1 : ℝ) ^ 2) * t) / (n + 1 : ℝ)]

/-- Definitional unfolding of `rotatingWave`. -/
lemma rotatingWave_def (n : ℕ) (t : ℝ) :
    rotatingWave n t = ![(Real.cos (((n + 1 : ℝ) ^ 2) * t) - 1) / (n + 1 : ℝ),
      Real.sin (((n + 1 : ℝ) ^ 2) * t) / (n + 1 : ℝ)] := by rfl

/-- Initial value of `rotatingWave n` at $t = 0$ vanishes. -/
@[simp, grind =]
theorem rotatingWave_zero (n : ℕ) : rotatingWave n 0 = 0 := by
  funext i; fin_cases i <;> simp [rotatingWave_def]

/-- Uniform $O(1 / (n + 1))$ supremum-norm bound on `rotatingWave n`. -/
theorem norm_rotatingWave_le (n : ℕ) (t : ℝ) : ‖rotatingWave n t‖ ≤ 2 / (n + 1 : ℝ) := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_; fin_cases i
  · change |(Real.cos (((n + 1 : ℝ) ^ 2) * t) - 1) / (n + 1 : ℝ)| ≤ 2 / (n + 1 : ℝ)
    rw [abs_div, abs_of_pos hpos]; refine div_le_div_of_nonneg_right ?_ hpos.le
    linarith [abs_sub (Real.cos (((n + 1 : ℝ) ^ 2) * t)) 1,
      Real.abs_cos_le_one (((n + 1 : ℝ) ^ 2) * t), abs_one (α := ℝ)]
  · change |Real.sin (((n + 1 : ℝ) ^ 2) * t) / (n + 1 : ℝ)| ≤ 2 / (n + 1 : ℝ)
    rw [abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right ((Real.abs_sin_le_one _).trans (by norm_num)) hpos.le

/-- Smoothness of `rotatingWave n`. -/
theorem contDiff_rotatingWave (n : ℕ) : ContDiff ℝ 1 (rotatingWave n) :=
  contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact ((contDiff_const.mul contDiff_id).cos.sub contDiff_const).div_const _
    · exact ((contDiff_const.mul contDiff_id).sin).div_const _

private lemma hasDerivAt_rotatingWave (n : ℕ) (t : ℝ) :
    HasDerivAt (rotatingWave n)
      ![-(n + 1 : ℝ) * Real.sin (((n + 1 : ℝ) ^ 2) * t),
        (n + 1 : ℝ) * Real.cos (((n + 1 : ℝ) ^ 2) * t)] t := by
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  have hlin : HasDerivAt (fun r ↦ ((n + 1 : ℝ) ^ 2) * r) ((n + 1 : ℝ) ^ 2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ((n + 1 : ℝ) ^ 2)
  refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
  · exact ((hlin.cos.sub_const 1).div_const (n + 1 : ℝ)).congr_deriv
      (by simp; field_simp [hpos]; ring)
  · exact (hlin.sin.div_const (n + 1 : ℝ)).congr_deriv (by simp; field_simp [hpos])

/-- Globally $C^\infty_b$ vector field $V(y)(v) = (v_0, v_1, \sin(y_0) v_1 - \sin(y_1) v_0)$. -/
noncomputable def rotatingAreaVF (y : Fin 3 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0] +
    Real.sin (y 0) • ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.proj 1] -
    Real.sin (y 1) • ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.proj 0]

/-- Definitional unfolding of `rotatingAreaVF`. -/
lemma rotatingAreaVF_def (y : Fin 3 → ℝ) :
    rotatingAreaVF y =
      ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0] +
        Real.sin (y 0) • ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.proj 1] -
        Real.sin (y 1) • ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.proj 0] := by rfl

/-- Evaluation of `rotatingAreaVF y` on tangent vector $v$. -/
@[simp, grind =]
theorem rotatingAreaVF_apply (y : Fin 3 → ℝ) (v : Fin 2 → ℝ) :
    rotatingAreaVF y v = ![v 0, v 1, Real.sin (y 0) * v 1 - Real.sin (y 1) * v 0] := by
  funext i; fin_cases i <;> simp [rotatingAreaVF_def]

private lemma norm_proj_le_one {k : ℕ} (i : Fin k) :
    ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact norm_le_pi_norm v i

private lemma norm_pi_clm_le {f : Fin 3 → (Fin 2 → ℝ) →L[ℝ] ℝ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖ContinuousLinearMap.pi f‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    exact fun i ↦ ((f i).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) (hf i))

section SinCombo
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma iteratedFDeriv_sin_proj_smul (idx : Fin 3) (C : G) (j : ℕ) (y : Fin 3 → ℝ) :
    iteratedFDeriv ℝ j (fun z : Fin 3 → ℝ ↦ Real.sin (z idx) • C) y =
      ((ContinuousLinearMap.id ℝ ℝ).smulRight C).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ j Real.sin (y idx)).compContinuousLinearMap fun _ ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) idx) := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj idx
  let S : ℝ →L[ℝ] G := (ContinuousLinearMap.id ℝ ℝ).smulRight C
  have hfn : (fun z : Fin 3 → ℝ ↦ Real.sin (z idx) • C) = S ∘ (Real.sin ∘ L) := rfl
  have hsin : ContDiff ℝ (j : WithTop ℕ∞) Real.sin := Real.contDiff_sin
  rw [hfn, S.iteratedFDeriv_comp_left (hsin.comp L.contDiff).contDiffAt le_rfl,
    L.iteratedFDeriv_comp_right hsin y le_rfl]; rfl

private lemma norm_comp_smul_proj_le (idx : Fin 3) (C : G) (hC : ‖C‖ ≤ 1) {j : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ℝ) ℝ) :
    ‖((ContinuousLinearMap.id ℝ ℝ).smulRight C).compContinuousMultilinearMap
        (T.compContinuousLinearMap fun _ ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) idx)‖ ≤ ‖T‖ := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj idx
  let S : ℝ →L[ℝ] G := (ContinuousLinearMap.id ℝ ℝ).smulRight C
  have hS : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
    rw [one_mul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg r) hC
  have hL : ‖L‖ ≤ 1 := norm_proj_le_one idx
  calc ‖S.compContinuousMultilinearMap (T.compContinuousLinearMap fun _ ↦ L)‖
      ≤ ‖S‖ * (‖T‖ * ∏ _i : Fin j, ‖L‖) := (S.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left (T.norm_compContinuousLinearMap_le _) (norm_nonneg S))
    _ ≤ 1 * (‖T‖ * ∏ _i : Fin j, (1 : ℝ)) := by gcongr
    _ = ‖T‖ := by simp

private lemma norm_iteratedFDeriv_sin_proj_smul_le (idx : Fin 3) (C : G) (hC : ‖C‖ ≤ 1)
    (j : ℕ) (hj : j ≤ 2) (y : Fin 3 → ℝ) :
    ‖iteratedFDeriv ℝ j (fun z : Fin 3 → ℝ ↦ Real.sin (z idx) • C) y‖ ≤ 1 := by
  rw [iteratedFDeriv_sin_proj_smul]; refine (norm_comp_smul_proj_le idx C hC _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases j
  · simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (y idx)
  · simpa [iteratedDeriv_one, Real.deriv_sin, Real.norm_eq_abs] using Real.abs_cos_le_one (y idx)
  · rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv Real.sin = Real.cos from
      funext fun r ↦ (Real.hasDerivAt_sin r).deriv, Real.deriv_cos, norm_neg, Real.norm_eq_abs]
    exact Real.abs_sin_le_one (y idx)

private lemma norm_iteratedFDeriv_two_sin_proj_smul_sub_le (idx : Fin 3) (C : G) (hC : ‖C‖ ≤ 1)
    (y₁ y₂ : Fin 3 → ℝ) :
    ‖iteratedFDeriv ℝ 2 (fun z : Fin 3 → ℝ ↦ Real.sin (z idx) • C) y₁ -
      iteratedFDeriv ℝ 2 (fun z : Fin 3 → ℝ ↦ Real.sin (z idx) • C) y₂‖ ≤ ‖y₁ - y₂‖ := by
  rw [iteratedFDeriv_sin_proj_smul, iteratedFDeriv_sin_proj_smul]
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj idx
  let S : ℝ →L[ℝ] G := (ContinuousLinearMap.id ℝ ℝ).smulRight C
  have hsub : S.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ 2 Real.sin (y₁ idx)).compContinuousLinearMap fun _ ↦ L) -
      S.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ 2 Real.sin (y₂ idx)).compContinuousLinearMap fun _ ↦ L) =
      S.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ 2 Real.sin (y₁ idx) - iteratedFDeriv ℝ 2 Real.sin (y₂ idx))
          |>.compContinuousLinearMap fun _ ↦ L) := by ext m; simp [map_sub]
  change ‖S.compContinuousMultilinearMap _ - S.compContinuousMultilinearMap _‖ ≤ _; rw [hsub]
  refine (norm_comp_smul_proj_le idx C hC _).trans <|
    (ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg (y₁ idx - y₂ idx)) fun m ↦ ?_).trans
      (norm_le_pi_norm (y₁ - y₂) idx)
  have hsin2 : ∀ r, iteratedFDeriv ℝ 2 Real.sin r m = -Real.sin r * (m 0 * m 1) := fun r ↦ by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv Real.sin = Real.cos from funext fun u ↦ (Real.hasDerivAt_sin u).deriv,
      Real.deriv_cos, Fin.prod_univ_two]; simp [smul_eq_mul, mul_comm]
  simp only [sub_apply, hsin2, Fin.prod_univ_two, Real.norm_eq_abs]
  rw [show -Real.sin (y₁ idx) * (m 0 * m 1) - -Real.sin (y₂ idx) * (m 0 * m 1) =
    -(Real.sin (y₁ idx) - Real.sin (y₂ idx)) * (m 0 * m 1) by ring, abs_mul, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le _ _) (by positivity)

private lemma isLipGamma_three_of_sin_combo (C₀ C₁ C₂ : G) (hC₀ : ‖C₀‖ ≤ 1) (hC₁ : ‖C₁‖ ≤ 1)
    (hC₂ : ‖C₂‖ ≤ 1) :
    IsLipGamma 3 3 (fun y : Fin 3 → ℝ ↦ C₀ + Real.sin (y 0) • C₁ - Real.sin (y 1) • C₂) := by
  have hord : lipGammaOrder 3 = 2 := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using lipGammaOrder_natCast_succ 2
  have hcd1 : ContDiff ℝ (2 : ℕ) (fun y : Fin 3 → ℝ ↦ Real.sin (y 0) • C₁) :=
    (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3))).smul contDiff_const
  have hcd2 : ContDiff ℝ (2 : ℕ) (fun y : Fin 3 → ℝ ↦ Real.sin (y 1) • C₂) :=
    (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (1 : Fin 3))).smul contDiff_const
  have hf_eq : ∀ (j : ℕ), j ≤ 2 → ∀ y : Fin 3 → ℝ,
      iteratedFDeriv ℝ j (fun z : Fin 3 → ℝ ↦ C₀ + Real.sin (z 0) • C₁ - Real.sin (z 1) • C₂) y =
        iteratedFDeriv ℝ j (fun _ : Fin 3 → ℝ ↦ C₀) y +
          iteratedFDeriv ℝ j (fun z : Fin 3 → ℝ ↦ Real.sin (z 0) • C₁) y -
          iteratedFDeriv ℝ j (fun z : Fin 3 → ℝ ↦ Real.sin (z 1) • C₂) y := fun j hj y ↦ by
    have hj' : (j : WithTop ℕ∞) ≤ (2 : ℕ) := by exact_mod_cast hj
    exact (iteratedFDeriv_sub_apply ((contDiff_const.add hcd1).of_le hj').contDiffAt
        (hcd2.of_le hj').contDiffAt).trans
      (congrArg (· - _) (iteratedFDeriv_add_apply (contDiff_const (c := C₀)).contDiffAt
        (hcd1.of_le hj').contDiffAt))
  refine ⟨by norm_num, by norm_num, by rw [hord]; exact (contDiff_const.add hcd1).sub hcd2,
    fun j hj y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · rw [hord] at hj; rw [hf_eq j hj y]
    have h0 : ‖iteratedFDeriv ℝ j (fun _ : Fin 3 → ℝ ↦ C₀) y‖ ≤ 1 := by
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero] using hC₀
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    have h1 := norm_iteratedFDeriv_sin_proj_smul_le 0 C₁ hC₁ j hj y
    have h2 := norm_iteratedFDeriv_sin_proj_smul_le 1 C₂ hC₂ j hj y
    exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  · rw [hord, Nat.cast_ofNat, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one,
      hf_eq 2 le_rfl y₁, hf_eq 2 le_rfl y₂]
    simp only [iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0), Pi.zero_apply, zero_add]
    have h1 := norm_iteratedFDeriv_two_sin_proj_smul_sub_le 0 C₁ hC₁ y₁ y₂
    have h2 := norm_iteratedFDeriv_two_sin_proj_smul_sub_le 1 C₂ hC₂ y₁ y₂
    rw [show ∀ a b c d : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin 3 → ℝ) G,
        (a - b) - (c - d) = (a - c) - (b - d) from fun _ _ _ _ ↦ by abel]
    exact (norm_sub_le _ _).trans (by linarith [norm_nonneg (y₁ - y₂)])

end SinCombo

/-- `rotatingAreaVF` satisfies `IsLipGamma 3 3 rotatingAreaVF`. -/
theorem isLipGamma_rotatingAreaVF : IsLipGamma 3 3 rotatingAreaVF := by
  let C₀ : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0]
  let C₁ : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.proj 1]
  let C₂ : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.proj 0]
  rw [show rotatingAreaVF = fun y ↦ C₀ + Real.sin (y 0) • C₁ - Real.sin (y 1) • C₂ from
    funext fun _ ↦ rfl]
  exact isLipGamma_three_of_sin_combo C₀ C₁ C₂
    (norm_pi_clm_le fun i ↦ by
      fin_cases i <;> [exact norm_proj_le_one (0 : Fin 2);
        exact norm_proj_le_one (1 : Fin 2); simp])
    (norm_pi_clm_le fun i ↦ by fin_cases i <;> [simp; simp; exact norm_proj_le_one (1 : Fin 2)])
    (norm_pi_clm_le fun i ↦ by fin_cases i <;> [simp; simp; exact norm_proj_le_one (0 : Fin 2)])

/-- Explicit classical RDE solution for `rotatingAreaVF` driven by `rotatingWave n`. -/
noncomputable def rotatingWaveSol (n : ℕ) (t : ℝ) : Fin 3 → ℝ :=
  ![rotatingWave n t 0, rotatingWave n t 1,
    ∫ r in (0 : ℝ)..t,
      Real.sin (rotatingWave n r 0) * deriv (rotatingWave n) r 1 -
        Real.sin (rotatingWave n r 1) * deriv (rotatingWave n) r 0]

/-- Definitional unfolding of `rotatingWaveSol`. -/
lemma rotatingWaveSol_def (n : ℕ) (t : ℝ) :
    rotatingWaveSol n t = ![rotatingWave n t 0, rotatingWave n t 1,
      ∫ r in (0 : ℝ)..t,
        Real.sin (rotatingWave n r 0) * deriv (rotatingWave n) r 1 -
          Real.sin (rotatingWave n r 1) * deriv (rotatingWave n) r 0] := by rfl

/-- Initial value of `rotatingWaveSol n` at $t = 0$ vanishes. -/
@[simp, grind =]
theorem rotatingWaveSol_zero (n : ℕ) : rotatingWaveSol n 0 = 0 := by
  funext i; fin_cases i <;> simp [rotatingWaveSol_def]

private lemma continuous_rotatingArea_integrand (n : ℕ) :
    Continuous (fun r ↦ Real.sin (rotatingWave n r 0) * deriv (rotatingWave n) r 1 -
      Real.sin (rotatingWave n r 1) * deriv (rotatingWave n) r 0) :=
  have hx := contDiff_rotatingWave n
  ((Real.continuous_sin.comp ((continuous_apply 0).comp hx.continuous)).mul
    ((continuous_apply 1).comp (hx.continuous_deriv le_rfl))).sub
  ((Real.continuous_sin.comp ((continuous_apply 1).comp hx.continuous)).mul
    ((continuous_apply 0).comp (hx.continuous_deriv le_rfl)))

/-- `rotatingWaveSol n` solves `IsClassicalRDESolution rotatingAreaVF (rotatingWave n) 0 1 0`. -/
theorem isClassicalRDESolution_rotatingWaveSol (n : ℕ) :
    IsClassicalRDESolution rotatingAreaVF (rotatingWave n) 0 1 0 (rotatingWaveSol n) := by
  have hx := contDiff_rotatingWave n; have hg := continuous_rotatingArea_integrand n
  have h2_hd : ∀ t, HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s,
      Real.sin (rotatingWave n r 0) * deriv (rotatingWave n) r 1 -
        Real.sin (rotatingWave n r 1) * deriv (rotatingWave n) r 0)
      (Real.sin (rotatingWave n t 0) * deriv (rotatingWave n) t 1 -
        Real.sin (rotatingWave n t 1) * deriv (rotatingWave n) t 0) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, rotatingWaveSol_zero n, fun t _ ↦ ?_⟩
  · fin_cases i
    · exact contDiff_pi.mp hx 0
    · exact contDiff_pi.mp hx 1
    · change ContDiff ℝ 1 (fun s ↦ ∫ r in (0 : ℝ)..s,
        Real.sin (rotatingWave n r 0) * deriv (rotatingWave n) r 1 -
          Real.sin (rotatingWave n r 1) * deriv (rotatingWave n) r 0)
      rw [contDiff_one_iff_deriv]
      exact ⟨fun t ↦ (h2_hd t).differentiableAt,
        by rw [show deriv _ = _ from funext fun t ↦ (h2_hd t).deriv]; exact hg⟩
  · exact (hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa [rotatingWaveSol_def] using hasDerivAt_coord_of_contDiff hx 0 t
      · simpa [rotatingWaveSol_def] using hasDerivAt_coord_of_contDiff hx 1 t
      · simpa [rotatingWaveSol_def] using h2_hd t).deriv

private lemma abs_sin_sub_self_le (u : ℝ) : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
  have hpos : ∀ x : ℝ, 0 < x → |Real.sin x - x| ≤ x ^ 3 / 6 := fun x hx ↦ by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_le hx.le)), neg_sub]
    linarith [Real.sin_gt_sub_cube hx]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h := hpos (-u) (neg_pos.mpr hu)
    rw [Real.sin_neg, show -Real.sin u - -u = -(Real.sin u - u) by ring, abs_neg] at h
    simpa only [abs_of_neg hu] using h
  · simp
  · simpa only [abs_of_pos hu] using hpos u hu

private lemma rotatingWave_area_integrand (n : ℕ) (r : ℝ) :
    rotatingWave n r 0 * deriv (rotatingWave n) r 1 -
      rotatingWave n r 1 * deriv (rotatingWave n) r 0 =
      1 - Real.cos (((n + 1 : ℝ) ^ 2) * r) := by
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [(hasDerivAt_rotatingWave n r).deriv]
  simp only [rotatingWave_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hpos]; nlinarith [Real.cos_sq_add_sin_sq (((n + 1 : ℝ) ^ 2) * r)]

private lemma integral_one_sub_cos_sq (n : ℕ) :
    ∫ r in (0 : ℝ)..1, (1 - Real.cos (((n + 1 : ℝ) ^ 2) * r)) =
      1 - Real.sin ((n + 1 : ℝ) ^ 2) / (n + 1 : ℝ) ^ 2 := by
  have hpos : (n + 1 : ℝ) ^ 2 ≠ 0 := by positivity
  have hcos : Continuous (fun r : ℝ ↦ Real.cos (((n + 1 : ℝ) ^ 2) * r)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcos.intervalIntegrable 0 1),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_comp_mul_left (f := Real.cos) hpos, integral_cos]
  simp [div_eq_inv_mul]

private lemma tendsto_one_sub_sin_sq_div_sq :
    Tendsto (fun n : ℕ ↦ 1 - Real.sin ((n + 1 : ℝ) ^ 2) / (n + 1 : ℝ) ^ 2) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n : ℕ ↦ Real.sin ((n + 1 : ℝ) ^ 2) / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun n ↦ by
      have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos.le).trans
        (one_div_le_one_div_of_le (by positivity) (by nlinarith)))
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_zero] using tendsto_const_nhds.sub hzero

/-- **Exact level-$2$ Lévy area of Lyons's rotating plane wave**:
$S^{(2)}(x_n)_{0, 1}^{0, 1} - S^{(2)}(x_n)_{0, 1}^{1, 0} \to 1 \ne 0$. -/
theorem tendsto_rotatingWave_levyArea :
    Tendsto (fun n ↦ smoothSignatureLevel (rotatingWave n) 2 0 1 ![0, 1] -
      smoothSignatureLevel (rotatingWave n) 2 0 1 ![1, 0]) atTop (𝓝 1) := by
  have hval : ∀ n, smoothSignatureLevel (rotatingWave n) 2 0 1 ![0, 1] -
      smoothSignatureLevel (rotatingWave n) 2 0 1 ![1, 0] =
      1 - Real.sin ((n + 1 : ℝ) ^ 2) / (n + 1 : ℝ) ^ 2 := fun n ↦ by
    have hx := contDiff_rotatingWave n
    have hc1 : Continuous (fun r ↦ rotatingWave n r 0 * deriv (rotatingWave n) r 1) :=
      ((continuous_apply 0).comp hx.continuous).mul
        ((continuous_apply 1).comp (hx.continuous_deriv le_rfl))
    have hc2 : Continuous (fun r ↦ rotatingWave n r 1 * deriv (rotatingWave n) r 0) :=
      ((continuous_apply 1).comp hx.continuous).mul
        ((continuous_apply 0).comp (hx.continuous_deriv le_rfl))
    have h1 : ∀ r, smoothSignatureLevel (rotatingWave n) 1 0 r
        (fun i ↦ (![0, 1] : Fin 2 → Fin 2) i.castSucc) *
        deriv (rotatingWave n) r ((![0, 1] : Fin 2 → Fin 2) (Fin.last 1)) =
        rotatingWave n r 0 * deriv (rotatingWave n) r 1 := fun r ↦ by
      rw [smoothSignatureLevel_one hx]; simp
    have h2 : ∀ r, smoothSignatureLevel (rotatingWave n) 1 0 r
        (fun i ↦ (![1, 0] : Fin 2 → Fin 2) i.castSucc) *
        deriv (rotatingWave n) r ((![1, 0] : Fin 2 → Fin 2) (Fin.last 1)) =
        rotatingWave n r 1 * deriv (rotatingWave n) r 0 := fun r ↦ by
      rw [smoothSignatureLevel_one hx]; simp
    rw [smoothSignatureLevel_succ, smoothSignatureLevel_succ]
    simp_rw [h1, h2]
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    simpa only [rotatingWave_area_integrand] using integral_one_sub_cos_sq n
  simp_rw [hval]; exact tendsto_one_sub_sin_sq_div_sq

/-- **Rotating plane wave terminal-value discontinuity**: for `rotatingAreaVF` at $y_0 = 0$,
$y_n(1)_2 \to 1$ while $x_n \to 0$ uniformly on $[0, 1]$. -/
theorem lyons_rotatingPlaneWave_supNorm_discontinuity :
    Tendsto (fun n ↦ rotatingWaveSol n 1 2) atTop (𝓝 1) := by
  have hdiff : ∀ n,
      |rotatingWaveSol n 1 2 - (1 - Real.sin ((n + 1 : ℝ) ^ 2) / (n + 1 : ℝ) ^ 2)| ≤
        (3 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hcB : Continuous (fun r ↦ 1 - Real.cos (((n + 1 : ℝ) ^ 2) * r)) :=
      continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [show rotatingWaveSol n 1 2 = ∫ r in (0 : ℝ)..1,
        (Real.sin (rotatingWave n r 0) * deriv (rotatingWave n) r 1 -
          Real.sin (rotatingWave n r 1) * deriv (rotatingWave n) r 0) from rfl,
      ← integral_one_sub_cos_sq n,
      ← intervalIntegral.integral_sub ((continuous_rotatingArea_integrand n).intervalIntegrable 0 1)
        (hcB.intervalIntegrable 0 1), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (3 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) fun r _ ↦ ?_).trans_eq (by simp)
    rw [← rotatingWave_area_integrand n r]
    set x := rotatingWave n r; set d := deriv (rotatingWave n) r
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hd : d = ![-(n + 1 : ℝ) * Real.sin (((n + 1 : ℝ) ^ 2) * r),
        (n + 1 : ℝ) * Real.cos (((n + 1 : ℝ) ^ 2) * r)] := (hasDerivAt_rotatingWave n r).deriv
    have hx0 : |x 0| ≤ 2 / (n + 1 : ℝ) := (norm_le_pi_norm x 0).trans (norm_rotatingWave_le n r)
    have hx1 : |x 1| ≤ 1 / (n + 1 : ℝ) := by
      change |Real.sin (((n + 1 : ℝ) ^ 2) * r) / (n + 1 : ℝ)| ≤ 1 / (n + 1 : ℝ)
      rw [abs_div, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos.le
    have hd0 : |d 0| ≤ (n + 1 : ℝ) := by
      rw [hd]; change |-(n + 1 : ℝ) * Real.sin (((n + 1 : ℝ) ^ 2) * r)| ≤ (n + 1 : ℝ)
      rw [abs_mul, abs_neg, abs_of_pos hpos]
      exact mul_le_of_le_one_right hpos.le (Real.abs_sin_le_one _)
    have hd1 : |d 1| ≤ (n + 1 : ℝ) := by
      rw [hd]; change |(n + 1 : ℝ) * Real.cos (((n + 1 : ℝ) ^ 2) * r)| ≤ (n + 1 : ℝ)
      rw [abs_mul, abs_of_pos hpos]
      exact mul_le_of_le_one_right hpos.le (Real.abs_cos_le_one _)
    have he0 : |Real.sin (x 0) - x 0| ≤ 4 / (3 * (n + 1 : ℝ) ^ 3) :=
      (abs_sin_sub_self_le _).trans <|
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx0 3) (by norm_num)).trans_eq
          (by field_simp [hpos.ne']; ring)
    have he1 : |Real.sin (x 1) - x 1| ≤ 1 / (6 * (n + 1 : ℝ) ^ 3) :=
      (abs_sin_sub_self_le _).trans <|
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx1 3) (by norm_num)).trans_eq
          (by field_simp [hpos.ne'])
    rw [show (Real.sin (x 0) * d 1 - Real.sin (x 1) * d 0) - (x 0 * d 1 - x 1 * d 0) =
      (Real.sin (x 0) - x 0) * d 1 - (Real.sin (x 1) - x 1) * d 0 by ring, Real.norm_eq_abs]
    calc |(Real.sin (x 0) - x 0) * d 1 - (Real.sin (x 1) - x 1) * d 0|
        ≤ |Real.sin (x 0) - x 0| * |d 1| + |Real.sin (x 1) - x 1| * |d 0| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (4 / (3 * (n + 1 : ℝ) ^ 3)) * (n + 1 : ℝ) +
            (1 / (6 * (n + 1 : ℝ) ^ 3)) * (n + 1 : ℝ) :=
          add_le_add (mul_le_mul he0 hd1 (abs_nonneg _) (by positivity))
            (mul_le_mul he1 hd0 (abs_nonneg _) (by positivity))
      _ = (3 / 2 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp [hpos.ne']; ring
      _ ≤ (3 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos (by nlinarith)) (by norm_num)
  have hrem : Tendsto (fun n : ℕ ↦
      rotatingWaveSol n 1 2 - (1 - Real.sin ((n + 1 : ℝ) ^ 2) / (n + 1 : ℝ) ^ 2)) atTop (𝓝 0) :=
    squeeze_zero_norm hdiff <| by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 / 2 : ℝ)
  simpa only [sub_add_cancel, zero_add] using hrem.add tendsto_one_sub_sin_sq_div_sq

/-- **No continuous supremum-norm Itô map**: no continuous map
$\Psi : C([0, 1], \mathbb{R}^2) \to \mathbb{R}^3$ agrees with classical RDE terminal values for
`rotatingAreaVF` at $y_0 = 0$. -/
theorem not_exists_continuous_supNorm_itoMap :
    ¬ ∃ Ψ : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) → (Fin 3 → ℝ),
        Continuous Ψ ∧
        ∀ (x : ℝ → Fin 2 → ℝ) (hx : ContDiff ℝ 1 x) (y : ℝ → Fin 3 → ℝ),
          IsClassicalRDESolution rotatingAreaVF x 0 1 0 y →
          Ψ ⟨fun t ↦ x t.1, hx.continuous.comp continuous_subtype_val⟩ = y 1 := by
  rintro ⟨Ψ, hΨ_cont, hΨ_sol⟩
  let xn : ℕ → C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) := fun n ↦
    ⟨fun t ↦ rotatingWave n t.1, (contDiff_rotatingWave n).continuous.comp continuous_subtype_val⟩
  let x0 : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) := ⟨fun _ ↦ 0, continuous_const⟩
  have hxn_tend : Tendsto xn atTop (𝓝 x0) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]; intro ε hε
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    filter_upwards [(tendsto_order.mp h2).2 ε hε] with n hn t
    rw [dist_comm, dist_eq_norm]
    simpa only [x0, xn, ContinuousMap.coe_mk, sub_zero] using lt_of_le_of_lt
      (by simpa only [mul_one_div] using norm_rotatingWave_le n t.1) hn
  have hΨ0 : Ψ x0 = 0 := hΨ_sol (fun _ ↦ 0) contDiff_const (fun _ ↦ 0)
    ⟨contDiff_const, rfl, fun t _ ↦ by
      funext i; fin_cases i <;> simp [deriv_const, rotatingAreaVF_apply]⟩
  have hΨn : ∀ n, Ψ (xn n) = rotatingWaveSol n 1 := fun n ↦
    hΨ_sol (rotatingWave n) (contDiff_rotatingWave n) (rotatingWaveSol n)
      (isClassicalRDESolution_rotatingWaveSol n)
  have hlim0 : Tendsto (fun n ↦ (Ψ (xn n)) 2) atTop (𝓝 0) := by
    have h := ((continuous_apply (2 : Fin 3)).comp hΨ_cont).continuousAt.tendsto.comp hxn_tend
    change Tendsto (fun n ↦ (Ψ (xn n)) 2) atTop (𝓝 ((Ψ x0) 2)) at h
    simpa only [hΨ0, Pi.zero_apply] using h
  exact zero_ne_one (tendsto_nhds_unique hlim0
    (by simpa only [hΨn] using lyons_rotatingPlaneWave_supNorm_discontinuity))

/-- Globally bounded $\mathrm{Lip}(1/2)$ Peano vector field
$V(y)(v) = 2\sqrt{\min(|y_0|, 1)}\,v$. -/
noncomputable def peanoSqrtVF (y : Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  (2 * Real.sqrt (min |y 0| 1)) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)

/-- Definitional unfolding of `peanoSqrtVF`. -/
lemma peanoSqrtVF_def (y : Fin 1 → ℝ) :
    peanoSqrtVF y = (2 * Real.sqrt (min |y 0| 1)) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by rfl

/-- Evaluation of `peanoSqrtVF y` on tangent vector $v$. -/
@[simp, grind =]
theorem peanoSqrtVF_apply (y v : Fin 1 → ℝ) :
    peanoSqrtVF y v = (2 * Real.sqrt (min |y 0| 1)) • v := by rfl

private lemma abs_sqrt_sub_sqrt_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u - v| := by
  refine Real.le_sqrt_of_sq_le ?_; rw [sq_abs]
  have hle : |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt u + Real.sqrt v :=
    abs_le.mpr ⟨by linarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v],
      by linarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]⟩
  calc (Real.sqrt u - Real.sqrt v) ^ 2
      = |Real.sqrt u - Real.sqrt v| * |Real.sqrt u - Real.sqrt v| := by rw [← sq, sq_abs]
    _ ≤ |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = |u - v| := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)), ← abs_mul,
          show (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) =
            Real.sqrt u ^ 2 - Real.sqrt v ^ 2 by ring, Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- **Sharpness (under standard Lean axioms) 2 (Peano non-uniqueness for $\gamma = 1/2 < 1 = p$)**:
`peanoSqrtVF` satisfies `IsLipGamma (1 / 2) 2 peanoSqrtVF`, yet for $x(t) = t$ on $[0, 1]$ and
$y_0 = 0$, both $0$ and $t \mapsto t^2$ are classical RDE solutions differing at $t = 1$. -/
theorem exists_nonunique_rde_of_lipGamma_lt_one :
    IsLipGamma (1 / 2) 2 peanoSqrtVF ∧
      ∃ y₁ y₂ : ℝ → Fin 1 → ℝ,
        IsClassicalRDESolution peanoSqrtVF (fun t _ ↦ t) 0 1 0 y₁ ∧
        IsClassicalRDESolution peanoSqrtVF (fun t _ ↦ t) 0 1 0 y₂ ∧ y₁ 1 ≠ y₂ 1 := by
  have hord : lipGammaOrder (1 / 2) = 0 := by
    rw [lipGammaOrder_def]
    have hc : ⌈(1 / 2 : ℝ)⌉₊ = 1 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num); omega
  have hid : ‖ContinuousLinearMap.id ℝ (Fin 1 → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hlip : IsLipGamma (1 / 2) 2 peanoSqrtVF := by
    refine ⟨by norm_num, by norm_num, ?_, fun j hj y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
    · rw [hord]; exact contDiff_zero.mpr <| (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_abs.comp (continuous_apply 0)).min continuous_const))).smul continuous_const
    · rw [hord, Nat.le_zero] at hj; subst hj
      rw [norm_iteratedFDeriv_zero, peanoSqrtVF_def, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _))
        zero_le_two) hid (norm_nonneg _) (by positivity)).trans_eq (by simp)
    · rw [hord, Nat.cast_zero, sub_zero]
      refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (peanoSqrtVF y₁ -
        peanoSqrtVF y₂)) fun _ ↦ by simp).trans ?_
      rw [peanoSqrtVF_def, peanoSqrtVF_def,
        ← sub_smul (2 * Real.sqrt (min |y₁ 0| 1)) (2 * Real.sqrt (min |y₂ 0| 1))
          (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)), norm_smul,
        Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
      have hmin : |min |y₁ 0| 1 - min |y₂ 0| 1| ≤ ‖y₁ - y₂‖ :=
        ((abs_min_sub_min_le_max |y₁ 0| 1 |y₂ 0| 1).trans_eq (by simp)).trans
          ((abs_abs_sub_abs_le _ _).trans (norm_le_pi_norm (y₁ - y₂) 0))
      have hsqrt : |Real.sqrt (min |y₁ 0| 1) - Real.sqrt (min |y₂ 0| 1)| ≤
          ‖y₁ - y₂‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (abs_sqrt_sub_sqrt_le (le_min (abs_nonneg _) zero_le_one)
          (le_min (abs_nonneg _) zero_le_one)).trans (Real.sqrt_le_sqrt hmin)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt zero_le_two) hid (norm_nonneg _)
        (by positivity)).trans_eq (mul_one _)
  have hdx : ∀ t : ℝ, deriv (fun r (_ : Fin 1) ↦ r) t = fun _ ↦ 1 := fun t ↦
    (hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id t).deriv
  refine ⟨hlip, fun _ _ ↦ 0, fun t _ ↦ t ^ 2,
    ⟨contDiff_const, rfl, fun t _ ↦ by simp [deriv_const, peanoSqrtVF_apply]⟩,
    ⟨contDiff_pi.mpr fun _ ↦ contDiff_id.pow 2, by funext i; simp, fun t ht ↦ ?_⟩,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0⟩
  have hdy : HasDerivAt (fun r (_ : Fin 1) ↦ r ^ 2) (fun _ ↦ 2 * t) t :=
    hasDerivAt_pi.mpr fun _ ↦ (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
  rw [hdy.deriv, hdx t]; funext i
  simp [peanoSqrtVF_apply, abs_of_nonneg (sq_nonneg t),
    min_eq_left (show t ^ 2 ≤ 1 by nlinarith [ht.1, ht.2]), Real.sqrt_sq ht.1]

end StandardAxiomsSharpness

end ProbabilityTheory
