/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Lipschitz–Killing Curvature Densities and Weyl Intrinsic Volumes

Pure-formalization in Lean with standard axioms of the Lipschitz–Killing curvature densities
$K_i^M(x)$ and Weyl intrinsic volumes $V_i(M) = \int_M K_i^M\,d\mu_g$ on finite-dimensional smooth
Riemannian manifolds, together with Weyl's general-basis coupling formula, $O(n)$-invariance,
$C^\infty$-smoothness and integrability, elementary degree evaluations ($i > n$, odd $n - i$,
$i = n$, $i = n - 2$, $i = 0$ matching `TauCeti.chernGaussBonnetDensity`), Riemannian isometry
invariance, constant metric-rescaling laws, and flat-curvature vanishing.

## Main declarations

- `PaperLib.Riemannian.lipschitzKillingDensity`: the $i$-th Lipschitz–Killing curvature density
  $K_i^M(x)$, with unfolding `PaperLib.Riemannian.lipschitzKillingDensity_def` and vanishing lemmas
  `PaperLib.Riemannian.lipschitzKillingDensity_of_gt_finrank`,
  `PaperLib.Riemannian.lipschitzKillingDensity_of_odd_sub`.
- `PaperLib.Riemannian.basisRaisedCurvature`,
  `PaperLib.Riemannian.lipschitzKillingDensity_eq_of_basis`,
  `PaperLib.Riemannian.lipschitzKillingDensity_eq_of_orthonormalBasis`: raised-index curvature
  components in an arbitrary tangent-space basis, Weyl's general-basis coupling identity via
  Cauchy–Binet, and full $O(n)$-orthonormal-basis independence.
- `PaperLib.Riemannian.contMDiff_lipschitzKillingDensity`,
  `PaperLib.Riemannian.continuous_lipschitzKillingDensity`,
  `PaperLib.Riemannian.integrable_lipschitzKillingDensity`: global $C^\infty$ smoothness,
  continuity, and integrability on compact manifolds.
- `PaperLib.Riemannian.weylIntrinsicVolume`: the $i$-th Weyl intrinsic volume $V_i(M)$, with
  `PaperLib.Riemannian.weylIntrinsicVolume_def`,
  `PaperLib.Riemannian.weylIntrinsicVolume_of_gt_finrank`, and
  `PaperLib.Riemannian.weylIntrinsicVolume_of_odd_sub`.
- `PaperLib.Riemannian.lipschitzKillingDensity_self`,
  `PaperLib.Riemannian.weylIntrinsicVolume_self`,
  `PaperLib.Riemannian.lipschitzKillingDensity_sub_two`,
  `PaperLib.Riemannian.weylIntrinsicVolume_sub_two`,
  `PaperLib.Riemannian.lipschitzKillingDensity_zero_eq_chernGaussBonnetDensity`: elementary degree
  identities.
- `PaperLib.Riemannian.lipschitzKillingDensity_map_of_riemannianIsometry`,
  `PaperLib.Riemannian.weylIntrinsicVolume_eq_of_riemannianIsometry`: Riemannian isometry invariance
  across arbitrary model spaces.
- `PaperLib.Riemannian.lipschitzKillingDensity_rescale_const`,
  `PaperLib.Riemannian.weylIntrinsicVolume_rescale_const`: homothety scaling laws under constant
  rescaling `g ↦ c g` (`0 < c`).
- `PaperLib.Riemannian.lipschitzKillingDensity_eq_zero_of_curvatureTensor_eq_zero`,
  `PaperLib.Riemannian.weylIntrinsicVolume_eq_zero_of_curvatureTensor_eq_zero`,
  `PaperLib.Riemannian.lipschitzKillingDensity_model_space`,
  `PaperLib.Riemannian.weylIntrinsicVolume_model_space`: flat curvature and Euclidean benchmarks.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle MeasureTheory Module Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

namespace PaperLib.Riemannian

/-! ### 1. Definition and General-Basis Weyl Coupling Formula -/

section LipschitzKillingDensity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The `i`-th **Lipschitz–Killing curvature density** `K_i^M(x)` of a smooth Riemannian manifold
`M`: `0` when `i > dim E` or `dim E - i` is odd, and when `i ≤ dim E` with `dim E - i = 2r`,
`(2^{3r} π^r r!)⁻¹ ∑_{τ, σ} sgn(σ) ∏_{a=0}^{r-1} ⟪R_x(e_{τ(σ(2a))}, e_{τ(σ(2a+1))})
e_{τ(2a+1)}, e_{τ(2a)}⟫` in an orthonormal basis of `T_x M`. -/
def lipschitzKillingDensity (i : ℕ) (x : M) : ℝ :=
  if h : i ≤ Module.finrank ℝ E ∧ Even (Module.finrank ℝ E - i) then
    let r := (Module.finrank ℝ E - i) / 2
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
      ∑ τ : Fin (2 * r) ↪ Fin (Module.finrank ℝ (TangentSpace I x)),
        ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
          ∏ a : Fin r, ⟪(leviCivitaConnection I M).curvatureTensor x
            (b (τ (σ ⟨2 * a.1, by omega⟩))) (b (τ (σ ⟨2 * a.1 + 1, by omega⟩)))
            (b (τ ⟨2 * a.1 + 1, by omega⟩)), b (τ ⟨2 * a.1, by omega⟩)⟫_ℝ
  else 0

/-- Definitional unfolding of `PaperLib.Riemannian.lipschitzKillingDensity`. -/
theorem lipschitzKillingDensity_def (i : ℕ) (x : M) :
    lipschitzKillingDensity I M i x =
      if _ : i ≤ Module.finrank ℝ E ∧ Even (Module.finrank ℝ E - i) then
        let r := (Module.finrank ℝ E - i) / 2
        let b := stdOrthonormalBasis ℝ (TangentSpace I x)
        (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
          ∑ τ : Fin (2 * r) ↪ Fin (Module.finrank ℝ (TangentSpace I x)),
            ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
              ∏ a : Fin r, ⟪(leviCivitaConnection I M).curvatureTensor x
                (b (τ (σ ⟨2 * a.1, by omega⟩))) (b (τ (σ ⟨2 * a.1 + 1, by omega⟩)))
                (b (τ ⟨2 * a.1 + 1, by omega⟩)), b (τ ⟨2 * a.1, by omega⟩)⟫_ℝ
      else 0 := by
  rfl

/-- Above the manifold dimension, the Lipschitz–Killing curvature density vanishes. -/
@[simp, grind =]
theorem lipschitzKillingDensity_of_gt_finrank {i : ℕ} (hi : Module.finrank ℝ E < i) (x : M) :
    lipschitzKillingDensity I M i x = 0 := by
  rw [lipschitzKillingDensity_def, dite_eq_right (fun h ↦ by omega)]

/-- Whenever `dim E - i` is odd, the Lipschitz–Killing curvature density vanishes. -/
@[simp, grind =]
theorem lipschitzKillingDensity_of_odd_sub {i : ℕ} (hi : Odd (Module.finrank ℝ E - i)) (x : M) :
    lipschitzKillingDensity I M i x = 0 := by
  rw [lipschitzKillingDensity_def, dite_eq_right (fun h ↦ (Nat.not_even_iff_odd.mpr hi) h.2)]

private theorem lipschitzKillingDensity_eq_of_sub {i r : ℕ} (hi : i ≤ Module.finrank ℝ E)
    (hsub : Module.finrank ℝ E - i = 2 * r) (x : M) :
    lipschitzKillingDensity I M i x =
      let b := stdOrthonormalBasis ℝ (TangentSpace I x)
      (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
        ∑ τ : Fin (2 * r) ↪ Fin (Module.finrank ℝ (TangentSpace I x)),
          ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
            ∏ a : Fin r, ⟪(leviCivitaConnection I M).curvatureTensor x
              (b (τ (σ ⟨2 * a.1, by omega⟩))) (b (τ (σ ⟨2 * a.1 + 1, by omega⟩)))
              (b (τ ⟨2 * a.1 + 1, by omega⟩)), b (τ ⟨2 * a.1, by omega⟩)⟫_ℝ := by
  have heven : Even (Module.finrank ℝ E - i) := ⟨r, by omega⟩
  have hr : (Module.finrank ℝ E - i) / 2 = r := by omega
  rw [lipschitzKillingDensity_def, dite_eq_left ⟨hi, heven⟩]
  subst hr
  rfl

/-- Raised-index Riemann curvature components `R^{cd}_{pq}(v) = ∑_{a,b} G^{ca} G^{db}
⟪R_x(v_a, v_b)v_q, v_p⟫` in an arbitrary tangent-space basis `v` with Gram matrix
`G_{ab} = ⟪v_a, v_b⟫`. -/
def basisRaisedCurvature {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (v : Module.Basis ι ℝ (TangentSpace I x)) (c d p q : ι) : ℝ :=
  let G : Matrix ι ι ℝ := Matrix.of fun a b ↦ ⟪v a, v b⟫_ℝ
  ∑ a : ι, ∑ b : ι, G⁻¹ c a * G⁻¹ d b *
    ⟪(leviCivitaConnection I M).curvatureTensor x (v a) (v b) (v q), v p⟫_ℝ

/-- Definitional unfolding of `PaperLib.Riemannian.basisRaisedCurvature`. -/
theorem basisRaisedCurvature_def {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (v : Module.Basis ι ℝ (TangentSpace I x)) (c d p q : ι) :
    basisRaisedCurvature I M x v c d p q =
      let G : Matrix ι ι ℝ := Matrix.of fun a b ↦ ⟪v a, v b⟫_ℝ
      ∑ a : ι, ∑ b : ι, G⁻¹ c a * G⁻¹ d b *
        ⟪(leviCivitaConnection I M).curvatureTensor x (v a) (v b) (v q), v p⟫_ℝ := by
  rfl

/-- In an orthonormal basis, the raised-index curvature components coincide with the covariant
curvature components `⟪R_x(b_c, b_d)b_q, b_p⟫`. -/
@[simp, grind =]
theorem basisRaisedCurvature_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (c d p q : ι) :
    basisRaisedCurvature I M x b.toBasis c d p q =
      ⟪(leviCivitaConnection I M).curvatureTensor x (b c) (b d) (b q), b p⟫_ℝ := by
  rw [basisRaisedCurvature_def]
  have hG : (Matrix.of fun a a' ↦ ⟪b a, b a'⟫_ℝ) = (1 : Matrix ι ι ℝ) :=
    Matrix.gram_eq_one_iff_orthonormal.mpr b.orthonormal
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hG, inv_one]
  simp [Matrix.one_apply]

private def pairEven {r : ℕ} (a : Fin r) : Fin (2 * r) := ⟨2 * a.1, by omega⟩

private def pairOdd {r : ℕ} (a : Fin r) : Fin (2 * r) := ⟨2 * a.1 + 1, by omega⟩

private def pairEquiv (r : ℕ) : Fin r × Fin 2 ≃ Fin (2 * r) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))

private theorem pairEquiv_apply {r : ℕ} (a : Fin r) :
    pairEquiv r (a, 0) = pairEven a ∧ pairEquiv r (a, 1) = pairOdd a :=
  ⟨Fin.ext (by simp [pairEquiv, pairEven, mul_comm]),
    Fin.ext (by simp [pairEquiv, pairOdd, mul_comm, add_comm])⟩

private def embeddingEquivPowersetCardProdPerm (m d : ℕ) :
    (Fin m ↪ Fin d) ≃ Set.powersetCard (Fin d) m × Equiv.Perm (Fin m) where
  toFun τ :=
    let s := Set.powersetCard.ofFinEmb m (Fin d) τ
    let e := Set.powersetCard.ofFinEmbEquiv.symm s
    have hrange : Set.range e = Set.range τ := Set.ext fun k ↦ by
      rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,
        Set.powersetCard.mem_ofFinEmb_iff_mem_range]
    ⟨s, (Equiv.ofInjective τ τ.injective).trans
      ((Set.equivOfEq hrange.symm).trans (Equiv.ofInjective e e.injective).symm)⟩
  invFun p := p.2.toEmbedding.trans (Set.powersetCard.ofFinEmbEquiv.symm p.1).toEmbedding
  left_inv τ := by
    refine Function.Embedding.ext fun k ↦ ?_
    dsimp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      RelEmbedding.coe_toEmbedding, Equiv.trans_apply, Set.equivOfEq_apply]
    exact Equiv.apply_ofInjective_symm
      (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmb m (Fin d) τ)).injective _
  right_inv p := by
    rcases p with ⟨s, p₀⟩
    have hs : Set.powersetCard.ofFinEmb m (Fin d)
        (p₀.toEmbedding.trans (Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding) = s := by
      refine SetLike.ext fun k ↦ ?_
      rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range,
        ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s k]
      simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨p₀ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨p₀.symm j, by simpa using hj⟩⟩
    apply Prod.ext hs
    refine Equiv.ext fun k ↦ ?_
    have he : Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofFinEmb m (Fin d)
          (p₀.toEmbedding.trans (Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding)) =
        Set.powersetCard.ofFinEmbEquiv.symm s := by rw [hs]
    dsimp only [Equiv.trans_apply, Set.equivOfEq_apply, Equiv.ofInjective_apply,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, RelEmbedding.coe_toEmbedding]
    set e' := Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmb m (Fin d)
        (p₀.toEmbedding.trans (Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding))
    apply (Set.powersetCard.ofFinEmbEquiv.symm s).injective
    refine Eq.trans (congrArg (fun f : Fin m ↪o Fin d ↦ f _) he.symm) ?_
    exact Equiv.apply_ofInjective_symm e'.injective _

private theorem embeddingEquivPowersetCardProdPerm_symm_apply (m d : ℕ)
    (s : Set.powersetCard (Fin d) m) (p₀ : Equiv.Perm (Fin m)) (k : Fin m) :
    (embeddingEquivPowersetCardProdPerm m d).symm (s, p₀) k =
      Set.powersetCard.ofFinEmbEquiv.symm s (p₀ k) := by
  rfl

private theorem cauchyBinet_coupling_sum {d m : ℕ} (C D : Matrix (Fin d) (Fin d) ℝ)
    (hCD : C * D = 1) (K : (Fin m → Fin d) → (Fin m → Fin d) → ℝ) :
    (∑ τ : Fin m ↪ Fin d, ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
        ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
          (∏ k : Fin m, D (τ (σ k)) (μ k)) * (∏ k : Fin m, C (α k) (τ k)) * K μ α) =
      ∑ τ : Fin m ↪ Fin d, ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
        K (fun k ↦ τ (σ k)) τ := by
  classical
  have h1 : (∑ τ : Fin m ↪ Fin d, ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
        ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
          (∏ k : Fin m, D (τ (σ k)) (μ k)) * (∏ k : Fin m, C (α k) (τ k)) * K μ α) =
      ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
        (∑ s : Set.powersetCard (Fin d) m,
          plucker (fun j k ↦ D k (μ j)) s * plucker (fun j k ↦ C (α j) k) s) * K μ α := by
    rw [← (embeddingEquivPowersetCardProdPerm m d).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    simp_rw [embeddingEquivPowersetCardProdPerm_symm_apply]
    have hperm (s : Set.powersetCard (Fin d) m) (p₁ : Equiv.Perm (Fin m)) :
        (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
            (∏ k : Fin m, D (Set.powersetCard.ofFinEmbEquiv.symm s (p₁ (σ k))) (μ k)) *
              (∏ k : Fin m, C (α k) (Set.powersetCard.ofFinEmbEquiv.symm s (p₁ k))) * K μ α) =
        ∑ p₂ : Equiv.Perm (Fin m), (Equiv.Perm.sign p₁ : ℝ) * (Equiv.Perm.sign p₂ : ℝ) *
          ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
            (∏ k : Fin m, D (Set.powersetCard.ofFinEmbEquiv.symm s (p₂ k)) (μ k)) *
              (∏ k : Fin m, C (α k) (Set.powersetCard.ofFinEmbEquiv.symm s (p₁ k))) * K μ α := by
      refine (Equiv.sum_comp (Equiv.mulLeft p₁⁻¹) _).symm.trans ?_
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      have hmul (k : Fin m) : p₁ ((Equiv.mulLeft p₁⁻¹) p₂ k) = p₂ k :=
        p₁.apply_symm_apply (p₂ k)
      simp_rw [hmul]
      simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.sign_inv]
    simp_rw [hperm]
    have hswap (s : Set.powersetCard (Fin d) m) :
        (∑ p₁ : Equiv.Perm (Fin m), ∑ p₂ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign p₁ : ℝ) * (Equiv.Perm.sign p₂ : ℝ) *
            ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
              (∏ k : Fin m, D (Set.powersetCard.ofFinEmbEquiv.symm s (p₂ k)) (μ k)) *
                (∏ k : Fin m, C (α k) (Set.powersetCard.ofFinEmbEquiv.symm s (p₁ k))) *
                K μ α) =
        ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
          (plucker (fun j k ↦ D k (μ j)) s * plucker (fun j k ↦ C (α j) k) s) * K μ α := by
      have hstep (p₁ p₂ : Equiv.Perm (Fin m)) :
          (Equiv.Perm.sign p₁ : ℝ) * (Equiv.Perm.sign p₂ : ℝ) *
            ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
              (∏ k : Fin m, D (Set.powersetCard.ofFinEmbEquiv.symm s (p₂ k)) (μ k)) *
                (∏ k : Fin m, C (α k) (Set.powersetCard.ofFinEmbEquiv.symm s (p₁ k))) *
                K μ α =
          ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
            (Equiv.Perm.sign p₁ : ℝ) * (Equiv.Perm.sign p₂ : ℝ) *
              ((∏ k : Fin m, D (Set.powersetCard.ofFinEmbEquiv.symm s (p₂ k)) (μ k)) *
                (∏ k : Fin m, C (α k) (Set.powersetCard.ofFinEmbEquiv.symm s (p₁ k))) *
                K μ α) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ ↦ Finset.mul_sum _ _ _
      have h23 (p₁ : Equiv.Perm (Fin m)) :
          (∑ p₂ : Equiv.Perm (Fin m), ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
            (Equiv.Perm.sign p₁ : ℝ) * (Equiv.Perm.sign p₂ : ℝ) *
              ((∏ k : Fin m, D (Set.powersetCard.ofFinEmbEquiv.symm s (p₂ k)) (μ k)) *
                (∏ k : Fin m, C (α k) (Set.powersetCard.ofFinEmbEquiv.symm s (p₁ k))) *
                K μ α)) =
          ∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d, ∑ p₂ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign p₁ : ℝ) * (Equiv.Perm.sign p₂ : ℝ) *
              ((∏ k : Fin m, D (Set.powersetCard.ofFinEmbEquiv.symm s (p₂ k)) (μ k)) *
                (∏ k : Fin m, C (α k) (Set.powersetCard.ofFinEmbEquiv.symm s (p₁ k))) *
                K μ α) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
      simp_rw [hstep, h23]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hdetD : (∑ p₂ : Equiv.Perm (Fin m), (Equiv.Perm.sign p₂ : ℝ) *
            ∏ k : Fin m, D (Set.powersetCard.ofFinEmbEquiv.symm s (p₂ k)) (μ k)) =
          plucker (fun j k ↦ D k (μ j)) s := by
        rw [plucker_apply, ← Matrix.det_transpose, Matrix.det_apply]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul]
        simp only [Matrix.transpose_apply, Matrix.of_apply]
      have hdetC : (∑ p₁ : Equiv.Perm (Fin m), (Equiv.Perm.sign p₁ : ℝ) *
            ∏ k : Fin m, C (α k) (Set.powersetCard.ofFinEmbEquiv.symm s (p₁ k))) =
          plucker (fun j k ↦ C (α j) k) s := by
        rw [plucker_apply, ← Matrix.det_transpose, Matrix.det_apply]
        refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul]
        simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [← hdetD, ← hdetC, mul_comm (∑ p₂, _), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      ring
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_mul]
  rw [h1]
  have hcb (μ α : Fin m → Fin d) :
      (∑ s : Set.powersetCard (Fin d) m,
        plucker (fun j k ↦ D k (μ j)) s * plucker (fun j k ↦ C (α j) k) s) =
      (Matrix.of fun j l : Fin m ↦ if μ j = α l then (1 : ℝ) else 0).det := by
    rw [← det_mul_transpose_eq_sum_plucker_mul]
    congr 1
    ext j l
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    have hentry : (∑ k : Fin d, D k (μ j) * C (α l) k) = (C * D) (α l) (μ j) := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hentry, hCD, Matrix.one_apply]
    by_cases h : μ j = α l <;> simp [h, eq_comm]
  simp_rw [hcb]
  have hinj : (∑ μ : Fin m → Fin d, ∑ α : Fin m → Fin d,
        (Matrix.of fun j l : Fin m ↦ if μ j = α l then (1 : ℝ) else 0).det * K μ α) =
      ∑ τ' : Fin m ↪ Fin d, ∑ α : Fin m → Fin d,
        (Matrix.of fun j l : Fin m ↦ if τ' j = α l then (1 : ℝ) else 0).det * K τ' α := by
    rw [← Fintype.sum_subtype_add_sum_subtype Function.Injective
      (fun μ ↦ ∑ α : Fin m → Fin d,
        (Matrix.of fun j l : Fin m ↦ if μ j = α l then (1 : ℝ) else 0).det * K μ α)]
    have hzero : (∑ μ : {μ : Fin m → Fin d // ¬ Function.Injective μ}, ∑ α : Fin m → Fin d,
        (Matrix.of fun j l : Fin m ↦ if μ.1 j = α l then (1 : ℝ) else 0).det * K μ.1 α) = 0 := by
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      obtain ⟨j₁, j₂, hjeq, hjne⟩ := Function.not_injective_iff.mp μ.2
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [Matrix.det_zero_of_row_eq hjne (funext fun l ↦ by simp [hjeq]), zero_mul]
    rw [hzero, add_zero, ← (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Fin d)).symm.sum_comp]
    rfl
  rw [hinj]
  have hcol (τ' : Fin m ↪ Fin d) :
      (∑ α : Fin m → Fin d,
        (Matrix.of fun j l : Fin m ↦ if τ' j = α l then (1 : ℝ) else 0).det * K τ' α) =
      ∑ ρ : Equiv.Perm (Fin m), (Equiv.Perm.sign ρ : ℝ) * K τ' (fun k ↦ τ' (ρ k)) := by
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hprod (α : Fin m → Fin d) :
        (∏ j : Fin m, if τ' (ρ j) = α j then (1 : ℝ) else 0) =
          if α = fun k ↦ τ' (ρ k) then (1 : ℝ) else 0 := by
      by_cases hα : α = fun k ↦ τ' (ρ k)
      · subst hα; simp
      · rw [ite_eq_right hα]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right (Ne.symm hj))
    simp only [Matrix.of_apply, mul_assoc, hprod, ite_mul, one_mul, zero_mul]
    rw [← Finset.mul_sum]
    simp [Finset.sum_ite_eq']
  simp_rw [hcol]
  let E_perm : (Fin m ↪ Fin d) × Equiv.Perm (Fin m) ≃
      (Fin m ↪ Fin d) × Equiv.Perm (Fin m) :=
    { toFun := fun p ↦ (p.2.toEmbedding.trans p.1, p.2⁻¹)
      invFun := fun p ↦ (p.2.toEmbedding.trans p.1, p.2⁻¹)
      left_inv := fun ⟨τ', ρ⟩ ↦ Prod.ext (by ext k; simp) (inv_inv ρ)
      right_inv := fun ⟨τ'', σ''⟩ ↦ Prod.ext (by ext k; simp) (inv_inv σ'') }
  have hL :
      (∑ τ' : Fin m ↪ Fin d, ∑ ρ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign ρ : ℝ) * K τ' (fun k ↦ τ' (ρ k))) =
      ∑ p : (Fin m ↪ Fin d) × Equiv.Perm (Fin m),
        (Equiv.Perm.sign p.2 : ℝ) * K p.1 (fun k ↦ p.1 (p.2 k)) :=
    (Fintype.sum_prod_type (fun p : (Fin m ↪ Fin d) × Equiv.Perm (Fin m) ↦
      (Equiv.Perm.sign p.2 : ℝ) * K p.1 (fun k ↦ p.1 (p.2 k)))).symm
  have hR :
      (∑ τ : Fin m ↪ Fin d, ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℝ) * K (fun k ↦ τ (σ k)) τ) =
      ∑ p : (Fin m ↪ Fin d) × Equiv.Perm (Fin m),
        (Equiv.Perm.sign p.2 : ℝ) * K (fun k ↦ p.1 (p.2 k)) p.1 :=
    (Fintype.sum_prod_type (fun p : (Fin m ↪ Fin d) × Equiv.Perm (Fin m) ↦
      (Equiv.Perm.sign p.2 : ℝ) * K (fun k ↦ p.1 (p.2 k)) p.1)).symm
  rw [hL, hR, ← E_perm.sum_comp]
  refine Finset.sum_congr rfl fun ⟨τ', ρ⟩ _ ↦ ?_
  simp [E_perm]
  rfl

private theorem basisRaisedCurvature_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (x : M) (v : Module.Basis ι ℝ (TangentSpace I x))
    (e : ι ≃ ι') (c d p q : ι') :
    basisRaisedCurvature I M x (v.reindex e) c d p q =
      basisRaisedCurvature I M x v (e.symm c) (e.symm d) (e.symm p) (e.symm q) := by
  rw [basisRaisedCurvature_def, basisRaisedCurvature_def]
  let G : Matrix ι ι ℝ := Matrix.of fun a b ↦ ⟪v a, v b⟫_ℝ
  let G' : Matrix ι' ι' ℝ := Matrix.of fun a b ↦ ⟪(v.reindex e) a, (v.reindex e) b⟫_ℝ
  have hG' : G' = G.submatrix e.symm e.symm := by
    ext a b
    simp [G, G', Module.Basis.reindex_apply]
  have hG_pos : G.PosDef := Matrix.posDef_gram_of_linearIndependent v.linearIndependent
  have hG_inv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_pos.det_pos.ne'.isUnit
  have hG'_inv :
      (Matrix.of fun a b ↦ ⟪(v.reindex e) a, (v.reindex e) b⟫_ℝ)⁻¹ =
        G⁻¹.submatrix e.symm e.symm := by
    apply Matrix.inv_eq_left_inv
    change G⁻¹.submatrix e.symm e.symm * G' = 1
    rw [hG', Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm,
      hG_inv, Matrix.submatrix_one_equiv]
  dsimp only [G] at hG'_inv ⊢
  rw [hG'_inv, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [Module.Basis.reindex_apply]

/-- **General-basis Weyl coupling formula**: whenever `i ≤ dim E` and `dim E - i = 2r`, the
Lipschitz–Killing curvature density at `x` equals the Weyl coupling sum of the raised-index
curvature components in any tangent-space basis `v` of `T_x M`. -/
theorem lipschitzKillingDensity_eq_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i r : ℕ} (hi : i ≤ Module.finrank ℝ E) (hsub : Module.finrank ℝ E - i = 2 * r) (x : M)
    (v : Module.Basis ι ℝ (TangentSpace I x)) :
    lipschitzKillingDensity I M i x =
      (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
        ∑ τ : Fin (2 * r) ↪ ι, ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
          ∏ a : Fin r, basisRaisedCurvature I M x v (τ (σ ⟨2 * a.1, by omega⟩))
            (τ (σ ⟨2 * a.1 + 1, by omega⟩)) (τ ⟨2 * a.1, by omega⟩)
            (τ ⟨2 * a.1 + 1, by omega⟩) := by
  classical
  let d := Module.finrank ℝ (TangentSpace I x)
  let eι : ι ≃ Fin d := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis v).symm
  let v' : Module.Basis (Fin d) ℝ (TangentSpace I x) := v.reindex eι
  have hreidx :
      (∑ τ : Fin (2 * r) ↪ ι, ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
        ∏ a : Fin r, basisRaisedCurvature I M x v (τ (σ ⟨2 * a.1, by omega⟩))
          (τ (σ ⟨2 * a.1 + 1, by omega⟩)) (τ ⟨2 * a.1, by omega⟩)
          (τ ⟨2 * a.1 + 1, by omega⟩)) =
      ∑ τ : Fin (2 * r) ↪ Fin d, ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
        ∏ a : Fin r, basisRaisedCurvature I M x v' (τ (σ ⟨2 * a.1, by omega⟩))
          (τ (σ ⟨2 * a.1 + 1, by omega⟩)) (τ ⟨2 * a.1, by omega⟩)
          (τ ⟨2 * a.1 + 1, by omega⟩) := by
    let E_emb : (Fin (2 * r) ↪ ι) ≃ (Fin (2 * r) ↪ Fin d) :=
      Equiv.embeddingCongr (Equiv.refl (Fin (2 * r))) eι
    rw [← E_emb.symm.sum_comp]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [v', basisRaisedCurvature_reindex, E_emb]
  rw [hreidx, lipschitzKillingDensity_eq_of_sub I M hi hsub x]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let R := (leviCivitaConnection I M).curvatureTensor x
  let C : Matrix (Fin d) (Fin d) ℝ := b.toBasis.toMatrix v'
  let D : Matrix (Fin d) (Fin d) ℝ := v'.toMatrix b.toBasis
  have hCD : C * D = 1 := b.toBasis.toMatrix_mul_toMatrix_flip v'
  have hDC : D * C = 1 := v'.toMatrix_mul_toMatrix_flip b.toBasis
  have hv'_exp (p : Fin d) : v' p = ∑ α : Fin d, C α p • b α := by
    simpa [C, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis] using
      (b.toBasis.sum_repr (v' p)).symm
  let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b' ↦ ⟪v' a, v' b'⟫_ℝ
  have hG_inv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G
    (Matrix.posDef_gram_of_linearIndependent v'.linearIndependent).det_pos.ne'.isUnit
  have hdual_vec (c : Fin d) :
      (∑ a : Fin d, G⁻¹ c a • v' a) = ∑ μ : Fin d, D c μ • b μ := by
    refine InnerProductSpace.ext_inner_right_basis v' fun k ↦ ?_
    have hlhs : ⟪∑ a : Fin d, G⁻¹ c a • v' a, v' k⟫_ℝ = (1 : Matrix (Fin d) (Fin d) ℝ) c k := by
      have h := congrFun (congrFun hG_inv c) k
      simpa [G, Matrix.mul_apply, sum_inner, real_inner_smul_left] using h
    have hrhs : ⟪∑ μ : Fin d, D c μ • b μ, v' k⟫_ℝ = (1 : Matrix (Fin d) (Fin d) ℝ) c k := by
      have hC_entry (μ : Fin d) : ⟪b μ, v' k⟫_ℝ = C μ k := by
        simp [C, Module.Basis.toMatrix_apply, b.repr_apply_apply]
      have h := congrFun (congrFun hDC c) k
      simpa [sum_inner, real_inner_smul_left, hC_entry, Matrix.mul_apply] using h
    exact hlhs.trans hrhs.symm
  have hcurv_exp (c d' p q : Fin d) :
      basisRaisedCurvature I M x v' c d' p q =
        ∑ μ : Fin d, ∑ ν : Fin d, ∑ α : Fin d, ∑ β : Fin d,
          D c μ * D d' ν * C α p * C β q * ⟪R (b μ) (b ν) (b β), b α⟫_ℝ := by
    rw [basisRaisedCurvature_def]
    have hbilin :
        (∑ a : Fin d, ∑ b' : Fin d, G⁻¹ c a * G⁻¹ d' b' * ⟪R (v' a) (v' b') (v' q), v' p⟫_ℝ) =
          ⟪R (∑ a : Fin d, G⁻¹ c a • v' a) (∑ b' : Fin d, G⁻¹ d' b' • v' b') (v' q),
            v' p⟫_ℝ := by
      have h1 (y : TangentSpace I x) : ⟪R (∑ a, G⁻¹ c a • v' a) y (v' q), v' p⟫_ℝ =
          ∑ a, G⁻¹ c a * ⟪R (v' a) y (v' q), v' p⟫_ℝ := by
        rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left]
      have h2 (a : Fin d) : ⟪R (v' a) (∑ b', G⁻¹ d' b' • v' b') (v' q), v' p⟫_ℝ =
          ∑ b', G⁻¹ d' b' * ⟪R (v' a) (v' b') (v' q), v' p⟫_ℝ := by
        rw [map_sum, LinearMap.sum_apply, sum_inner]
        exact Finset.sum_congr rfl fun b' _ ↦ by
          rw [map_smul, LinearMap.smul_apply, real_inner_smul_left]
      rw [h1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [h2 a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ ↦ by ring
    rw [hbilin, hdual_vec c, hdual_vec d', hv'_exp p, hv'_exp q]
    have e1 (y₁ y₂ y₃ : TangentSpace I x) : ⟪R (∑ μ, D c μ • b μ) y₁ y₂, y₃⟫_ℝ =
        ∑ μ, D c μ * ⟪R (b μ) y₁ y₂, y₃⟫_ℝ := by
      rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner]
      exact Finset.sum_congr rfl fun μ _ ↦ by
        rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left]
    have e2 (u y₂ y₃ : TangentSpace I x) : ⟪R u (∑ ν, D d' ν • b ν) y₂, y₃⟫_ℝ =
        ∑ ν, D d' ν * ⟪R u (b ν) y₂, y₃⟫_ℝ := by
      rw [map_sum, LinearMap.sum_apply, sum_inner]
      exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [map_smul, LinearMap.smul_apply, real_inner_smul_left]
    have e3 (u₁ u₂ y₃ : TangentSpace I x) : ⟪R u₁ u₂ (∑ β, C β q • b β), y₃⟫_ℝ =
        ∑ β, C β q * ⟪R u₁ u₂ (b β), y₃⟫_ℝ := by
      rw [map_sum, sum_inner]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, real_inner_smul_left]
    have e4 (u₁ u₂ u₃ : TangentSpace I x) : ⟪R u₁ u₂ u₃, ∑ α, C α p • b α⟫_ℝ =
        ∑ α, C α p * ⟪R u₁ u₂ u₃, b α⟫_ℝ := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun α _ ↦ real_inner_smul_right _ _ _
    rw [e1]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [e2, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [e4, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [e3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  let Rm (μ ν β α : Fin d) : ℝ := ⟪R (b μ) (b ν) (b β), b α⟫_ℝ
  let K (μ α : Fin (2 * r) → Fin d) : ℝ :=
    ∏ a : Fin r, Rm (μ (pairEven a)) (μ (pairOdd a)) (α (pairOdd a)) (α (pairEven a))
  have hprod_exp (τ : Fin (2 * r) ↪ Fin d) (σ : Equiv.Perm (Fin (2 * r))) :
      (∏ a : Fin r, basisRaisedCurvature I M x v' (τ (σ ⟨2 * a.1, by omega⟩))
          (τ (σ ⟨2 * a.1 + 1, by omega⟩)) (τ ⟨2 * a.1, by omega⟩)
          (τ ⟨2 * a.1 + 1, by omega⟩)) =
        ∑ μ : Fin (2 * r) → Fin d, ∑ α : Fin (2 * r) → Fin d,
          (∏ k : Fin (2 * r), D (τ (σ k)) (μ k)) *
            (∏ k : Fin (2 * r), C (α k) (τ k)) * K μ α := by
    have hterm (a : Fin r) :
        basisRaisedCurvature I M x v' (τ (σ ⟨2 * a.1, by omega⟩))
            (τ (σ ⟨2 * a.1 + 1, by omega⟩)) (τ ⟨2 * a.1, by omega⟩)
            (τ ⟨2 * a.1 + 1, by omega⟩) =
          ∑ p : (Fin d × Fin d) × (Fin d × Fin d),
            (D (τ (σ (pairEven a))) p.1.1 * D (τ (σ (pairOdd a))) p.1.2 *
              C p.2.1 (τ (pairEven a)) * C p.2.2 (τ (pairOdd a))) *
                Rm p.1.1 p.1.2 p.2.2 p.2.1 := by
      rw [hcurv_exp]
      simp [Fintype.sum_prod_type, pairEven, pairOdd, Rm]
    simp_rw [hterm, Fintype.prod_sum]
    let E_idx : (Fin r → (Fin d × Fin d) × (Fin d × Fin d)) ≃
        (Fin (2 * r) → Fin d) × (Fin (2 * r) → Fin d) :=
      { toFun := fun f ↦
          (fun k ↦ if ((pairEquiv r).symm k).2 = 0 then (f ((pairEquiv r).symm k).1).1.1
            else (f ((pairEquiv r).symm k).1).1.2,
           fun k ↦ if ((pairEquiv r).symm k).2 = 0 then (f ((pairEquiv r).symm k).1).2.1
            else (f ((pairEquiv r).symm k).1).2.2)
        invFun := fun p a ↦
          ((p.1 (pairEven a), p.1 (pairOdd a)), (p.2 (pairEven a), p.2 (pairOdd a)))
        left_inv := fun f ↦ funext fun a ↦ by
          have h0 := (pairEquiv_apply a).1
          have h1 := (pairEquiv_apply a).2
          ext <;> simp [← h0, ← h1]
        right_inv := fun ⟨μ, α⟩ ↦ Prod.ext
          (funext fun k ↦ by
            obtain ⟨⟨a, j⟩, rfl⟩ := (pairEquiv r).surjective k
            dsimp only
            obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
            · simp only [Equiv.symm_apply_apply]; exact congrArg μ (pairEquiv_apply a).1.symm
            · simp only [Equiv.symm_apply_apply]; exact congrArg μ (pairEquiv_apply a).2.symm)
          (funext fun k ↦ by
            obtain ⟨⟨a, j⟩, rfl⟩ := (pairEquiv r).surjective k
            dsimp only
            obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
            · simp only [Equiv.symm_apply_apply]; exact congrArg α (pairEquiv_apply a).1.symm
            · simp only [Equiv.symm_apply_apply]; exact congrArg α (pairEquiv_apply a).2.symm) }
    refine (Fintype.sum_equiv E_idx _
      (fun p : (Fin (2 * r) → Fin d) × (Fin (2 * r) → Fin d) ↦
        (∏ k : Fin (2 * r), D (τ (σ k)) (p.1 k)) * (∏ k : Fin (2 * r), C (p.2 k) (τ k)) *
          K p.1 p.2) fun f ↦ ?_).trans (Fintype.sum_prod_type _)
    dsimp only [E_idx, Equiv.coe_fn_mk]
    have hprod_D :
        (∏ k : Fin (2 * r), D (τ (σ k)) (if ((pairEquiv r).symm k).2 = 0
          then (f ((pairEquiv r).symm k).1).1.1 else (f ((pairEquiv r).symm k).1).1.2)) =
        ∏ a : Fin r, D (τ (σ (pairEven a))) (f a).1.1 * D (τ (σ (pairOdd a))) (f a).1.2 := by
      rw [← (pairEquiv r).prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Fin.prod_univ_two, ← (pairEquiv_apply a).1, ← (pairEquiv_apply a).2,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp
    have hprod_C :
        (∏ k : Fin (2 * r), C (if ((pairEquiv r).symm k).2 = 0
          then (f ((pairEquiv r).symm k).1).2.1 else (f ((pairEquiv r).symm k).1).2.2)
            (τ k)) =
        ∏ a : Fin r, C (f a).2.1 (τ (pairEven a)) * C (f a).2.2 (τ (pairOdd a)) := by
      rw [← (pairEquiv r).prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Fin.prod_univ_two, ← (pairEquiv_apply a).1, ← (pairEquiv_apply a).2,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp
    have hK :
        K (fun k ↦ if ((pairEquiv r).symm k).2 = 0
            then (f ((pairEquiv r).symm k).1).1.1 else (f ((pairEquiv r).symm k).1).1.2)
          (fun k ↦ if ((pairEquiv r).symm k).2 = 0
            then (f ((pairEquiv r).symm k).1).2.1 else (f ((pairEquiv r).symm k).1).2.2) =
        ∏ a : Fin r, Rm (f a).1.1 (f a).1.2 (f a).2.2 (f a).2.1 := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp [← (pairEquiv_apply a).1, ← (pairEquiv_apply a).2]
    rw [hprod_D, hprod_C, hK, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    ring
  simp_rw [hprod_exp]
  rw [cauchyBinet_coupling_sum C D hCD K]
  rfl

/-- **$O(n)$-invariance of `lipschitzKillingDensity`**: whenever `i ≤ dim E` and `dim E - i = 2r`,
the Lipschitz–Killing curvature density evaluates identically in any orthonormal basis `b` of
`T_x M`. -/
theorem lipschitzKillingDensity_eq_of_orthonormalBasis {ι : Type*} [Fintype ι]
    {i r : ℕ} (hi : i ≤ Module.finrank ℝ E) (hsub : Module.finrank ℝ E - i = 2 * r) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    lipschitzKillingDensity I M i x =
      (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
        ∑ τ : Fin (2 * r) ↪ ι, ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
          ∏ a : Fin r, ⟪(leviCivitaConnection I M).curvatureTensor x
            (b (τ (σ ⟨2 * a.1, by omega⟩))) (b (τ (σ ⟨2 * a.1 + 1, by omega⟩)))
            (b (τ ⟨2 * a.1 + 1, by omega⟩)), b (τ ⟨2 * a.1, by omega⟩)⟫_ℝ := by
  classical
  rw [lipschitzKillingDensity_eq_of_basis I M hi hsub x b.toBasis]
  simp only [basisRaisedCurvature_orthonormalBasis]

end LipschitzKillingDensity

/-! ### 2. Smoothness, Continuity, Integrability, and Weyl Intrinsic Volume -/

section RegularityAndVolume

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The `i`-th Lipschitz–Killing curvature density is `C^∞` on any smooth Hausdorff Riemannian
manifold. -/
theorem contMDiff_lipschitzKillingDensity (i : ℕ) :
    ContMDiff I 𝓘(ℝ) ∞ (lipschitzKillingDensity I M i) := by
  by_cases h : i ≤ Module.finrank ℝ E ∧ Even (Module.finrank ℝ E - i)
  · obtain ⟨hi, heven⟩ := h
    let r := (Module.finrank ℝ E - i) / 2
    have hsub : Module.finrank ℝ E - i = 2 * r := by
      rcases heven with ⟨k, hk⟩
      omega
    intro x₀
    let tr := trivializationAt E (TangentSpace I : M → Type _) x₀
    have hsource : (chartAt H x₀).source = tr.baseSet :=
      (TangentBundle.trivializationAt_baseSet (I := I) x₀).symm
    have hx₀_tr : x₀ ∈ tr.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' x₀
    have hU : tr.baseSet ∈ 𝓝 x₀ := tr.open_baseSet.mem_nhds hx₀_tr
    let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
      simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
    obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hU).mem_iff.mp hU
    let X (k : Fin (Module.finrank ℝ E)) : Π y : M, TangentSpace I y :=
      (ρ : M → ℝ) • chartLocalFrame (I := I) x₀ k
    have hX (k : Fin (Module.finrank ℝ E)) : CMDiff (∞ : ℕ∞ω) (T% (X k)) :=
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport tr.open_baseSet hρ
        (contMDiffOn_chartLocalFrame (I := I) (n := (∞ : ℕ∞ω)) x₀ k)
    have hcurv_sm (a b p q : Fin (Module.finrank ℝ E)) :
        ContMDiffAt I 𝓘(ℝ) (∞ : ℕ∞ω)
          (fun y ↦ ⟪(leviCivitaConnection I M).curvatureTensor y
            (chartLocalFrame (I := I) x₀ a y)
            (chartLocalFrame (I := I) x₀ b y)
            (chartLocalFrame (I := I) x₀ q y),
            chartLocalFrame (I := I) x₀ p y⟫_ℝ) x₀ := by
      let cov := leviCivitaConnection I M
      have hR_op : ContMDiff I 𝓘(ℝ) (∞ : ℕ∞ω)
          (fun y ↦ ⟪cov.curvatureOperator (X a) (X b) (X q) y, X p y⟫_ℝ) :=
        ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (b := fun y ↦ y) (cov.contMDiff_curvatureOperator (hX a) (hX b) (hX q)) (hX p)
      refine (hR_op x₀).congr_of_eventuallyEq ?_
      filter_upwards [ρ.eventuallyEq_one, hU] with y hρy _
      have hXy (k : Fin (Module.finrank ℝ E)) :
          X k y = chartLocalFrame (I := I) x₀ k y := by
        simp only [X, Pi.smul_apply', hρy, Pi.one_apply, one_smul]
      rw [← cov.curvatureTensor_apply y (hX a) (hX b) (hX q), hXy a, hXy b, hXy q, hXy p]
    have hraised_sm (c d p q : Fin (Module.finrank ℝ E)) :
        ContMDiffAt I 𝓘(ℝ) (∞ : ℕ∞ω) (fun y ↦ ∑ a, ∑ b,
          chartInvGramMatrix (I := I) x₀ y c a *
            chartInvGramMatrix (I := I) x₀ y d b *
            ⟪(leviCivitaConnection I M).curvatureTensor y
              (chartLocalFrame (I := I) x₀ a y)
              (chartLocalFrame (I := I) x₀ b y)
              (chartLocalFrame (I := I) x₀ q y),
              chartLocalFrame (I := I) x₀ p y⟫_ℝ) x₀ :=
      contMDiffAt_finsetSum fun a _ ↦ contMDiffAt_finsetSum fun b _ ↦
        (((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := (∞ : ℕ∞ω))
            x₀ c a).contMDiffAt hU).mul
          ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := (∞ : ℕ∞ω))
            x₀ d b).contMDiffAt hU)).mul (hcurv_sm a b p q)
    let g : M → ℝ := fun y ↦
      (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
        ∑ τ : Fin (2 * r) ↪ Fin (Module.finrank ℝ E),
          ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
            ∏ a : Fin r, ∑ a', ∑ b',
              chartInvGramMatrix (I := I) x₀ y
                (τ (σ ⟨2 * a.1, by omega⟩)) a' *
                chartInvGramMatrix (I := I) x₀ y
                  (τ (σ ⟨2 * a.1 + 1, by omega⟩)) b' *
                ⟪(leviCivitaConnection I M).curvatureTensor y
                  (chartLocalFrame (I := I) x₀ a' y)
                  (chartLocalFrame (I := I) x₀ b' y)
                  (chartLocalFrame (I := I) x₀
                    (τ ⟨2 * a.1 + 1, by omega⟩) y),
                  chartLocalFrame (I := I) x₀
                    (τ ⟨2 * a.1, by omega⟩) y⟫_ℝ
    have hg_sm : ContMDiffAt I 𝓘(ℝ) (∞ : ℕ∞ω) g x₀ :=
      contMDiffAt_const.mul (contMDiffAt_finsetSum fun τ _ ↦ contMDiffAt_finsetSum fun σ _ ↦
        contMDiffAt_const.mul (contMDiffAt_finsetProd fun a _ ↦ hraised_sm _ _ _ _))
    refine hg_sm.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    have hy_src : y ∈ (chartAt H x₀).source := by rwa [hsource]
    let vy := tr.basisAt (Module.finBasis ℝ E) hy
    have hvy (k : Fin (Module.finrank ℝ E)) :
        vy k = chartLocalFrame (I := I) x₀ k y :=
      (chartLocalFrame_apply_of_mem_chart_source (I := I) x₀ hy_src k).symm
    have hG : (Matrix.of fun a b' ↦ ⟪vy a, vy b'⟫_ℝ) =
        chartGramMatrix (I := I) x₀ y := by
      ext a b'; simp [chartGramMatrix_apply, hvy]
    rw [lipschitzKillingDensity_eq_of_basis I M hi hsub y vy]
    refine congrArg _ (Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦
      congrArg _ (Finset.prod_congr rfl fun a _ ↦ ?_))
    rw [basisRaisedCurvature_def]; dsimp only
    have hG_inv : (Matrix.of fun a b' ↦ ⟪vy a, vy b'⟫_ℝ)⁻¹ =
        chartInvGramMatrix (I := I) x₀ y := by
      rw [hG, ← chartInvGramMatrix_def]
    rw [hG_inv]; simp only [hvy]
  · have hzero : lipschitzKillingDensity I M i = fun _ ↦ (0 : ℝ) := by
      funext x; rw [lipschitzKillingDensity_def, dite_eq_right h]
    rw [hzero]; exact contMDiff_const

/-- The `i`-th Lipschitz–Killing curvature density is continuous on any smooth Hausdorff
Riemannian manifold. -/
theorem continuous_lipschitzKillingDensity (i : ℕ) :
    Continuous (lipschitzKillingDensity I M i) :=
  (contMDiff_lipschitzKillingDensity I M i).continuous

/-- On a compact smooth Hausdorff Riemannian manifold, the `i`-th Lipschitz–Killing curvature
density is integrable against the Riemannian volume measure. -/
theorem integrable_lipschitzKillingDensity [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (i : ℕ) :
    Integrable (lipschitzKillingDensity I M i) (riemannianVolume I M) :=
  (continuous_lipschitzKillingDensity I M i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The `i`-th **Weyl intrinsic volume** `V_i(M) = ∫_M K_i^M dμ_g` of a smooth Hausdorff
Riemannian manifold. -/
def weylIntrinsicVolume [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (i : ℕ) : ℝ :=
  ∫ x, lipschitzKillingDensity I M i x ∂riemannianVolume I M

/-- Definitional unfolding of `PaperLib.Riemannian.weylIntrinsicVolume`. -/
theorem weylIntrinsicVolume_def [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (i : ℕ) :
    weylIntrinsicVolume I M i = ∫ x, lipschitzKillingDensity I M i x ∂riemannianVolume I M := by
  rfl

/-- Above the manifold dimension, the Weyl intrinsic volume vanishes. -/
@[simp, grind =]
theorem weylIntrinsicVolume_of_gt_finrank [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {i : ℕ} (hi : Module.finrank ℝ E < i) :
    weylIntrinsicVolume I M i = 0 := by
  simp [weylIntrinsicVolume_def, hi]

/-- Whenever `dim E - i` is odd, the Weyl intrinsic volume vanishes. -/
@[simp, grind =]
theorem weylIntrinsicVolume_of_odd_sub [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {i : ℕ} (hi : Odd (Module.finrank ℝ E - i)) :
    weylIntrinsicVolume I M i = 0 := by
  simp [weylIntrinsicVolume_def, hi]

end RegularityAndVolume

/-! ### 3. Elementary Degrees and Flat Benchmarks -/

section ElementaryDegrees

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- In top degree `i = dim E`, the Lipschitz–Killing curvature density is identically `1`. -/
@[simp, grind =]
theorem lipschitzKillingDensity_self (x : M) :
    lipschitzKillingDensity I M (Module.finrank ℝ E) x = 1 := by
  rw [lipschitzKillingDensity_eq_of_sub I M le_rfl (by omega : Module.finrank ℝ E - _ = 2 * 0) x]
  simp

/-- On a compact smooth Hausdorff Riemannian manifold, the top-degree Weyl intrinsic volume
`V_n(M)` equals the total Riemannian volume. -/
theorem weylIntrinsicVolume_self [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    weylIntrinsicVolume I M (Module.finrank ℝ E) = riemannianTotalVolume I M := by
  rw [weylIntrinsicVolume_def]
  simp_rw [lipschitzKillingDensity_self]
  rw [integral_const, smul_eq_mul, mul_one, riemannianTotalVolume_def, Measure.real]

/-- In degree `dim E - 2` (`2 ≤ dim E`), `K_{n-2}^M(x) = Scal_M(x) / (4π)`. -/
theorem lipschitzKillingDensity_sub_two (hdim : 2 ≤ Module.finrank ℝ E) (x : M) :
    lipschitzKillingDensity I M (Module.finrank ℝ E - 2) x =
      (leviCivitaConnection I M).scalarCurvature x / (4 * Real.pi) := by
  let C := leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let d := Module.finrank ℝ (TangentSpace I x)
  rw [lipschitzKillingDensity_eq_of_orthonormalBasis I M (by omega)
    (by omega : Module.finrank ℝ E - (Module.finrank ℝ E - 2) = 2 * 1) x b]
  have hzero : (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin (2 * 1)) = 0 := rfl
  have hone : (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin (2 * 1)) = 1 := rfl
  simp_rw [Fin.prod_univ_one, hzero, hone]
  have hperm (τ : Fin (2 * 1) ↪ Fin d) :
      (∑ σ : Equiv.Perm (Fin (2 * 1)), (Equiv.Perm.sign σ : ℝ) *
        ⟪C.curvatureTensor x (b (τ (σ 0))) (b (τ (σ 1))) (b (τ 1)), b (τ 0)⟫_ℝ) =
      2 * ⟪C.curvatureTensor x (b (τ 0)) (b (τ 1)) (b (τ 1)), b (τ 0)⟫_ℝ := by
    have hantisymm : ⟪C.curvatureTensor x (b (τ 1)) (b (τ 0)) (b (τ 1)), b (τ 0)⟫_ℝ =
        -⟪C.curvatureTensor x (b (τ 0)) (b (τ 1)) (b (τ 1)), b (τ 0)⟫_ℝ := by
      rw [C.curvatureTensor_antisymm x (b (τ 1)) (b (τ 0)), LinearMap.neg_apply, inner_neg_left]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (2 * 1)))) =
        {1, Equiv.swap (0 : Fin 2) 1} := Equiv.Perm.univ_fin_two
    rw [huniv, Finset.sum_pair (Ne.symm (Equiv.swap_eq_one_iff.not.mpr Fin.zero_ne_one))]
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
      one_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg]
    change ⟪C.curvatureTensor x (b (τ 0)) (b (τ 1)) (b (τ 1)), b (τ 0)⟫_ℝ +
        (-1 : ℝ) * ⟪C.curvatureTensor x (b (τ 1)) (b (τ 0)) (b (τ 1)), b (τ 0)⟫_ℝ = _
    linarith [hantisymm]
  have hsum_τ :
      (∑ τ : Fin (2 * 1) ↪ Fin d, ∑ σ : Equiv.Perm (Fin (2 * 1)), (Equiv.Perm.sign σ : ℝ) *
        ⟪C.curvatureTensor x (b (τ (σ 0))) (b (τ (σ 1))) (b (τ 1)), b (τ 0)⟫_ℝ) =
      2 * ∑ τ : Fin (2 * 1) ↪ Fin d,
        ⟪C.curvatureTensor x (b (τ 0)) (b (τ 1)) (b (τ 1)), b (τ 0)⟫_ℝ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ hperm τ
  rw [hsum_τ]
  let E_pair : {p : Fin d × Fin d // p.1 ≠ p.2} ≃ (Fin (2 * 1) ↪ Fin d) :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨![p.1, p.2], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      invFun := fun τ ↦ ⟨(τ 0, τ 1), fun h ↦ Fin.zero_ne_one (τ.injective h)⟩
      left_inv := fun ⟨⟨a, b'⟩, _⟩ ↦ rfl
      right_inv := fun τ ↦ by ext i; fin_cases i <;> rfl }
  have hsum_emb :
      (∑ τ : Fin (2 * 1) ↪ Fin d,
          ⟪C.curvatureTensor x (b (τ 0)) (b (τ 1)) (b (τ 1)), b (τ 0)⟫_ℝ) =
        C.scalarCurvature x := by
    rw [← E_pair.sum_comp]
    have hdiag :
        (∑ p : {p : Fin d × Fin d // p.1 ≠ p.2},
            ⟪C.curvatureTensor x (b p.1.1) (b p.1.2) (b p.1.2), b p.1.1⟫_ℝ) =
          ∑ j : Fin d, ∑ k : Fin d, ⟪C.curvatureTensor x (b j) (b k) (b k), b j⟫_ℝ := by
      classical
      have hzero_diag :
          (∑ p : {p : Fin d × Fin d // ¬ (p.1 ≠ p.2)},
            ⟪C.curvatureTensor x (b p.1.1) (b p.1.2) (b p.1.2), b p.1.1⟫_ℝ) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          have heq : p.1.1 = p.1.2 := not_ne_iff.mp p.2
          rw [heq]; simp [C.curvatureTensor_self]
      have hsub := Fintype.sum_subtype_add_sum_subtype (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)
        (fun p ↦ ⟪C.curvatureTensor x (b p.1) (b p.2) (b p.2), b p.1⟫_ℝ)
      rw [hzero_diag, add_zero, Fintype.sum_prod_type] at hsub; exact hsub
    rw [show (∑ p : {p : Fin d × Fin d // p.1 ≠ p.2},
          ⟪C.curvatureTensor x (b (E_pair p 0)) (b (E_pair p 1)) (b (E_pair p 1)),
            b (E_pair p 0)⟫_ℝ) =
        ∑ p : {p : Fin d × Fin d // p.1 ≠ p.2},
          ⟪C.curvatureTensor x (b p.1.1) (b p.1.2) (b p.1.2), b p.1.1⟫_ℝ from
      Finset.sum_congr rfl fun p _ ↦ rfl, hdiag,
      C.scalarCurvature_eq_sum_inner_curvatureTensor x b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
  rw [hsum_emb]; norm_num [Nat.factorial]; ring

/-- In degree `dim E - 2` (`2 ≤ dim E`), `V_{n-2}(M) = (∫_M Scal_M dμ_g) / (4π)`. -/
theorem weylIntrinsicVolume_sub_two (hdim : 2 ≤ Module.finrank ℝ E)
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    weylIntrinsicVolume I M (Module.finrank ℝ E - 2) =
      (∫ x, (leviCivitaConnection I M).scalarCurvature x ∂riemannianVolume I M) /
        (4 * Real.pi) := by
  rw [weylIntrinsicVolume_def]
  simp_rw [lipschitzKillingDensity_sub_two I M hdim, div_eq_mul_inv, integral_mul_const]

/-- In even dimension `dim E = 2r`, the degree-`0` Lipschitz–Killing density `K_0^M` agrees
pointwise with the Chern–Gauss–Bonnet Euler density `chernGaussBonnetDensity`. -/
theorem lipschitzKillingDensity_zero_eq_chernGaussBonnetDensity {r : ℕ}
    (hdim : Module.finrank ℝ E = 2 * r) (x : M) :
    lipschitzKillingDensity I M 0 x = chernGaussBonnetDensity I M r hdim x := by
  let e := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))
  rw [lipschitzKillingDensity_eq_of_orthonormalBasis I M (Nat.zero_le _)
    (by omega : Module.finrank ℝ E - 0 = 2 * r) x e,
    chernGaussBonnetDensity_eq_of_orthonormalBasis I M r hdim x e]
  congr 1
  let E_perm : Equiv.Perm (Fin (2 * r)) ≃ (Fin (2 * r) ↪ Fin (2 * r)) :=
    { toFun := fun p₀ ↦ p₀.toEmbedding
      invFun := fun τ ↦ Equiv.ofBijective τ (Finite.injective_iff_bijective.mp τ.injective)
      left_inv := fun p₀ ↦ by ext k; rfl
      right_inv := fun τ ↦ by ext k; rfl }
  rw [← E_perm.sum_comp]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  refine (Equiv.sum_comp (Equiv.mulLeft σ'⁻¹) _).symm.trans ?_
  refine Finset.sum_congr rfl fun τ' _ ↦ ?_
  have hsign : (Equiv.Perm.sign ((Equiv.mulLeft σ'⁻¹) τ') : ℝ) =
      (Equiv.Perm.sign σ' : ℝ) * (Equiv.Perm.sign τ' : ℝ) := by
    change (Equiv.Perm.sign (σ'⁻¹ * τ') : ℝ) = _
    simp [map_mul, Units.val_mul, Int.cast_mul]
  rw [hsign]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp [E_perm]

/-- At any flat point (`R_x = 0`), every Lipschitz–Killing curvature density of degree
`i ≠ dim E` vanishes. -/
theorem lipschitzKillingDensity_eq_zero_of_curvatureTensor_eq_zero {i : ℕ}
    (hi : i ≠ Module.finrank ℝ E) {x : M} (hR : (leviCivitaConnection I M).curvatureTensor x = 0) :
    lipschitzKillingDensity I M i x = 0 := by
  rcases lt_or_ge (Module.finrank ℝ E) i with hgt | hle
  · exact lipschitzKillingDensity_of_gt_finrank I M hgt x
  · rcases Nat.even_or_odd (Module.finrank ℝ E - i) with heven | hodd
    · obtain ⟨r, hr⟩ := heven
      have hsub : Module.finrank ℝ E - i = 2 * r := by omega
      have hr_pos : 1 ≤ r := by omega
      rw [lipschitzKillingDensity_eq_of_sub I M hle hsub x]
      have hprod_zero (τ : Fin (2 * r) ↪ Fin (Module.finrank ℝ (TangentSpace I x)))
          (σ : Equiv.Perm (Fin (2 * r))) :
          (∏ a : Fin r, ⟪(leviCivitaConnection I M).curvatureTensor x
            (stdOrthonormalBasis ℝ (TangentSpace I x) (τ (σ ⟨2 * a.1, by omega⟩)))
            (stdOrthonormalBasis ℝ (TangentSpace I x) (τ (σ ⟨2 * a.1 + 1, by omega⟩)))
            (stdOrthonormalBasis ℝ (TangentSpace I x) (τ ⟨2 * a.1 + 1, by omega⟩)),
            stdOrthonormalBasis ℝ (TangentSpace I x) (τ ⟨2 * a.1, by omega⟩)⟫_ℝ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, hr_pos⟩) (by simp [hR])
      simp [hprod_zero]
    · exact lipschitzKillingDensity_of_odd_sub I M hodd x

/-- On a globally flat smooth Hausdorff Riemannian manifold, every Weyl intrinsic volume of
degree `i ≠ dim E` vanishes. -/
theorem weylIntrinsicVolume_eq_zero_of_curvatureTensor_eq_zero {i : ℕ}
    (hi : i ≠ Module.finrank ℝ E)
    (hR : ∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0)
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    weylIntrinsicVolume I M i = 0 := by
  rw [weylIntrinsicVolume_def]
  simp_rw [lipschitzKillingDensity_eq_zero_of_curvatureTensor_eq_zero I M hi (hR _)]
  exact integral_zero _ _

end ElementaryDegrees

section FlatModelSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space `E`, the Lipschitz–Killing curvature density
of degree `i ≠ dim E` vanishes identically. -/
theorem lipschitzKillingDensity_model_space {i : ℕ} (hi : i ≠ Module.finrank ℝ E) (x : E) :
    lipschitzKillingDensity 𝓘(ℝ, E) E i x = 0 :=
  lipschitzKillingDensity_eq_zero_of_curvatureTensor_eq_zero 𝓘(ℝ, E) E hi
    (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space x)

/-- On a finite-dimensional real inner product space `E`, the Weyl intrinsic volume of degree
`i ≠ dim E` vanishes. -/
theorem weylIntrinsicVolume_model_space [MeasurableSpace E] [BorelSpace E]
    [IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)]
    {i : ℕ} (hi : i ≠ Module.finrank ℝ E) :
    weylIntrinsicVolume 𝓘(ℝ, E) E i = 0 :=
  weylIntrinsicVolume_eq_zero_of_curvatureTensor_eq_zero 𝓘(ℝ, E) E hi
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space

end FlatModelSpace

/-! ### 4. Riemannian Isometry Invariance -/

section IsometryInvariance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Smooth Riemannian isometries preserve the Lipschitz–Killing curvature densities pointwise for
every degree `i : ℕ`. -/
theorem lipschitzKillingDensity_map_of_riemannianIsometry
    (Φ : RiemannianIsometry I J M N) (i : ℕ) (x : M) :
    lipschitzKillingDensity J N i (Φ x) = lipschitzKillingDensity I M i x := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by
    rw [← TauCeti.finrank_tangentSpace (I := I) x, ← TauCeti.finrank_tangentSpace (I := J) (Φ x)]
    exact (Φ.mfderivToLinearIsometryEquiv x).toLinearEquiv.finrank_eq
  rcases lt_or_ge (Module.finrank ℝ E) i with hgt | hle
  · rw [lipschitzKillingDensity_of_gt_finrank J N (by omega) (Φ x),
      lipschitzKillingDensity_of_gt_finrank I M hgt x]
  · rcases Nat.even_or_odd (Module.finrank ℝ E - i) with heven | hodd
    · obtain ⟨r, hr⟩ := heven
      have hsubE : Module.finrank ℝ E - i = 2 * r := by omega
      have hsubF : Module.finrank ℝ F - i = 2 * r := by omega
      obtain ⟨L, hL⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv x
      let eM := stdOrthonormalBasis ℝ (TangentSpace I x)
      let eN := eM.map L
      rw [lipschitzKillingDensity_eq_of_orthonormalBasis J N (by omega) hsubF (Φ x) eN,
        lipschitzKillingDensity_eq_of_orthonormalBasis I M hle hsubE x eM]
      refine congrArg _ (Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦
        congrArg _ (Finset.prod_congr rfl fun a _ ↦ ?_))
      simp only [eN, OrthonormalBasis.map_apply, hL]
      exact Φ.isLocalRiemannianIsometry.inner_curvatureTensor_mfderiv x _ _ _ _
    · rw [lipschitzKillingDensity_of_odd_sub J N (by rwa [← hdim]) (Φ x),
        lipschitzKillingDensity_of_odd_sub I M hodd x]

omit [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space N] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
private theorem measurePreserving_riemannianVolume_of_riemannianIsometry
    [IsManifold I 1 M] [IsManifold J 1 N]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) :
    MeasurePreserving Φ (riemannianVolume I M) (riemannianVolume J N) := by
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
  let _ : MeasurableSpace F := TauCeti.extChartAtMeasurableSpaceE (E := F)
  let _ : BorelSpace F := TauCeti.extChartAtBorelSpaceE (E := F)
  let eH : M ≃ₜ N := Φ.toDiffeomorph.toHomeomorph
  have heH : ⇑eH = ⇑Φ := rfl
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · have _ : IsEmpty N := Φ.toDiffeomorph.toEquiv.symm.isEmpty
    exact ⟨heH ▸ eH.measurable, Subsingleton.elim _ _⟩
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by
    obtain ⟨L₀, -⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv x₀
    rw [← TauCeti.finrank_tangentSpace (I := I) x₀,
      ← TauCeti.finrank_tangentSpace (I := J) (Φ x₀)]
    exact L₀.toLinearEquiv.finrank_eq
  let e_idx : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ F) := finCongr hdim
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  let S : F ≃L[ℝ] E := (bF.equiv bE e_idx.symm).toContinuousLinearEquiv
  have hS_emb : MeasurableEmbedding S := S.toHomeomorph.measurableEmbedding
  have hS_haar : Measure.map S bF.addHaar = bE.addHaar := by
    rw [Module.Basis.map_addHaar]
    have hb : bF.map S.toLinearEquiv = bE.reindex e_idx := by ext j; simp [S, bF, bE]
    rw [hb, Module.Basis.addHaar_reindex]
  refine ⟨heH ▸ eH.measurable, TauCeti.eq_riemannianVolume_iff.2 fun β ↦ ?_⟩
  set Uβ := (chartAt H' β).source
  have hUβ : MeasurableSet Uβ := (chartAt H' β).open_source.measurableSet
  rw [← heH, Measure.restrict_map eH.measurable hUβ]
  suffices h : (TauCeti.riemannianVolume I M).restrict (eH ⁻¹' Uβ) =
      (TauCeti.chartRiemannianVolume (I := J) β).map eH.symm by
    rw [h, Measure.map_map eH.measurable eH.symm.measurable, eH.self_comp_symm, Measure.map_id]
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  refine Measure.ext_of_biUnion_eq_univ ht hcover fun α _ ↦ ?_
  ext s hs
  have hsα_meas : MeasurableSet (s ∩ (chartAt H α).source) :=
    hs.inter (chartAt H α).open_source.measurableSet
  set W := s ∩ (chartAt H α).source ∩ eH ⁻¹' Uβ
  have hW : MeasurableSet W := hsα_meas.inter (hUβ.preimage eH.measurable)
  have hΦW : MeasurableSet (Φ '' W) := by
    rw [← heH, eH.image_eq_preimage_symm]
    exact hW.preimage eH.symm.measurable
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.restrict_apply hsα_meas,
    Measure.map_apply eH.symm.measurable hsα_meas,
    ← TauCeti.chartRiemannianVolume_restrict_source β, Measure.restrict_apply' hUβ,
    Homeomorph.preimage_symm, ← image_inter_preimage,
    TauCeti.riemannianVolume_apply_of_subset (inter_subset_left.trans inter_subset_right)]
  change TauCeti.chartRiemannianVolume (I := I) α W =
    TauCeti.chartRiemannianVolume (I := J) β (Φ '' W)
  have hWα : W ⊆ (chartAt H α).source := inter_subset_left.trans inter_subset_right
  have hWα' : W ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
  have hWβ : MapsTo Φ W (chartAt H' β).source := fun _ hx ↦ hx.2
  have hWβ' : Φ '' W ⊆ (extChartAt J β).source := by
    rw [extChartAt_source]; exact hWβ.image_subset
  rw [TauCeti.chartRiemannianVolume_apply α hW, TauCeti.chartRiemannianVolume_apply β hΦW,
    inter_eq_left.2 hWα', inter_eq_left.2 hWβ']
  let A := extChartAt I α '' W
  let B := extChartAt J β '' (Φ '' W)
  let g : E → E := S ∘ extChartAt J β ∘ Φ ∘ (extChartAt I α).symm
  have hA : MeasurableSet A := hW.image_extChartAt α hWα'
  have hA_range : A ⊆ range I := (image_mono hWα').trans
    ((extChartAt I α).image_source_eq_target.subset.trans (extChartAt_target_subset_range α))
  have himg_g : g '' A = S '' B := by
    simp only [A, B, g, image_image]
    exact image_congr fun x hx ↦ by
      simp only [Function.comp_apply, (extChartAt I α).left_inv (hWα' hx)]
  have hinj_g : InjOn g A := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    have h1 : extChartAt J β (Φ x) = extChartAt J β (Φ x') := S.injective (by
      simpa only [g, Function.comp_apply, (extChartAt I α).left_inv (hWα' hx),
        (extChartAt I α).left_inv (hWα' hx')] using h)
    rw [EquivLike.injective Φ ((extChartAt J β).injOn (hWβ' (mem_image_of_mem Φ hx))
      (hWβ' (mem_image_of_mem Φ hx')) h1)]
  have hderiv (x : M) (hx : x ∈ W) :
      HasFDerivWithinAt g (S.toContinuousLinearMap ∘L mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x) ∘L
        mfderiv I J Φ x ∘L mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I)
          (extChartAt I α x) : E →L[ℝ] E) (range I) (extChartAt I α x) :=
    S.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt (extChartAt I α x)
      ((Φ.mdifferentiableAt x).hasMFDerivAt.hasFDerivWithinAt_of_mem_source (hWα hx) (hWβ hx))
  have hdens_eq (x : M) (hx : x ∈ W) :
      TauCeti.chartVolumeDensity (I := I) α x =
        |(S.toContinuousLinearMap ∘L mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x) ∘L
            mfderiv I J Φ x ∘L mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I)
              (extChartAt I α x) : E →L[ℝ] E).det| *
          TauCeti.chartVolumeDensity (I := J) β (Φ x) := by
    have hα_triv : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hWα hx
    have hβ_triv : Φ x ∈ (trivializationAt F (TangentSpace J) β).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hWβ hx
    set bα := (trivializationAt E (TangentSpace I) α).basisAt bE hα_triv
    set bβ := (trivializationAt F (TangentSpace J) β).basisAt bF hβ_triv
    set bβ' := bβ.reindex e_idx.symm
    set L : E →L[ℝ] E := S.toContinuousLinearMap ∘L mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x) ∘L
      mfderiv I J Φ x ∘L mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x)
    have hS_repr (k : Fin (Module.finrank ℝ E)) (v : F) :
        bE.repr (S v) k = bF.repr v (e_idx k) := by
      have hlin : (Finsupp.lapply k).comp (bE.repr.toLinearMap.comp S.toLinearMap) =
          (Finsupp.lapply (e_idx k)).comp bF.repr.toLinearMap := bF.ext fun j ↦ by
        change bE.repr ((bF.equiv bE e_idx.symm) (bF j)) k = bF.repr (bF j) (e_idx k)
        rw [Module.Basis.equiv_apply, Module.Basis.repr_self, Module.Basis.repr_self]
        simp only [Finsupp.single_apply, e_idx.symm_apply_eq]
      exact LinearMap.congr_fun hlin v
    have hmat : LinearMap.toMatrix bα bβ' (mfderiv I J Φ x).toLinearMap =
        LinearMap.toMatrix bE bE L.toLinearMap := by
      ext k i
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]; dsimp only [bβ']
      rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
      simp only [bα, bβ, Trivialization.basisAt, Module.Basis.map_apply, Module.Basis.map_repr,
        LinearEquiv.trans_apply, LinearEquiv.symm_symm, Trivialization.linearEquivAt_symm_apply,
        Trivialization.linearEquivAt_apply]
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hβ_triv,
        ← Trivialization.symmL_apply (R := ℝ) _ hα_triv,
        TangentBundle.symmL_trivializationAt (hWα hx),
        TangentBundle.continuousLinearMapAt_trivializationAt (hWβ hx), ← hS_repr k]; rfl
    have hform : innerₗ (TangentSpace I x) = LinearMap.BilinForm.comp
        (innerₗ (TangentSpace J (Φ x))) (mfderiv I J Φ x).toLinearMap
        (mfderiv I J Φ x).toLinearMap := by ext v w; simp [Φ.inner_mfderiv x]
    have hdet_bβ' : (LinearMap.BilinForm.toMatrix bβ' (innerₗ (TangentSpace J (Φ x)))).det =
        (chartGramMatrix (I := J) β (Φ x)).det := by
      have hre : LinearMap.BilinForm.toMatrix bβ' (innerₗ (TangentSpace J (Φ x))) =
          Matrix.reindex e_idx.symm e_idx.symm
            (LinearMap.BilinForm.toMatrix bβ (innerₗ (TangentSpace J (Φ x)))) := by
        ext i j; simp [bβ', LinearMap.BilinForm.toMatrix_apply]
      rw [hre, Matrix.det_reindex_self, ← chartGramMatrix_eq_toMatrix β hβ_triv]
    have hdet : (chartGramMatrix (I := I) α x).det =
        L.det ^ 2 * (chartGramMatrix (I := J) β (Φ x)).det := by
      rw [chartGramMatrix_eq_toMatrix α hα_triv, hform,
        LinearMap.BilinForm.toMatrix_comp bβ' bα, hmat, Matrix.det_mul, Matrix.det_mul,
        hdet_bβ', Matrix.det_transpose, LinearMap.det_toMatrix, ContinuousLinearMap.det]; ring
    rw [TauCeti.chartVolumeDensity_def, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      TauCeti.chartVolumeDensity_def]
  have hSB : ∫⁻ z in B,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := J) β ((extChartAt J β).symm z))
          ∂bF.addHaar =
      ∫⁻ w in S '' B,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := J) β ((extChartAt J β).symm (S.symm w)))
          ∂bE.addHaar := by
    rw [← hS_haar, hS_emb.restrict_map, hS_emb.lintegral_map, preimage_image_eq B S.injective]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  symm
  rw [hSB, ← himg_g, show (Module.finBasis ℝ E).addHaar = bE.addHaar from rfl,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul bE.addHaar hA
      (f' := fun y ↦ fderivWithin ℝ g (range I) y)
      (fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ (hderiv x hx).differentiableWithinAt.hasFDerivWithinAt.mono
        hA_range) hinj_g]
  refine setLIntegral_congr_fun hA fun y ⟨x, hx, hxy⟩ ↦ ?_; subst hxy
  rw [(hderiv x hx).fderivWithin (I.uniqueDiffOn _ (hA_range (mem_image_of_mem _ hx))),
    (extChartAt I α).left_inv (hWα' hx)]
  simp only [g, Function.comp_apply, (extChartAt I α).left_inv (hWα' hx),
    ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt J β).left_inv (hWβ' (mem_image_of_mem Φ hx))]
  rw [hdens_eq x hx, ENNReal.ofReal_mul (abs_nonneg _)]

/-- Smooth Riemannian isometries preserve the Weyl intrinsic volumes in every degree `i : ℕ`. -/
theorem weylIntrinsicVolume_eq_of_riemannianIsometry
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (i : ℕ) :
    weylIntrinsicVolume J N i = weylIntrinsicVolume I M i := by
  have hmp := measurePreserving_riemannianVolume_of_riemannianIsometry Φ
  have hemb : MeasurableEmbedding Φ := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
  rw [weylIntrinsicVolume_def, weylIntrinsicVolume_def, ← hmp.integral_comp hemb]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    lipschitzKillingDensity_map_of_riemannianIsometry Φ i x)

end IsometryInvariance

/-! ### 5. Constant Metric Rescaling -/

section Rescaling

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private theorem mfderiv_ofWithMetric_curvatureTensor
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v w : TangentSpace I x) :
    (let _ : T2Space (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.t2Space;
      mfderiv I I (WithMetric.ofWithMetric : WithMetric g₀ → M) (WithMetric.toWithMetric g₀ x)
        ((leviCivitaConnection I (WithMetric g₀)).curvatureTensor
          (WithMetric.toWithMetric g₀ x)
          (mfderiv I I (WithMetric.toWithMetric g₀) x u)
          (mfderiv I I (WithMetric.toWithMetric g₀) x v)
          (mfderiv I I (WithMetric.toWithMetric g₀) x w))) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩;
       (leviCivitaConnection I M).curvatureTensor x u v w) := by
  let _ : T2Space (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.t2Space
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  have hisom : IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g₀ → M) :=
    ⟨WithMetric.contMDiff_ofWithMetric, fun y ↦
      ⟨ContinuousLinearEquiv.refl ℝ _, by rw [WithMetric.mfderiv_ofWithMetric]; rfl⟩,
      fun y v₁ v₂ ↦ by rw [WithMetric.inner_def]; rfl⟩
  have hnat := hisom.mfderiv_curvatureTensor (WithMetric.toWithMetric g₀ x)
    (mfderiv I I (WithMetric.toWithMetric g₀) x u)
    (mfderiv I I (WithMetric.toWithMetric g₀) x v)
    (mfderiv I I (WithMetric.toWithMetric g₀) x w)
  have hu := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g₀) x u
  have hv := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g₀) x v
  have hw := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g₀) x w
  rwa [WithMetric.ofWithMetric_toWithMetric, hu, hv, hw] at hnat

private theorem curvatureTensor_withMetric_eq_of_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) (u v w : TangentSpace I x) :
    (let _ : T2Space (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) :=
        (WithMetric.homeomorph _).symm.t2Space;
      mfderiv I I (WithMetric.ofWithMetric : WithMetric _ → M) (WithMetric.toWithMetric _ x)
        ((leviCivitaConnection I (WithMetric
            (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)))).curvatureTensor
          (WithMetric.toWithMetric _ x)
          (mfderiv I I (WithMetric.toWithMetric _) x u)
          (mfderiv I I (WithMetric.toWithMetric _) x v)
          (mfderiv I I (WithMetric.toWithMetric _) x w))) =
      (let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space;
      mfderiv I I (WithMetric.ofWithMetric : WithMetric g → M) (WithMetric.toWithMetric g x)
        ((leviCivitaConnection I (WithMetric g)).curvatureTensor
          (WithMetric.toWithMetric g x)
          (mfderiv I I (WithMetric.toWithMetric g) x u)
          (mfderiv I I (WithMetric.toWithMetric g) x v)
          (mfderiv I I (WithMetric.toWithMetric g) x w))) := by
  let g_c := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  rw [mfderiv_ofWithMetric_curvatureTensor g_c x u v w,
    mfderiv_ofWithMetric_curvatureTensor g x u v w]
  exact congrArg (fun T ↦ T u v w)
    (Bundle.ContMDiffRiemannianMetric.curvatureTensor_leviCivitaConnection_rescale_const g hc x)

/-- **Homothety scaling of the Lipschitz–Killing curvature density**: under constant metric
rescaling `g ↦ c g` (`0 < c`), when `i ≤ dim E` and `dim E - i = 2r`, `K_i` scales by
`(c⁻¹)^r`. -/
theorem lipschitzKillingDensity_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {i r : ℕ} (hi : i ≤ Module.finrank ℝ E)
    (hsub : Module.finrank ℝ E - i = 2 * r) (x : M) :
    (let _ : T2Space (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) :=
        (WithMetric.homeomorph _).symm.t2Space;
      lipschitzKillingDensity I
        (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) i
        (WithMetric.toWithMetric _ x)) =
      c⁻¹ ^ r *
        (let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space;
        lipschitzKillingDensity I (WithMetric g) i (WithMetric.toWithMetric g x)) := by
  let g_c := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  let _ : T2Space (WithMetric g_c) := (WithMetric.homeomorph g_c).symm.t2Space
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let d := Module.finrank ℝ (TangentSpace I (WithMetric.toWithMetric g x))
  let b := stdOrthonormalBasis ℝ (TangentSpace I (WithMetric.toWithMetric g x))
  let s : ℝ := (Real.sqrt c)⁻¹
  have hs0 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let eT : TangentSpace I (WithMetric.toWithMetric g x) ≃ₗ[ℝ]
      TangentSpace I (WithMetric.toWithMetric g_c x) :=
    { toFun := fun v ↦ mfderiv I I (WithMetric.toWithMetric g_c) x
        (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) v)
      invFun := fun v ↦ mfderiv I I (WithMetric.toWithMetric g) x
        (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g_c x) v)
      map_add' := fun u v ↦ by simp
      map_smul' := fun r v ↦ by simp
      left_inv := fun v ↦ by
        have h1 := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g_c) x
          (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) v)
        have h2 := WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric (g := g)
          (WithMetric.toWithMetric g x) v
        dsimp only at h1 ⊢
        rw [WithMetric.ofWithMetric_toWithMetric] at h2
        rw [h1, h2]
      right_inv := fun v ↦ by
        have h1 := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) x
          (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g_c x) v)
        have h2 := WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric (g := g_c)
          (WithMetric.toWithMetric g_c x) v
        dsimp only at h1 ⊢
        rw [WithMetric.ofWithMetric_toWithMetric] at h2
        rw [h1, h2] }
  let b_lin : Module.Basis (Fin d) ℝ (TangentSpace I (WithMetric.toWithMetric g_c x)) :=
    (b.toBasis.map eT).unitsSMul fun _ ↦ Units.mk0 s (inv_ne_zero hs0.ne')
  have hb_lin_apply (k : Fin d) : b_lin k = s • eT (b k) := by
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, Module.Basis.map_apply,
      OrthonormalBasis.coe_toBasis]
  have hb_on : Orthonormal ℝ b_lin := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [hb_lin_apply j, hb_lin_apply k, WithMetric.inner_rescale]
    have hmc (l : Fin d) :
        mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g_c x) (s • eT (b l)) =
          s • mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) (b l) := by
      have h1 := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g_c) x
        (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) (b l))
      have heT_apply : eT (b l) = mfderiv I I (WithMetric.toWithMetric g_c) x
          (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) (b l)) := rfl
      rw [map_smul, heT_apply, h1]
    have hinner_g : g.inner x
        (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g_c x) (s • eT (b j)))
        (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g_c x) (s • eT (b k))) =
        s * s * ⟪b j, b k⟫_ℝ := by
      rw [hmc j, hmc k]
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← WithMetric.inner_def (x := WithMetric.toWithMetric g x) (b j) (b k)]
      ring
    rw [WithMetric.ofWithMetric_toWithMetric, hinner_g, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs
    · have hss : s * s * c = 1 := by
        simp only [s]; field_simp; exact (Real.sq_sqrt hc.le).symm
      simpa [mul_assoc, mul_comm, mul_left_comm] using hss
    · simp
  let b' : OrthonormalBasis (Fin d) ℝ (TangentSpace I (WithMetric.toWithMetric g_c x)) :=
    b_lin.toOrthonormalBasis hb_on
  have hb'_apply (k : Fin d) : b' k = s • eT (b k) := by
    rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis, hb_lin_apply]
  rw [lipschitzKillingDensity_eq_of_orthonormalBasis I (WithMetric g_c) hi hsub
      (WithMetric.toWithMetric g_c x) b',
    lipschitzKillingDensity_eq_of_orthonormalBasis I (WithMetric g) hi hsub
      (WithMetric.toWithMetric g x) b]
  have hfactor (k₁ k₂ k₃ k₄ : Fin d) :
      ⟪(leviCivitaConnection I (WithMetric g_c)).curvatureTensor
          (WithMetric.toWithMetric g_c x) (b' k₁) (b' k₂) (b' k₃), b' k₄⟫_ℝ =
        c⁻¹ * ⟪(leviCivitaConnection I (WithMetric g)).curvatureTensor
          (WithMetric.toWithMetric g x) (b k₁) (b k₂) (b k₃), b k₄⟫_ℝ := by
    rw [hb'_apply k₁, hb'_apply k₂, hb'_apply k₃, hb'_apply k₄]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [WithMetric.inner_rescale, WithMetric.ofWithMetric_toWithMetric]
    let u (k : Fin d) : TangentSpace I x :=
      mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) (b k)
    have heT (k : Fin d) : eT (b k) = mfderiv I I (WithMetric.toWithMetric g_c) x (u k) := rfl
    have hbk (k : Fin d) : b k = mfderiv I I (WithMetric.toWithMetric g) x (u k) := by
      have h2 := WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric (g := g)
        (WithMetric.toWithMetric g x) (b k)
      rw [WithMetric.ofWithMetric_toWithMetric] at h2
      exact h2.symm
    have hcurv_eq := curvatureTensor_withMetric_eq_of_rescale_const g hc x (u k₁) (u k₂) (u k₃)
    dsimp only at hcurv_eq
    rw [heT k₁, heT k₂, heT k₃, hcurv_eq, ← hbk k₁, ← hbk k₂, ← hbk k₃]
    have hmf_vec :
        mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g_c x) (eT (b k₄)) =
          mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) (b k₄) :=
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g_c) x
        (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) (b k₄))
    rw [hmf_vec, ← WithMetric.inner_def (x := WithMetric.toWithMetric g x)]
    have hcoeff : c * (s * (s * (s * s))) = c⁻¹ := by
      simp only [s]
      have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      calc c * ((Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹)))
          = c * ((Real.sqrt c ^ 2)⁻¹ * (Real.sqrt c ^ 2)⁻¹) := by ring
        _ = c * (c⁻¹ * c⁻¹) := by rw [hsq]
        _ = c⁻¹ := by field_simp
    calc s * (s * (s * (s * (c *
          ⟪(leviCivitaConnection I (WithMetric g)).curvatureTensor
            (WithMetric.toWithMetric g x) (b k₁) (b k₂) (b k₃), b k₄⟫_ℝ))))
        = (c * (s * (s * (s * s)))) *
          ⟪(leviCivitaConnection I (WithMetric g)).curvatureTensor
            (WithMetric.toWithMetric g x) (b k₁) (b k₂) (b k₃), b k₄⟫_ℝ := by ring
      _ = c⁻¹ * ⟪(leviCivitaConnection I (WithMetric g)).curvatureTensor
            (WithMetric.toWithMetric g x) (b k₁) (b k₂) (b k₃), b k₄⟫_ℝ := by rw [hcoeff]
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_left_comm (Equiv.Perm.sign _ : ℝ) (c⁻¹ ^ r), ← Finset.mul_sum]
  ring

/-- **Homothety scaling of the Weyl intrinsic volume**: under constant metric rescaling `g ↦ c g`
(`0 < c`), on a compact manifold (and more generally any Lindelöf manifold), the `i`-th Weyl
intrinsic volume scales by `c ^ (i / 2)` for every `i : ℕ`. -/
theorem weylIntrinsicVolume_rescale_const [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    (let _ : T2Space (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) :=
        (WithMetric.homeomorph _).symm.t2Space;
      weylIntrinsicVolume I
        (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) i) =
      c ^ ((i : ℝ) / 2) *
        (let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space;
        weylIntrinsicVolume I (WithMetric g) i) := by
  let g_c := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  let _ : T2Space (WithMetric g_c) := (WithMetric.homeomorph g_c).symm.t2Space
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  by_cases h : i ≤ Module.finrank ℝ E ∧ Even (Module.finrank ℝ E - i)
  · obtain ⟨hi, heven⟩ := h
    let r := (Module.finrank ℝ E - i) / 2
    have hsub : Module.finrank ℝ E - i = 2 * r := by
      rcases heven with ⟨k, hk⟩
      omega
    let φ : M → ℝ := fun y ↦ lipschitzKillingDensity I (WithMetric g_c) i
      (WithMetric.toWithMetric g_c y)
    have hLHS :
        weylIntrinsicVolume I (WithMetric g_c) i =
          ∫ x, φ x.ofWithMetric ∂riemannianVolume I (WithMetric g_c) := rfl
    rw [hLHS, WithMetric.integral_riemannianVolume_rescale
      (hf := contMDiff_const) (hf_pos := fun _ ↦ hc) φ]
    have hRHS_eq :
        (∫ x, c ^ ((Module.finrank ℝ E : ℝ) / 2) • φ x.ofWithMetric
          ∂riemannianVolume I (WithMetric g)) =
        (c ^ ((Module.finrank ℝ E : ℝ) / 2) * c⁻¹ ^ r) *
          weylIntrinsicVolume I (WithMetric g) i := by
      have hpt (x : WithMetric g) :
          c ^ ((Module.finrank ℝ E : ℝ) / 2) • φ x.ofWithMetric =
            (c ^ ((Module.finrank ℝ E : ℝ) / 2) * c⁻¹ ^ r) *
              lipschitzKillingDensity I (WithMetric g) i x := by
        dsimp only [φ]
        have hsc := lipschitzKillingDensity_rescale_const g hc hi hsub x.ofWithMetric
        dsimp only at hsc
        rw [WithMetric.toWithMetric_ofWithMetric] at hsc
        rw [smul_eq_mul, hsc, mul_assoc]
      simp_rw [hpt, integral_const_mul, weylIntrinsicVolume_def]
    rw [hRHS_eq]
    congr 1
    have hexp : (Module.finrank ℝ E : ℝ) / 2 - (r : ℝ) = (i : ℝ) / 2 := by
      have hnat : (Module.finrank ℝ E : ℝ) = (i : ℝ) + 2 * (r : ℝ) := by exact_mod_cast (by omega :
        Module.finrank ℝ E = i + 2 * r)
      rw [hnat]
      ring
    rw [← Real.rpow_natCast c⁻¹ r, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
      ← Real.rpow_add hc, ← sub_eq_add_neg, hexp]
  · rcases lt_or_ge (Module.finrank ℝ E) i with hgt | hle
    · rw [weylIntrinsicVolume_of_gt_finrank I (WithMetric g_c) hgt,
        weylIntrinsicVolume_of_gt_finrank I (WithMetric g) hgt, mul_zero]
    · have hodd : Odd (Module.finrank ℝ E - i) :=
        Nat.not_even_iff_odd.mp fun hev ↦ h ⟨hle, hev⟩
      rw [weylIntrinsicVolume_of_odd_sub I (WithMetric g_c) hodd,
        weylIntrinsicVolume_of_odd_sub I (WithMetric g) hodd, mul_zero]

end Rescaling

end PaperLib.Riemannian
