module

public import PaperLib.Geometry.InformationGeometry.FisherRao.ProductMetric
public import PaperLib.Geometry.InformationGeometry.FisherRao.Replicator

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Product Replicator Dynamics, Well-Posedness, and Nash Limit Criterion

Continuous-time multi-population replicator dynamics on `ProductSimplex n c` and
`ClosedProductSimplex n c` in `PaperLib.InformationGeometry`.

## Main definitions

- `IsProductReplicatorSol`: interior product replicator trajectory predicate on `s : Set ℝ`
  using `HasDerivWithinAt`.
- `IsClosedProductSimplexNash`: multi-population Nash equilibrium predicate on
  `ClosedProductSimplex n c`.

## Main results

- `isProductReplicatorSol_productExp_within_iff`, `isProductReplicatorSol_productExp_iff`:
  equivalence with the unconstrained tangent-space ODE via `productExp`.
- `exists_unique_productReplicatorSol_of_lipschitz`,
  `exists_unique_productReplicatorSol_of_frobenius_lipschitz`:
  global well-posedness for payoffs Lipschitz in either the product Fisher–Rao or Frobenius metric.
- `IsClosedProductSimplexNash.closedProductReplicatorOp_eq_zero`,
  `hasDerivWithinAt_log_div_along_productReplicator`, `tendsto_productReplicator_mem_nash`:
  Bomze's Nash equilibrium limit criterion on product simplices.

## References

- S. Amari, *Information Geometry and Its Applications*, Springer, 2016
  (`10.1007/978-4-431-55978-8`).
- N. Ay, J. Jost, H. V. Lê, and L. J. Schwachhöfer, *Information Geometry*, Springer, 2017
  (`10.1007/978-3-319-56478-4`).
- P. D. Taylor and L. B. Jonker, *Evolutionary stable strategies and game dynamics*, Mathematical
  Biosciences, 1978 (`10.1016/0025-5564(78)90077-9`).
-/

public section

open Filter Set Topology
open scoped NNReal Topology

noncomputable section

namespace PaperLib.InformationGeometry

section ProductReplicatorODE

/-- Predicate stating that `W : ℝ → ProductSimplex n c` is a product replicator trajectory
for the payoff field `F : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)` on `s : Set ℝ`. -/
@[expose] def IsProductReplicatorSol {n c : ℕ}
    (F : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c))
    (W : ℝ → ProductSimplex n c) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (W τ).val)
    (productReplicatorOp (W t) (F (W t))).toAmbient s t

theorem isProductReplicatorSol_productExp_within_iff {n c : ℕ} [NeZero c]
    (F : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c))
    (W₀ : ProductSimplex n c) (V : ℝ → TangentProductSimplex n c) (s : Set ℝ) :
    IsProductReplicatorSol F (fun t ↦ productExp W₀ (V t).toAmbient) s ↔
      ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (V τ).toAmbient)
        (productTangentProj n c (F (productExp W₀ (V t).toAmbient))).toAmbient s t := by
  refine ⟨?_, ?_⟩
  · intro hW t ht
    let W := fun τ ↦ productExp W₀ (V τ).toAmbient
    have hlog : ∀ ij : Fin n × Fin c, HasDerivWithinAt
        (fun τ ↦ Real.log (W τ ij.1 ij.2 / W₀ ij.1 ij.2))
        (F (W t) ij - ∑ k : Fin c, W t ij.1 k * F (W t) (ij.1, k)) s t := fun ⟨i, j⟩ ↦ by
      have hcoord := (coordProjProd n c (i, j)).hasFDerivAt.comp_hasDerivWithinAt t (hW t ht)
      refine ((Real.hasDerivAt_log (div_pos ((W t).pos i j) (W₀.pos i j)).ne').comp_hasDerivWithinAt
        t (hcoord.div_const (W₀ i j))).congr_deriv ?_
      simp only [coordProjProd_apply, TangentProductSimplex.toAmbient_apply,
        productReplicatorOp_apply]
      have hw0 := W₀.ne_zero i j; have hwt := (W t).ne_zero i j; field_simp; ring
    let L : ℝ → EuclideanSpace ℝ (Fin n × Fin c) :=
      fun τ ↦ WithLp.toLp 2 fun ij ↦ Real.log (W τ ij.1 ij.2 / W₀ ij.1 ij.2)
    let M : EuclideanSpace ℝ (Fin n × Fin c) :=
      WithLp.toLp 2 fun ij ↦ ∑ k : Fin c, W t ij.1 k * F (W t) (ij.1, k)
    have hproj : HasDerivWithinAt (⇑(productTangentProjAmbient n c) ∘ L)
        ((productTangentProjAmbient n c) (F (W t) - M)) s t :=
      (productTangentProjAmbient n c).hasFDerivAt.comp_hasDerivWithinAt t
        (((toProdEuclideanEquiv n c).symm.hasFDerivAt.comp_hasDerivWithinAt t
          (hasDerivWithinAt_pi.mpr hlog)).congr_deriv (by ext ⟨i, j⟩; rfl) :
          HasDerivWithinAt L (F (W t) - M) s t)
    have hVeq : (⇑(productTangentProjAmbient n c) ∘ L) = fun τ ↦ (V τ).toAmbient := by
      ext τ ⟨i, j⟩; simp only [Function.comp_apply, productTangentProjAmbient_apply, L,
        ← simplexLog_apply]
      exact congrArg (fun U : TangentProductSimplex n c ↦ U.toAmbient (i, j))
        (productLog_productExp W₀ (V τ))
    have hM0 : productTangentProjAmbient n c M = 0 := by
      ext ⟨i, j⟩; simp only [productTangentProjAmbient_apply, PiLp.zero_apply, M,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c); field_simp; ring
    rw [hVeq, map_sub, hM0, sub_zero] at hproj; exact hproj
  · intro hV t ht
    refine ((hasFDerivAt_coe_productExp W₀ (V t).toAmbient).comp_hasDerivWithinAt t
      (hV t ht)).congr_deriv ?_
    simp

/-- Equivalence between the product replicator ODE on `ProductSimplex n c` and the unconstrained
tangent-space ODE on `TangentProductSimplex n c` via `productExp`. -/
theorem isProductReplicatorSol_productExp_iff {n c : ℕ} [NeZero c]
    (F : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c))
    (W₀ : ProductSimplex n c) (V : ℝ → TangentProductSimplex n c) :
    IsProductReplicatorSol F (fun t ↦ productExp W₀ (V t).toAmbient) Set.univ ↔
      ∀ t : ℝ, HasDerivAt (fun τ ↦ (V τ).toAmbient)
        (productTangentProj n c (F (productExp W₀ (V t).toAmbient))).toAmbient t := by
  simpa [hasDerivWithinAt_univ] using isProductReplicatorSol_productExp_within_iff F W₀ V Set.univ

private theorem exists_unique_productReplicatorSol_of_tangent_lipschitz {n c : ℕ} [NeZero c]
    (F : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c))
    (W₀ : ProductSimplex n c) (K : ℝ≥0)
    (hG : LipschitzWith K (fun V : TangentProductSimplex n c ↦
      productTangentProj n c (F (productExp W₀ V.toAmbient)))) :
    ∃! W : ℝ → ProductSimplex n c, W 0 = W₀ ∧ IsProductReplicatorSol F W Set.univ := by
  let G : TangentProductSimplex n c → TangentProductSimplex n c :=
    fun V ↦ productTangentProj n c (F (productExp W₀ V.toAmbient))
  let V := ODE.globalSolution G hG 0
  refine ⟨fun t ↦ productExp W₀ (V t).toAmbient, ⟨by simp [V, ODE.globalSolution_zero],
      (isProductReplicatorSol_productExp_iff F W₀ V).mpr fun t ↦
      (TangentProductSimplex.toAmbientCLM n c).hasFDerivAt.comp_hasDerivAt t
        (ODE.hasDerivAt_globalSolution G hG 0 t)⟩, ?_⟩
  rintro W' ⟨hW'0, hW'sol⟩; let V' := fun t ↦ productLog W₀ (W' t)
  have hW'eq : W' = fun t ↦ productExp W₀ (V' t).toAmbient :=
    funext fun t ↦ (productExp_productLog W₀ (W' t)).symm
  have hV'_deriv : ∀ t : ℝ, HasDerivAt V' (G (V' t)) t := fun t ↦ by
    simpa [G, V', Function.comp_def] using (productTangentProj n c).hasFDerivAt.comp_hasDerivAt t
      (((isProductReplicatorSol_productExp_iff F W₀ V').mp (hW'eq ▸ hW'sol)) t)
  rw [hW'eq, show V' = V by simpa [V, V', hW'0] using ODE.eq_globalSolution G hG hV'_deriv]

private theorem exists_unique_productReplicatorSol_of_amb_lipschitz {n c : ℕ} [NeZero c]
    (F : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c))
    (W₀ : ProductSimplex n c) (K : ℝ≥0) (hamb : ∀ V₁ V₂ : TangentProductSimplex n c,
      ‖F (productExp W₀ V₁.toAmbient) - F (productExp W₀ V₂.toAmbient)‖ ≤
        K * ‖V₁.toAmbient - V₂.toAmbient‖) :
    ∃! W : ℝ → ProductSimplex n c, W 0 = W₀ ∧ IsProductReplicatorSol F W Set.univ := by
  refine exists_unique_productReplicatorSol_of_tangent_lipschitz F W₀ K
    (LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_)
  rw [dist_eq_norm, ← map_sub]
  refine (norm_productTangentProj_le n c _).trans ((hamb V₁ V₂).trans_eq ?_)
  rw [dist_eq_norm (a := V₁), ← TangentProductSimplex.toAmbientCLM_apply,
    ← TangentProductSimplex.toAmbientCLM_apply, ← map_sub,
    TangentProductSimplex.toAmbientCLM_apply, TangentProductSimplex.norm_toAmbient]

/-- Global existence and uniqueness of product replicator trajectories for payoffs Lipschitz
with respect to the product Fisher–Rao metric. -/
theorem exists_unique_productReplicatorSol_of_lipschitz {n c : ℕ} [NeZero c]
    {F : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (W₀ : ProductSimplex n c) :
    ∃! W : ℝ → ProductSimplex n c, W 0 = W₀ ∧ IsProductReplicatorSol F W Set.univ := by
  refine exists_unique_productReplicatorSol_of_amb_lipschitz F W₀ K fun V₁ V₂ ↦ ?_
  have hexp := (lipschitzWith_productExp n c W₀).dist_le_mul V₁.toAmbient V₂.toAmbient
  rw [NNReal.coe_one, one_mul] at hexp
  rw [← dist_eq_norm, ← dist_eq_norm (a := V₁.toAmbient)]
  exact (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hexp K.coe_nonneg)

/-- Global existence and uniqueness of product replicator trajectories for payoffs Lipschitz
with respect to the ambient Frobenius metric. -/
theorem exists_unique_productReplicatorSol_of_frobenius_lipschitz {n c : ℕ} [NeZero c]
    {F : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)} {K : ℝ≥0}
    (hF : ∀ W₁ W₂ : ProductSimplex n c, ‖F W₁ - F W₂‖ ≤ K * ‖W₁.val - W₂.val‖)
    (W₀ : ProductSimplex n c) :
    ∃! W : ℝ → ProductSimplex n c, W 0 = W₀ ∧ IsProductReplicatorSol F W Set.univ := by
  refine exists_unique_productReplicatorSol_of_amb_lipschitz F W₀ K fun V₁ V₂ ↦ ?_
  have hexp := (lipschitzWith_coe_productExp W₀).dist_le_mul V₁.toAmbient V₂.toAmbient
  rw [dist_eq_norm (a := (productExp W₀ V₁.toAmbient).val),
    dist_eq_norm (a := V₁.toAmbient), NNReal.coe_one, one_mul] at hexp
  exact (hF _ _).trans (mul_le_mul_of_nonneg_left hexp K.coe_nonneg)

/-- Nash equilibrium predicate on `ClosedProductSimplex n c` for a continuous multi-population
payoff field `F : ClosedProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)`: every active
strategy `j` (`0 < W i j`) in every population `i` achieves maximal payoff `F W (i, j)`. -/
@[expose] def IsClosedProductSimplexNash {n c : ℕ}
    (F : ClosedProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c))
    (W : ClosedProductSimplex n c) : Prop :=
  ∀ i : Fin n, ∀ j : Fin c, 0 < W i j → ∀ k : Fin c, F W (i, k) ≤ F W (i, j)

theorem isClosedProductSimplexNash_def {n c : ℕ}
    (F : ClosedProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c))
    (W : ClosedProductSimplex n c) :
    IsClosedProductSimplexNash F W ↔
      ∀ i : Fin n, ∀ j : Fin c, 0 < W i j → ∀ k : Fin c, F W (i, k) ≤ F W (i, j) :=
  Iff.rfl

theorem isClosedProductSimplexNash_iff_row {n c : ℕ}
    (F : ClosedProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c))
    (W : ClosedProductSimplex n c) :
    IsClosedProductSimplexNash F W ↔
      ∀ i : Fin n, IsClosedSimplexNash (fun _ : ClosedSimplex c ↦ rowSlice n c i (F W)) (W i) :=
  Iff.rfl

theorem IsClosedProductSimplexNash.closedProductReplicatorOp_eq_zero {n c : ℕ}
    {F : ClosedProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)}
    {W : ClosedProductSimplex n c} (hW : IsClosedProductSimplexNash F W) :
    closedProductReplicatorOp W (F W) = 0 := by
  ext i j
  simp only [closedProductReplicatorOp_apply, PiLp.zero_apply]
  have hrow := IsClosedSimplexNash.closedReplicatorOp_eq_zero
    ((isClosedProductSimplexNash_iff_row F W).1 hW i)
  have hj := congrArg (fun u : TangentSimplex c ↦ u.1 j) hrow
  simpa [closedReplicatorOp_apply] using hj

/-- Pairwise logarithmic ratio derivative identity along interior product replicator trajectories.
-/
theorem hasDerivWithinAt_log_div_along_productReplicator {n c : ℕ}
    {F : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)}
    {W : ℝ → ProductSimplex n c} {s : Set ℝ} (hW : IsProductReplicatorSol F W s)
    {t : ℝ} (ht : t ∈ s) (i : Fin n) (j k : Fin c) :
    HasDerivWithinAt (fun τ ↦ Real.log (W τ i j) - Real.log (W τ i k))
      (F (W t) (i, j) - F (W t) (i, k)) s t := by
  have hj_d : HasDerivWithinAt (fun τ ↦ W τ i j)
      (W t i j * (F (W t) (i, j) - ∑ m : Fin c, W t i m * F (W t) (i, m))) s t := by
    change HasDerivWithinAt (fun τ ↦ (coordProjProd n c (i, j)) (W τ).val)
      (coordProjProd n c (i, j) (productReplicatorOp (W t) (F (W t))).toAmbient) s t
    exact (coordProjProd n c (i, j)).hasFDerivAt.comp_hasDerivWithinAt t (hW t ht)
  have hk_d : HasDerivWithinAt (fun τ ↦ W τ i k)
      (W t i k * (F (W t) (i, k) - ∑ m : Fin c, W t i m * F (W t) (i, m))) s t := by
    change HasDerivWithinAt (fun τ ↦ (coordProjProd n c (i, k)) (W τ).val)
      (coordProjProd n c (i, k) (productReplicatorOp (W t) (F (W t))).toAmbient) s t
    exact (coordProjProd n c (i, k)).hasFDerivAt.comp_hasDerivWithinAt t (hW t ht)
  have hlj : HasDerivWithinAt (fun τ ↦ Real.log (W τ i j))
      (F (W t) (i, j) - ∑ m : Fin c, W t i m * F (W t) (i, m)) s t := by
    convert hj_d.log ((W t).ne_zero i j) using 1
    field_simp [(W t).ne_zero i j]
  have hlk : HasDerivWithinAt (fun τ ↦ Real.log (W τ i k))
      (F (W t) (i, k) - ∑ m : Fin c, W t i m * F (W t) (i, m)) s t := by
    convert hk_d.log ((W t).ne_zero i k) using 1
    field_simp [(W t).ne_zero i k]
  convert hlj.sub hlk using 1; ring

private lemma closedProductSimplex_continuous_apply {n c : ℕ} (i : Fin n) (j : Fin c) :
    Continuous (fun W : ClosedProductSimplex n c ↦ W i j) :=
  (ClosedSimplex.continuous_apply c j).comp
    ((continuous_apply i).comp (ClosedProductSimplex.rowHomeomorph n c).continuous)

/-- **Bomze's criterion on product simplices**: every limit point
`W_star : ClosedProductSimplex n c` as `t → ∞` of an interior product replicator trajectory for a
continuous payoff field `Fbar` is a Nash equilibrium of `Fbar`. -/
theorem tendsto_productReplicator_mem_nash {n c : ℕ}
    {Fbar : ClosedProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)} (hF : Continuous Fbar)
    {W : ℝ → ProductSimplex n c}
    (hW : IsProductReplicatorSol (fun Q ↦ Fbar (ClosedProductSimplex.ofOpen Q)) W (Ici 0))
    {W_star : ClosedProductSimplex n c}
    (hlim : Tendsto (fun t ↦ ClosedProductSimplex.ofOpen (W t)) atTop (𝓝 W_star)) :
    IsClosedProductSimplexNash Fbar W_star := by
  intro i j hj k; by_contra! hlt
  have hlt' : Fbar W_star (i, j) < Fbar W_star (i, k) := hlt
  set δ : ℝ := (Fbar W_star (i, k) - Fbar W_star (i, j)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.2 hlt')
  have hdiff_lim : Tendsto
      (fun t ↦ Fbar (ClosedProductSimplex.ofOpen (W t)) (i, k) -
        Fbar (ClosedProductSimplex.ofOpen (W t)) (i, j))
      atTop (𝓝 (Fbar W_star (i, k) - Fbar W_star (i, j))) :=
    ((coordProjProd n c (i, k)).continuous.comp hF |>.tendsto W_star |>.comp hlim).sub
      ((coordProjProd n c (i, j)).continuous.comp hF |>.tendsto W_star |>.comp hlim)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hdiff_lim.eventually (Ici_mem_nhds (half_lt_self (sub_pos.2 hlt'))))
  set T : ℝ := max T₀ 0; have hT_nonneg : 0 ≤ T := le_max_right _ _
  let g : ℝ → ℝ := fun t ↦ Real.log (W t i k) - Real.log (W t i j)
  let g' : ℝ → ℝ := fun t ↦
    Fbar (ClosedProductSimplex.ofOpen (W t)) (i, k) -
      Fbar (ClosedProductSimplex.ofOpen (W t)) (i, j)
  have hg_deriv : ∀ t ≥ T, HasDerivWithinAt g (g' t) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_log_div_along_productReplicator hW (hT_nonneg.trans ht) i k j
  have hg_growth : ∀ t ≥ T, g T + δ * (t - T) ≤ g t := by
    intro t ht; rcases eq_or_lt_of_le ht with rfl | hTt
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hTt
        (fun s hs ↦ (hg_deriv s hs.1).continuousWithinAt.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hT_nonneg)))
        (fun s hs ↦ (hg_deriv s hs.1.le).hasDerivAt
          (Ici_mem_nhds (hT_nonneg.trans_lt hs.1)))
      have hδ_le : δ ≤ (g t - g T) / (t - T) :=
        (hT₀ ξ ((le_max_left T₀ 0).trans hξ.1.le)).trans_eq hslope
      rw [le_div_iff₀ (sub_pos.2 hTt)] at hδ_le; linarith
  have hwj_lim :
      Tendsto (fun t ↦ Real.log (W t i j)) atTop (𝓝 (Real.log (W_star i j))) :=
    (Real.continuousAt_log hj.ne').tendsto.comp
      ((closedProductSimplex_continuous_apply i j).tendsto W_star |>.comp hlim)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    (hwj_lim.eventually (Ici_mem_nhds (sub_one_lt (Real.log (W_star i j)))))
  let t : ℝ := max (max T T₁) (T + (1 - Real.log (W_star i j) - g T + 1) / δ)
  have htT : T ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have htT₁ : T₁ ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have hlog_k : Real.log (W t i k) ≤ 0 :=
    Real.log_nonpos ((W t i).nonneg k) ((W t i).le_one k)
  have hgt_upper : g t ≤ 1 - Real.log (W_star i j) := by
    have hj_lb := hT₁ t htT₁; dsimp [g]; linarith
  have hgt_lower : 1 - Real.log (W_star i j) < g t := by
    have h3 : (1 - Real.log (W_star i j) - g T + 1) / δ ≤ t - T := by
      linarith [le_max_right (max T T₁) (T + (1 - Real.log (W_star i j) - g T + 1) / δ)]
    rw [div_le_iff₀ hδ, mul_comm] at h3; linarith [hg_growth t htT]
  linarith

end ProductReplicatorODE

end PaperLib.InformationGeometry
