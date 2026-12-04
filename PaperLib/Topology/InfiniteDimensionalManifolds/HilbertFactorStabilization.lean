module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells

import PaperLib.Topology.Manifold.TorunczykCharacterization

/-!
# Hilbert-Space Factor Stabilization, Klee's Closed-Ball Theorem, and Rigidity Corollaries

This module develops explicit homeomorphisms, unconditional discrete-cells theorems,
non-local-compactness criteria for products, and unconditional `@[megatheorem_corollary]`
consequences of Toruńczyk's $\ell_2$-characterization and the Dobrowolski–Toruńczyk theorem:

1. **Explicit homeomorphisms on $\ell_2$**: the even-odd coordinate-interleaving homeomorphism
   `TopologicalSpace.ell2SpaceProdHomeomorph` ($\ell_2 \times \ell_2 \simeq_t \ell_2$) and the
   radial homeomorphism `TopologicalSpace.openUnitBallEll2Homeomorph` from the open unit ball
   $B(0, 1) \subset \ell_2$ onto $\ell_2$, with full `@[simp, grind =]` evaluation APIs.
2. **Discrete-cells theorems and non-local-compactness criteria**:
   `TopologicalSpace.hasTorunczykDiscreteCellsProperty_prod_ell2Space` and
   `TopologicalSpace.hasTorunczykDiscreteCellsProperty_ell2Space_prod` establishing
   `TopologicalSpace.HasTorunczykDiscreteCellsProperty` for $X \times \ell_2$ and
   $\ell_2 \times X$ for every metrizable space $X$ (without any compactness assumption),
   `TopologicalSpace.hasTorunczykDiscreteCellsProperty_closedBall_ell2Space` for every
   positive-radius closed ball $\overline{B}(x_0, r) \subseteq \ell_2$, and
   non-local-compactness criteria for countable and binary products
   (`TopologicalSpace.not_locallyCompactSpace_pi_nat_of_frequently_not_compactSpace`,
   `TopologicalSpace.not_locallyCompactSpace_prod_left`,
   `TopologicalSpace.not_locallyCompactSpace_prod_right`).
3. **Toruńczyk's unrestricted Polish-AR $\ell_2$-stabilization theorem and Klee's closed-ball
   theorem (`@[megatheorem_corollary]`)**: $X \times \ell_2 \simeq_t \ell_2$,
   $\ell_2 \times X \simeq_t \ell_2$, $X \times Y \simeq_t \ell_2$, $Y \times X \simeq_t \ell_2$,
   $X \times \mathbb{R}^{\mathbb{N}} \simeq_t \ell_2$, and $C \times \ell_2 \simeq_t \ell_2$ for
   arbitrary Polish absolute retracts and nonempty Polish convex subsets of locally convex real
   topological vector spaces, together with Klee's closed-ball theorem
   $\overline{B}(x_0, r) \simeq_t \ell_2$ for every $x_0 \in \ell_2$ and $r > 0$.
4. **Dobrowolski–Toruńczyk and Kadec–Anderson product and rigidity corollaries
   (`@[megatheorem_corollary]`)**: countable and binary products of Polish absolute-retract
   topological groups (multiplicative and additive), countable powers $G^{\mathbb{N}} \simeq_t
   \ell_2$ and $\ell_2^{\mathbb{N}} \simeq_t \ell_2$, countable products of Polish locally convex
   real vector spaces with infinitely many nontrivial factors, and Kadec–Anderson mutual
   homeomorphism rigidity $E_1 \simeq_t E_2$ across arbitrary universes for infinite-dimensional
   separable Fréchet and real Banach spaces.

## Main declarations

- `TopologicalSpace.ell2SpaceProdHomeomorph`, `TopologicalSpace.openUnitBallEll2Homeomorph`:
  explicit homeomorphisms $\ell_2 \times \ell_2 \simeq_t \ell_2$ and $B_{\ell_2}(0, 1) \simeq_t
  \ell_2$.
- `TopologicalSpace.hasTorunczykDiscreteCellsProperty_prod_ell2Space`,
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_ell2Space_prod`,
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_closedBall_ell2Space`: discrete-cells
  theorems for arbitrary metrizable products with $\ell_2$ and closed balls in $\ell_2$.
- `TopologicalSpace.not_locallyCompactSpace_pi_nat_of_frequently_not_compactSpace`,
  `TopologicalSpace.not_locallyCompactSpace_prod_left`,
  `TopologicalSpace.not_locallyCompactSpace_prod_right`: non-local-compactness criteria for
  countable and binary products.
- `TopologicalSpace.nonempty_prod_ell2Space_homeomorph_ell2Space`,
  `TopologicalSpace.nonempty_ell2Space_prod_homeomorph_ell2Space`,
  `TopologicalSpace.nonempty_prod_homeomorph_ell2Space_of_polishSpace`,
  `TopologicalSpace.nonempty_polishSpace_prod_homeomorph_ell2Space`,
  `TopologicalSpace.nonempty_prod_pi_nat_real_homeomorph_ell2Space`,
  `TopologicalSpace.nonempty_convex_prod_ell2Space_homeomorph_ell2Space`: Toruńczyk's unrestricted
  Polish-AR $\ell_2$-stabilization theorems.
- `TopologicalSpace.nonempty_closedBall_homeomorph_ell2Space`: Klee's closed-ball theorem for
  $\ell_2$.
- `TopologicalSpace.nonempty_pi_nat_homeomorph_ell2Space_of_topologicalGroup`,
  `TopologicalSpace.nonempty_pi_nat_homeomorph_ell2Space_of_topologicalAddGroup`,
  `TopologicalSpace.nonempty_nat_pow_homeomorph_ell2Space_of_topologicalGroup`,
  `TopologicalSpace.nonempty_prod_homeomorph_ell2Space_of_topologicalGroup_left`,
  `TopologicalSpace.nonempty_prod_homeomorph_ell2Space_of_topologicalGroup_right`,
  `TopologicalSpace.nonempty_nat_pi_ell2Space_homeomorph_ell2Space`,
  `TopologicalSpace.nonempty_pi_nat_homeomorph_ell2Space_of_locallyConvexSpace`,
  `TopologicalSpace.nonempty_homeomorph_of_locallyConvexSpace`,
  `TopologicalSpace.nonempty_homeomorph_of_banachSpace`: Dobrowolski–Toruńczyk product and
  Kadec–Anderson mutual homeomorphism rigidity corollaries.
-/

public section

open Filter Function Metric Set Topology

universe u v

namespace TopologicalSpace

/-! ### 1. Explicit Homeomorphisms on $\ell_2$ -/

section ExplicitEll2Homeomorphs

/-- Explicit even-odd coordinate-interleaving homeomorphism $\ell_2 \times \ell_2 \simeq_t \ell_2$
sending $(x, y)$ to $n \mapsto \text{if } n \equiv 0 \pmod 2 \text{ then } x_{n/2} \text{ else }
y_{n/2}$, with inverse $w \mapsto ((w_{2k})_{k \in \mathbb{N}}, (w_{2k+1})_{k \in \mathbb{N}})$. -/
@[expose]
noncomputable def ell2SpaceProdHomeomorph : ell2Space × ell2Space ≃ₜ ell2Space where
  toFun p := ⟨fun n ↦ if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2), by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    refine memℓp_gen (Summable.even_add_odd ?_ ?_)
    · refine (p.1.2.summable h2).congr fun k ↦ ?_
      have h0 : (2 * k) % 2 = 0 := by omega
      have h1 : (2 * k) / 2 = k := by omega
      simp [h0, h1]
    · refine (p.2.2.summable h2).congr fun k ↦ ?_
      have h1 : (2 * k + 1) / 2 = k := by omega
      simp [h1]⟩
  invFun w :=
    (⟨fun k ↦ w (2 * k), memℓp_gen
        ((w.2.summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective
          (fun a b h ↦ by omega))⟩,
     ⟨fun k ↦ w (2 * k + 1), memℓp_gen
        ((w.2.summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective
          (fun a b h ↦ by omega))⟩)
  left_inv := fun ⟨x, y⟩ ↦ Prod.ext
    (by
      ext k
      have h0 : (2 * k) % 2 = 0 := by omega
      have h1 : (2 * k) / 2 = k := by omega
      change (if (2 * k) % 2 = 0 then x ((2 * k) / 2) else y ((2 * k) / 2)) = x k
      rw [ite_eq_left h0, h1])
    (by
      ext k
      have h0 : (2 * k + 1) % 2 ≠ 0 := by omega
      have h1 : (2 * k + 1) / 2 = k := by omega
      change (if (2 * k + 1) % 2 = 0 then x ((2 * k + 1) / 2) else y ((2 * k + 1) / 2)) = y k
      rw [ite_eq_right h0, h1])
  right_inv w := by
    ext n
    by_cases h : n % 2 = 0
    · have heq : 2 * (n / 2) = n := by omega
      change (if n % 2 = 0 then w (2 * (n / 2)) else w (2 * (n / 2) + 1)) = w n
      rw [ite_eq_left h, heq]
    · have heq : 2 * (n / 2) + 1 = n := by omega
      change (if n % 2 = 0 then w (2 * (n / 2)) else w (2 * (n / 2) + 1)) = w n
      rw [ite_eq_right h, heq]
  continuous_toFun := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hmem : ∀ p : ell2Space × ell2Space,
        Memℓp (fun n : ℕ ↦ if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)) 2 := fun p ↦ by
      refine memℓp_gen (Summable.even_add_odd ?_ ?_)
      · refine (p.1.2.summable h2).congr fun k ↦ ?_
        have h0 : (2 * k) % 2 = 0 := by omega
        have h1 : (2 * k) / 2 = k := by omega
        simp [h0, h1]
      · refine (p.2.2.summable h2).congr fun k ↦ ?_
        have h1 : (2 * k + 1) / 2 = k := by omega
        simp [h1]
    let L : (ell2Space × ell2Space) →ₗ[ℝ] ell2Space :=
      { toFun := fun p ↦
          ⟨fun n ↦ if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2), hmem p⟩
        map_add' := fun p q ↦ by
          ext n
          rw [lp.coeFn_add, Pi.add_apply]
          change (if n % 2 = 0 then (p.1 + q.1) (n / 2) else (p.2 + q.2) (n / 2)) =
            (if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)) +
              (if n % 2 = 0 then q.1 (n / 2) else q.2 (n / 2))
          split_ifs <;> simp
        map_smul' := fun c p ↦ by
          ext n
          rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
          change (if n % 2 = 0 then (c • p.1) (n / 2) else (c • p.2) (n / 2)) =
            c • (if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2))
          split_ifs <;> simp }
    have hbound : ∀ p : ell2Space × ell2Space, ‖L p‖ ≤ 2 * ‖p‖ := fun p ↦ by
      have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
      have hsq : ‖L p‖ ^ (2 : ℝ) ≤ (2 * ‖p‖) ^ (2 : ℝ) := by
        have heven : (fun k ↦ ‖L p (2 * k)‖ ^ (2 : ENNReal).toReal) =
            fun k ↦ ‖p.1 k‖ ^ (2 : ENNReal).toReal := by
          ext k
          have h0 : (2 * k) % 2 = 0 := by omega
          have h1 : (2 * k) / 2 = k := by omega
          simp [L, h0, h1]
        have hodd : (fun k ↦ ‖L p (2 * k + 1)‖ ^ (2 : ENNReal).toReal) =
            fun k ↦ ‖p.2 k‖ ^ (2 : ENNReal).toReal := by
          ext k
          have h1 : (2 * k + 1) / 2 = k := by omega
          simp [L, h1]
        rw [← htoReal, lp.norm_rpow_eq_tsum h2,
          ← tsum_even_add_odd (f := fun n ↦ ‖L p n‖ ^ (2 : ENNReal).toReal)
            (heven.symm ▸ p.1.2.summable h2) (hodd.symm ▸ p.2.2.summable h2),
          heven, hodd, ← lp.norm_rpow_eq_tsum h2, ← lp.norm_rpow_eq_tsum h2, htoReal,
          Real.rpow_two, Real.rpow_two, Real.rpow_two]
        nlinarith [norm_fst_le p, norm_snd_le p, norm_nonneg p, norm_nonneg p.1, norm_nonneg p.2]
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (by norm_num : (0 : ℝ) < 2)).mp
        hsq
    exact (L.mkContinuous 2 hbound).continuous
  continuous_invFun := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    let R : ell2Space →ₗ[ℝ] (ell2Space × ell2Space) :=
      { toFun := fun w ↦
          (⟨fun k ↦ w (2 * k), memℓp_gen ((w.2.summable h2).comp_injective
              (fun a b h ↦ by omega))⟩,
           ⟨fun k ↦ w (2 * k + 1), memℓp_gen ((w.2.summable h2).comp_injective
              (fun a b h ↦ by omega))⟩)
        map_add' := fun x y ↦ Prod.ext
          (by ext k; change (x + y) (2 * k) = x (2 * k) + y (2 * k); rfl)
          (by ext k; change (x + y) (2 * k + 1) = x (2 * k + 1) + y (2 * k + 1); rfl)
        map_smul' := fun c x ↦ Prod.ext
          (by ext k; change (c • x) (2 * k) = c • x (2 * k); rfl)
          (by ext k; change (c • x) (2 * k + 1) = c • x (2 * k + 1); rfl) }
    have hbound : ∀ w : ell2Space, ‖R w‖ ≤ 1 * ‖w‖ := fun w ↦ by
      have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
      have hsum_eq : ‖(R w).1‖ ^ (2 : ℝ) + ‖(R w).2‖ ^ (2 : ℝ) = ‖w‖ ^ (2 : ℝ) := by
        rw [← htoReal, lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
        exact tsum_even_add_odd (f := fun n ↦ ‖w n‖ ^ (2 : ENNReal).toReal)
          ((R w).1.2.summable h2) ((R w).2.2.summable h2)
      rw [one_mul, Prod.norm_def, max_le_iff]
      refine ⟨(Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _)
          (by norm_num : (0 : ℝ) < 2)).mp (by
            linarith [Real.rpow_nonneg (norm_nonneg (R w).2) (2 : ℝ)]),
        (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _)
          (by norm_num : (0 : ℝ) < 2)).mp (by
            linarith [Real.rpow_nonneg (norm_nonneg (R w).1) (2 : ℝ)])⟩
    exact (R.mkContinuous 1 hbound).continuous

/-- Coordinate evaluation of `TopologicalSpace.ell2SpaceProdHomeomorph`. -/
lemma ell2SpaceProdHomeomorph_apply (p : ell2Space × ell2Space) (n : ℕ) :
    ell2SpaceProdHomeomorph p n = if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2) := rfl

/-- Evaluating `TopologicalSpace.ell2SpaceProdHomeomorph` at an even index $2k$ recovers the
$k$-th coordinate of the first factor. -/
@[simp, grind =]
lemma ell2SpaceProdHomeomorph_apply_two_mul (p : ell2Space × ell2Space) (k : ℕ) :
    ell2SpaceProdHomeomorph p (2 * k) = p.1 k := by
  have h0 : (2 * k) % 2 = 0 := by omega
  have h1 : (2 * k) / 2 = k := by omega
  rw [ell2SpaceProdHomeomorph_apply, ite_eq_left h0, h1]

/-- Evaluating `TopologicalSpace.ell2SpaceProdHomeomorph` at an odd index $2k + 1$ recovers the
$k$-th coordinate of the second factor. -/
@[simp, grind =]
lemma ell2SpaceProdHomeomorph_apply_two_mul_add_one (p : ell2Space × ell2Space) (k : ℕ) :
    ell2SpaceProdHomeomorph p (2 * k + 1) = p.2 k := by
  have h0 : (2 * k + 1) % 2 ≠ 0 := by omega
  have h1 : (2 * k + 1) / 2 = k := by omega
  rw [ell2SpaceProdHomeomorph_apply, ite_eq_right h0, h1]

/-- The first factor of the inverse of `TopologicalSpace.ell2SpaceProdHomeomorph` extracts even
coordinates. -/
@[simp, grind =]
lemma ell2SpaceProdHomeomorph_symm_fst_apply (w : ell2Space) (k : ℕ) :
    (ell2SpaceProdHomeomorph.symm w).1 k = w (2 * k) := rfl

/-- The second factor of the inverse of `TopologicalSpace.ell2SpaceProdHomeomorph` extracts odd
coordinates. -/
@[simp, grind =]
lemma ell2SpaceProdHomeomorph_symm_snd_apply (w : ell2Space) (k : ℕ) :
    (ell2SpaceProdHomeomorph.symm w).2 k = w (2 * k + 1) := rfl

/-- Explicit radial homeomorphism $B_{\ell_2}(0, 1) \simeq_t \ell_2$ sending $x \in B(0, 1)$ to
$(1 - \|x\|)^{-1} x$, with inverse $y \mapsto (1 + \|y\|)^{-1} y$. -/
@[expose]
noncomputable def openUnitBallEll2Homeomorph :
    ↥(Metric.ball (0 : ell2Space) 1) ≃ₜ ell2Space where
  toFun x := (1 - ‖x.1‖)⁻¹ • x.1
  invFun y := ⟨(1 + ‖y‖)⁻¹ • y, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 1 + ‖y‖)), inv_mul_lt_iff₀ (by positivity)]
    linarith⟩
  left_inv x := by
    ext1
    dsimp only
    have hx : ‖x.1‖ < 1 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp x.2
    have hden : 0 < 1 - ‖x.1‖ := sub_pos.mpr hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)]
    have h1 : 1 + (1 - ‖x.1‖)⁻¹ * ‖x.1‖ = (1 - ‖x.1‖)⁻¹ := by
      field_simp [hden.ne']
      ring
    rw [h1, inv_inv, smul_smul, mul_inv_cancel₀ hden.ne', one_smul]
  right_inv y := by
    dsimp only
    have hden : 0 < 1 + ‖y‖ := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)]
    have h1 : 1 - (1 + ‖y‖)⁻¹ * ‖y‖ = (1 + ‖y‖)⁻¹ := by
      field_simp [hden.ne']
      ring
    rw [h1, inv_inv, smul_smul, mul_inv_cancel₀ hden.ne', one_smul]
  continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val.norm).inv₀ fun x ↦ by
      have hx : ‖x.1‖ < 1 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp x.2
      change (1 : ℝ) - ‖x.1‖ ≠ 0
      linarith).smul continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.add continuous_norm).inv₀ fun y : ell2Space ↦ by
      change (1 : ℝ) + ‖y‖ ≠ 0
      positivity).smul continuous_id

/-- Forward evaluation of `TopologicalSpace.openUnitBallEll2Homeomorph`. -/
@[simp, grind =]
lemma openUnitBallEll2Homeomorph_apply (x : ↥(Metric.ball (0 : ell2Space) 1)) :
    openUnitBallEll2Homeomorph x = (1 - ‖x.1‖)⁻¹ • x.1 := rfl

/-- Underlying vector of the inverse of `TopologicalSpace.openUnitBallEll2Homeomorph`. -/
@[simp, grind =]
lemma coe_openUnitBallEll2Homeomorph_symm_apply (y : ell2Space) :
    (openUnitBallEll2Homeomorph.symm y : ell2Space) = (1 + ‖y‖)⁻¹ • y := rfl

end ExplicitEll2Homeomorphs

/-! ### 2. Discrete-Cells Theorems and Non-Local-Compactness Criteria -/

section DiscreteCellsAndNonLocalCompactness

private lemma exists_lipschitz_openCover_radius {X : Type*} [MetricSpace X]
    (𝒰 : Set (Set X)) (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : ⋃₀ 𝒰 = Set.univ) :
    ∃ β : X → ℝ, LipschitzWith (1 / 2) β ∧ (∀ x, 0 < β x) ∧ (∀ x, β x ≤ 1 / 2) ∧
      (∀ x, ∃ U ∈ 𝒰, Metric.ball x (β x) ⊆ U) := by
  classical
  let ψ : Set X → X → ℝ := fun U x ↦ if U = Set.univ then 1 else min (Metric.infDist x Uᶜ) 1
  have hψ_le_one : ∀ U x, ψ U x ≤ 1 := fun U x ↦ by
    dsimp only [ψ]; split_ifs; exacts [le_rfl, min_le_right _ _]
  have hψ_lip : ∀ U x y, ψ U x ≤ ψ U y + dist x y := fun U x y ↦ by
    dsimp only [ψ]
    split_ifs
    · linarith [dist_nonneg (x := x) (y := y)]
    · rw [min_le_iff]
      by_cases h : Metric.infDist y Uᶜ ≤ 1
      · left; rw [min_eq_left h]
        exact (Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Uᶜ)).trans
          (by linarith [dist_comm x y])
      · right; rw [min_eq_right (le_of_not_ge h)]; linarith [dist_nonneg (x := x) (y := y)]
  let S : X → ℝ := fun x ↦ sSup ((fun U ↦ ψ U x) '' 𝒰)
  have hS_bdd : ∀ x, BddAbove ((fun U ↦ ψ U x) '' 𝒰) := fun x ↦
    ⟨1, by rintro _ ⟨U, -, rfl⟩; exact hψ_le_one U x⟩
  have hS_ne : ∀ x, ((fun U ↦ ψ U x) '' 𝒰).Nonempty := fun x ↦
    let ⟨U, hU, _⟩ := mem_sUnion.mp (h𝒰_cover.symm ▸ mem_univ x); ⟨ψ U x, U, hU, rfl⟩
  have hS_pos : ∀ x, 0 < S x := fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (h𝒰_cover.symm ▸ mem_univ x)
    refine lt_of_lt_of_le ?_ (le_csSup (hS_bdd x) ⟨U, hU, rfl⟩)
    dsimp only [ψ]
    split_ifs with hUniv
    · norm_num
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (h𝒰_open U hU) x hxU
      have hne : Uᶜ.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
        exact hUniv hempty
      have hinf : ε ≤ Metric.infDist x Uᶜ :=
        (Metric.le_infDist hne).mpr fun y hy ↦ not_lt.mp fun hlt ↦
          hy (hball (by simpa only [Metric.mem_ball, dist_comm] using hlt))
      exact lt_min (hε.trans_le hinf) zero_lt_one
  have hS_lip : ∀ x y, S x ≤ S y + dist x y := fun x y ↦
    csSup_le (hS_ne x) (by
      rintro _ ⟨U, hU, rfl⟩
      exact (hψ_lip U x y).trans (add_le_add_left (le_csSup (hS_bdd y) ⟨U, hU, rfl⟩) _))
  refine ⟨fun x ↦ S x / 2, ?_, fun x ↦ half_pos (hS_pos x),
    fun x ↦ by linarith [csSup_le (hS_ne x) (by rintro _ ⟨U, -, rfl⟩; exact hψ_le_one U x)], ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, abs_le]
    have hxy : S x - S y ≤ dist x y := sub_le_iff_le_add'.mpr (hS_lip x y)
    have hyx : S y - S x ≤ dist x y := by rw [dist_comm]; exact sub_le_iff_le_add'.mpr (hS_lip y x)
    push_cast
    exact ⟨by linarith, by linarith⟩
  · intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hU_lt⟩ :=
      (lt_csSup_iff (hS_bdd x) (hS_ne x)).mp (half_lt_self (hS_pos x))
    refine ⟨U, hU, fun y hy ↦ ?_⟩
    dsimp only [ψ] at hU_lt
    split_ifs at hU_lt with hUniv
    · rw [hUniv]; exact mem_univ y
    · by_contra hyU
      have hle : Metric.infDist x Uᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyU
      have hy' : dist x y < S x / 2 := by simpa only [Metric.mem_ball, dist_comm] using hy
      exact not_lt_of_ge hle (hy'.trans (hU_lt.trans_le (min_le_left _ _)))

private lemma continuous_ell2_eval (k : ℕ) : Continuous (fun x : ell2Space ↦ x k) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact lp.norm_apply_le_norm (by norm_num) (x - y) k).continuous

private def strictMonoAbove (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | n + 1 => max (M (n + 1)) (strictMonoAbove M n + 1)

private lemma le_strictMonoAbove (M : ℕ → ℕ) (n : ℕ) : M n ≤ strictMonoAbove M n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

private lemma strictMono_strictMonoAbove (M : ℕ → ℕ) : StrictMono (strictMonoAbove M) :=
  strictMono_nat_of_lt_succ fun _ ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

private noncomputable def ell2Trunc (N : ℕ) (x : ell2Space) : ell2Space :=
  ∑ k ∈ Finset.range N, lp.single 2 k (x k)

private lemma ell2Trunc_apply_lt {N k : ℕ} (hk : k < N) (x : ell2Space) :
    ell2Trunc N x k = x k := by
  dsimp only [ell2Trunc]
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [Pi.single_eq_same]
  · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
  · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim

private lemma ell2Trunc_apply_ge {N k : ℕ} (hk : N ≤ k) (x : ell2Space) :
    ell2Trunc N x k = 0 := by
  dsimp only [ell2Trunc]
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : k ≠ j := by have := Finset.mem_range.mp hj; omega
  simp [Pi.single_eq_of_ne hne]

private lemma continuous_ell2Trunc (N : ℕ) : Continuous (ell2Trunc N) := by
  change Continuous (fun x : ell2Space ↦
    ∑ k ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (x k))
  refine continuous_finsetSum (Finset.range N) fun k _ ↦ ?_
  exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous.comp
    (continuous_ell2_eval k)

private lemma ell2Trunc_sub (N : ℕ) (x y : ell2Space) :
    ell2Trunc N (x - y) = ell2Trunc N x - ell2Trunc N y := by
  ext k
  by_cases hk : k < N
  · simp [ell2Trunc_apply_lt hk]
  · simp [ell2Trunc_apply_ge (not_lt.mp hk)]

private lemma norm_ell2Trunc_le (N : ℕ) (x : ell2Space) : ‖ell2Trunc N x‖ ≤ ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  have hsq : ‖ell2Trunc N x‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
    rw [← htoReal, lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2, htoReal]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((ell2Trunc N x).2.summable h2) (x.2.summable h2)
    by_cases hk : k < N
    · rw [ell2Trunc_apply_lt hk]
    · rw [ell2Trunc_apply_ge (not_lt.mp hk), norm_zero, Real.zero_rpow (by norm_num)]
      exact Real.rpow_nonneg (norm_nonneg _) _
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num : (0 : ℝ) < 2)).mp hsq

private lemma tendsto_norm_sub_ell2Trunc (x : ell2Space) :
    Filter.Tendsto (fun N : ℕ ↦ ‖x - ell2Trunc N x‖) Filter.atTop (𝓝 0) := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  let a : ℕ → ℝ := fun k ↦ ‖x k‖ ^ (2 : ℝ)
  have ha : Summable a := x.2.summable h2
  have hsq : ∀ N : ℕ,
      ‖x - ell2Trunc N x‖ ^ (2 : ℝ) = (∑' k, a k) - ∑ k ∈ Finset.range N, a k := fun N ↦ by
    rw [← htoReal, lp.norm_rpow_eq_tsum h2, htoReal]
    have hsplit : ∀ k : ℕ,
        a k = (if k ∈ Finset.range N then a k else 0) + ‖(x - ell2Trunc N x) k‖ ^ (2 : ℝ) := by
      intro k
      by_cases hk : k < N
      · rw [ite_eq_left (Finset.mem_range.mpr hk), lp.coeFn_sub, Pi.sub_apply,
          ell2Trunc_apply_lt hk, sub_self, norm_zero, Real.zero_rpow (by norm_num), add_zero]
      · rw [ite_eq_right (by simpa [Finset.mem_range] using hk), zero_add, lp.coeFn_sub,
          Pi.sub_apply, ell2Trunc_apply_ge (not_lt.mp hk), sub_zero]
    have hfin : Summable (fun k : ℕ ↦ if k ∈ Finset.range N then a k else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ite_eq_right hk
    have hrem : Summable (fun k : ℕ ↦ ‖(x - ell2Trunc N x) k‖ ^ (2 : ℝ)) :=
      (x - ell2Trunc N x).2.summable h2
    have hsum_ite : (∑' k : ℕ, if k ∈ Finset.range N then a k else 0) =
        ∑ k ∈ Finset.range N, a k := by
      rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ ite_eq_right hk]
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
    have htsum : (∑' k, a k) =
        (∑ k ∈ Finset.range N, a k) + ∑' k, ‖(x - ell2Trunc N x) k‖ ^ (2 : ℝ) := by
      rw [← hsum_ite, ← hfin.tsum_add hrem]
      exact tsum_congr hsplit
    linarith
  have htend_sq :
      Filter.Tendsto (fun N : ℕ ↦ ‖x - ell2Trunc N x‖ ^ (2 : ℝ)) Filter.atTop (𝓝 0) := by
    simp_rw [hsq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k, a k)).sub ha.hasSum.tendsto_sum_nat
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ by
    dsimp only [Function.comp_apply]
    rw [Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]

private lemma exists_ell2Trunc_uniform_lt {K : Set ell2Space} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ K, ‖x - ell2Trunc N x‖ < ε := by
  obtain ⟨s, -, hs_fin, hs_cover⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := ε / 3))
    (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self (by positivity)))
  let t : Finset ell2Space := hs_fin.toFinset
  have hex : ∀ y : t, ∃ N_y : ℕ, ∀ N ≥ N_y, ‖y.1 - ell2Trunc N y.1‖ < ε / 3 := fun y ↦
    (Metric.tendsto_atTop.mp (tendsto_norm_sub_ell2Trunc y.1) (ε / 3) (by positivity)).imp
      fun N_y hN N hle ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N hle
  choose N_y hN_y using hex
  refine ⟨t.attach.sup N_y, fun N hN x hxK ↦ ?_⟩
  obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs_cover hxK)
  have hyt : y ∈ t := hs_fin.mem_toFinset.mpr hys
  have hxy' : ‖x - y‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxy
  have hNy : ‖y - ell2Trunc N y‖ < ε / 3 :=
    hN_y ⟨y, hyt⟩ N ((Finset.le_sup (f := N_y) (Finset.mem_attach t ⟨y, hyt⟩)).trans hN)
  have htr : ‖ell2Trunc N (y - x)‖ < ε / 3 :=
    (norm_ell2Trunc_le N (y - x)).trans_lt (by simpa [norm_sub_rev] using hxy')
  have hdecomp : x - ell2Trunc N x = (x - y) + (y - ell2Trunc N y) + ell2Trunc N (y - x) := by
    rw [ell2Trunc_sub]; abel
  rw [hdecomp]
  linarith [norm_add_le ((x - y) + (y - ell2Trunc N y)) (ell2Trunc N (y - x)),
    norm_add_le (x - y) (y - ell2Trunc N y)]

private lemma not_both_mem_ball_of_sep_half {X : Type*} [PseudoMetricSpace X] {β : X → ℝ}
    (hβ_lip : LipschitzWith (1 / 2) β) (hβ_pos : ∀ x, 0 < β x) {x u v w : X}
    (huv : dist u v < (3 / 4) * β u) (hv : v ∈ Metric.ball x (β x / 8))
    (hw : w ∈ Metric.ball x (β x / 8)) (hsep : β u / 2 ≤ dist v w) : False := by
  rw [Metric.mem_ball] at hv hw
  have hvw : dist v w < β x / 4 :=
    (dist_triangle v x w).trans_lt (by rw [dist_comm x w]; linarith)
  have hux : dist u x < (3 / 4) * β u + β x / 8 :=
    (dist_triangle u v x).trans_lt (add_lt_add huv hv)
  have hlip : β x - β u ≤ (1 / 2) * dist u x := by
    have := lipschitzWith_iff_dist_le_mul.mp hβ_lip x u
    rw [Real.dist_eq, dist_comm] at this
    push_cast at this
    exact (le_abs_self _).trans this
  linarith [hβ_pos x]

private lemma not_both_mem_ball_of_sep_quarter {X : Type*} [PseudoMetricSpace X] {β : X → ℝ}
    (hβ_lip : LipschitzWith (1 / 2) β) (hβ_pos : ∀ x, 0 < β x) {x u v w : X}
    (huv : dist u v < (3 / 4) * β u) (hv : v ∈ Metric.ball x (β x / 16))
    (hw : w ∈ Metric.ball x (β x / 16)) (hsep : β u / 4 ≤ dist v w) : False := by
  rw [Metric.mem_ball] at hv hw
  have hvw : dist v w < β x / 8 :=
    (dist_triangle v x w).trans_lt (by rw [dist_comm x w]; linarith)
  have hux : dist u x < (3 / 4) * β u + β x / 16 :=
    (dist_triangle u v x).trans_lt (add_lt_add huv hv)
  have hlip : β x - β u ≤ (1 / 2) * dist u x := by
    have := lipschitzWith_iff_dist_le_mul.mp hβ_lip x u
    rw [Real.dist_eq, dist_comm] at this
    push_cast at this
    exact (le_abs_self _).trans this
  linarith [hβ_pos x]

/-- For every metrizable space $X$ in an arbitrary universe (with no compactness assumption), the
product $X \times \ell_2$ satisfies `TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_prod_ell2Space {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] : HasTorunczykDiscreteCellsProperty (X × ell2Space) := by
  let : MetricSpace X := metrizableSpaceMetric X
  intro 𝒰 h𝒰_open h𝒰_cover f hf
  obtain ⟨β, hβ_lip, hβ_pos, -, hβ_ball⟩ :=
    exists_lipschitz_openCover_radius 𝒰 h𝒰_open h𝒰_cover
  have hM : ∀ n : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∀ z : HilbertCube,
      ‖(f n z).2 - ell2Trunc N (f n z).2‖ < β (f n z) / 4 := fun n ↦ by
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn ⟨hilbertCubeZero, mem_univ _⟩
      (hβ_lip.continuous.comp (hf n)).continuousOn
    obtain ⟨M, hM⟩ := exists_ell2Trunc_uniform_lt
      (isCompact_range (continuous_snd.comp (hf n)))
      (ε := β (f n z₀) / 4) (by linarith [hβ_pos (f n z₀)])
    refine ⟨M, fun N hN z ↦ (hM N hN _ ⟨z, rfl⟩).trans_le ?_⟩
    have hle : β (f n z₀) ≤ β (f n z) := hz₀ (mem_univ z)
    linarith
  choose M hM using hM
  let N : ℕ → ℕ := strictMonoAbove M
  let g : ℕ → HilbertCube → X × ell2Space := fun n z ↦
    ((f n z).1, ell2Trunc (N n) (f n z).2 + (β (f n z) / 2) • lp.single 2 (N n) (1 : ℝ))
  have hdist_fg : ∀ n z, dist (f n z) (g n z) < (3 / 4) * β (f n z) := fun n z ↦ by
    rw [Prod.dist_eq, show (g n z).1 = (f n z).1 from rfl, dist_self, max_eq_right dist_nonneg,
      dist_eq_norm]
    dsimp only [g]
    rw [sub_add_eq_sub_sub]
    have h2 : ‖(β (f n z) / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (N n) (1 : ℝ)‖ =
        β (f n z) / 2 := by
      rw [norm_smul, lp.norm_single (by norm_num : (0 : ENNReal) < 2), Real.norm_eq_abs,
        abs_of_pos (half_pos (hβ_pos (f n z))), norm_one, mul_one]
    have htr := hM n (N n) (le_strictMonoAbove M n) z
    linarith [norm_sub_le ((f n z).2 - ell2Trunc (N n) (f n z).2)
      ((β (f n z) / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (N n) (1 : ℝ))]
  refine ⟨g, fun n ↦ (continuous_fst.comp (hf n)).prodMk
      (((continuous_ell2Trunc (N n)).comp (continuous_snd.comp (hf n))).add
        (((hβ_lip.continuous.comp (hf n)).div_const 2).smul continuous_const)),
    fun n z ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨U, hU, hball⟩ := hβ_ball (f n z)
    refine ⟨U, hU, hball (Metric.mem_ball_self (hβ_pos _)), hball ?_⟩
    rw [Metric.mem_ball, dist_comm]
    exact (hdist_fg n z).trans (by linarith [hβ_pos (f n z)])
  · refine ⟨Metric.ball p (β p / 8), Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith [hβ_pos p]), fun m hm n hn ↦ ?_⟩
    by_contra hmn
    have hcontra : ∀ {i j : ℕ}, i < j →
        (Metric.ball p (β p / 8) ∩ Set.range (g i)).Nonempty →
        (Metric.ball p (β p / 8) ∩ Set.range (g j)).Nonempty → False := by
      intro i j hij hi hj
      obtain ⟨_, hbi, w, rfl⟩ := hi
      obtain ⟨_, hbj, z, rfl⟩ := hj
      refine not_both_mem_ball_of_sep_half hβ_lip hβ_pos (hdist_fg j z) hbj hbi ?_
      have hNlt : N i < N j := strictMono_strictMonoAbove M hij
      refine le_trans ?_ (le_max_right (dist (g j z).1 (g i w).1) (dist (g j z).2 (g i w).2))
      rw [dist_eq_norm]
      have h1 : ‖((g j z).2 - (g i w).2) (N j)‖ ≤ ‖(g j z).2 - (g i w).2‖ :=
        lp.norm_apply_le_norm (by norm_num) _ (N j)
      have h2 : ((g j z).2 - (g i w).2) (N j) = β (f j z) / 2 := by
        dsimp only [g]
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply,
          ell2Trunc_apply_ge le_rfl, ell2Trunc_apply_ge hNlt.le, zero_add, zero_add,
          lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
          lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hNlt.ne', smul_eq_mul,
          smul_eq_mul, mul_one, mul_zero, sub_zero]
      rwa [h2, Real.norm_eq_abs, abs_of_pos (half_pos (hβ_pos (f j z)))] at h1
    exact (lt_or_gt_of_ne hmn).elim (fun hlt ↦ hcontra hlt hm hn) (fun hgt ↦ hcontra hgt hn hm)

/-- For every metrizable space $X$ in an arbitrary universe (with no compactness assumption), the
product $\ell_2 \times X$ satisfies `TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_ell2Space_prod {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] : HasTorunczykDiscreteCellsProperty (ell2Space × X) :=
  hasTorunczykDiscreteCellsProperty_prod_ell2Space.of_homeomorph (Homeomorph.prodComm X ell2Space)

private lemma hasTorunczykDiscreteCellsProperty_closedUnitBall_ell2Space :
    HasTorunczykDiscreteCellsProperty ↥(Metric.closedBall (0 : ell2Space) 1) := by
  intro 𝒰 h𝒰_open h𝒰_cover f hf
  obtain ⟨β, hβ_lip, hβ_pos, hβ_le, hβ_ball⟩ :=
    exists_lipschitz_openCover_radius 𝒰 h𝒰_open h𝒰_cover
  have hM : ∀ n : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∀ z : HilbertCube,
      ‖(f n z : ell2Space) - ell2Trunc N (f n z)‖ < β (f n z) / 4 := fun n ↦ by
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn ⟨hilbertCubeZero, mem_univ _⟩
      (hβ_lip.continuous.comp (hf n)).continuousOn
    obtain ⟨M, hM⟩ := exists_ell2Trunc_uniform_lt
      (isCompact_range (continuous_subtype_val.comp (hf n)))
      (ε := β (f n z₀) / 4) (by linarith [hβ_pos (f n z₀)])
    refine ⟨M, fun N hN z ↦ (hM N hN _ ⟨z, rfl⟩).trans_le ?_⟩
    have hle : β (f n z₀) ≤ β (f n z) := hz₀ (mem_univ z)
    linarith
  choose M hM using hM
  let N : ℕ → ℕ := strictMonoAbove M
  let gVal : ℕ → HilbertCube → ell2Space := fun n z ↦
    (1 - β (f n z) / 4) • ell2Trunc (N n) (f n z) +
      (β (f n z) / 4) • lp.single 2 (N n) (1 : ℝ)
  have hgVal_mem : ∀ n z, gVal n z ∈ Metric.closedBall (0 : ell2Space) 1 := fun n z ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hη_pos : 0 < β (f n z) / 4 := by linarith [hβ_pos (f n z)]
    have hη_le : β (f n z) / 4 ≤ 1 := by linarith [hβ_le (f n z)]
    have h1_nonneg : 0 ≤ 1 - β (f n z) / 4 := sub_nonneg.mpr hη_le
    have hfx_le : ‖(f n z : ell2Space)‖ ≤ 1 := by
      rw [← dist_zero_right]
      exact Metric.mem_closedBall.mp (f n z).2
    have htr_le : ‖ell2Trunc (N n) (f n z)‖ ≤ 1 := (norm_ell2Trunc_le (N n) (f n z)).trans hfx_le
    have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (N n) (1 : ℝ)‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
    have hnorm := norm_add_le
      ((1 - β (f n z) / 4) • ell2Trunc (N n) (f n z))
      ((β (f n z) / 4) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (N n) (1 : ℝ))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1_nonneg,
      abs_of_pos hη_pos, hsingle, mul_one] at hnorm
    nlinarith
  let g : ℕ → HilbertCube → ↥(Metric.closedBall (0 : ell2Space) 1) :=
    fun n z ↦ ⟨gVal n z, hgVal_mem n z⟩
  have hdist_fg : ∀ n z, dist (f n z) (g n z) < (3 / 4) * β (f n z) := fun n z ↦ by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hdecomp : (f n z : ell2Space) - gVal n z =
        ((f n z : ell2Space) - ell2Trunc (N n) (f n z)) +
          (β (f n z) / 4) • (ell2Trunc (N n) (f n z) - lp.single 2 (N n) (1 : ℝ)) := by
      dsimp only [gVal]
      rw [sub_smul, one_smul, smul_sub]
      abel
    change ‖(f n z : ell2Space) - gVal n z‖ < (3 / 4) * β (f n z)
    rw [hdecomp]
    have hfx_le : ‖(f n z : ell2Space)‖ ≤ 1 := by
      rw [← dist_zero_right]
      exact Metric.mem_closedBall.mp (f n z).2
    have htr_le : ‖ell2Trunc (N n) (f n z)‖ ≤ 1 := (norm_ell2Trunc_le (N n) (f n z)).trans hfx_le
    have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (N n) (1 : ℝ)‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
    have hdiff_le : ‖ell2Trunc (N n) (f n z) - lp.single 2 (N n) (1 : ℝ)‖ ≤ 2 := by
      linarith [norm_sub_le (ell2Trunc (N n) (f n z)) (lp.single 2 (N n) (1 : ℝ))]
    have hsmul_le :
        ‖(β (f n z) / 4) • (ell2Trunc (N n) (f n z) - lp.single 2 (N n) (1 : ℝ))‖ ≤
          β (f n z) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hβ_pos (f n z)])]
      nlinarith [hβ_pos (f n z)]
    have htr := hM n (N n) (le_strictMonoAbove M n) z
    linarith [norm_add_le ((f n z : ell2Space) - ell2Trunc (N n) (f n z))
      ((β (f n z) / 4) • (ell2Trunc (N n) (f n z) - lp.single 2 (N n) (1 : ℝ)))]
  refine ⟨g, fun n ↦ Continuous.subtype_mk
      (((continuous_const.sub ((hβ_lip.continuous.comp (hf n)).div_const 4)).smul
        ((continuous_ell2Trunc (N n)).comp (continuous_subtype_val.comp (hf n)))).add
        (((hβ_lip.continuous.comp (hf n)).div_const 4).smul continuous_const)) _,
    fun n z ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨U, hU, hball⟩ := hβ_ball (f n z)
    refine ⟨U, hU, hball (Metric.mem_ball_self (hβ_pos _)), hball ?_⟩
    rw [Metric.mem_ball, dist_comm]
    exact (hdist_fg n z).trans (by linarith [hβ_pos (f n z)])
  · refine ⟨Metric.ball x (β x / 16), Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith [hβ_pos x]), fun m hm n hn ↦ ?_⟩
    by_contra hmn
    have hcontra : ∀ {i j : ℕ}, i < j →
        (Metric.ball x (β x / 16) ∩ Set.range (g i)).Nonempty →
        (Metric.ball x (β x / 16) ∩ Set.range (g j)).Nonempty → False := by
      intro i j hij hi hj
      obtain ⟨_, hbi, w, rfl⟩ := hi
      obtain ⟨_, hbj, z, rfl⟩ := hj
      refine not_both_mem_ball_of_sep_quarter hβ_lip hβ_pos (hdist_fg j z) hbj hbi ?_
      have hNlt : N i < N j := strictMono_strictMonoAbove M hij
      rw [Subtype.dist_eq, dist_eq_norm]
      have h1 : ‖(gVal j z - gVal i w) (N j)‖ ≤ ‖gVal j z - gVal i w‖ :=
        lp.norm_apply_le_norm (by norm_num) _ (N j)
      have h2 : (gVal j z - gVal i w) (N j) = β (f j z) / 4 := by
        dsimp only [gVal]
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply,
          lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
          lp.coeFn_smul, Pi.smul_apply, ell2Trunc_apply_ge le_rfl, ell2Trunc_apply_ge hNlt.le,
          lp.single_apply, lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hNlt.ne',
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, mul_one, mul_zero,
          zero_add, zero_add, sub_zero]
      rwa [h2, Real.norm_eq_abs, abs_of_pos (by linarith [hβ_pos (f j z)])] at h1
    exact (lt_or_gt_of_ne hmn).elim (fun hlt ↦ hcontra hlt hm hn) (fun hgt ↦ hcontra hgt hn hm)

private noncomputable def closedBallAffineHomeomorph (x₀ : ell2Space) {r : ℝ} (hr : 0 < r) :
    ↥(Metric.closedBall (0 : ell2Space) 1) ≃ₜ ↥(Metric.closedBall x₀ r) where
  toFun y := ⟨x₀ + r • y.1, by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    have hy : ‖y.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp y.2
    nlinarith⟩
  invFun z := ⟨r⁻¹ • (z.1 - x₀), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp z.2⟩
  left_inv y := by
    ext1
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv z := by
    ext1
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  continuous_toFun :=
    (continuous_const.add ((continuous_const (y := r)).smul continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_const (y := r⁻¹)).smul (continuous_subtype_val.sub continuous_const)).subtype_mk _

/-- Every positive-radius closed ball $\overline{B}(x_0, r) \subseteq \ell_2$ satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_closedBall_ell2Space (x₀ : ell2Space) {r : ℝ}
    (hr : 0 < r) : HasTorunczykDiscreteCellsProperty ↥(Metric.closedBall x₀ r) :=
  hasTorunczykDiscreteCellsProperty_closedUnitBall_ell2Space.of_homeomorph
    (closedBallAffineHomeomorph x₀ hr)

/-- A countable product $\prod_{n \in \mathbb{N}} X_n$ of nonempty topological spaces with
infinitely many non-compact factors is not locally compact. -/
theorem not_locallyCompactSpace_pi_nat_of_frequently_not_compactSpace {X : ℕ → Type u}
    [∀ n, TopologicalSpace (X n)] (hne : ∀ n, Nonempty (X n))
    (hfreq : ∃ᶠ n in Filter.atTop, ¬ CompactSpace (X n)) :
    ¬ LocallyCompactSpace (∀ n : ℕ, X n) := by
  classical
  intro hlc
  let x : ∀ n : ℕ, X n := fun n ↦ Classical.choice (hne n)
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x
  obtain ⟨U, hUK, hU_open, hxU⟩ := mem_nhds_iff.mp hK_nhds
  obtain ⟨I, u, hu_open, hpi_sub⟩ := isOpen_pi_iff.mp hU_open x hxU
  obtain ⟨m, hm_ge, hm_notCp⟩ := Filter.frequently_atTop.mp hfreq (I.sup id + 1)
  have hm_notMem : m ∉ I := fun hmI ↦ by
    have hle : m ≤ I.sup id := Finset.le_sup (f := id) hmI
    omega
  have huniv_eq : (fun f : ∀ n : ℕ, X n ↦ f m) '' K = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ⟨Function.update x m y, hUK (hpi_sub ?_), by simp⟩
    intro i hi
    have him : i ≠ m := fun heq ↦ hm_notMem (heq ▸ hi)
    rw [Function.update_of_ne him]
    exact (hu_open i hi).2
  have hcomp_univ : IsCompact (Set.univ : Set (X m)) :=
    huniv_eq ▸ hK_comp.image (continuous_apply m)
  exact hm_notCp (isCompact_univ_iff.mp hcomp_univ)

/-- If $X$ is not locally compact and $Y$ is nonempty, then the product $X \times Y$ is not locally
compact. -/
theorem not_locallyCompactSpace_prod_left {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y]
    (hX : ¬ LocallyCompactSpace X) : ¬ LocallyCompactSpace (X × Y) := by
  intro hlc
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine hX ⟨fun x s hs ↦ ?_⟩
  obtain ⟨K, hK_nhds, hK_sub, hK_comp⟩ :=
    hlc.local_compact_nhds (x, y₀) (Prod.fst ⁻¹' s) (continuous_fst.continuousAt hs)
  exact ⟨Prod.fst '' K, isOpenMap_fst.image_mem_nhds hK_nhds, Set.image_subset_iff.mpr hK_sub,
    hK_comp.image continuous_fst⟩

/-- If $Y$ is not locally compact and $X$ is nonempty, then the product $X \times Y$ is not locally
compact. -/
theorem not_locallyCompactSpace_prod_right {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    (hY : ¬ LocallyCompactSpace Y) : ¬ LocallyCompactSpace (X × Y) :=
  fun hlc ↦ not_locallyCompactSpace_prod_left hY
    ((Homeomorph.prodComm X Y).locallyCompactSpace_iff.mp hlc)

end DiscreteCellsAndNonLocalCompactness

/-! ### 3. Toruńczyk's Unrestricted Stabilization, Klee's Closed-Ball Theorem, and Rigidity -/

section StabilizationKleeAndRigidity

/-- **Toruńczyk's unrestricted Polish-AR $\ell_2$-stabilization theorem** (Toruńczyk, 1981): for
every Polish absolute retract $X$ in an arbitrary universe, $X \times \ell_2$ is homeomorphic to
`TopologicalSpace.ell2Space` ($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_prod_ell2Space_homeomorph_ell2Space
    (X : Type u) [TopologicalSpace X] [PolishSpace X]
    (hAR : IsAbsoluteRetractForMetrizable X) :
    Nonempty ((X × ell2Space) ≃ₜ ell2Space) := by
  have : SeparableSpace ell2Space := separableSpace_ell2Space
  exact PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_discreteCells (X × ell2Space)
    (hAR.prod (isAbsoluteRetractForMetrizable_of_normedSpace ell2Space))
    hasTorunczykDiscreteCellsProperty_prod_ell2Space

/-- **Toruńczyk's unrestricted Polish-AR $\ell_2$-stabilization theorem (left $\ell_2$ factor)**:
for every Polish absolute retract $X$ in an arbitrary universe, $\ell_2 \times X$ is homeomorphic
to `TopologicalSpace.ell2Space` ($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_ell2Space_prod_homeomorph_ell2Space
    (X : Type u) [TopologicalSpace X] [PolishSpace X]
    (hAR : IsAbsoluteRetractForMetrizable X) :
    Nonempty ((ell2Space × X) ≃ₜ ell2Space) :=
  let ⟨e⟩ := nonempty_prod_ell2Space_homeomorph_ell2Space X hAR
  ⟨(Homeomorph.prodComm ell2Space X).trans e⟩

/-- If $X$ is homeomorphic to `TopologicalSpace.ell2Space` and $Y$ is a Polish absolute retract for
metrizable spaces (in arbitrary universes), then $X \times Y$ is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_prod_homeomorph_ell2Space_of_polishSpace
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Nonempty (X ≃ₜ ell2Space)) [PolishSpace Y]
    (hARY : IsAbsoluteRetractForMetrizable Y) :
    Nonempty ((X × Y) ≃ₜ ell2Space) := by
  obtain ⟨eX⟩ := hX
  obtain ⟨e⟩ := nonempty_ell2Space_prod_homeomorph_ell2Space Y hARY
  exact ⟨(eX.prodCongr (Homeomorph.refl Y)).trans e⟩

/-- If $Y$ is a Polish absolute retract for metrizable spaces and $X$ is homeomorphic to
`TopologicalSpace.ell2Space` (in arbitrary universes), then $Y \times X$ is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_polishSpace_prod_homeomorph_ell2Space
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace Y] (hARY : IsAbsoluteRetractForMetrizable Y)
    (hX : Nonempty (X ≃ₜ ell2Space)) :
    Nonempty ((Y × X) ≃ₜ ell2Space) := by
  obtain ⟨e⟩ := nonempty_prod_homeomorph_ell2Space_of_polishSpace hX hARY
  exact ⟨(Homeomorph.prodComm Y X).trans e⟩

/-- For every Polish absolute retract $X$ in an arbitrary universe, the product
$X \times \mathbb{R}^{\mathbb{N}}$ is homeomorphic to `TopologicalSpace.ell2Space` ($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_prod_pi_nat_real_homeomorph_ell2Space
    (X : Type u) [TopologicalSpace X] [PolishSpace X]
    (hAR : IsAbsoluteRetractForMetrizable X) :
    Nonempty ((X × (ℕ → ℝ)) ≃ₜ ell2Space) :=
  nonempty_polishSpace_prod_homeomorph_ell2Space hAR
    PaperLib.TopologicalSpace.nonempty_pi_nat_real_homeomorph_ell2Space

/-- For every nonempty Polish convex subset $C$ of a locally convex real topological vector space
$E$ in an arbitrary universe, the product $C \times \ell_2$ is homeomorphic to
`TopologicalSpace.ell2Space` ($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_convex_prod_ell2Space_homeomorph_ell2Space
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {C : Set E} [PolishSpace ↥C]
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) :
    Nonempty ((↥C × ell2Space) ≃ₜ ell2Space) :=
  nonempty_prod_ell2Space_homeomorph_ell2Space ↥C
    (isAbsoluteRetractForMetrizable_of_convex hC_ne hC_conv)

/-- **Klee's closed-ball theorem for $\ell_2$**: every positive-radius closed ball
$\overline{B}(x_0, r)$ in `TopologicalSpace.ell2Space` is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_closedBall_homeomorph_ell2Space (x₀ : ell2Space) {r : ℝ} (hr : 0 < r) :
    Nonempty (↥(Metric.closedBall x₀ r) ≃ₜ ell2Space) := by
  have : SeparableSpace ell2Space := separableSpace_ell2Space
  have : PolishSpace ↥(Metric.closedBall x₀ r) := Metric.isClosed_closedBall.polishSpace
  exact PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_discreteCells
    ↥(Metric.closedBall x₀ r)
    (isAbsoluteRetractForMetrizable_of_convex ⟨x₀, Metric.mem_closedBall_self hr.le⟩
      (convex_closedBall x₀ r))
    (hasTorunczykDiscreteCellsProperty_closedBall_ell2Space x₀ hr)

/-- Any countable product $\prod_{n \in \mathbb{N}} G_n$ of Polish absolute-retract topological
groups in an arbitrary universe with infinitely many non-compact factors is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_pi_nat_homeomorph_ell2Space_of_topologicalGroup
    {G : ℕ → Type u} [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
    [∀ n, IsTopologicalGroup (G n)] [∀ n, PolishSpace (G n)]
    (hAR : ∀ n, IsAbsoluteRetractForMetrizable (G n))
    (hfreq : ∃ᶠ n in Filter.atTop, ¬ CompactSpace (G n)) :
    Nonempty ((∀ n : ℕ, G n) ≃ₜ ell2Space) :=
  PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_topologicalGroup (∀ n : ℕ, G n)
    (IsAbsoluteRetractForMetrizable.countable_pi hAR)
    (not_locallyCompactSpace_pi_nat_of_frequently_not_compactSpace (fun _ ↦ ⟨1⟩) hfreq)

/-- Any countable product $\prod_{n \in \mathbb{N}} E_n$ of Polish absolute-retract additive
topological groups in an arbitrary universe with infinitely many non-compact factors is
homeomorphic to `TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_pi_nat_homeomorph_ell2Space_of_topologicalAddGroup
    {E : ℕ → Type u} [∀ n, AddGroup (E n)] [∀ n, TopologicalSpace (E n)]
    [∀ n, IsTopologicalAddGroup (E n)] [∀ n, PolishSpace (E n)]
    (hAR : ∀ n, IsAbsoluteRetractForMetrizable (E n))
    (hfreq : ∃ᶠ n in Filter.atTop, ¬ CompactSpace (E n)) :
    Nonempty ((∀ n : ℕ, E n) ≃ₜ ell2Space) :=
  PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_topologicalAddGroup (∀ n : ℕ, E n)
    (IsAbsoluteRetractForMetrizable.countable_pi hAR)
    (not_locallyCompactSpace_pi_nat_of_frequently_not_compactSpace (fun _ ↦ ⟨0⟩) hfreq)

/-- Any countable power $G^{\mathbb{N}}$ of a non-compact Polish absolute-retract topological group
$G$ in an arbitrary universe is homeomorphic to `TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_nat_pow_homeomorph_ell2Space_of_topologicalGroup
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hAR : IsAbsoluteRetractForMetrizable G) (hnotCp : ¬ CompactSpace G) :
    Nonempty ((ℕ → G) ≃ₜ ell2Space) :=
  nonempty_pi_nat_homeomorph_ell2Space_of_topologicalGroup (fun _ ↦ hAR)
    (Filter.Frequently.of_forall fun _ ↦ hnotCp)

/-- Any binary product $G \times H$ of Polish absolute-retract topological groups (in arbitrary
universes) whose left factor $G$ is not locally compact is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_prod_homeomorph_ell2Space_of_topologicalGroup_left
    (G : Type u) (H : Type v) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [PolishSpace G] [PolishSpace H]
    (hARG : IsAbsoluteRetractForMetrizable G) (hARH : IsAbsoluteRetractForMetrizable H)
    (hnotLC : ¬ LocallyCompactSpace G) :
    Nonempty ((G × H) ≃ₜ ell2Space) :=
  PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_topologicalGroup (G × H)
    (hARG.prod hARH) (not_locallyCompactSpace_prod_left hnotLC)

/-- Any binary product $G \times H$ of Polish absolute-retract topological groups (in arbitrary
universes) whose right factor $H$ is not locally compact is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_prod_homeomorph_ell2Space_of_topologicalGroup_right
    (G : Type u) (H : Type v) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [PolishSpace G] [PolishSpace H]
    (hARG : IsAbsoluteRetractForMetrizable G) (hARH : IsAbsoluteRetractForMetrizable H)
    (hnotLC : ¬ LocallyCompactSpace H) :
    Nonempty ((G × H) ≃ₜ ell2Space) :=
  PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_topologicalGroup (G × H)
    (hARG.prod hARH) (not_locallyCompactSpace_prod_right hnotLC)

/-- The countable product $\ell_2^{\mathbb{N}}$ is homeomorphic to `TopologicalSpace.ell2Space`
($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_nat_pi_ell2Space_homeomorph_ell2Space :
    Nonempty ((ℕ → ell2Space) ≃ₜ ell2Space) := by
  have : SeparableSpace ell2Space := separableSpace_ell2Space
  have hnotCp : ¬ CompactSpace ell2Space := fun _ ↦
    PaperLib.TopologicalSpace.not_locallyCompactSpace_of_nonempty_homeomorph_ell2Space
      ⟨Homeomorph.refl ell2Space⟩ inferInstance
  exact nonempty_pi_nat_homeomorph_ell2Space_of_topologicalAddGroup
    (fun _ ↦ isAbsoluteRetractForMetrizable_of_normedSpace ell2Space)
    (Filter.Frequently.of_forall fun _ ↦ hnotCp)

private lemma not_compactSpace_of_nontrivial_real_tvs {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [FirstCountableTopology E] [ContinuousSMul ℝ E]
    (hnt : Nontrivial E) :
    ¬ CompactSpace E := by
  intro hcp
  obtain ⟨a, b, hab⟩ := hnt
  let x : E := a - b
  have hx : x ≠ 0 := sub_ne_zero.mpr hab
  obtain ⟨y, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set E)).tendsto_subseq
      (x := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) • x) (fun _ ↦ mem_univ _)
  have hc_tend : Filter.Tendsto (fun k : ℕ ↦ (((φ k + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (𝓝 0) := by
    refine Filter.Tendsto.inv_tendsto_atTop ?_
    exact tendsto_natCast_atTop_atTop.comp
      ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
  have hsmul_tend :
      Filter.Tendsto (fun k : ℕ ↦ (((φ k + 1 : ℕ) : ℝ))⁻¹ • (((φ k + 1 : ℕ) : ℝ) • x))
        Filter.atTop (𝓝 ((0 : ℝ) • y)) := hc_tend.smul hφ_tend
  rw [zero_smul] at hsmul_tend
  have hconst :
      (fun k : ℕ ↦ (((φ k + 1 : ℕ) : ℝ))⁻¹ • (((φ k + 1 : ℕ) : ℝ) • x)) = fun _ ↦ x := by
    ext k
    have hpos : ((φ k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
  rw [hconst] at hsmul_tend
  exact hx (tendsto_nhds_unique tendsto_const_nhds hsmul_tend)

/-- Any countable product $\prod_{n \in \mathbb{N}} E_n$ of Polish locally convex real topological
vector spaces in an arbitrary universe with infinitely many nontrivial factors is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_pi_nat_homeomorph_ell2Space_of_locallyConvexSpace
    {E : ℕ → Type u} [∀ n, AddCommGroup (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, TopologicalSpace (E n)] [∀ n, IsTopologicalAddGroup (E n)]
    [∀ n, ContinuousSMul ℝ (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
    [∀ n, PolishSpace (E n)]
    (hfreq : ∃ᶠ n in Filter.atTop, Nontrivial (E n)) :
    Nonempty ((∀ n : ℕ, E n) ≃ₜ ell2Space) :=
  nonempty_pi_nat_homeomorph_ell2Space_of_topologicalAddGroup
    (fun n ↦ isAbsoluteRetractForMetrizable_of_locallyConvexSpace (E n))
    (hfreq.mono fun _ hnt ↦ not_compactSpace_of_nontrivial_real_tvs hnt)

/-- **Kadec–Anderson mutual homeomorphism rigidity for Fréchet spaces**: any two
infinite-dimensional separable completely metrizable locally convex real topological vector spaces
$E_1, E_2$ (in arbitrary universes) are homeomorphic. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_of_locallyConvexSpace
    (E₁ : Type u) (E₂ : Type v)
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁] [LocallyConvexSpace ℝ E₁] [PolishSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂] [LocallyConvexSpace ℝ E₂] [PolishSpace E₂]
    (hInf₁ : ¬ FiniteDimensional ℝ E₁) (hInf₂ : ¬ FiniteDimensional ℝ E₂) :
    Nonempty (E₁ ≃ₜ E₂) :=
  let ⟨e₁⟩ :=
    PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_locallyConvexSpace E₁ hInf₁
  let ⟨e₂⟩ :=
    PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_locallyConvexSpace E₂ hInf₂
  ⟨e₁.trans e₂.symm⟩

/-- **Kadec–Anderson mutual homeomorphism rigidity for Banach spaces**: any two
infinite-dimensional separable real Banach spaces $E_1, E_2$ (in arbitrary universes) are
homeomorphic. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_of_banachSpace
    (E₁ : Type u) (E₂ : Type v)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [SeparableSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [SeparableSpace E₂]
    (hInf₁ : ¬ FiniteDimensional ℝ E₁) (hInf₂ : ¬ FiniteDimensional ℝ E₂) :
    Nonempty (E₁ ≃ₜ E₂) :=
  nonempty_homeomorph_of_locallyConvexSpace E₁ E₂ hInf₁ hInf₂

end StabilizationKleeAndRigidity

end TopologicalSpace
