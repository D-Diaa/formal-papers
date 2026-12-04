module

public import PaperLib.Combinatorics.Matroid.BasePolytope
public import PaperLib.Optimization.Combinatorial.Greedy

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Edmonds' Matroid Base Polytope Theorem, Scaled Cones, and Rational Carathéodory Decompositions

This module develops geometric and rational convex-hull foundations for combinatorial optimization
on top of `Matroid.basePolytope` from `PaperLib.Combinatorics.Matroid.BasePolytope`:

* **Scaled cones (`scaledCone`)**: the lifted nonnegative cone
  `{(a, x) ∈ ℝ × E | 0 ≤ a ∧ ∃ z ∈ S, x = a • z}` over any set `S : Set E`, its evaluation rules
  at `a = 0` and `a > 0`, preservation of convexity (`convex_scaledCone`), and closedness for any
  compact base `S` in a Hausdorff topological `ℝ`-action (`isClosed_scaledCone`).
* **Rational Carathéodory decomposition (`exists_rat_convexCombination_of_mem_convexHull`)**: every
  rational point `z : E → ℚ` whose real image lies in the real convex hull of a rational subset
  `S : Set (E → ℚ)` is a strictly positive rational convex combination of at most
  `Fintype.card E + 1` points of `S`.
* **Edmonds' Matroid Base Polytope Theorem and decompositions**: building on `Matroid.basePolytope`
  (`PaperLib.Combinatorics.Matroid.BasePolytope`), establishes closedness, `[0, 1]`-interval
  bounds, the full-set `finsetRk`–`rank` bridge, **Edmonds' Matroid Base Polytope Theorem**
  (`Matroid.basePolytope_eq_basePolyhedron`), `{0, 1}`-vertex characterization
  (`Matroid.mem_basePolytope_zero_one_iff_isBase`), real and rational Carathéodory base
  decompositions, closed convex scaled base cone, and explicit non-vacuity and separation witnesses
  on `Fin 2`.

## Main declarations

* `scaledCone`, `mem_scaledCone_iff`, `mem_scaledCone_zero_iff`, `mem_scaledCone_pos_iff`,
  `convex_scaledCone`, `isClosed_scaledCone`: scaled cone API, convexity, and closedness.
* `exists_rat_convexCombination_of_mem_convexHull`: rational Carathéodory decomposition over
  `E → ℚ`.
* `Matroid.mem_basePolytope_mem_Icc`, `Matroid.finsetRk_univ_eq_rank`,
  `Matroid.isClosed_basePolytope`, `Matroid.greedyVec_finsetRk_eq_indicator_greedyFinset`,
  `Matroid.basePolytope_eq_basePolyhedron`, `Matroid.mem_basePolytope_iff_finsetRk`,
  `Matroid.mem_basePolytope_iff_nonneg_finsetRk`: Edmonds' matroid base polytope theorem and
  rank/closedness helpers.
* `Matroid.mem_basePolytope_zero_one_iff_isBase`, `Matroid.mem_basePolytope_iff_isBase_of_zero_one`,
  `Matroid.exists_convexCombination_base_of_mem_basePolytope`,
  `Matroid.exists_rat_convexCombination_base_of_mem_basePolytope`,
  `Matroid.convex_scaledCone_basePolytope`, `Matroid.isClosed_scaledCone_basePolytope`:
  zero-one vertices, Carathéodory base decompositions, and scaled base cone.
-/

@[expose] public section

/-! ### Scaled cone of a set -/

section ScaledConeBasic

variable {E : Type*}

/-- The lifted nonnegative cone `{(a, x) ∈ ℝ × E | 0 ≤ a ∧ ∃ z ∈ S, x = a • z}` over `S`. -/
def scaledCone [SMul ℝ E] (S : Set E) : Set (ℝ × E) :=
  {p | 0 ≤ p.1 ∧ ∃ z ∈ S, p.2 = p.1 • z}

/-- Definitional equality for `scaledCone`. -/
theorem scaledCone_def [SMul ℝ E] (S : Set E) :
    scaledCone S = {p | 0 ≤ p.1 ∧ ∃ z ∈ S, p.2 = p.1 • z} := rfl

/-- Membership characterization for `scaledCone S`. -/
@[simp, grind =] theorem mem_scaledCone_iff [SMul ℝ E] {S : Set E} {p : ℝ × E} :
    p ∈ scaledCone S ↔ 0 ≤ p.1 ∧ ∃ z ∈ S, p.2 = p.1 • z := Iff.rfl

/-- For `0 ≤ a` and `z ∈ S`, the scaled pair `(a, a • z)` lies in `scaledCone S`. -/
theorem mk_mem_scaledCone_of_mem [SMul ℝ E] {S : Set E} {a : ℝ} {z : E}
    (ha : 0 ≤ a) (hz : z ∈ S) : (a, a • z) ∈ scaledCone S :=
  ⟨ha, z, hz, rfl⟩

/-- `scaledCone` is monotone with respect to subset inclusion. -/
theorem scaledCone_mono [SMul ℝ E] {S T : Set E} (hST : S ⊆ T) :
    scaledCone S ⊆ scaledCone T :=
  fun _ ⟨ha, z, hz, hx⟩ ↦ ⟨ha, z, hST hz, hx⟩

/-- When `S` is nonempty, the origin `(0, 0)` lies in `scaledCone S`. -/
theorem zero_mem_scaledCone_of_nonempty [Zero E] [SMulWithZero ℝ E] {S : Set E}
    (hS : S.Nonempty) : ((0 : ℝ), (0 : E)) ∈ scaledCone S :=
  let ⟨z, hz⟩ := hS
  ⟨le_rfl, z, hz, (zero_smul ℝ z).symm⟩

/-- When `S` is nonempty, `(0, x) ∈ scaledCone S` if and only if `x = 0`. -/
@[grind =] theorem mem_scaledCone_zero_iff [Zero E] [SMulWithZero ℝ E] {S : Set E}
    (hS : S.Nonempty) {x : E} : ((0 : ℝ), x) ∈ scaledCone S ↔ x = 0 := by
  refine ⟨fun ⟨_, z, _, hx⟩ ↦ by simpa using hx, fun hx ↦ ?_⟩
  subst hx
  exact zero_mem_scaledCone_of_nonempty hS

/-- For strictly positive scale `0 < a`, `(a, x) ∈ scaledCone S` iff `a⁻¹ • x ∈ S`. -/
theorem mem_scaledCone_pos_iff [MulAction ℝ E] {S : Set E} {a : ℝ} (ha : 0 < a) {x : E} :
    (a, x) ∈ scaledCone S ↔ a⁻¹ • x ∈ S := by
  refine ⟨fun ⟨_, z, hz, hx⟩ ↦ ?_, fun h ↦ ⟨ha.le, a⁻¹ • x, h, by rw [smul_inv_smul₀ ha.ne']⟩⟩
  change x = a • z at hx
  rw [hx, inv_smul_smul₀ ha.ne']
  exact hz

/-- `scaledCone S` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_scaledCone [MulAction ℝ E] {S : Set E} {c : ℝ} (hc : 0 ≤ c) {p : ℝ × E}
    (hp : p ∈ scaledCone S) : c • p ∈ scaledCone S := by
  obtain ⟨ha, z, hz, hx⟩ := hp
  refine ⟨mul_nonneg hc ha, z, hz, ?_⟩
  change c • p.2 = (c * p.1) • z
  rw [hx, mul_smul]

/-- The scaled cone of a convex set is convex. -/
theorem convex_scaledCone [AddCommMonoid E] [Module ℝ E] {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ (scaledCone S) := by
  rw [convex_iff_add_mem]
  rintro ⟨t₁, x₁⟩ ⟨ht₁, z₁, hz₁, hx₁⟩ ⟨t₂, x₂⟩ ⟨ht₂, z₂, hz₂, hx₂⟩ a b ha hb hab
  dsimp only at ht₁ hx₁ ht₂ hx₂
  subst hx₁ hx₂
  set T : ℝ := a * t₁ + b * t₂
  have hT : 0 ≤ T := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
  refine ⟨hT, ?_⟩
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · have h1 : a * t₁ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    have h2 : b * t₂ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    refine ⟨z₁, hz₁, ?_⟩
    change a • (t₁ • z₁) + b • (t₂ • z₂) = T • z₁
    rw [smul_smul, smul_smul, h1, h2, ← hT0, zero_smul, zero_smul, add_zero]
  · refine ⟨(a * t₁ / T) • z₁ + (b * t₂ / T) • z₂, ?_, ?_⟩
    · exact hS hz₁ hz₂ (div_nonneg (mul_nonneg ha ht₁) hTpos.le)
        (div_nonneg (mul_nonneg hb ht₂) hTpos.le)
        (by rw [← add_div, div_self hTpos.ne'])
    · change a • (t₁ • z₁) + b • (t₂ • z₂) =
        T • ((a * t₁ / T) • z₁ + (b * t₂ / T) • z₂)
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ hTpos.ne', mul_div_cancel₀ _ hTpos.ne']

/-- The scaled cone of a compact set in a Hausdorff topological `ℝ`-action is closed. -/
theorem isClosed_scaledCone [SMul ℝ E] [TopologicalSpace E] [T2Space E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : IsCompact S) : IsClosed (scaledCone S) := by
  classical
  rw [isClosed_iff_clusterPt]
  intro p hp
  have hp1 : 0 ≤ p.1 :=
    isClosed_iff_clusterPt.mp (isClosed_le continuous_const continuous_fst) p
      (hp.mono (Filter.principal_mono.mpr fun _ hq ↦ hq.1))
  let g : ℝ × E → E := fun q ↦ if h : ∃ z ∈ S, q.2 = q.1 • z then h.choose else p.2
  have hg : ∀ q ∈ scaledCone S, g q ∈ S ∧ q.2 = q.1 • g q := fun q hq ↦ by
    have hq' : ∃ z ∈ S, q.2 = q.1 • z := hq.2
    simpa only [g, dite_eq_left hq'] using hq'.choose_spec
  set F : Filter (ℝ × E) := nhds p ⊓ Filter.principal (scaledCone S)
  have _ : F.NeBot := hp
  have hF_map_le : Filter.map g F ≤ Filter.principal S := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.mem_of_superset (Filter.mem_inf_of_right (Filter.mem_principal_self _))
      fun q hq ↦ (hg q hq).1
  obtain ⟨z₀, hz₀S, hz₀_cl⟩ := hS hF_map_le
  set G : Filter (ℝ × E) := F ⊓ Filter.comap g (nhds z₀)
  have hG_map : (Filter.map g G).NeBot := by
    rw [show Filter.map g G = Filter.map g F ⊓ nhds z₀ from Filter.push_pull _ _ _, inf_comm]
    exact hz₀_cl
  have _ : G.NeBot := hG_map.of_map
  have hG_le_nhds : G ≤ nhds p := inf_le_left.trans inf_le_left
  have hfst : Filter.Tendsto Prod.fst G (nhds p.1) :=
    continuous_fst.continuousAt.tendsto.mono_left hG_le_nhds
  have hsnd : Filter.Tendsto Prod.snd G (nhds p.2) :=
    continuous_snd.continuousAt.tendsto.mono_left hG_le_nhds
  have hg_tendsto : Filter.Tendsto g G (nhds z₀) :=
    Filter.tendsto_iff_comap.mpr inf_le_right
  have hsmul : Filter.Tendsto (fun q : ℝ × E ↦ q.1 • g q) G (nhds (p.1 • z₀)) :=
    hfst.smul hg_tendsto
  have hev : ∀ᶠ q in G, q.2 = q.1 • g q :=
    Filter.mem_of_superset
      (Filter.mem_inf_of_left (Filter.mem_inf_of_right (Filter.mem_principal_self _)))
      fun q hq ↦ (hg q hq).2
  have hsnd' : Filter.Tendsto Prod.snd G (nhds (p.1 • z₀)) :=
    hsmul.congr' (hev.mono fun _ h ↦ h.symm)
  exact ⟨hp1, z₀, hz₀S, tendsto_nhds_unique hsnd hsnd'⟩

end ScaledConeBasic

/-! ### Rational Carathéodory decomposition -/

section RationalCaratheodory

private lemma linearIndependent_augmented_of_affineIndependent {E ι : Type*} [Finite ι]
    {u : ι → E → ℝ} (hu : AffineIndependent ℝ u) :
    LinearIndependent ℝ (fun (i : ι) (k : Unit ⊕ E) ↦
      Sum.elim (fun _ ↦ (1 : ℝ)) (u i) k) := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum0 : ∑ i : ι, c i = 0 := by
    have h := congrFun hc (Sum.inl ())
    simpa using h
  have hlin0 : ∑ i : ι, c i • u i = 0 := by
    ext x
    have h := congrFun hc (Sum.inr x)
    simpa using h
  intro i
  exact (affineIndependent_iff.mp hu) Finset.univ c hsum0 hlin0 i (Finset.mem_univ i)

/-- **Rational Carathéodory Decomposition**: if a rational vector `z : E → ℚ` on a finite index
type `E` has its real image in the real convex hull of a rational subset `S : Set (E → ℚ)`, then
`z` is a strictly positive rational convex combination of at most `Fintype.card E + 1` points of
`S`. -/
theorem exists_rat_convexCombination_of_mem_convexHull {E : Type*} [Fintype E]
    {S : Set (E → ℚ)} {z : E → ℚ}
    (hz : (fun e ↦ (z e : ℝ)) ∈
      convexHull ℝ ((fun q : E → ℚ ↦ (fun e ↦ (q e : ℝ))) '' S)) :
    ∃ t ≤ Fintype.card E + 1, ∃ (w : Fin t → ℚ) (v : Fin t → E → ℚ),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, v i ∈ S) ∧ ∑ i, w i • v i = z := by
  classical
  obtain ⟨ι, hι, u, wR, huS, hu_ind, hwR_pos, hwR_sum, hwR_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz
  have hcard : Fintype.card ι ≤ Fintype.card E + 1 := by
    calc
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range u)) + 1 :=
        hu_ind.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (E → ℝ) + 1 :=
        Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = Fintype.card E + 1 := by rw [Module.finrank_pi]
  set t : ℕ := Fintype.card ι
  let e : Fin t ≃ ι := (Fintype.equivFin ι).symm
  have hv_ex : ∀ i : Fin t, ∃ q ∈ S, (fun x ↦ (q x : ℝ)) = u (e i) := fun i ↦
    huS (Set.mem_range_self (e i))
  let v : Fin t → E → ℚ := fun i ↦ (hv_ex i).choose
  have hv_mem : ∀ i, v i ∈ S := fun i ↦ (hv_ex i).choose_spec.1
  have hv_cast : ∀ i x, (v i x : ℝ) = u (e i) x := fun i x ↦
    congrFun (hv_ex i).choose_spec.2 x
  let a : Fin t → ℝ := fun i ↦ wR (e i)
  have ha_pos : ∀ i, 0 < a i := fun i ↦ hwR_pos (e i)
  have ha_sum : ∑ i, a i = 1 := by
    rw [← hwR_sum]
    exact Equiv.sum_comp e wR
  have ha_comb : ∀ x : E, ∑ i, a i * (v i x : ℝ) = (z x : ℝ) := fun x ↦ by
    have h := congrFun hwR_comb x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    simpa only [a, hv_cast] using Equiv.sum_comp e (fun j ↦ wR j * u j x)
  have hu_e_ind : AffineIndependent ℝ (fun i : Fin t ↦ u (e i)) :=
    hu_ind.comp_embedding e.toEmbedding
  let augQ : Fin t → Unit ⊕ E → ℚ := fun i k ↦ Sum.elim (fun _ ↦ (1 : ℚ)) (v i) k
  let augR : Fin t → Unit ⊕ E → ℝ := fun i k ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (u (e i)) k
  have haug_cast : ∀ i k, (augQ i k : ℝ) = augR i k := fun i k ↦ by
    cases k with
    | inl u0 => simp [augQ, augR]
    | inr x => simpa [augQ, augR] using hv_cast i x
  have haugR_ind : LinearIndependent ℝ augR :=
    linearIndependent_augmented_of_affineIndependent hu_e_ind
  have haugQ_ind : LinearIndependent ℚ augQ := by
    rw [Fintype.linearIndependent_iff] at haugR_ind ⊢
    intro c hc i
    have hcR : ∑ j : Fin t, (c j : ℝ) • augR j = 0 := by
      ext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
      have hcast : ((∑ j : Fin t, c j * augQ j k : ℚ) : ℝ) = 0 := by rw [hk]; simp
      simpa [haug_cast] using hcast
    exact Rat.cast_eq_zero.mp (haugR_ind (fun j ↦ (c j : ℝ)) hcR i)
  let F : (Fin t → ℚ) →ₗ[ℚ] (Unit ⊕ E → ℚ) := Fintype.linearCombination ℚ augQ
  have hF_inj : Function.Injective F := Fintype.linearIndependent_iff'.mp haugQ_ind |> fun _ ↦
    LinearMap.ker_eq_bot.mp (by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      ext i
      exact Fintype.linearIndependent_iff.mp haugQ_ind c hc i)
  obtain ⟨L, hLF⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hF_inj)
  let M : Fin t → Unit ⊕ E → ℚ := fun i k ↦ L (Pi.single k 1) i
  have hL_eval : ∀ (y : Unit ⊕ E → ℚ) (i : Fin t), L y i = ∑ k, y k * M i k := fun y i ↦ by
    have hy : y = ∑ k : Unit ⊕ E, y k • Pi.single k (1 : ℚ) := by
      ext k'; simp [Pi.single_apply]
    conv_lhs => rw [hy]
    simp [map_sum, map_smul, M, smul_eq_mul]
  have hM_augQ : ∀ i j : Fin t, ∑ k : Unit ⊕ E, augQ j k * M i k = if i = j then 1 else 0 := by
    intro i j
    have hFj : F (Pi.single j (1 : ℚ)) = augQ j := by
      simp [F]
    have hLFj : L (augQ j) i = if i = j then 1 else 0 := by
      have h := congrFun (LinearMap.congr_fun hLF (Pi.single j (1 : ℚ))) i
      simpa [hFj, Pi.single_apply, eq_comm] using h
    rw [← hL_eval, hLFj]
  have hM_augR : ∀ i j : Fin t,
      ∑ k : Unit ⊕ E, augR j k * (M i k : ℝ) = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (Rat.cast (K := ℝ)) (hM_augQ i j)
    push_cast at h
    simpa [haug_cast, apply_ite] using h
  let zAugQ : Unit ⊕ E → ℚ := Sum.elim (fun _ ↦ 1) z
  let zAugR : Unit ⊕ E → ℝ := Sum.elim (fun _ ↦ 1) (fun x ↦ (z x : ℝ))
  have hzAug_cast : ∀ k, (zAugQ k : ℝ) = zAugR k := fun k ↦ by
    cases k <;> simp [zAugQ, zAugR]
  have hzAug_comb : ∀ k, zAugR k = ∑ j : Fin t, a j * augR j k := fun k ↦ by
    cases k with
    | inl u0 => simpa [zAugR, augR] using ha_sum.symm
    | inr x => simpa [zAugR, augR, hv_cast] using (ha_comb x).symm
  let w : Fin t → ℚ := fun i ↦ ∑ k : Unit ⊕ E, zAugQ k * M i k
  have hw_cast : ∀ i, (w i : ℝ) = a i := fun i ↦ by
    calc
      (w i : ℝ) = ∑ k : Unit ⊕ E, zAugR k * (M i k : ℝ) := by
        simp [w, hzAug_cast]
      _ = ∑ k : Unit ⊕ E, (∑ j : Fin t, a j * augR j k) * (M i k : ℝ) := by
        simp_rw [hzAug_comb]
      _ = ∑ j : Fin t, a j * ∑ k : Unit ⊕ E, augR j k * (M i k : ℝ) := by
        simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ j : Fin t, a j * (if i = j then (1 : ℝ) else 0) := by
        simp_rw [hM_augR]
      _ = a i := by simp
  refine ⟨t, hcard, w, v, ?_, ?_, hv_mem, ?_⟩
  · intro i
    exact Rat.cast_pos.mp (hw_cast i ▸ ha_pos i)
  · apply Rat.cast_injective (α := ℝ)
    simp [hw_cast, ha_sum]
  · ext x
    apply Rat.cast_injective (α := ℝ)
    simp [hw_cast, ha_comb]

end RationalCaratheodory

/-! ### Matroid base polytope and Edmonds' characterization -/

namespace Matroid

section BasePolytopeBasic

variable {E : Type*}

/-- Every coordinate of a point in `M.basePolytope` lies in `[0, 1]`. -/
theorem mem_basePolytope_mem_Icc {M : Matroid E} {z : E → ℝ} (hz : z ∈ M.basePolytope) (e : E) :
    z e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mem_basePolytope_nonneg hz e, mem_basePolytope_le_one hz e⟩

/-- On a finite type `E`, `M.finsetRk Finset.univ` equals `M.rank`. -/
theorem finsetRk_univ_eq_rank [Fintype E] (M : Matroid E) : M.finsetRk Finset.univ = M.rank := by
  rw [M.finsetRk_def, Finset.coe_univ, ← M.rk_def, ← M.rk_inter_ground, Set.univ_inter, M.rk_ground]

/-- On a finite type `E`, `M.basePolytope` is closed. -/
theorem isClosed_basePolytope [Finite E] (M : Matroid E) : IsClosed M.basePolytope :=
  M.isCompact_basePolytope.isClosed

end BasePolytopeBasic

section EdmondsBasePolytope

variable {E : Type*}

/-- Along any enumeration `σ : Fin n ≃ E`, Edmonds' greedy vector for `M.finsetRk` (cast into any
ring `K`) coincides with the `{0, 1}`-indicator vector of the combinatorial greedy base. -/
theorem greedyVec_finsetRk_eq_indicator_greedyFinset {K : Type*} [Ring K] [DecidableEq E] {n : ℕ}
    (M : Matroid E) (σ : Fin n ≃ E) :
    greedyVec (fun S : Finset E ↦ (M.finsetRk S : K)) σ =
      ((greedyFinset {S : Finset E | M.Indep (S : Set E)} σ : Finset E) : Set E).indicator 1 := by
  set B := greedyFinset {S : Finset E | M.Indep (S : Set E)} σ
  funext e
  set i : Fin n := σ.symm e
  have he : e = σ i := (σ.apply_symm_apply e).symm
  rw [he, greedyVec_sigma, ← M.card_greedyChain_indep_eq_finsetRk σ i.succ,
    ← M.card_greedyChain_indep_eq_finsetRk σ i.castSucc,
    ← greedyFinset_inter_chainPrefix _ σ i.succ,
    ← greedyFinset_inter_chainPrefix _ σ i.castSucc, chainPrefix_succ]
  by_cases hmem : σ i ∈ B
  · have hnot : σ i ∉ B ∩ chainPrefix σ i.castSucc :=
      fun h ↦ notMem_chainPrefix_castSucc σ i (Finset.mem_inter.mp h).2
    rw [Finset.inter_insert_of_mem hmem, Finset.card_insert_of_notMem hnot,
      Set.indicator_of_mem (Finset.mem_coe.mpr hmem), Pi.one_apply, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_left]
  · rw [Finset.inter_insert_of_notMem hmem, sub_self,
      Set.indicator_of_notMem (by simpa using hmem)]

/-- **Edmonds' Matroid Base Polytope Theorem**: on any finite type `E`, the base polytope
`M.basePolytope` equals the polymatroid base polyhedron `basePolyhedron (fun S ↦ M.finsetRk S)`. -/
theorem basePolytope_eq_basePolyhedron [Fintype E] (M : Matroid E) :
    M.basePolytope = basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rw [basePolytope_def]
    refine convexHull_min ?_ (convex_basePolyhedron _)
    rintro _ ⟨B, hB, rfl⟩
    have hBf : M.IsBase (B.toFinset : Set E) := by simpa using hB
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun S ↦ ?_, ?_⟩
    · have hsum : ∑ e ∈ S, B.indicator (1 : E → ℝ) e = ((S ∩ B.toFinset).card : ℝ) := by
        rw [Finset.sum_indicator_eq_sum_filter]
        simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext e
        simp
      rw [hsum]
      exact_mod_cast (hBf.indep.subset
        (Finset.coe_subset.mpr Finset.inter_subset_right)).card_le_finsetRk_of_subset
        Finset.inter_subset_left
    · have hsum : ∑ e : E, B.indicator (1 : E → ℝ) e = (B.toFinset.card : ℝ) := by
        simp [Set.indicator]
      rw [hsum]
      exact_mod_cast hBf.card_eq_finsetRk_univ
  · intro x hx
    by_contra hx_not
    obtain ⟨f, u, hfu, hux⟩ :=
      geometric_hahn_banach_closed_point M.convex_basePolytope M.isClosed_basePolytope hx_not
    let w : E → ℝ := fun e ↦ f (Pi.single e 1)
    have hf_eq : ∀ y : E → ℝ, f y = ∑ e : E, w e * y e := fun y ↦ by
      have hy : y = ∑ e : E, y e • Pi.single e (1 : ℝ) := by
        ext e'; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      simp [map_sum, map_smul, w, mul_comm]
    obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
    have hpoly : IsPolymatroidFn (fun S : Finset E ↦ (M.finsetRk S : ℝ)) :=
      M.isPolymatroidFn_cast_finsetRk
    have hopt := (edmonds_greedy_basePolyhedron hpoly.map_empty hpoly.submodular hwσ).2 x hx
    set B := greedyFinset {S : Finset E | M.Indep (S : Set E)} σ
    have hy_eq : greedyVec (fun S : Finset E ↦ (M.finsetRk S : ℝ)) σ =
        (B : Set E).indicator (1 : E → ℝ) :=
      M.greedyVec_finsetRk_eq_indicator_greedyFinset σ
    have hB_mem : (B : Set E).indicator (1 : E → ℝ) ∈ M.basePolytope :=
      M.indicator_mem_basePolytope (M.isBase_greedyFinset σ)
    have hfx_le : f x ≤ f ((B : Set E).indicator (1 : E → ℝ)) := by
      rw [hf_eq x, hf_eq ((B : Set E).indicator 1), ← hy_eq]
      exact hopt
    exact (hfx_le.trans_lt (hfu _ hB_mem)).not_ge hux.le

/-- Membership in `M.basePolytope` expressed via `Matroid.finsetRk` inequalities and total sum. -/
theorem mem_basePolytope_iff_finsetRk [Fintype E] (M : Matroid E) {z : E → ℝ} :
    z ∈ M.basePolytope ↔
      (∀ A : Finset E, ∑ e ∈ A, z e ≤ (M.finsetRk A : ℝ)) ∧
        ∑ e : E, z e = (M.finsetRk Finset.univ : ℝ) := by
  rw [M.basePolytope_eq_basePolyhedron, mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]

/-- Membership in `M.basePolytope` with explicit nonnegativity, `M.rank` total sum, and
`Matroid.finsetRk` subset inequalities. -/
theorem mem_basePolytope_iff_nonneg_finsetRk [Fintype E] (M : Matroid E) {z : E → ℝ} :
    z ∈ M.basePolytope ↔
      (∀ e, 0 ≤ z e) ∧ (∑ e : E, z e = (M.rank : ℝ)) ∧
        ∀ A : Finset E, ∑ e ∈ A, z e ≤ (M.finsetRk A : ℝ) := by
  constructor
  · intro hz
    have hbp : z ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)) :=
      M.basePolytope_eq_basePolyhedron ▸ hz
    have hnonneg : ∀ e, 0 ≤ z e :=
      (basePolyhedron_subset_polymatroid_of_monotone
        (fun _ _ hST ↦ Nat.mono_cast (M.finsetRk_mono hST)) hbp).1
    obtain ⟨hrk, htot⟩ := M.mem_basePolytope_iff_finsetRk.mp hz
    exact ⟨hnonneg, by rwa [M.finsetRk_univ_eq_rank] at htot, hrk⟩
  · rintro ⟨_, htot, hrk⟩
    exact M.mem_basePolytope_iff_finsetRk.mpr ⟨hrk, by rwa [M.finsetRk_univ_eq_rank]⟩

/-- Zero-one vectors in `M.basePolytope` are precisely the indicator vectors of bases of `M`. -/
theorem mem_basePolytope_zero_one_iff_isBase [Finite E] (M : Matroid E) {z : E → ℝ} :
    (z ∈ M.basePolytope ∧ ∀ e, z e = 0 ∨ z e = 1) ↔
      M.IsBase {e | z e = 1} ∧ z = {e | z e = 1}.indicator 1 := by
  classical
  have := Fintype.ofFinite E
  constructor
  · rintro ⟨hz, h01⟩
    have hz_ind : z = {e | z e = 1}.indicator (1 : E → ℝ) := by
      funext e
      rcases h01 e with h0 | h1
      · simp [Set.indicator, h0]
      · simp [Set.indicator, h1]
    set B : Finset E := Finset.univ.filter (fun e ↦ z e = 1)
    have hB_coe : (B : Set E) = {e | z e = 1} := by ext e; simp [B]
    obtain ⟨hrk, htot⟩ := M.mem_basePolytope_iff_finsetRk.mp hz
    have hsumB : ∑ e ∈ B, z e = (B.card : ℝ) := by
      calc
        ∑ e ∈ B, z e = ∑ _e ∈ B, (1 : ℝ) :=
          Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2
        _ = (B.card : ℝ) := by simp
    have hsumU : ∑ e : E, z e = (B.card : ℝ) := by
      rw [← hsumB]
      refine (Finset.sum_subset (Finset.subset_univ B) fun e _ heB ↦ ?_).symm
      rcases h01 e with h0 | h1
      · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩) heB
    have hcard_le : B.card ≤ M.finsetRk B := by exact_mod_cast hsumB ▸ hrk B
    have hB_indep : M.Indep (B : Set E) :=
      (M.indep_coe_finset_iff_finsetRk_eq_card B).mpr (le_antisymm (M.finsetRk_le_card B) hcard_le)
    have hB_card : B.card = M.finsetRk Finset.univ := by exact_mod_cast hsumU ▸ htot
    have hB_base : M.IsBase (B : Set E) := M.isBase_coe_finset_iff.mpr ⟨hB_indep, hB_card⟩
    exact ⟨hB_coe ▸ hB_base, hz_ind⟩
  · rintro ⟨hB, hz_ind⟩
    refine ⟨hz_ind ▸ M.indicator_mem_basePolytope hB, fun e ↦ ?_⟩
    rw [hz_ind]
    by_cases he : z e = 1 <;> simp [Set.indicator, he]

/-- Given a `{0, 1}`-valued vector `z : E → ℝ`, membership in `M.basePolytope` is equivalent to
its support `{e | z e = 1}` being a base of `M`. -/
theorem mem_basePolytope_iff_isBase_of_zero_one [Finite E] (M : Matroid E) {z : E → ℝ}
    (h01 : ∀ e, z e = 0 ∨ z e = 1) : z ∈ M.basePolytope ↔ M.IsBase {e | z e = 1} :=
  ⟨fun hz ↦ (M.mem_basePolytope_zero_one_iff_isBase.mp ⟨hz, h01⟩).1, fun hB ↦ by
    have hz_ind : z = {e | z e = 1}.indicator (1 : E → ℝ) := by
      funext e
      rcases h01 e with h0 | h1
      · simp [Set.indicator, h0]
      · simp [Set.indicator, h1]
    exact (M.mem_basePolytope_zero_one_iff_isBase.mpr ⟨hB, hz_ind⟩).1⟩

/-- **Real Carathéodory Base Decomposition**: every point `z ∈ M.basePolytope` is a strictly
positive real convex combination of at most `Fintype.card E + 1` base indicator vectors. -/
theorem exists_convexCombination_base_of_mem_basePolytope [Fintype E] {M : Matroid E} {z : E → ℝ}
    (hz : z ∈ M.basePolytope) :
    ∃ t ≤ Fintype.card E + 1, ∃ (w : Fin t → ℝ) (B : Fin t → Finset E),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, M.IsBase (B i : Set E)) ∧
        ∑ i, w i • (B i : Set E).indicator (1 : E → ℝ) = z := by
  classical
  rw [basePolytope_def] at hz
  obtain ⟨ι, hι, u, wR, huS, hu_ind, hwR_pos, hwR_sum, hwR_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz
  have hcard : Fintype.card ι ≤ Fintype.card E + 1 := by
    calc
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range u)) + 1 :=
        hu_ind.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (E → ℝ) + 1 :=
        Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = Fintype.card E + 1 := by rw [Module.finrank_pi]
  set t : ℕ := Fintype.card ι
  let e : Fin t ≃ ι := (Fintype.equivFin ι).symm
  have hB_ex : ∀ i : Fin t, ∃ B : Set E, M.IsBase B ∧ B.indicator (1 : E → ℝ) = u (e i) :=
    fun i ↦ huS (Set.mem_range_self (e i))
  let B : Fin t → Finset E := fun i ↦ (hB_ex i).choose.toFinset
  have hB_base : ∀ i, M.IsBase (B i : Set E) := fun i ↦ by
    simpa [B] using (hB_ex i).choose_spec.1
  have hB_ind : ∀ i, (B i : Set E).indicator (1 : E → ℝ) = u (e i) := fun i ↦ by
    simpa [B] using (hB_ex i).choose_spec.2
  refine ⟨t, hcard, fun i ↦ wR (e i), B, fun i ↦ hwR_pos (e i), ?_, hB_base, ?_⟩
  · rw [← hwR_sum]; exact Equiv.sum_comp e wR
  · rw [← hwR_comb]
    simpa only [hB_ind] using Equiv.sum_comp e (fun j ↦ wR j • u j)

/-- **Rational Carathéodory Base Decomposition**: every rational vector `z : E → ℚ` whose real
image lies in `M.basePolytope` is a strictly positive rational convex combination of at most
`Fintype.card E + 1` base indicator vectors. -/
theorem exists_rat_convexCombination_base_of_mem_basePolytope [Fintype E] {M : Matroid E}
    {z : E → ℚ} (hz : (fun e ↦ (z e : ℝ)) ∈ M.basePolytope) :
    ∃ t ≤ Fintype.card E + 1, ∃ (w : Fin t → ℚ) (B : Fin t → Finset E),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, M.IsBase (B i : Set E)) ∧
        ∑ i, w i • (B i : Set E).indicator (1 : E → ℚ) = z := by
  classical
  let SQ : Set (E → ℚ) :=
    (fun B : Set E ↦ B.indicator (1 : E → ℚ)) '' {B : Set E | M.IsBase B}
  have himg : (fun q : E → ℚ ↦ (fun e ↦ (q e : ℝ))) '' SQ =
      (fun B : Set E ↦ B.indicator (1 : E → ℝ)) '' {B : Set E | M.IsBase B} := by
    ext x
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      refine ⟨B, hB, ?_⟩
      funext e
      by_cases he : e ∈ B <;> simp [Set.indicator, he]
    · rintro ⟨B, hB, rfl⟩
      refine ⟨B.indicator (1 : E → ℚ), ⟨B, hB, rfl⟩, ?_⟩
      funext e
      by_cases he : e ∈ B <;> simp [Set.indicator, he]
  rw [basePolytope_def, ← himg] at hz
  obtain ⟨t, ht, w, v, hw_pos, hw_sum, hv_mem, hv_comb⟩ :=
    exists_rat_convexCombination_of_mem_convexHull hz
  have hB_ex : ∀ i : Fin t, ∃ B : Set E, M.IsBase B ∧ B.indicator (1 : E → ℚ) = v i :=
    fun i ↦ hv_mem i
  let B : Fin t → Finset E := fun i ↦ (hB_ex i).choose.toFinset
  refine ⟨t, ht, w, B, hw_pos, hw_sum, fun i ↦ by simpa [B] using (hB_ex i).choose_spec.1, ?_⟩
  rw [← hv_comb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hBi : (B i : Set E).indicator (1 : E → ℚ) = v i := by
    simpa [B] using (hB_ex i).choose_spec.2
  rw [hBi]

/-- The scaled cone over `M.basePolytope` is convex. -/
theorem convex_scaledCone_basePolytope (M : Matroid E) :
    Convex ℝ (scaledCone M.basePolytope) :=
  convex_scaledCone M.convex_basePolytope

/-- On a finite type `E`, the scaled cone over `M.basePolytope` is closed. -/
theorem isClosed_scaledCone_basePolytope [Finite E] (M : Matroid E) :
    IsClosed (scaledCone M.basePolytope) :=
  isClosed_scaledCone M.isCompact_basePolytope

end EdmondsBasePolytope

/-! ### Non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses

/-- On the uniform rank-`1` matroid `unif 1 2` on `Fin 2`, `(1/2, 1/2)` lies in `basePolytope`
while not being a `{0, 1}`-indicator vector. -/
theorem halfVec_mem_basePolytope_unif_one_two :
    (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ (unif 1 2).basePolytope := by
  have h0 : (unif 1 2).IsBase ({(0 : Fin 2)} : Set (Fin 2)) := by
    rw [unif_isBase_iff (by decide : 1 ≤ 2)]; simp
  have h1 : (unif 1 2).IsBase ({(1 : Fin 2)} : Set (Fin 2)) := by
    rw [unif_isBase_iff (by decide : 1 ≤ 2)]; simp
  have heq : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) =
      (1 / 2 : ℝ) • ({(0 : Fin 2)} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) +
        (1 / 2 : ℝ) • ({(1 : Fin 2)} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> norm_num [Set.indicator]
  rw [heq]
  exact (unif 1 2).convex_basePolytope ((unif 1 2).indicator_mem_basePolytope h0)
    ((unif 1 2).indicator_mem_basePolytope h1) (by norm_num) (by norm_num) (by norm_num)

/-- The zero vector does not belong to `(unif 1 2).basePolytope`. -/
theorem zero_notMem_basePolytope_unif_one_two :
    (0 : Fin 2 → ℝ) ∉ (unif 1 2).basePolytope := by
  intro hz
  have hsum := sum_eq_rank_of_mem_basePolytope hz
  have hrk : (unif 1 2).rank = 1 := by simp [unif_rank_eq]
  rw [hrk] at hsum
  norm_num at hsum

/-- The all-ones vector `(1, 1)` does not belong to `(unif 1 2).basePolytope`. -/
theorem oneOne_notMem_basePolytope_unif_one_two :
    (![(1 : ℝ), 1] : Fin 2 → ℝ) ∉ (unif 1 2).basePolytope := by
  intro hz
  have hsum := sum_eq_rank_of_mem_basePolytope hz
  have hrk : (unif 1 2).rank = 1 := by simp [unif_rank_eq]
  rw [hrk, Fin.sum_univ_two] at hsum
  norm_num at hsum

/-- Positive and negative separation witnesses for `scaledCone (unif 1 2).basePolytope`:
`(2, (1, 1))` and `(0, (0, 0))` belong to the scaled cone, while `(0, (1, 0))` and
`(-1, (-1, 0))` do not. -/
theorem scaledCone_basePolytope_unif_one_two_witnesses :
    ((2 : ℝ), (![(1 : ℝ), 1] : Fin 2 → ℝ)) ∈ scaledCone (unif 1 2).basePolytope ∧
      ((0 : ℝ), (0 : Fin 2 → ℝ)) ∈ scaledCone (unif 1 2).basePolytope ∧
      ((0 : ℝ), (![(1 : ℝ), 0] : Fin 2 → ℝ)) ∉ scaledCone (unif 1 2).basePolytope ∧
      ((-1 : ℝ), (![(-1 : ℝ), 0] : Fin 2 → ℝ)) ∉ scaledCone (unif 1 2).basePolytope := by
  refine ⟨⟨by norm_num, ![(1 / 2 : ℝ), 1 / 2], halfVec_mem_basePolytope_unif_one_two, ?_⟩,
    zero_mem_scaledCone_of_nonempty (unif 1 2).basePolytope_nonempty, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num
  · rw [mem_scaledCone_zero_iff (unif 1 2).basePolytope_nonempty]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  · rintro ⟨hneg, _⟩
    norm_num at hneg

/-- Non-vacuity witness for rational Carathéodory base decomposition on `unif 1 2`:
`(1/2, 1/2) : Fin 2 → ℚ` decomposes as a positive rational convex combination of at most `3`
bases of `unif 1 2`. -/
theorem exists_rat_convexCombination_base_halfVec_unif_one_two :
    ∃ t ≤ Fintype.card (Fin 2) + 1, ∃ (w : Fin t → ℚ) (B : Fin t → Finset (Fin 2)),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, (unif 1 2).IsBase (B i : Set (Fin 2))) ∧
        ∑ i, w i • (B i : Set (Fin 2)).indicator (1 : Fin 2 → ℚ) = ![(1 / 2 : ℚ), 1 / 2] := by
  refine exists_rat_convexCombination_base_of_mem_basePolytope (M := unif 1 2)
    (z := ![(1 / 2 : ℚ), 1 / 2]) ?_
  convert halfVec_mem_basePolytope_unif_one_two using 1
  ext i
  fin_cases i <;> norm_num

end Witnesses

end Matroid

end
