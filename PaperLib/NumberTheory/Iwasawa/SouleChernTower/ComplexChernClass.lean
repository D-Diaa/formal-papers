/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology
public import TauCeti.Topology.Grassmannian.DirectSum
public import TauCeti.Topology.Grassmannian.WhitneySum

/-!
# Complex Chern Class Splitting, Whitney Sum, Stabilization, Tensor, and Exterior Formulas

Building on `GrassmannLineChern` and `ProjectiveFlagSplit`, proves the Splitting Principle formula
for `totalChernClass`, rank-1 identification `c₁(f) = firstChernLine f`, trivial-bundle vanishing,
the Whitney sum formula `totalChernClass (blockSum f g) = totalChernClass f * totalChernClass g`,
orthogonal complement `c(V) c(Vᗮ) = 1`, `buStep` stabilization, and the splitting-root formulas
for `tensorGrassmann` and `extPowerGrassmann`.

## References

* A. Grothendieck, *La théorie des classes de Chern*, Bull. Soc. Math. France **86** (1958),
  137–154.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies **76**,
  Princeton University Press, 1974, §14.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Matrix Module MonoidalCategory
open CartesianMonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology
open scoped BigOperators DirectSum Matrix

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

section ChernClassFormulas

attribute [local instance high] ModuleCat.hasColimitsOfShape

private lemma inner_starProjection_right_eq {N : ℕ}
    {K : Submodule ℂ (EuclideanSpace ℂ (Fin N))} {w : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ K) (u : EuclideanSpace ℂ (Fin N)) :
    inner ℂ w (K.starProjection u) = inner ℂ w u := by
  have h0 : inner ℂ w (u - K.starProjection u) = 0 :=
    Submodule.sub_starProjection_mem_orthogonal (K := K) u w hw
  rw [inner_sub_right, sub_eq_zero] at h0; exact h0.symm

private lemma starProjection_eq_of_mem_of_orth {N : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin N))) (x y : EuclideanSpace ℂ (Fin N))
    (hy : y ∈ K) (horth : ∀ w ∈ K, inner ℂ w (x - y) = 0) :
    K.starProjection x = y := by
  have h0 : K.starProjection (x - y) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [inner_starProjection_right_eq (Submodule.starProjection_apply_mem K (x - y))]
    exact horth _ (Submodule.starProjection_apply_mem K (x - y))
  have hdecomp : x = y + (x - y) := (add_sub_cancel y x).symm
  conv_lhs => rw [hdecomp]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hy, h0, add_zero]

private lemma firstChernLine_eq_of_clm {B : Type} [TopologicalSpace B] {N₁ N₂ : ℕ}
    (L₁ : C(B, finiteGrassmannian ℂ 1 N₁)) (L₂ : C(B, finiteGrassmannian ℂ 1 N₂))
    (T : B → EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₂)) (hT : Continuous T)
    (hMap : ∀ x : B, ∀ v : EuclideanSpace ℂ (Fin N₁),
      v ∈ (L₁ x).toEuclidean → T x v ∈ (L₂ x).toEuclidean ∧ (T x v = 0 → v = 0)) :
    firstChernLine L₁ = firstChernLine L₂ := by
  rw [firstChernLine_eq_complexLineEuler, firstChernLine_eq_complexLineEuler]
  let φ : ∀ x : B, Tautological ℂ 1 N₁ (L₁ x) ≃L[ℂ] Tautological ℂ 1 N₂ (L₂ x) := fun x ↦ by
    let L : Tautological ℂ 1 N₁ (L₁ x) →ₗ[ℂ] Tautological ℂ 1 N₂ (L₂ x) :=
      { toFun := fun v ↦ ⟨T x v.1, by
          rw [Submodule.range_starProjection]
          exact (hMap x v.1 ((SetLike.ext_iff.mp
            (Submodule.range_starProjection (L₁ x).toEuclidean) _).mp v.2)).1⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add (T x) _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul (T x) _ _) }
    have hInj : Function.Injective L := fun u w huw ↦ Subtype.ext <| sub_eq_zero.mp <|
      (hMap x (u.1 - w.1) ((SetLike.ext_iff.mp
        (Submodule.range_starProjection (L₁ x).toEuclidean) _).mp
        (Submodule.sub_mem _ u.2 w.2))).2 (by
          have h1 := congrArg (fun z : Tautological ℂ 1 N₂ _ ↦ z.1) huw
          simpa [L, map_sub] using sub_eq_zero.mpr h1)
    have hFr : finrank ℂ (Tautological ℂ 1 N₁ (L₁ x)) =
        finrank ℂ (Tautological ℂ 1 N₂ (L₂ x)) := by
      rw [(tautologicalEquiv ℂ 1 N₁ _).finrank_eq, (L₁ x).2,
        (tautologicalEquiv ℂ 1 N₂ _).finrank_eq, (L₂ x).2]
    exact (LinearEquiv.ofBijective L
      ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFr).1 hInj⟩)
        |>.toContinuousLinearEquiv
  have hφ : Continuous fun v : TotalSpace (Fin 1 → ℂ) ((⇑L₁) *ᵖ (Tautological ℂ 1 N₁)) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := (⇑L₂) *ᵖ (Tautological ℂ 1 N₂))
        v.proj (φ v.proj v.2) := by
    rw [(inducing_pullbackTotalSpaceEmbedding (B := _) (F := Fin 1 → ℂ)
      (E := Tautological ℂ 1 N₂) _).continuous_iff, continuous_prodMk]
    refine ⟨FiberBundle.continuous_proj _ _, ?_⟩
    rw [(isEmbedding_totalSpace_range (𝕜 := ℂ) _ _).continuous_iff]
    have hE := (isEmbedding_totalSpace_range (𝕜 := ℂ) (Fin 1 → ℂ)
      (fun V : finiteGrassmannian ℂ 1 N₁ ↦ V.toEuclidean.starProjection)).continuous.comp
      (Pullback.continuous_lift (Fin 1 → ℂ) (Tautological ℂ 1 N₁) (⇑L₁))
    exact (L₂.continuous.comp (FiberBundle.continuous_proj _ _)).prodMk
      ((hT.comp (FiberBundle.continuous_proj _ _)).clm_apply (continuous_snd.comp hE))
  exact (complexLineEuler_eq_singularCohomologyMap_of_fiberwise (finrank_fin_fun ℂ)
    (finrank_fin_fun ℂ) (g := ContinuousMap.id _) (φ := φ) hφ).trans
    (by rw [show TopCat.ofHom (ContinuousMap.id _) = 𝟙 _ from rfl,
          TopCat.singularCohomologyMap_id, ModuleCat.id_apply])

private lemma firstChernLine_eq_of_linearMap {B : Type} [TopologicalSpace B] {N₁ N₂ : ℕ}
    (L₁ : C(B, finiteGrassmannian ℂ 1 N₁)) (L₂ : C(B, finiteGrassmannian ℂ 1 N₂))
    (T : (Fin N₁ → ℂ) →ₗ[ℂ] (Fin N₂ → ℂ))
    (hMap : ∀ x : B, ∀ v : Fin N₁ → ℂ, v ∈ (L₁ x).1 → T v ∈ (L₂ x).1 ∧ (T v = 0 → v = 0)) :
    firstChernLine L₁ = firstChernLine L₂ := by
  let T_euc : EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₂) :=
    ((WithLp.linearEquiv 2 ℂ (Fin N₂ → ℂ)).symm.toLinearMap.comp
      (T.comp (WithLp.linearEquiv 2 ℂ (Fin N₁ → ℂ)).toLinearMap)).toContinuousLinearMap
  refine firstChernLine_eq_of_clm L₁ L₂ (fun _ ↦ T_euc) continuous_const fun x v hv ↦ ?_
  have ⟨h1, h2⟩ := hMap x (WithLp.ofLp v) (finiteGrassmannian.mem_toEuclidean.mp hv)
  exact ⟨finiteGrassmannian.mem_toEuclidean.mpr (by simpa [T_euc] using h1),
    fun h0 ↦ WithLp.ofLp_injective 2 (h2 (by
      have := congrArg WithLp.ofLp h0; simpa [T_euc] using this))⟩

/-- **Splitting Formula for `totalChernClass`**: if `f : C(B, Gr_r(ℂ^N))` over a compact base `B`
admits an `OrthogonalSplitting S` into line bundles `L_i`, then
`totalChernClass f = ∏ i : Fin r, (1 + evenHomog 1 (firstChernLine (S.line i)))`
(`\label{thm:sct-ccc-split}`). -/
theorem totalChernClass_of_orthogonalSplitting {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r N : ℕ} {f : C(B, finiteGrassmannian ℂ r N)} (S : OrthogonalSplitting f) :
    totalChernClass f =
      ∏ i : Fin r, (1 + evenHomog 1 (firstChernLine (S.line i))) := by
  cases r with
  | zero =>
    ext k
    rw [totalChernClass_apply, Finset.univ_eq_empty, Finset.prod_empty,
      TopCat.evenSingularCohomologyRing_one]
    cases k with
    | zero => simp [chernClass_zero]
    | succ k =>
      rw [chernClass_of_gt f (by omega), DirectSum.of_eq_of_ne 0 (k + 1) _ (Nat.succ_ne_zero k)]
  | succ r =>
    let E := TopCat.of (projBundle f)
    let pProj := projBundleProj f
    let x := projBundleHyperplane f
    let L₀ := tautLineProj f
    -- Open cover `U_i = {p ∈ P(f) | P_{L_i}(L₀(p)) ≠ 0}` of `P(f)`.
    let P_i (i : Fin (r + 1)) (p : projBundle f) :=
      (S.line i p.base).toEuclidean.starProjection.comp p.line.toEuclidean.starProjection
    let U : Fin (r + 1) → Set E := fun i ↦ {p : projBundle f | P_i i p ≠ 0}
    have hUopen (i : Fin (r + 1)) : IsOpen (U i) := by
      have hCont : Continuous (P_i i) :=
        ((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
          ((S.line i).continuous.comp (continuous_projBundle_base f))).clm_comp
        ((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
          (continuous_projBundle_line f))
      exact isOpen_ne.preimage hCont
    have hUcov : ⋃ i, U i = Set.univ := by
      ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U]
      by_contra hall; push Not at hall
      have hall' (i : Fin (r + 1)) : P_i i p = 0 := not_ne_iff.mp (hall i)
      have hsum0 :
          (f p.base).toEuclidean.starProjection.comp p.line.toEuclidean.starProjection = 0 := by
        rw [← S.sum_starProjection_eq p.base]
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, zero_apply]
        exact Finset.sum_eq_zero fun i _ ↦ DFunLike.congr_fun (hall' i) v
      have hne : p.line.toEuclidean ≠ ⊥ := fun h ↦ by
        have := finrank_toEuclidean p.line; rw [h, finrank_bot] at this; omega
      obtain ⟨v, hvL, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have h1 := DFunLike.congr_fun hsum0 v
      rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hvL,
        Submodule.starProjection_eq_self_iff.mpr
          (finiteGrassmannian.mem_toEuclidean.mpr
            (p.le_fiber (finiteGrassmannian.mem_toEuclidean.mp hvL))),
        zero_apply] at h1
      exact hvne h1
    -- On `U_i`, `P_{L_i}` gives a fiberwise isomorphism `L₀|_{U_i} ≃ (pProj^* L_i)|_{U_i}`, so
    -- `pProj^*(c₁(L_i)) + x = pProj^*(c₁(L_i)) - c₁(L₀) = 0` on `U_i`.
    let a : Fin (r + 1) → E.singularCohomology mZ ℤ mZ 2 := fun i ↦
      x + TopCat.singularCohomologyMap pProj 2 (firstChernLine (S.line i))
    have ha (i : Fin (r + 1)) :
        TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) 2
          (a i) = 0 := by
      let inc : C(↥(U i), projBundle f) := ContinuousMap.subtypeVal (U i)
      simp only [a, x, projBundleHyperplane_eq, map_add, map_neg, ← firstChernLine_comp]
      rw [neg_add_eq_zero]
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
      have hRight : TopCat.singularCohomologyMap (TopCat.ofHom inc ≫ pProj) 2
          (firstChernLine (S.line i)) = firstChernLine ((S.line i).comp (pProj.hom.comp inc)) := by
        rw [firstChernLine_comp]; rfl
      rw [hRight]
      refine firstChernLine_eq_of_clm ((tautLineProj f).comp inc)
        ((S.line i).comp (pProj.hom.comp inc))
        (fun q ↦ (S.line i q.1.base).toEuclidean.starProjection)
        ((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
          ((S.line i).continuous.comp
            ((continuous_projBundle_base f).comp continuous_subtype_val))) fun q v hv ↦ ?_
      have hEqR : ((S.line i).comp (pProj.hom.comp inc)) q = S.line i q.1.base := by
        simp only [ContinuousMap.comp_apply, pProj, inc, ContinuousMap.subtypeVal_apply]
        exact congrArg (S.line i) (projBundleProj_apply f q.1)
      have hvMem : v ∈ q.1.line.toEuclidean := by
        simpa only [ContinuousMap.comp_apply, tautLineProj_apply, inc,
          ContinuousMap.subtypeVal_apply] using hv
      refine ⟨by rw [hEqR]; exact Submodule.starProjection_apply_mem _ v, fun hv0 ↦ ?_⟩
      by_contra hvne
      have hLspan : q.1.line.toEuclidean = ℂ ∙ v := by
        refine (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvMem)) ?_).symm
        rw [finrank_span_singleton hvne, finrank_toEuclidean]
      apply q.2
      refine ContinuousLinearMap.ext fun w ↦ ?_
      have hw : q.1.line.toEuclidean.starProjection w ∈ ℂ ∙ v :=
        hLspan ▸ Submodule.starProjection_apply_mem _ w
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
      change (S.line i q.1.base).toEuclidean.starProjection
        (q.1.line.toEuclidean.starProjection w) = 0
      rw [← hc, map_smul, hv0, smul_zero]
    have hkill := evenRing_prod_eq_zero_of_openCover U hUopen hUcov a ha
    -- Expand `∏_{i} (x + π^*(t_i)) = x^{r+1} + ∑_{k=1}^{r+1} π^*(e_k(t)) * x^{r+1-k} = 0`.
    let t : Fin (r + 1) → (TopCat.of B).EvenSingularCohomologyRing ℤ :=
      fun i ↦ evenHomog 1 (firstChernLine (S.line i))
    let P : (TopCat.of B).EvenSingularCohomologyRing ℤ := ∏ i : Fin (r + 1), (1 + t i)
    have hExpand : ∀ (m : ℕ) {R : Type} [CommRing R] (y : R) (s : Fin m → R),
        ∏ i : Fin m, (y + s i) =
          ∑ k ∈ Finset.range (m + 1), (Multiset.ofList (List.ofFn s)).esymm k * y ^ (m - k) := by
      intro m R _ y s
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.prod_univ_succ, ih (fun i : Fin m ↦ s i.succ), List.ofFn_succ]
        set M : Multiset R := Multiset.ofList (List.ofFn fun i : Fin m ↦ s i.succ)
        change (y + s 0) * ∑ k ∈ Finset.range (m + 1), M.esymm k * y ^ (m - k) =
          ∑ k ∈ Finset.range (m + 2), (s 0 ::ₘ M).esymm k * y ^ (m + 1 - k)
        rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        have hLHS1 : ∑ k ∈ Finset.range (m + 1), y * (M.esymm k * y ^ (m - k)) =
            y ^ (m + 1) + ∑ k ∈ Finset.range m, M.esymm (k + 1) * y ^ (m - k) := by
          rw [Finset.sum_range_succ']
          simp only [Multiset.esymm_zero, one_mul, Nat.sub_zero, ← pow_succ', add_comm]
          congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hlt : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ']; ring
        have hLHS2 : ∑ k ∈ Finset.range (m + 1), s 0 * (M.esymm k * y ^ (m - k)) =
            (∑ k ∈ Finset.range m, s 0 * M.esymm k * y ^ (m - k)) + s 0 * M.esymm m := by
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, pow_zero, mul_one, mul_assoc]
        rw [hLHS1, hLHS2, Finset.sum_range_succ', Finset.sum_range_succ, Multiset.esymm_zero,
          one_mul, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, multiset_esymm_cons,
          Multiset.esymm_of_card_lt (s := M) (n := m + 1) (by simp [M]), add_zero]
        have hMid : ∑ k ∈ Finset.range m,
            ((s 0 ::ₘ M).esymm (k + 1)) * y ^ (m + 1 - (k + 1)) =
            (∑ k ∈ Finset.range m, M.esymm (k + 1) * y ^ (m - k)) +
              ∑ k ∈ Finset.range m, s 0 * M.esymm k * y ^ (m - k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [multiset_esymm_cons, Nat.succ_sub_succ_eq_sub]; ring
        rw [hMid]; ring
    have hP_deg (k : ℕ) : evenHomog k (P k) = (Multiset.ofList (List.ofFn t)).esymm k := by
      have hP1 : P = ∑ j ∈ Finset.range (r + 2), (Multiset.ofList (List.ofFn t)).esymm j := by
        have := hExpand (r + 1) (1 : (TopCat.of B).EvenSingularCohomologyRing ℤ) t
        simpa only [one_pow, mul_one] using this
      have hEsymmPure (j : ℕ) (S_ms : Multiset (Fin (r + 1))) (hcard : S_ms.card = j) :
          (S_ms.map t).prod = evenHomog j ((S_ms.map t).prod j) := by
        induction S_ms using Multiset.induction_on generalizing j with
        | empty =>
          obtain rfl : j = 0 := by simpa using hcard.symm
          simp [← evenHomog_zero_one]
        | cons i s ihs =>
          rw [Multiset.card_cons] at hcard
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨s.card, hcard.symm⟩
          rw [Multiset.map_cons, Multiset.prod_cons, ihs j' (by omega),
            show t i = evenHomog 1 (firstChernLine (S.line i)) from rfl,
            evenHomog_mul]
          have h1j : 1 + j' = j' + 1 := Nat.add_comm 1 j'
          ext l; by_cases hl : l = j' + 1
          · subst hl
            have hcast : ∀ {d : ℕ} (hd : 1 + j' = d)
                (v : (TopCat.of B).singularCohomology mZ ℤ mZ (2 * (1 + j'))),
                DirectSum.of (TopCat.EvenSingularCohomologyGrade (TopCat.of B) ℤ) (1 + j') v d =
                DirectSum.of (TopCat.EvenSingularCohomologyGrade (TopCat.of B) ℤ) d
                  (DirectSum.of (TopCat.EvenSingularCohomologyGrade (TopCat.of B) ℤ)
                    (1 + j') v d) d := fun _ _ ↦ (DirectSum.of_eq_same _ _).symm
            exact hcast h1j _
          · rw [DirectSum.of_eq_of_ne (1 + j') l _ (by omega),
              DirectSum.of_eq_of_ne (j' + 1) l _ hl]
      have hEsymmHom (j : ℕ) : (Multiset.ofList (List.ofFn t)).esymm j =
          evenHomog j (((Multiset.ofList (List.ofFn t)).esymm j) j) := by
        rw [Multiset.esymm, show Multiset.ofList (List.ofFn t) =
          (Finset.univ.val).map t by
          have : List.ofFn t = (List.finRange (r + 1)).map t := List.ofFn_eq_map
          rw [this, ← Multiset.map_coe]; rfl,
          Multiset.powersetCard_map, Multiset.map_map]
        have hterm : ∀ s ∈ (Finset.univ.val).powersetCard j,
            (s.map t).prod = evenHomog j ((s.map t).prod j) := fun s hs ↦
          hEsymmPure j s (Multiset.mem_powersetCard.mp hs).2
        have hmapEq := Multiset.map_congr rfl fun s hs ↦ hterm s hs
        change ((Finset.univ.val.powersetCard j).map (fun s ↦ (s.map t).prod)).sum = _
        rw [hmapEq]
        have hcomp :
            ((Finset.univ.val.powersetCard j).map
              (fun s : Multiset (Fin (r + 1)) ↦
                DirectSum.of ((TopCat.of B).EvenSingularCohomologyGrade ℤ) j ((s.map t).prod j))) =
            ((Finset.univ.val.powersetCard j).map
              (fun s : Multiset (Fin (r + 1)) ↦ (s.map t).prod j)).map
              (DirectSum.of ((TopCat.of B).EvenSingularCohomologyGrade ℤ) j) :=
          (Multiset.map_map _ _ _).symm
        rw [hcomp, ← map_multiset_sum (DirectSum.of _ j)]
        congr 1
        have hMsum : ∀ (m : Multiset ((TopCat.of B).EvenSingularCohomologyRing ℤ)),
            (m.map fun a ↦ a j).sum = m.sum j := fun m ↦ by
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a s ih => simp [ih]
        simpa only [Multiset.map_map, Function.comp_def] using
          hMsum ((Finset.univ.val.powersetCard j).map (fun s ↦ (s.map t).prod))
      have hSumApp : ∀ {α : Type} (s : Finset α)
          (g : α → (TopCat.of B).EvenSingularCohomologyRing ℤ) (l : ℕ),
          (∑ a ∈ s, g a) l = ∑ a ∈ s, g a l := by
        intro α s g l; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hPk : P k = ((Multiset.ofList (List.ofFn t)).esymm k) k := by
        rw [hP1, hSumApp]
        by_cases hk : k < r + 2
        · rw [Finset.sum_eq_single k]
          · intro j _ hjk
            rw [hEsymmHom j, evenHomog_apply_of_ne hjk]
          · intro h; exact absurd (Finset.mem_range.mpr hk) h
        · rw [Multiset.esymm_of_card_lt (by simp; omega), DirectSum.zero_apply]
          exact Finset.sum_eq_zero fun j hj ↦ by
            rw [hEsymmHom j, evenHomog_apply_of_ne (by
              have := Finset.mem_range.mp hj; omega)]
      rw [hPk, ← hEsymmHom k]
    have hRelP : (evenHomog 1 x) ^ (r + 1) +
        ∑ k ∈ Finset.Icc 1 (r + 1),
          TopCat.evenSingularCohomologyRingMap ℤ pProj (evenHomog k (P k)) *
            (evenHomog 1 x) ^ (r + 1 - k) = 0 := by
      have hProdEq : ∏ i : Fin (r + 1), evenHomog 1 (a i) =
          ∏ i : Fin (r + 1), (evenHomog 1 x +
            TopCat.evenSingularCohomologyRingMap ℤ pProj (t i)) :=
        Finset.prod_congr rfl fun i _ ↦ by
          dsimp only [a, t]
          rw [evenHomog_add 1 x _, evenSingularCohomologyRingMap_evenHomog]
      rw [hProdEq, hExpand] at hkill
      rw [Finset.sum_range_succ'] at hkill
      simp only [Multiset.esymm_zero, one_mul, Nat.sub_zero] at hkill
      rw [add_comm] at hkill
      refine Eq.trans ?_ hkill; congr 1
      have hIcc : Finset.Icc 1 (r + 1) = (Finset.range (r + 1)).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk]
      rw [hP_deg (j + 1)]
      congr 1
      have hmap : Multiset.ofList (List.ofFn fun i : Fin (r + 1) ↦
          TopCat.evenSingularCohomologyRingMap ℤ pProj (t i)) =
          (Multiset.ofList (List.ofFn t)).map (TopCat.evenSingularCohomologyRingMap ℤ pProj) := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, ← Multiset.map_coe, ← Multiset.map_coe,
          Multiset.map_map]
        rfl
      have hMapEsymm : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
          (m : Multiset R) (l : ℕ), (m.map φ).esymm l = φ (m.esymm l) := by
        intro R S _ _ φ m l
        rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
          map_multiset_sum, Multiset.map_map]
        congr 1; refine Multiset.map_congr rfl fun s _ ↦ (map_multiset_prod φ s).symm
      rw [hmap]
      exact (hMapEsymm (TopCat.evenSingularCohomologyRingMap ℤ pProj).toRingHom _ _).symm
    have hEq := chernClass_eq_of_grothendieck_relation f (fun k ↦ P k) hRelP
    ext k
    rw [totalChernClass_apply]
    by_cases hk0 : k = 0
    · subst hk0
      rw [chernClass_zero]
      have h0 := congrArg (fun w : (TopCat.of B).EvenSingularCohomologyRing ℤ ↦ w 0) (hP_deg 0)
      simp only [evenHomog_apply_same, Multiset.esymm_zero,
        TopCat.evenSingularCohomologyRing_one] at h0
      exact h0.symm
    by_cases hkr : k ≤ r + 1
    · exact (hEq k (by omega) hkr).symm
    · rw [chernClass_of_gt f (by omega)]
      have h0 := congrArg (fun w : (TopCat.of B).EvenSingularCohomologyRing ℤ ↦ w k) (hP_deg k)
      rw [evenHomog_apply_same, Multiset.esymm_of_card_lt (by simp; omega),
        DirectSum.zero_apply] at h0
      exact h0.symm

/-- For rank `1`, `chernClass f 1 = firstChernLine f` for ANY space `B`
(`\label{thm:sct-ccc-chern}`). -/
theorem chernClass_one_eq_firstChernLine {B : Type} [TopologicalSpace B] {N : ℕ}
    (f : C(B, finiteGrassmannian ℂ 1 N)) :
    chernClass f 1 = firstChernLine f := by
  let id1 := ContinuousMap.id (finiteGrassmannian ℂ 1 N)
  have hUniv : chernClass id1 1 = firstChernLine id1 := by
    let S : OrthogonalSplitting id1 :=
      ⟨fun _ ↦ id1, fun _ _ ↦ le_refl _, fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
    have hT := totalChernClass_of_orthogonalSplitting S
    have h1 := congrArg
      (fun w : (TopCat.of (finiteGrassmannian ℂ 1 N)).EvenSingularCohomologyRing ℤ ↦ w 1) hT
    rw [totalChernClass_apply, Finset.univ_unique, Finset.prod_singleton] at h1
    rw [DirectSum.add_apply, ← evenHomog_zero_one, evenHomog_apply_of_ne (by omega),
      evenHomog_apply_same, zero_add] at h1; exact h1
  have hfac : f = id1.comp f := rfl
  rw [hfac, chernClass_comp, hUniv]
  exact (firstChernLine_comp id1 f).symm

/-- Constant maps (trivial bundles) have trivial total Chern class `totalChernClass = 1`
(`\label{thm:sct-ccc-chern}`). -/
theorem totalChernClass_const {B : Type} [TopologicalSpace B] {r N : ℕ}
    (V₀ : finiteGrassmannian ℂ r N) :
    totalChernClass (ContinuousMap.const B V₀) = 1 := by
  let pt := ContinuousMap.const PUnit.{1} V₀
  have hpt : totalChernClass pt = 1 := by
    ext k
    rw [totalChernClass_apply, TopCat.evenSingularCohomologyRing_one]
    cases k with
    | zero => simp [chernClass_zero]
    | succ k =>
      rw [DirectSum.of_eq_of_ne 0 (k + 1) _ (Nat.succ_ne_zero k)]
      exact (ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_of_contractibleSpace mZ ℤ mZ (TopCat.of PUnit.{1})
          (by omega))).elim _ _
  have hfac : ContinuousMap.const B V₀ = pt.comp (ContinuousMap.const B PUnit.unit) := rfl
  rw [hfac, totalChernClass_comp, hpt, map_one]

/-- **Whitney Sum Formula** for `blockSum`:
`totalChernClass (blockSum f g) = totalChernClass f * totalChernClass g` for ALL spaces `B`
(`\label{thm:sct-ccc-whitney}`). -/
theorem totalChernClass_blockSum {B : Type} [TopologicalSpace B] {a b N M : ℕ}
    (f : C(B, finiteGrassmannian ℂ a N)) (g : C(B, finiteGrassmannian ℂ b M)) :
    totalChernClass ⟨fun x ↦ blockSum (f x) (g x),
        (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk g.continuous)⟩ =
      totalChernClass f * totalChernClass g := by
  -- Prove universally on `Gr_a(ℂ^N) × Gr_b(ℂ^M)` via the product flag space.
  let G1 := finiteGrassmannian ℂ a N
  let G2 := finiteGrassmannian ℂ b M
  let bs : C(G1 × G2, finiteGrassmannian ℂ (a + b) (N + M)) :=
    ⟨fun p ↦ blockSum p.1 p.2, continuous_blockSum (𝕜 := ℂ)⟩
  suffices hUniv : totalChernClass bs =
      totalChernClass (ContinuousMap.fst : C(G1 × G2, G1)) *
      totalChernClass (ContinuousMap.snd : C(G1 × G2, G2)) by
    let fg : C(B, G1 × G2) := ⟨fun x ↦ (f x, g x), f.continuous.prodMk g.continuous⟩
    have hEq : bs.comp fg = ⟨fun x ↦ blockSum (f x) (g x),
        (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk g.continuous)⟩ :=
      ContinuousMap.ext fun _ ↦ rfl
    have hfEq : (ContinuousMap.fst : C(G1 × G2, G1)).comp fg = f := ContinuousMap.ext fun _ ↦ rfl
    have hgEq : (ContinuousMap.snd : C(G1 × G2, G2)).comp fg = g := ContinuousMap.ext fun _ ↦ rfl
    rw [← hEq, ← hfEq, ← hgEq, totalChernClass_comp, totalChernClass_comp, totalChernClass_comp,
      ← map_mul, hUniv]
  obtain ⟨Fl1, _, _, π₁, _, hInj1, ⟨S1⟩⟩ := exists_flagBundle_splitting a
    (ContinuousMap.fst : C(G1 × G2, G1))
  obtain ⟨Fl2, _, _, π₂, _, hInj2, ⟨S2⟩⟩ := exists_flagBundle_splitting b
    ((ContinuousMap.snd : C(G1 × G2, G2)).comp π₁)
  let pFlag : C(Fl2, G1 × G2) := π₁.comp π₂
  have hInj : Function.Injective (TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag)) := by
    have h : TopCat.ofHom pFlag = TopCat.ofHom π₂ ≫ TopCat.ofHom π₁ := rfl
    rw [h, TopCat.evenSingularCohomologyRingMap_comp]
    exact hInj2.comp hInj1
  apply hInj
  rw [map_mul, ← totalChernClass_comp, ← totalChernClass_comp, ← totalChernClass_comp]
  let S1' : OrthogonalSplitting ((ContinuousMap.fst : C(G1 × G2, G1)).comp pFlag) :=
    S1.pullback π₂
  -- Embed each line of `S1'` in the first `N` coordinates and each line of `S2` in the last `M`.
  let embL : (Fin N → ℂ) →ₗ[ℂ] (Fin (N + M) → ℂ) :=
    ((LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin M) ℂ ℂ)).symm.toLinearMap.comp
      (LinearMap.inl ℂ _ _)
  let embR : (Fin M → ℂ) →ₗ[ℂ] (Fin (N + M) → ℂ) :=
    ((LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin M) ℂ ℂ)).symm.toLinearMap.comp
      (LinearMap.inr ℂ _ _)
  have hembL_inj : Function.Injective embL := by
    rw [LinearMap.coe_comp]; exact (LinearEquiv.injective _).comp LinearMap.inl_injective
  have hembR_inj : Function.Injective embR := by
    rw [LinearMap.coe_comp]; exact (LinearEquiv.injective _).comp LinearMap.inr_injective
  let mapL : C(finiteGrassmannian ℂ 1 N, finiteGrassmannian ℂ 1 (N + M)) :=
    ⟨finiteGrassmannian.map embL hembL_inj,
      finiteGrassmannian.continuous_map embL hembL_inj
        (LinearMap.continuous_of_finiteDimensional _)⟩
  let mapR : C(finiteGrassmannian ℂ 1 M, finiteGrassmannian ℂ 1 (N + M)) :=
    ⟨finiteGrassmannian.map embR hembR_inj,
      finiteGrassmannian.continuous_map embR hembR_inj
        (LinearMap.continuous_of_finiteDimensional _)⟩
  have hc1L (i : Fin a) :
      firstChernLine (mapL.comp (S1'.line i)) = firstChernLine (S1'.line i) :=
    (firstChernLine_eq_of_linearMap (S1'.line i) (mapL.comp (S1'.line i)) embL fun x v hv ↦
      ⟨by
        change embL v ∈ (finiteGrassmannian.map embL hembL_inj (S1'.line i x)).1
        rw [finiteGrassmannian.coe_map]; exact ⟨v, hv, rfl⟩,
       fun h0 ↦ hembL_inj (h0.trans (map_zero embL).symm)⟩).symm
  have hc1R (j : Fin b) :
      firstChernLine (mapR.comp (S2.line j)) = firstChernLine (S2.line j) :=
    (firstChernLine_eq_of_linearMap (S2.line j) (mapR.comp (S2.line j)) embR fun x v hv ↦
      ⟨by
        change embR v ∈ (finiteGrassmannian.map embR hembR_inj (S2.line j x)).1
        rw [finiteGrassmannian.coe_map]; exact ⟨v, hv, rfl⟩,
       fun h0 ↦ hembR_inj (h0.trans (map_zero embR).symm)⟩).symm
  have hembL_val (u : Fin N → ℂ) (k : Fin (N + M)) :
      embL u k = Fin.addCases u (fun _ ↦ 0) k := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [embL, LinearEquiv.funCongrLeft_symm, LinearEquiv.sumArrowLequivProdArrow]
    · simp [embL, LinearEquiv.funCongrLeft_symm, LinearEquiv.sumArrowLequivProdArrow]
  have hembR_val (v : Fin M → ℂ) (k : Fin (N + M)) :
      embR v k = Fin.addCases (fun _ ↦ 0) v k := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [embR, LinearEquiv.funCongrLeft_symm, LinearEquiv.sumArrowLequivProdArrow]
    · simp [embR, LinearEquiv.funCongrLeft_symm, LinearEquiv.sumArrowLequivProdArrow]
  let Ssum : OrthogonalSplitting (bs.comp pFlag) :=
    { line := Fin.append (fun i ↦ mapL.comp (S1'.line i)) (fun j ↦ mapR.comp (S2.line j))
      le := fun k x ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · intro z hz
          have hz' : WithLp.ofLp z ∈ (finiteGrassmannian.map embL hembL_inj (S1'.line i x)).1 := by
            simpa [Fin.append_left, mapL] using finiteGrassmannian.mem_toEuclidean.mp hz
          rw [finiteGrassmannian.coe_map, Submodule.mem_map] at hz'
          obtain ⟨u, hu, huz⟩ := hz'
          rw [finiteGrassmannian.mem_toEuclidean]
          change WithLp.ofLp z ∈ (blockSum (pFlag x).1 (pFlag x).2).1
          rw [mem_blockSum, ← huz]
          refine ⟨?_, ?_⟩
          · have h1 : (fun r ↦ embL u (Fin.castAdd M r)) = u := funext fun r ↦ by
              rw [hembL_val, Fin.addCases_left]
            rw [h1]
            exact finiteGrassmannian.mem_toEuclidean.mp
              (S1'.le i x (finiteGrassmannian.mem_toEuclidean.mpr hu))
          · have h2 : (fun r ↦ embL u (Fin.natAdd N r)) = 0 := funext fun r ↦ by
              rw [hembL_val, Fin.addCases_right]; rfl
            rw [h2]; exact Submodule.zero_mem _
        · intro z hz
          have hz' : WithLp.ofLp z ∈ (finiteGrassmannian.map embR hembR_inj (S2.line j x)).1 := by
            simpa [Fin.append_right, mapR] using finiteGrassmannian.mem_toEuclidean.mp hz
          rw [finiteGrassmannian.coe_map, Submodule.mem_map] at hz'
          obtain ⟨v, hv, hvz⟩ := hz'
          rw [finiteGrassmannian.mem_toEuclidean]
          change WithLp.ofLp z ∈ (blockSum (pFlag x).1 (pFlag x).2).1
          rw [mem_blockSum, ← hvz]
          refine ⟨?_, ?_⟩
          · have h1 : (fun r ↦ embR v (Fin.castAdd M r)) = 0 := funext fun r ↦ by
              rw [hembR_val, Fin.addCases_left]; rfl
            rw [h1]; exact Submodule.zero_mem _
          · have h2 : (fun r ↦ embR v (Fin.natAdd N r)) = v := funext fun r ↦ by
              rw [hembR_val, Fin.addCases_right]
            rw [h2]
            exact finiteGrassmannian.mem_toEuclidean.mp
              (S2.le j x (finiteGrassmannian.mem_toEuclidean.mpr hv))
      orth := fun {k₁ k₂} hne x z₁ hz₁ z₂ hz₂ ↦ by
        change inner ℂ z₂ z₁ = 0
        rw [PiLp.inner_apply, Fin.sum_univ_add]
        revert hne hz₁ hz₂
        refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) k₁ <;>
          refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) k₂ <;>
          intro hne hz₁ hz₂
        · simp only [Fin.append_left, finiteGrassmannian.mem_toEuclidean, ContinuousMap.comp_apply,
            mapL, ContinuousMap.coe_mk, finiteGrassmannian.coe_map, Submodule.mem_map] at hz₁ hz₂
          obtain ⟨u₁, hu₁, h1⟩ := hz₁; obtain ⟨u₂, hu₂, h2⟩ := hz₂
          have hhi : i₁ ≠ i₂ := fun h ↦ hne (congrArg (Fin.castAdd b) h)
          have hR0 : ∑ r : Fin M, inner ℂ (WithLp.ofLp z₂ (Fin.natAdd N r))
              (WithLp.ofLp z₁ (Fin.natAdd N r)) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              rw [← h1, ← h2, hembL_val, hembL_val, Fin.addCases_right, Fin.addCases_right,
                inner_zero_left]
          rw [hR0, add_zero]
          have hL : ∑ r : Fin N, inner ℂ (WithLp.ofLp z₂ (Fin.castAdd M r))
              (WithLp.ofLp z₁ (Fin.castAdd M r)) =
              inner ℂ (WithLp.toLp 2 u₂ : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 u₁) := by
            rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ by
              rw [← h1, ← h2, hembL_val, hembL_val, Fin.addCases_left, Fin.addCases_left]
          rw [hL]
          exact S1'.orth hhi x (finiteGrassmannian.mem_toEuclidean.mpr hu₁) _
            (finiteGrassmannian.mem_toEuclidean.mpr hu₂)
        · simp only [Fin.append_left, Fin.append_right, finiteGrassmannian.mem_toEuclidean,
            ContinuousMap.comp_apply, mapL, mapR, ContinuousMap.coe_mk, finiteGrassmannian.coe_map,
            Submodule.mem_map] at hz₁ hz₂
          obtain ⟨u₁, _, h1⟩ := hz₁; obtain ⟨v₂, _, h2⟩ := hz₂
          rw [Finset.sum_eq_zero (fun r _ ↦ by
              rw [← h2, hembR_val, Fin.addCases_left, inner_zero_left]),
            Finset.sum_eq_zero (fun r _ ↦ by
              rw [← h1, hembL_val, Fin.addCases_right, inner_zero_right]), add_zero]
        · simp only [Fin.append_left, Fin.append_right, finiteGrassmannian.mem_toEuclidean,
            ContinuousMap.comp_apply, mapL, mapR, ContinuousMap.coe_mk, finiteGrassmannian.coe_map,
            Submodule.mem_map] at hz₁ hz₂
          obtain ⟨v₁, _, h1⟩ := hz₁; obtain ⟨u₂, _, h2⟩ := hz₂
          rw [Finset.sum_eq_zero (fun r _ ↦ by
              rw [← h1, hembR_val, Fin.addCases_left, inner_zero_right]),
            Finset.sum_eq_zero (fun r _ ↦ by
              rw [← h2, hembL_val, Fin.addCases_right, inner_zero_left]), add_zero]
        · simp only [Fin.append_right, finiteGrassmannian.mem_toEuclidean, ContinuousMap.comp_apply,
            mapR, ContinuousMap.coe_mk, finiteGrassmannian.coe_map, Submodule.mem_map] at hz₁ hz₂
          obtain ⟨v₁, hv₁, h1⟩ := hz₁; obtain ⟨v₂, hv₂, h2⟩ := hz₂
          have hhj : j₁ ≠ j₂ := fun h ↦ hne (congrArg (Fin.natAdd a) h)
          have hL0 : ∑ r : Fin N, inner ℂ (WithLp.ofLp z₂ (Fin.castAdd M r))
              (WithLp.ofLp z₁ (Fin.castAdd M r)) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              rw [← h1, ← h2, hembR_val, hembR_val, Fin.addCases_left, Fin.addCases_left,
                inner_zero_left]
          rw [hL0, zero_add]
          have hR : ∑ r : Fin M, inner ℂ (WithLp.ofLp z₂ (Fin.natAdd N r))
              (WithLp.ofLp z₁ (Fin.natAdd N r)) =
              inner ℂ (WithLp.toLp 2 v₂ : EuclideanSpace ℂ (Fin M)) (WithLp.toLp 2 v₁) := by
            rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ by
              rw [← h1, ← h2, hembR_val, hembR_val, Fin.addCases_right, Fin.addCases_right]
          rw [hR]
          exact S2.orth hhj x (finiteGrassmannian.mem_toEuclidean.mpr hv₁) _
            (finiteGrassmannian.mem_toEuclidean.mpr hv₂) }
  have hSnd : (ContinuousMap.snd : C(G1 × G2, G2)).comp pFlag =
      ((ContinuousMap.snd : C(G1 × G2, G2)).comp π₁).comp π₂ := rfl
  rw [totalChernClass_of_orthogonalSplitting Ssum, totalChernClass_of_orthogonalSplitting S1',
    hSnd, totalChernClass_of_orthogonalSplitting S2, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ by simp [Ssum, hc1L]
  · refine Finset.prod_congr rfl fun j _ ↦ by simp [Ssum, hc1R]

/-- **Orthogonal Complement Formula**:
`totalChernClass f * totalChernClass (orthoComplement ∘ f) = 1` (`\label{thm:sct-ccc-whitney}`). -/
theorem totalChernClass_mul_orthoComplement {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) :
    totalChernClass f *
      totalChernClass ⟨fun x ↦ orthoComplement (f x),
        (continuous_orthoComplement r N).comp f.continuous⟩ = 1 := by
  let G := finiteGrassmannian ℂ r N
  let oc : C(G, finiteGrassmannian ℂ (N - r) N) :=
    ⟨orthoComplement, continuous_orthoComplement r N⟩
  suffices hUniv : totalChernClass (ContinuousMap.id G) * totalChernClass oc = 1 by
    have hf1 : (ContinuousMap.id G).comp f = f := rfl
    have hf2 : oc.comp f = ⟨fun x ↦ orthoComplement (f x),
        (continuous_orthoComplement r N).comp f.continuous⟩ := ContinuousMap.ext fun _ ↦ rfl
    rw [← hf2]
    nth_rw 1 [← hf1]
    rw [totalChernClass_comp, totalChernClass_comp, ← map_mul, hUniv, map_one]
  rcases le_or_gt r N with hrN | hNr
  · let fSum : C(G, finiteGrassmannian ℂ (r + (N - r)) (N + N)) :=
      ⟨fun V ↦ blockSum V (orthoComplement V),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (continuous_id.prodMk (continuous_orthoComplement r N))⟩
    let Vtop : finiteGrassmannian ℂ (r + (N - r)) N :=
      ⟨⊤, by rw [finrank_top, finrank_fin_fun]; omega⟩
    let fTriv : C(G, finiteGrassmannian ℂ (r + (N - r)) N) := ContinuousMap.const G Vtop
    have hBS := totalChernClass_blockSum (ContinuousMap.id G) oc
    have hfSumEq : (⟨fun x ↦ blockSum ((ContinuousMap.id G) x) (oc x),
        (continuous_blockSum (𝕜 := ℂ)).comp
          ((ContinuousMap.id G).continuous.prodMk oc.continuous)⟩ :
        C(G, finiteGrassmannian ℂ (r + (N - r)) (N + N))) = fSum :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [hfSumEq] at hBS
    rw [← hBS]
    have hEq : totalChernClass fSum = totalChernClass fTriv := by
      ext k; rw [totalChernClass_apply, totalChernClass_apply]
      refine chernClass_eq_of_fiberwise fSum fTriv (fun V ↦ ?_) ?_ k
      · let addMap : Tautological ℂ (r + (N - r)) (N + N) (fSum V) →ₗ[ℂ]
            Tautological ℂ (r + (N - r)) N (fTriv V) :=
          { toFun := fun v ↦ ⟨WithLp.toLp 2 (fun i ↦ WithLp.ofLp v.1 (Fin.castAdd N i) +
              WithLp.ofLp v.1 (Fin.natAdd N i)), by
              rw [Submodule.range_starProjection, finiteGrassmannian.mem_toEuclidean]; trivial⟩
            map_add' := fun u w ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun i ↦ by
              simp only [Submodule.coe_add, PiLp.add_apply]; ring
            map_smul' := fun c u ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun i ↦ by
              simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        have hInj : Function.Injective addMap := fun u w huw ↦ by
          have hmem := (mem_blockSum V (orthoComplement V) (WithLp.ofLp (u.1 - w.1))).mp
            (finiteGrassmannian.mem_toEuclidean.mp
              ((SetLike.ext_iff.mp (Submodule.range_starProjection (fSum V).toEuclidean) _).mp
                (Submodule.sub_mem _ u.2 w.2)))
          have hsum0 : (WithLp.toLp 2 fun i ↦ WithLp.ofLp (u.1 - w.1) (Fin.castAdd N i)) +
              (WithLp.toLp 2 fun j ↦ WithLp.ofLp (u.1 - w.1) (Fin.natAdd N j)) =
              (0 : EuclideanSpace ℂ (Fin N)) := by
            ext i
            have hi := congrFun (congrArg (fun z : Tautological ℂ _ N _ ↦ WithLp.ofLp z.1) huw) i
            simp only [addMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp] at hi
            change WithLp.ofLp (u.1 - w.1) (Fin.castAdd N i) +
              WithLp.ofLp (u.1 - w.1) (Fin.natAdd N i) = 0
            simp only [PiLp.sub_apply]
            linear_combination hi
          have horth : (WithLp.toLp 2 fun j ↦ WithLp.ofLp (u.1 - w.1) (Fin.natAdd N j)) ∈
              V.toEuclideanᗮ :=
            (toEuclidean_orthoComplement V) ▸ (finiteGrassmannian.mem_toEuclidean.mpr hmem.2)
          have h1 := eq_neg_of_add_eq_zero_left hsum0
          have hv1 : (WithLp.toLp 2 fun i ↦ WithLp.ofLp (u.1 - w.1) (Fin.castAdd N i)) ∈
              V.toEuclidean ⊓ V.toEuclideanᗮ :=
            ⟨finiteGrassmannian.mem_toEuclidean.mpr hmem.1, h1.symm ▸ Submodule.neg_mem _ horth⟩
          rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hv1
          have hv2 : (WithLp.toLp 2 fun j ↦ WithLp.ofLp (u.1 - w.1) (Fin.natAdd N j)) = 0 := by
            rw [hv1, zero_add] at hsum0; exact hsum0
          refine Subtype.ext <| sub_eq_zero.mp <| WithLp.ofLp_injective 2 <| funext fun idx ↦ ?_
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
          · exact congrArg (fun z : EuclideanSpace ℂ (Fin N) ↦ WithLp.ofLp z i) hv1
          · exact congrArg (fun z : EuclideanSpace ℂ (Fin N) ↦ WithLp.ofLp z j) hv2
        have hFr : finrank ℂ (Tautological ℂ (r + (N - r)) (N + N) (fSum V)) =
            finrank ℂ (Tautological ℂ (r + (N - r)) N (fTriv V)) := by
          rw [(tautologicalEquiv ℂ _ _ _).finrank_eq, (fSum V).2,
            (tautologicalEquiv ℂ _ _ _).finrank_eq, (fTriv V).2]
        exact (LinearEquiv.ofBijective addMap
          ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFr).1 hInj⟩)
            |>.toContinuousLinearEquiv
      · rw [(inducing_pullbackTotalSpaceEmbedding (B := _) (F := Fin (r + (N - r)) → ℂ)
          (E := Tautological ℂ (r + (N - r)) N) _).continuous_iff, continuous_prodMk]
        refine ⟨FiberBundle.continuous_proj _ _, ?_⟩
        rw [(isEmbedding_totalSpace_range (𝕜 := ℂ) _ _).continuous_iff]
        have hE := (isEmbedding_totalSpace_range (𝕜 := ℂ) (Fin (r + (N - r)) → ℂ)
          (fun V : finiteGrassmannian ℂ (r + (N - r)) (N + N) ↦
            V.toEuclidean.starProjection)).continuous.comp
          (Pullback.continuous_lift _ (Tautological ℂ (r + (N - r)) (N + N)) (⇑fSum))
        refine (fTriv.continuous.comp (FiberBundle.continuous_proj _ _)).prodMk ?_
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        exact ((continuous_apply (Fin.castAdd N i)).comp ((PiLp.continuous_ofLp 2 _).comp
          (continuous_snd.comp hE))).add
          ((continuous_apply (Fin.natAdd N i)).comp ((PiLp.continuous_ofLp 2 _).comp
            (continuous_snd.comp hE)))
    exact hEq.trans (totalChernClass_const Vtop)
  · have : IsEmpty (finiteGrassmannian ℂ r N) := ⟨fun V ↦ by
      have h := V.2; have hle := Submodule.finrank_le V.1
      rw [finrank_fin_fun] at hle; omega⟩
    exact (TopCat.subsingleton_evenSingularCohomologyRing_of_isEmpty
      (X := TopCat.of (finiteGrassmannian ℂ r N)) ℤ).elim _ _

/-- **Stabilization Invariance of `totalChernClass` under `buStep n`**:
`totalChernClass (buStep n) = totalChernClass id` on `buStage n` (`\label{thm:sct-ccc-buStep}`). -/
theorem totalChernClass_buStep (n : ℕ) :
    totalChernClass ⟨buStep n, (isClosedEmbedding_ambientStabilization (𝕜 := ℂ)).continuous.comp
        (isClosedEmbedding_rankStabilization (𝕜 := ℂ)).continuous⟩ =
      totalChernClass (ContinuousMap.id (buStage n)) := by
  let stepC : C(buStage n, buStage (n + 1)) :=
    ⟨buStep n, (isClosedEmbedding_ambientStabilization (𝕜 := ℂ)).continuous.comp
      (isClosedEmbedding_rankStabilization (𝕜 := ℂ)).continuous⟩
  let V1 : finiteGrassmannian ℂ 1 1 := ⟨⊤, by simp⟩
  let sumC : C(buStage n, finiteGrassmannian ℂ (n + 1) (2 * n + 1)) :=
    ⟨fun V ↦ blockSum V V1, (continuous_blockSum (𝕜 := ℂ)).comp
      (continuous_id.prodMk continuous_const)⟩
  have hSum : totalChernClass sumC = totalChernClass (ContinuousMap.id (buStage n)) := by
    have hBS := totalChernClass_blockSum (ContinuousMap.id (buStage n)) (ContinuousMap.const _ V1)
    have hEq : (⟨fun x ↦ blockSum ((ContinuousMap.id (buStage n)) x)
          ((ContinuousMap.const _ V1) x),
        (continuous_blockSum (𝕜 := ℂ)).comp
          ((ContinuousMap.id (buStage n)).continuous.prodMk
            (ContinuousMap.const _ V1).continuous)⟩ :
        C(buStage n, finiteGrassmannian ℂ (n + 1) (2 * n + 1))) = sumC :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [hEq, totalChernClass_const V1, mul_one] at hBS
    exact hBS
  rw [← hSum]
  ext k; rw [totalChernClass_apply, totalChernClass_apply]
  refine chernClass_eq_of_fiberwise stepC sumC (fun V ↦ ?_) ?_ k
  · -- Map `v ∈ buStep n V ⊆ ℂ^{2n+2}` to `(v₁, …, v_{2n}, v₀) ∈ blockSum V ℂ¹ ⊆ ℂ^{2n+1}`.
    let L : Tautological ℂ (n + 1) (2 * (n + 1)) (buStep n V) →ₗ[ℂ]
        Tautological ℂ (n + 1) (2 * n + 1) (blockSum V V1) :=
      { toFun := fun v ↦ ⟨WithLp.toLp 2 (Fin.addCases
            (fun i : Fin (2 * n) ↦ WithLp.ofLp v.1 (Fin.castSucc i).succ)
            (fun _ : Fin 1 ↦ WithLp.ofLp v.1 0)), by
          rw [Submodule.range_starProjection, finiteGrassmannian.mem_toEuclidean,
            WithLp.ofLp_toLp, mem_blockSum]
          have hv := (mem_ambientStabilization _ _).mp (finiteGrassmannian.mem_toEuclidean.mp
            ((SetLike.ext_iff.mp (Submodule.range_starProjection (buStep n V).toEuclidean) _).mp
              v.2))
          have hv1 := (mem_rankStabilization _ _).mp hv.1
          refine ⟨?_, trivial⟩
          convert hv1 using 1
          ext i; simp [Fin.tail, Fin.init]⟩
        map_add' := fun u w ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun idx ↦ by
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp
        map_smul' := fun c u ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun idx ↦ by
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp }
    have hInj : Function.Injective L := fun u w huw ↦ by
      have hu := (mem_ambientStabilization _ _).mp (finiteGrassmannian.mem_toEuclidean.mp
        ((SetLike.ext_iff.mp (Submodule.range_starProjection (buStep n V).toEuclidean) _).mp u.2))
      have hw := (mem_ambientStabilization _ _).mp (finiteGrassmannian.mem_toEuclidean.mp
        ((SetLike.ext_iff.mp (Submodule.range_starProjection (buStep n V).toEuclidean) _).mp w.2))
      refine Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun idx ↦ ?_
      refine Fin.cases ?_ (fun idx' ↦ ?_) idx
      · have h0 := congrFun (congrArg (fun z : Tautological ℂ _ _ _ ↦ WithLp.ofLp z.1) huw)
          (Fin.natAdd (2 * n) 0)
        simpa [L] using h0
      · refine Fin.lastCases ?_ (fun i ↦ ?_) idx'
        · exact hu.2.trans hw.2.symm
        · have hi := congrFun (congrArg (fun z : Tautological ℂ _ _ _ ↦ WithLp.ofLp z.1) huw)
            (Fin.castAdd 1 i)
          simpa [L] using hi
    have hFr : finrank ℂ (Tautological ℂ (n + 1) (2 * (n + 1)) (buStep n V)) =
        finrank ℂ (Tautological ℂ (n + 1) (2 * n + 1) (blockSum V V1)) := by
      rw [(tautologicalEquiv ℂ _ _ _).finrank_eq, (buStep n V).2,
        (tautologicalEquiv ℂ _ _ _).finrank_eq, (blockSum V V1).2]
    exact (LinearEquiv.ofBijective L
      ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFr).1 hInj⟩)
        |>.toContinuousLinearEquiv
  · rw [(inducing_pullbackTotalSpaceEmbedding (B := _) (F := Fin (n + 1) → ℂ)
      (E := Tautological ℂ (n + 1) (2 * n + 1)) _).continuous_iff, continuous_prodMk]
    refine ⟨FiberBundle.continuous_proj _ _, ?_⟩
    let pGr1 : finiteGrassmannian ℂ (n + 1) (2 * (n + 1)) →
        EuclideanSpace ℂ (Fin (2 * (n + 1))) →L[ℂ] EuclideanSpace ℂ (Fin (2 * (n + 1))) :=
      fun V ↦ V.toEuclidean.starProjection
    let pGr2 : finiteGrassmannian ℂ (n + 1) (2 * n + 1) →
        EuclideanSpace ℂ (Fin (2 * n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * n + 1)) :=
      fun V ↦ V.toEuclidean.starProjection
    rw [(isEmbedding_totalSpace_range (Fin (n + 1) → ℂ) pGr2).continuous_iff]
    have hE := (isEmbedding_totalSpace_range (Fin (n + 1) → ℂ) pGr1).continuous.comp
      (Pullback.continuous_lift _ (Tautological ℂ (n + 1) (2 * (n + 1))) (⇑stepC))
    refine (sumC.continuous.comp (FiberBundle.continuous_proj _ _)).prodMk ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
    refine Fin.addCases (fun i ↦ ?_) (fun _ ↦ ?_) idx
    · simp only [Fin.addCases_left]
      exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hE))
    · simp only [Fin.addCases_right]
      exact (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hE))

/-- **Tensor Product Splitting-Root Formula**: if `f` and `g` admit `OrthogonalSplitting`s `S₁, S₂`
over a compact base `B`, then
`totalChernClass (tensorGrassmann f g) = ∏ p : Fin a × Fin b, (1 + c₁(L_p.1) + c₁(M_p.2))`
(`\label{thm:sct-ccc-tensor-ext}`). -/
theorem totalChernClass_tensorGrassmann_of_splitting {B : Type} [TopologicalSpace B]
    [CompactSpace B] {a b N M : ℕ}
    {f : C(B, finiteGrassmannian ℂ a N)} {g : C(B, finiteGrassmannian ℂ b M)}
    (S₁ : OrthogonalSplitting f) (S₂ : OrthogonalSplitting g) :
    totalChernClass ⟨fun x ↦ tensorGrassmann (f x) (g x),
        (continuous_tensorGrassmann a b N M).comp (f.continuous.prodMk g.continuous)⟩ =
      ∏ p : Fin a × Fin b,
        (1 + evenHomog 1 (firstChernLine (S₁.line p.1)) +
          evenHomog 1 (firstChernLine (S₂.line p.2))) := by
  let fg : C(B, finiteGrassmannian ℂ (a * b) (N * M)) :=
    ⟨fun x ↦ tensorGrassmann (f x) (g x),
      (continuous_tensorGrassmann a b N M).comp (f.continuous.prodMk g.continuous)⟩
  let lineP (p : Fin (a * b)) : C(B, finiteGrassmannian ℂ 1 (N * M)) :=
    ⟨fun x ↦ tensorGrassmann (S₁.line (finProdFinEquiv.symm p).1 x)
        (S₂.line (finProdFinEquiv.symm p).2 x),
      (continuous_tensorGrassmann 1 1 N M).comp
        ((S₁.line _).continuous.prodMk (S₂.line _).continuous)⟩
  let S : OrthogonalSplitting fg :=
    { line := lineP
      le := fun p x z hz ↦ by
        obtain ⟨f₁, hf₁⟩ :=
          frameSpan_toFullRankFrame_surjective (S₁.line (finProdFinEquiv.symm p).1 x)
        obtain ⟨g₂, hg₂⟩ :=
          frameSpan_toFullRankFrame_surjective (S₂.line (finProdFinEquiv.symm p).2 x)
        have hz' : WithLp.ofLp z ∈ (tensorGrassmann (frameSpan f₁.toFullRankFrame)
            (frameSpan g₂.toFullRankFrame)).1 := by simpa [lineP, hf₁, hg₂] using hz
        rw [tensorGrassmann_frameSpan, coe_frameSpan, coe_toFullRankFrame,
          Submodule.mem_span_range_iff_exists_fun] at hz'
        obtain ⟨c, hc⟩ := hz'
        rw [finiteGrassmannian.mem_toEuclidean]
        change WithLp.ofLp z ∈ (tensorGrassmann (f x) (g x)).1
        rw [← hc]
        refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
        rw [kronFrame_apply]
        dsimp only at hf₁ hg₂
        have hv1 : f₁.1 (finProdFinEquiv.symm q).1 ∈ (S₁.line (finProdFinEquiv.symm p).1 x).1 := by
          rw [← hf₁, coe_frameSpan, coe_toFullRankFrame]; exact Submodule.subset_span ⟨_, rfl⟩
        have hv2 : g₂.1 (finProdFinEquiv.symm q).2 ∈ (S₂.line (finProdFinEquiv.symm p).2 x).1 := by
          rw [← hg₂, coe_frameSpan, coe_toFullRankFrame]; exact Submodule.subset_span ⟨_, rfl⟩
        exact kronVec_mem_tensorGrassmann (f x) (g x)
          (finiteGrassmannian.mem_toEuclidean.mp
            (S₁.le _ x (finiteGrassmannian.mem_toEuclidean.mpr hv1)))
          (finiteGrassmannian.mem_toEuclidean.mp
            (S₂.le _ x (finiteGrassmannian.mem_toEuclidean.mpr hv2)))
      orth := fun {p₁ p₂} hne x z₁ hz₁ z₂ hz₂ ↦ by
        obtain ⟨f₁, hf₁⟩ :=
          frameSpan_toFullRankFrame_surjective (S₁.line (finProdFinEquiv.symm p₁).1 x)
        obtain ⟨g₁, hg₁⟩ :=
          frameSpan_toFullRankFrame_surjective (S₂.line (finProdFinEquiv.symm p₁).2 x)
        obtain ⟨f₂, hf₂⟩ :=
          frameSpan_toFullRankFrame_surjective (S₁.line (finProdFinEquiv.symm p₂).1 x)
        obtain ⟨g₂, hg₂⟩ :=
          frameSpan_toFullRankFrame_surjective (S₂.line (finProdFinEquiv.symm p₂).2 x)
        dsimp only at hf₁ hg₁ hf₂ hg₂
        have h1 : WithLp.ofLp z₁ ∈ (frameSpan (kronFrame f₁ g₁).toFullRankFrame).1 := by
          rw [← tensorGrassmann_frameSpan, hf₁, hg₁]
          exact finiteGrassmannian.mem_toEuclidean.mp hz₁
        have h2 : WithLp.ofLp z₂ ∈ (frameSpan (kronFrame f₂ g₂).toFullRankFrame).1 := by
          rw [← tensorGrassmann_frameSpan, hf₂, hg₂]
          exact finiteGrassmannian.mem_toEuclidean.mp hz₂
        rw [coe_frameSpan, coe_toFullRankFrame, Submodule.mem_span_range_iff_exists_fun] at h1 h2
        obtain ⟨c₁, hc₁⟩ := h1; obtain ⟨c₂, hc₂⟩ := h2
        change inner ℂ z₂ z₁ = 0
        rw [PiLp.inner_apply, ← hc₁, ← hc₂, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply]
        have h0eq : ∀ (c : Fin (1 * 1) → ℂ) (f : finiteOrthonormalFrame ℂ 1 N)
            (g : finiteOrthonormalFrame ℂ 1 M) (i : Fin N) (j : Fin M),
            ∑ k : Fin (1 * 1), c k * (kronFrame f g).1 k (finProdFinEquiv (i, j)) =
              c 0 * (f.1 0 i * g.1 0 j) := fun c f g i j ↦ by
          let _ : Unique (Fin (1 * 1)) := inferInstanceAs (Unique (Fin 1))
          rw [Finset.univ_unique, Finset.sum_singleton, kronFrame_apply, kronVec_apply,
            Equiv.symm_apply_apply]
          simp [Subsingleton.elim _ (0 : Fin 1)]
        simp only [h0eq, map_mul]
        have hfact : ∑ i : Fin N, ∑ j : Fin M,
            c₁ 0 * (f₁.1 0 i * g₁.1 0 j) *
              ((starRingEnd ℂ) (c₂ 0) * ((starRingEnd ℂ) (f₂.1 0 i) * (starRingEnd ℂ) (g₂.1 0 j))) =
            c₁ 0 * (starRingEnd ℂ) (c₂ 0) *
              (inner ℂ (WithLp.toLp 2 (f₂.1 0) : EuclideanSpace ℂ (Fin N))
                (WithLp.toLp 2 (f₁.1 0))) *
              (inner ℂ (WithLp.toLp 2 (g₂.1 0) : EuclideanSpace ℂ (Fin M))
                (WithLp.toLp 2 (g₁.1 0))) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfact]
        have hne' : (finProdFinEquiv.symm p₁).1 ≠ (finProdFinEquiv.symm p₂).1 ∨
            (finProdFinEquiv.symm p₁).2 ≠ (finProdFinEquiv.symm p₂).2 := by
          by_contra h; push Not at h
          exact hne (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2))
        rcases hne' with hne1 | hne2
        · have hf1m : f₁.1 0 ∈ (S₁.line (finProdFinEquiv.symm p₁).1 x).1 := by
            rw [← hf₁, coe_frameSpan, coe_toFullRankFrame]; exact Submodule.subset_span ⟨0, rfl⟩
          have hf2m : f₂.1 0 ∈ (S₁.line (finProdFinEquiv.symm p₂).1 x).1 := by
            rw [← hf₂, coe_frameSpan, coe_toFullRankFrame]; exact Submodule.subset_span ⟨0, rfl⟩
          have h0 := S₁.orth hne1 x (finiteGrassmannian.mem_toEuclidean.mpr hf1m)
            _ (finiteGrassmannian.mem_toEuclidean.mpr hf2m)
          change inner ℂ (WithLp.toLp 2 (f₂.1 0) : EuclideanSpace ℂ (Fin N))
            (WithLp.toLp 2 (f₁.1 0)) = 0 at h0
          rw [h0, mul_zero, zero_mul]
        · have hg1m : g₁.1 0 ∈ (S₂.line (finProdFinEquiv.symm p₁).2 x).1 := by
            rw [← hg₁, coe_frameSpan, coe_toFullRankFrame]; exact Submodule.subset_span ⟨0, rfl⟩
          have hg2m : g₂.1 0 ∈ (S₂.line (finProdFinEquiv.symm p₂).2 x).1 := by
            rw [← hg₂, coe_frameSpan, coe_toFullRankFrame]; exact Submodule.subset_span ⟨0, rfl⟩
          have h0 := S₂.orth hne2 x (finiteGrassmannian.mem_toEuclidean.mpr hg1m)
            _ (finiteGrassmannian.mem_toEuclidean.mpr hg2m)
          change inner ℂ (WithLp.toLp 2 (g₂.1 0) : EuclideanSpace ℂ (Fin M))
            (WithLp.toLp 2 (g₁.1 0)) = 0 at h0
          rw [h0, mul_zero] }
  rw [totalChernClass_of_orthogonalSplitting S, ← Equiv.prod_comp finProdFinEquiv]
  refine Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  have h1 : firstChernLine (lineP (finProdFinEquiv (i, j))) =
      firstChernLine (S₁.line i) + firstChernLine (S₂.line j) := by
    have hEq : lineP (finProdFinEquiv (i, j)) =
        ⟨fun x ↦ tensorGrassmann (S₁.line i x) (S₂.line j x),
          (continuous_tensorGrassmann 1 1 N M).comp
            ((S₁.line i).continuous.prodMk (S₂.line j).continuous)⟩ :=
      ContinuousMap.ext fun x ↦ by simp only [lineP, ContinuousMap.coe_mk, Equiv.symm_apply_apply]
    rw [hEq, firstChernLine_tensor]
  rw [h1, evenHomog_add, ← add_assoc]

/-- Recursive ambient dimension `N^m` matching iterated `tensorGrassmann`. -/
private def powAmb (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => N * powAmb N m

/-- Recursive coordinate bijection `(Fin m → Fin N) ≃ Fin (powAmb N m)`. -/
private def powAmbEquiv (N : ℕ) : ∀ m : ℕ, (Fin m → Fin N) ≃ Fin (powAmb N m)
  | 0 => Equiv.ofUnique (Fin 0 → Fin N) (Fin 1)
  | m + 1 =>
    { toFun := fun f ↦ finProdFinEquiv (f 0, powAmbEquiv N m (fun a ↦ f a.succ))
      invFun := fun k ↦ Fin.cons (finProdFinEquiv.symm k).1
        ((powAmbEquiv N m).symm (finProdFinEquiv.symm k).2)
      left_inv := fun f ↦ funext fun i ↦ Fin.cases (by simp) (fun a ↦ by simp) i
      right_inv := fun k ↦ by
        let k' : Fin (N * powAmb N m) := k
        change finProdFinEquiv
          ((finProdFinEquiv.symm k').1,
            (powAmbEquiv N m) ((powAmbEquiv N m).symm (finProdFinEquiv.symm k').2)) = k'
        rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply] }

/-- Iterated Kronecker vector `v_0 ⊗ … ⊗ v_{m-1} ∈ ℂ^{powAmb N m}`. -/
private def iterKronVec {N : ℕ} : ∀ {m : ℕ}, (Fin m → (Fin N → ℂ)) → (Fin (powAmb N m) → ℂ)
  | 0, _ => fun _ ↦ 1
  | _ + 1, v => kronVec (v 0) (iterKronVec (fun a ↦ v a.succ))

private lemma iterKronVec_powAmbEquiv {N : ℕ} :
    ∀ {m : ℕ} (v : Fin m → (Fin N → ℂ)) (f : Fin m → Fin N),
      iterKronVec v (powAmbEquiv N m f) = ∏ a : Fin m, v a (f a)
  | 0, _, _ => by simp [iterKronVec]
  | m + 1, v, f => by
    change kronVec (v 0) (iterKronVec (fun a ↦ v a.succ))
        (finProdFinEquiv (f 0, powAmbEquiv N m (fun a ↦ f a.succ))) = _
    rw [kronVec_apply, Equiv.symm_apply_apply, Fin.prod_univ_succ, iterKronVec_powAmbEquiv]

/-- Iterated tensor product of `m` line bundles into `Gr₁(ℂ^{powAmb N m})`. -/
private def tenProdLine {B : Type} [TopologicalSpace B] {N : ℕ} :
    ∀ (m : ℕ), (Fin m → C(B, finiteGrassmannian ℂ 1 N)) →
      C(B, finiteGrassmannian ℂ 1 (powAmb N m))
  | 0, _ => ContinuousMap.const B ⟨⊤, by
      change finrank ℂ (⊤ : Submodule ℂ (Fin 1 → ℂ)) = 1; rw [finrank_top, finrank_fin_fun]⟩
  | m + 1, L =>
    ⟨fun x ↦ tensorGrassmann (L 0 x) (tenProdLine m (fun a ↦ L a.succ) x),
      (continuous_tensorGrassmann 1 1 N (powAmb N m)).comp
        ((L 0).continuous.prodMk (tenProdLine m (fun a ↦ L a.succ)).continuous)⟩

private lemma iterKronVec_mem_tenProdLine {B : Type} [TopologicalSpace B] {N : ℕ} :
    ∀ {m : ℕ} (L : Fin m → C(B, finiteGrassmannian ℂ 1 N)) (x : B)
      (v : Fin m → (Fin N → ℂ)) (_ : ∀ a, v a ∈ (L a x).1),
      iterKronVec v ∈ (tenProdLine m L x).1
  | 0, _, _, _, _ => trivial
  | m + 1, L, x, v, hv =>
    kronVec_mem_tensorGrassmann (L 0 x) (tenProdLine m (fun a ↦ L a.succ) x) (hv 0)
      (iterKronVec_mem_tenProdLine (fun a ↦ L a.succ) x (fun a ↦ v a.succ) (fun a ↦ hv a.succ))

private lemma firstChernLine_tenProdLine {B : Type} [TopologicalSpace B] {N : ℕ} :
    ∀ (m : ℕ) (L : Fin m → C(B, finiteGrassmannian ℂ 1 N)),
      firstChernLine (tenProdLine m L) = ∑ a : Fin m, firstChernLine (L a)
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, ← chernClass_one_eq_firstChernLine]
    let c0 : finiteGrassmannian ℂ 1 (powAmb N 0) :=
      ⟨⊤, by change finrank ℂ (⊤ : Submodule ℂ (Fin 1 → ℂ)) = 1; rw [finrank_top, finrank_fin_fun]⟩
    have h := congrArg (fun w : (TopCat.of B).EvenSingularCohomologyRing ℤ ↦ w 1)
      (totalChernClass_const (B := B) c0)
    change chernClass (ContinuousMap.const B c0) 1 = 0
    rw [← totalChernClass_apply]
    refine h.trans ?_
    rw [TopCat.evenSingularCohomologyRing_one]
    exact DirectSum.of_eq_of_ne 0 1 _ (by decide : (1 : ℕ) ≠ 0)
  | m + 1, L => by
    rw [Fin.sum_univ_succ, ← firstChernLine_tenProdLine m (fun a ↦ L a.succ)]
    exact firstChernLine_tensor (L 0) (tenProdLine m (fun a ↦ L a.succ))

/-- Constant antisymmetrization linear map `ℂ^{powAmb N m} →ₗ[ℂ] ℂ^{C(N, m)}`. -/
private def altPluckerMap (N m : ℕ) : (Fin (powAmb N m) → ℂ) →ₗ[ℂ] (Fin (N.choose m) → ℂ) where
  toFun w J := ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℂ) *
    w (powAmbEquiv N m fun a ↦ ((kSubsetEquiv m N).symm J).1.orderEmbOfFin
      ((kSubsetEquiv m N).symm J).2 (τ a))
  map_add' w₁ w₂ := funext fun J ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c w := funext fun J ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ by ring

private lemma altPluckerMap_iterKronVec {N m : ℕ} (v : Fin m → (Fin N → ℂ)) (J : Fin (N.choose m)) :
    altPluckerMap N m (iterKronVec v) J =
      (Matrix.of fun a b : Fin m ↦ v a (((kSubsetEquiv m N).symm J).1.orderEmbOfFin
        ((kSubsetEquiv m N).symm J).2 b)).det := by
  simp only [altPluckerMap, LinearMap.coe_mk, AddHom.coe_mk, iterKronVec_powAmbEquiv,
    Matrix.det_apply]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  rw [← Equiv.prod_comp τ]
  refine Finset.prod_congr rfl fun i _ ↦ by simp

/-- **Exterior Power Splitting-Root Formula**: if `f : C(B, Gr_r(ℂ^N))` admits an
`OrthogonalSplitting S` over a compact base `B`, then for every `k : ℕ`,
`totalChernClass (extPowerGrassmann k ∘ f) = ∏ s : {s : Finset (Fin r) // s.card = k},
  (1 + ∑ i ∈ s.1, evenHomog 1 (firstChernLine (S.line i)))`
(`\label{thm:sct-ccc-tensor-ext}`). -/
theorem totalChernClass_extPowerGrassmann_of_splitting {B : Type} [TopologicalSpace B]
    [CompactSpace B] {r N : ℕ} (k : ℕ)
    {f : C(B, finiteGrassmannian ℂ r N)} (S : OrthogonalSplitting f) :
    totalChernClass ⟨fun x ↦ extPowerGrassmann k (f x),
        (continuous_extPowerGrassmann k r N).comp f.continuous⟩ =
      ∏ s : {s : Finset (Fin r) // s.card = k},
        (1 + ∑ i ∈ s.1, evenHomog 1 (firstChernLine (S.line i))) := by
  -- For each `k`-subset `s` of `Fin r`, the `k`-fold exterior wedge `⋀_{i ∈ s} L_i` sits inside
  -- `extPowerGrassmann k f` as a continuous line bundle isomorphic to `⨂_{i ∈ s} L_i`.
  let extF : C(B, finiteGrassmannian ℂ (r.choose k) (N.choose k)) :=
    ⟨fun x ↦ extPowerGrassmann k (f x), (continuous_extPowerGrassmann k r N).comp f.continuous⟩
  -- For any `s : Finset (Fin r)` of size `k`, construct the `k`-plane `span {L_i | i ∈ s}`
  -- continuously, and apply `extPowerGrassmann k` to get a line `Gr₁(ℂ^{C(N,k)})`!
  let subK (s : {s : Finset (Fin r) // s.card = k}) (x : B) : finiteGrassmannian ℂ k N :=
    ⟨(⨆ a : Fin k, (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean).map
        (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap, by
      rw [LinearEquiv.finrank_map_eq]
      have hfinS : ∀ t : Finset (Fin k),
          finrank ℂ ↥(⨆ a ∈ t, (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean) = t.card := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha]
          have hinf : (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean ⊓
              (⨆ b ∈ t, (S.line (s.1.orderEmbOfFin s.2 b) x).toEuclidean) = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro v ⟨hv1, hv2⟩
            have hle : (⨆ b ∈ t, (S.line (s.1.orderEmbOfFin s.2 b) x).toEuclidean) ≤
                (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclideanᗮ :=
              iSup₂_le fun b hb ↦ S.orth (fun h ↦ ha (by
                rwa [← (s.1.orderEmbOfFin s.2).injective h])) x
            have hv : v ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
              (Submodule.inf_orthogonal_eq_bot (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean) ▸
                ⟨hv1, hle hv2⟩
            exact hv
          have hdim := Submodule.finrank_sup_add_finrank_inf_eq
            (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean
            (⨆ b ∈ t, (S.line (s.1.orderEmbOfFin s.2 b) x).toEuclidean)
          rw [hinf, finrank_bot, add_zero, finrank_toEuclidean, ih] at hdim
          omega
      have hEq : (⨆ a : Fin k, (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean) =
          ⨆ a ∈ (Finset.univ : Finset (Fin k)),
            (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean := by simp
      rw [hEq, hfinS, Finset.card_univ, Fintype.card_fin]⟩
  have hsubK_cont (s : {s : Finset (Fin r) // s.card = k}) : Continuous (subK s) := by
    refine (isClosedEmbedding_starProjection_toEuclidean k N).continuous_iff.mpr ?_
    let term (a : Fin k) (x : B) :
        EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
      (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean.starProjection
    have hterm (a : Fin k) : Continuous (term a) :=
      (finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
        (S.line (s.1.orderEmbOfFin s.2 a)).continuous
    have hStep : ∀ t : Finset (Fin k), Continuous (fun x : B ↦ ∑ a ∈ t, term a x) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | @insert a t ha ih =>
        simp only [Finset.sum_insert ha]; exact (hterm a).add ih
    refine (hStep Finset.univ).congr fun x ↦ ?_
    have hEuc : (subK s x).toEuclidean =
        ⨆ a : Fin k, (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean := by
      ext v; simp only [finiteGrassmannian.mem_toEuclidean, subK, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hvy⟩ ↦ (WithLp.ofLp_injective 2 hvy) ▸ hy, fun hv ↦ ⟨v, hv, rfl⟩⟩
    change ∑ a : Fin k, (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean.starProjection =
      (subK s x).toEuclidean.starProjection
    rw [hEuc]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]; symm
    refine starProjection_eq_of_mem_of_orth _ v _ ?_ ?_
    · exact Submodule.sum_mem _ fun a _ ↦ Submodule.mem_iSup_of_mem a
        (Submodule.starProjection_apply_mem _ v)
    · intro y hy
      refine Submodule.iSup_induction (fun a ↦ (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean)
        (motive := fun y ↦ inner ℂ y (v - ∑ b : Fin k,
          (S.line (s.1.orderEmbOfFin s.2 b) x).toEuclidean.starProjection v) = 0)
        hy (fun a w hw ↦ ?_) (by simp) (fun y₁ y₂ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      rw [inner_sub_right, inner_sum, Finset.sum_eq_single a]
      · rw [inner_starProjection_right_eq hw, sub_self]
      · intro b _ hba
        exact (S.orth (fun h ↦ hba ((s.1.orderEmbOfFin s.2).injective h)) x
          (Submodule.starProjection_apply_mem _ v)) w hw
      · intro h; exact absurd (Finset.mem_univ a) h
  let castGr (V : finiteGrassmannian ℂ (k.choose k) (N.choose k)) :
      finiteGrassmannian ℂ 1 (N.choose k) := ⟨V.1, by rw [V.2, Nat.choose_self]⟩
  have hcastGr_cont : Continuous castGr := by
    refine (isClosedEmbedding_starProjection_toEuclidean 1 (N.choose k)).continuous_iff.mpr ?_
    refine (finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).congr fun V ↦ ?_
    have hEuc : V.toEuclidean = (castGr V).toEuclidean := by
      ext v; simp [finiteGrassmannian.mem_toEuclidean, castGr]
    have hproj : ∀ {K₁ K₂ : Submodule ℂ (EuclideanSpace ℂ (Fin (N.choose k)))}
        [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection],
        K₁ = K₂ → K₁.starProjection = K₂.starProjection := by
      rintro K _ _ _ rfl; rfl
    exact hproj hEuc
  let lineS (s : {s : Finset (Fin r) // s.card = k}) : C(B, finiteGrassmannian ℂ 1 (N.choose k)) :=
    ⟨fun x ↦ castGr (extPowerGrassmann k (subK s x)),
      hcastGr_cont.comp ((continuous_extPowerGrassmann k k N).comp (hsubK_cont s))⟩
  -- For any `x : B`, build an orthonormal frame `fr x` of `f x` adapted to the splitting `S`!
  have hexFrame (x : B) : ∃ fr : finiteOrthonormalFrame ℂ r N,
      frameSpan fr.toFullRankFrame = f x ∧
      ∀ i : Fin r, WithLp.toLp 2 (fr.1 i) ∈ (S.line i x).toEuclidean := by
    have hu (i : Fin r) : ∃ v : Fin N → ℂ, WithLp.toLp 2 v ∈ (S.line i x).toEuclidean ∧
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ = 1 := by
      have hne : (S.line i x).toEuclidean ≠ ⊥ := fun h ↦ by
        have := finrank_toEuclidean (S.line i x); rw [h, finrank_bot] at this; omega
      obtain ⟨w, hw, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      let u : EuclideanSpace ℂ (Fin N) := (‖w‖⁻¹ : ℂ) • w
      refine ⟨WithLp.ofLp u, by rw [WithLp.toLp_ofLp]; exact Submodule.smul_mem _ _ hw, ?_⟩
      rw [WithLp.toLp_ofLp]
      simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hwne), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwne)]
    choose v hvMem hvNorm using hu
    let fr : finiteOrthonormalFrame ℂ r N := ⟨v, by
      rw [orthonormal_iff_ite]; intro i j
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_self_eq_norm_sq_to_K, hvNorm]; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        exact (S.orth (Ne.symm hij) x (hvMem j)) _ (hvMem i)⟩
    refine ⟨fr, ?_, hvMem⟩
    refine Subtype.ext <| Submodule.eq_of_le_of_finrank_eq ?_
      ((frameSpan _).2.trans (f x).2.symm)
    rw [coe_frameSpan, coe_toFullRankFrame, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact finiteGrassmannian.mem_toEuclidean.mp (S.le i x (hvMem i))
  have hsubK_frame (x : B) (fr : finiteOrthonormalFrame ℂ r N)
      (hfr : ∀ i : Fin r, WithLp.toLp 2 (fr.1 i) ∈ (S.line i x).toEuclidean)
      (s : {s : Finset (Fin r) // s.card = k}) :
      let frS : finiteOrthonormalFrame ℂ k N :=
        ⟨fun a ↦ fr.1 (s.1.orderEmbOfFin s.2 a),
          fr.2.comp _ (s.1.orderEmbOfFin s.2).injective⟩
      subK s x = frameSpan frS.toFullRankFrame := by
    intro frS
    refine Subtype.ext <| Submodule.eq_of_le_of_finrank_eq ?_
      ((subK s x).2.trans (frameSpan _).2.symm)
    rw [coe_frameSpan, coe_toFullRankFrame]
    intro z hz
    have hz' : WithLp.toLp 2 z ∈ (subK s x).toEuclidean :=
      finiteGrassmannian.mem_toEuclidean.mpr hz
    have hEuc : (subK s x).toEuclidean =
        ⨆ a : Fin k, (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean := by
      ext w; simp only [finiteGrassmannian.mem_toEuclidean, subK, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hwy⟩ ↦ (WithLp.ofLp_injective 2 hwy) ▸ hy, fun hw ↦ ⟨w, hw, rfl⟩⟩
    rw [hEuc] at hz'
    refine Submodule.iSup_induction (fun a ↦ (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean)
      (motive := fun w ↦ WithLp.ofLp w ∈ Submodule.span ℂ (Set.range frS.1))
      hz' (fun a w hw ↦ ?_) (by simp) (fun y₁ y₂ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    have hne : (WithLp.toLp 2 (frS.1 a) : EuclideanSpace ℂ (Fin N)) ≠ 0 :=
      (orthonormal_iff_ite.mp frS.2 a a |> fun h ↦ by
        intro h0; rw [h0, inner_zero_left] at h; norm_num at h)
    have hspan : (S.line (s.1.orderEmbOfFin s.2 a) x).toEuclidean =
        ℂ ∙ (WithLp.toLp 2 (frS.1 a) : EuclideanSpace ℂ (Fin N)) := by
      refine (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hfr _))) ?_).symm
      rw [finrank_span_singleton hne, finrank_toEuclidean]
    rw [hspan, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, rfl⟩)
  have hord_univ (t : Finset (Fin k)) (ht : t.card = k) (a : Fin k) :
      t.orderEmbOfFin ht a = a := by
    cases k with
    | zero => exact Fin.elim0 a
    | succ k' =>
      have hmono : StrictMono (t.orderEmbOfFin ht) := (t.orderEmbOfFin ht).strictMono
      have hge : ∀ i : Fin (k' + 1), i ≤ t.orderEmbOfFin ht i := fun i ↦ by
        induction i using Fin.induction with
        | zero => exact Fin.zero_le _
        | succ i ih =>
          exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono Fin.castSucc_lt_succ))
      have hle : ∀ i : Fin (k' + 1), t.orderEmbOfFin ht i ≤ i := fun i ↦ by
        by_contra h
        have hlt : i < t.orderEmbOfFin ht i := not_le.mp h
        have hge' : ∀ j : Fin (k' + 1), i ≤ j → j.val + 1 ≤ (t.orderEmbOfFin ht j).val := by
          intro j hij
          induction j using Fin.induction with
          | zero =>
            have : i = 0 := Fin.le_zero_iff.mp hij; subst this; exact hlt
          | succ j ihj =>
            by_cases hji : i = j.succ
            · subst hji; exact hlt
            · have hle' : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hij hji)
              exact Nat.succ_le_of_lt (lt_of_le_of_lt (ihj hle') (hmono Fin.castSucc_lt_succ))
        have hlast := hge' (Fin.last k') (Fin.le_last i)
        have hbd := (t.orderEmbOfFin ht (Fin.last k')).isLt
        simp only [Fin.val_last] at hlast
        omega
      exact le_antisymm (hle a) (hge a)
  have hlineS_eq (x : B) (fr : finiteOrthonormalFrame ℂ r N)
      (hfr : ∀ i : Fin r, WithLp.toLp 2 (fr.1 i) ∈ (S.line i x).toEuclidean)
      (s : {s : Finset (Fin r) // s.card = k}) :
      (lineS s x).1 = ℂ ∙ (extFrame k fr).1 (kSubsetEquiv k r s) := by
    let frS : finiteOrthonormalFrame ℂ k N :=
      ⟨fun a ↦ fr.1 (s.1.orderEmbOfFin s.2 a),
        fr.2.comp _ (s.1.orderEmbOfFin s.2).injective⟩
    have hEq : lineS s x = castGr (frameSpan (extFrame k frS).toFullRankFrame) := by
      change castGr (extPowerGrassmann k (subK s x)) = _
      rw [hsubK_frame x fr hfr s, extPowerGrassmann_frameSpan]
    rw [hEq]; change (frameSpan (extFrame k frS).toFullRankFrame).1 = _
    rw [coe_frameSpan, coe_toFullRankFrame]
    have hrange : Set.range (extFrame k frS).1 = {(extFrame k fr).1 (kSubsetEquiv k r s)} := by
      ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨I, rfl⟩
        ext J
        simp only [extFrame_apply, compoundMatrix_apply, frS]
        congr 1; ext a b
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hord_univ, Equiv.symm_apply_apply]
      · rintro rfl
        refine ⟨⟨0, by rw [Nat.choose_self]; omega⟩, funext fun J ↦ ?_⟩
        simp only [extFrame_apply, compoundMatrix_apply, frS]
        congr 1; ext a b
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hord_univ, Equiv.symm_apply_apply]
    rw [hrange]
  -- Assemble the `OrthogonalSplitting` of `extF`.
  let S_ext : OrthogonalSplitting extF :=
    { line := fun I ↦ lineS ((kSubsetEquiv k r).symm I)
      le := fun I x v hv ↦ by
        obtain ⟨fr, hfrSpan, hfrMem⟩ := hexFrame x
        have hv' : WithLp.ofLp v ∈ ℂ ∙ (extFrame k fr).1 I := by
          have := hlineS_eq x fr hfrMem ((kSubsetEquiv k r).symm I)
          rw [Equiv.apply_symm_apply] at this
          exact this ▸ finiteGrassmannian.mem_toEuclidean.mp hv
        rw [finiteGrassmannian.mem_toEuclidean]
        change WithLp.ofLp v ∈ (extPowerGrassmann k (f x)).1
        rw [← hfrSpan, extPowerGrassmann_frameSpan, coe_frameSpan, coe_toFullRankFrame]
        exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span (Set.mem_range_self I)))) hv'
      orth := fun {I J} hIJ x v hv w hw ↦ by
        obtain ⟨fr, _, hfrMem⟩ := hexFrame x
        have hv' : WithLp.ofLp v ∈ ℂ ∙ (extFrame k fr).1 I := by
          have := hlineS_eq x fr hfrMem ((kSubsetEquiv k r).symm I)
          rw [Equiv.apply_symm_apply] at this
          exact this ▸ finiteGrassmannian.mem_toEuclidean.mp hv
        have hw' : WithLp.ofLp w ∈ ℂ ∙ (extFrame k fr).1 J := by
          have := hlineS_eq x fr hfrMem ((kSubsetEquiv k r).symm J)
          rw [Equiv.apply_symm_apply] at this
          exact this ▸ finiteGrassmannian.mem_toEuclidean.mp hw
        obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hv'
        obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hw'
        have hvE : v = c₁ • WithLp.toLp 2 ((extFrame k fr).1 I) :=
          WithLp.ofLp_injective 2 hc₁.symm
        have hwE : w = c₂ • WithLp.toLp 2 ((extFrame k fr).1 J) :=
          WithLp.ofLp_injective 2 hc₂.symm
        change inner ℂ w v = 0
        rw [hvE, hwE, inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp (extFrame k fr).2 J I,
          ite_eq_right_iff.mpr fun h ↦ absurd h hIJ.symm, mul_zero, mul_zero] }
  -- Identify `firstChernLine (lineS s) = ∑ i ∈ s.1, firstChernLine (S.line i)` via `altPluckerMap`.
  have hLineChern (s : {s : Finset (Fin r) // s.card = k}) :
      firstChernLine (lineS s) = ∑ i ∈ s.1, firstChernLine (S.line i) := by
    let Ls : Fin k → C(B, finiteGrassmannian ℂ 1 N) := fun a ↦ S.line (s.1.orderEmbOfFin s.2 a)
    have hsum : ∑ a : Fin k, firstChernLine (Ls a) = ∑ i ∈ s.1, firstChernLine (S.line i) := by
      rw [← Finset.sum_coe_sort s.1]
      exact Equiv.sum_comp (s.1.orderIsoOfFin s.2).toEquiv
        (fun i : s.1 ↦ firstChernLine (S.line i.1))
    rw [← hsum, ← firstChernLine_tenProdLine k Ls]
    have hMap (x : B) (v : Fin (powAmb N k) → ℂ) (hv : v ∈ (tenProdLine k Ls x).1) :
        altPluckerMap N k v ∈ (lineS s x).1 ∧ (altPluckerMap N k v = 0 → v = 0) := by
      obtain ⟨fr, _, hfrMem⟩ := hexFrame x
      let vs : Fin k → (Fin N → ℂ) := fun a ↦ fr.1 (s.1.orderEmbOfFin s.2 a)
      have hvsMem (a : Fin k) : vs a ∈ (Ls a x).1 :=
        finiteGrassmannian.mem_toEuclidean.mp (hfrMem _)
      have hgenMem : iterKronVec vs ∈ (tenProdLine k Ls x).1 :=
        iterKronVec_mem_tenProdLine Ls x vs hvsMem
      have hgenAlt : altPluckerMap N k (iterKronVec vs) =
          (extFrame k fr).1 (kSubsetEquiv k r s) := by
        ext J; rw [altPluckerMap_iterKronVec]
        simp only [extFrame_apply, compoundMatrix_apply, Equiv.symm_apply_apply]; rfl
      have hAltNe : altPluckerMap N k (iterKronVec vs) ≠ 0 := fun h0 ↦ by
        have h1 := orthonormal_iff_ite.mp (extFrame k fr).2 (kSubsetEquiv k r s)
          (kSubsetEquiv k r s)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← hgenAlt, h0] at h1
        simp at h1
      have hgenNe : iterKronVec vs ≠ 0 := fun h0 ↦ hAltNe (by rw [h0, map_zero])
      have hspan : (tenProdLine k Ls x).1 = ℂ ∙ iterKronVec vs := by
        refine (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hgenMem)) ?_).symm
        rw [finrank_span_singleton hgenNe, (tenProdLine k Ls x).2]
      rw [hspan, Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      refine ⟨?_, fun hc0 ↦ ?_⟩
      · rw [map_smul, hgenAlt, hlineS_eq x fr hfrMem s]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
      · rw [map_smul, smul_eq_zero] at hc0
        rcases hc0 with rfl | h0
        · exact zero_smul _ _
        · exact absurd h0 hAltNe
    exact (firstChernLine_eq_of_linearMap (tenProdLine k Ls) (lineS s) (altPluckerMap N k)
      hMap).symm
  rw [totalChernClass_of_orthogonalSplitting S_ext, ← Equiv.prod_comp (kSubsetEquiv k r)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hsEq : firstChernLine (S_ext.line (kSubsetEquiv k r s)) =
      ∑ i ∈ s.1, firstChernLine (S.line i) := by
    have : S_ext.line (kSubsetEquiv k r s) = lineS s := by simp [S_ext]
    rw [this]; exact hLineChern s
  rw [hsEq, evenHomog_sum]

end ChernClassFormulas

/-! ### 5. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses for `ComplexChernClass`:
1. `firstChernLine` of the tautological line on `ℂP¹` is nonzero in `H²(ℂP¹; ℤ)`;
2. `totalChernClass` of the trivial rank-`2` bundle on `ℂP¹` is `1`;
3. `totalChernClass` of `γ₁ ⊕ γ₁⊥` on `ℂP¹` equals `1` (`\label{prop:sct-ccc-ground}`). -/
theorem ground_and_sharpness_complexChernClass :
    firstChernLine ⟨ComplexProjectiveSpace.grassmannianHomeomorph 1,
        (ComplexProjectiveSpace.grassmannianHomeomorph 1).continuous⟩ ≠ 0 ∧
      totalChernClass (ContinuousMap.const (ComplexProjectiveSpace 1)
        (⟨⊤, by simp⟩ : finiteGrassmannian ℂ 2 2)) = 1 ∧
      totalChernClass ⟨ComplexProjectiveSpace.grassmannianHomeomorph 1,
          (ComplexProjectiveSpace.grassmannianHomeomorph 1).continuous⟩ *
        totalChernClass
          ⟨fun p ↦ orthoComplement (ComplexProjectiveSpace.grassmannianHomeomorph 1 p),
          (continuous_orthoComplement 1 2).comp
            (ComplexProjectiveSpace.grassmannianHomeomorph 1).continuous⟩ = 1 := by
  refine ⟨fun h0 ↦ ?_, totalChernClass_const _,
    totalChernClass_mul_orthoComplement ⟨ComplexProjectiveSpace.grassmannianHomeomorph 1,
      (ComplexProjectiveSpace.grassmannianHomeomorph 1).continuous⟩⟩
  have hbij := bijective_smul_cp_neg_firstChern_pow 1 (k := 1) le_rfl
  have hpow1 : (TopCat.of (ComplexProjectiveSpace 1)).singularCupPow ℤ
      (-(firstChernLine ⟨ComplexProjectiveSpace.grassmannianHomeomorph 1,
        (ComplexProjectiveSpace.grassmannianHomeomorph 1).continuous⟩)) 1 = 0 := by
    rw [TopCat.singularCupPow_one, h0, neg_zero, map_zero]
  exact one_ne_zero (hbij.1 (show (1 : ℤ) • _ = (0 : ℤ) • _ by
    simp only [one_zsmul, zero_zsmul, hpow1]))

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
