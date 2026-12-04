module

public import PaperLib.AlgebraicTopology.SphereLinking.GenericImmersion
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import PaperLib.AlgebraicTopology.SphereLinking.OddZeroParity
import PaperLib.AlgebraicTopology.SphereLinking.SimplexDeletedSphere
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton

/-!
# The Van Kampen--Flores Theorem for the `n`-Skeleton of the `(2n + 2)`-Simplex

This module proves the van Kampen--Flores non-embeddability theorem and its mod-`2` double-point
parity refinement for the `n`-skeleton of the `(2 * n + 2)`-simplex
`((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n)` (`n ≥ 1`):

1. **Mod-`2` van Kampen double-point parity**: for every generic PL immersion
   `φ : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization →
   EuclideanSpace ℝ (Fin (2 * n))` (`1 ≤ n`), the van Kampen double-point sum
   `vanKampenDoublePointSum n ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n) φ`
   is odd (equivalently, equals `1` in `ZMod 2`).
2. **Topological non-embeddability**: for every `n ≥ 1`, there is no topological embedding
   `((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization →
   EuclideanSpace ℝ (Fin (2 * n))`.

## Main declarations

- `AlgebraicTopology.vanKampenDoublePointSum_simplexSkeleton_zmod2`: for `1 ≤ n` and any generic
  PL immersion `φ` of the `n`-skeleton of `Δ^{2n + 2}` into `ℝ^{2n}`,
  `(vanKampenDoublePointSum n _ φ : ZMod 2) = 1`.
- `AlgebraicTopology.odd_vanKampenDoublePointSum_simplexSkeleton`: `Odd` refinement of
  `vanKampenDoublePointSum_simplexSkeleton_zmod2`.
- `AlgebraicTopology.not_exists_isEmbedding_simplexSkeleton`: for `1 ≤ n`, the `n`-skeleton of
  `Δ^{2n + 2}` admits no topological embedding into `EuclideanSpace ℝ (Fin (2 * n))`.
-/

public section

noncomputable section

open AbstractSimplicialComplex Finset Metric Module Set Topology
open scoped unitInterval

namespace AlgebraicTopology

private abbrev SimplexTop (n : ℕ) : AbstractSimplicialComplex (Fin (2 * n + 3)) := ⊤

private abbrev SimplexSkel (n : ℕ) : AbstractSimplicialComplex (Fin (2 * n + 3)) :=
  (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n

/-! ### 1. Local simplex parametrization, chart, and linear homotopy -/

section LocalChartAndHomotopy

private structure LocalSimplexParam (n : ℕ)
    (φ : (SimplexSkel n).Realization → EuclideanSpace ℝ (Fin (2 * n)))
    (S : SimplicialSubdivision (SimplexSkel n))
    (x₀ : (SimplexSkel n).Realization) where
  r : ℝ
  ψ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ
  A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))
  T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)
  es : Fin (n + 1) ≃ x₀.1.support
  r_pos : 0 < r
  cont : Continuous ψ
  sum_eq_one : ∀ v, ∑ i : Fin (2 * n + 3), ψ v i = 1
  zero_off : ∀ v, ∀ i, i ∉ x₀.1.support → ψ v i = 0
  at_zero : ∀ i, ψ 0 i = x₀.1 i
  pos_on_ball : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
    ∀ i ∈ x₀.1.support, 0 < ψ v i
  coord_eq : ∀ v (i : Fin n),
    ψ v (es i.castSucc).1 = x₀.1 (es i.castSucc).1 + (T v).ofLp i
  phi_eq : ∀ (v : EuclideanSpace ℝ (Fin n)) (_ : v ∈ Metric.ball 0 r)
    (pt : (SimplexSkel n).Realization), (∀ i, pt.1 i = ψ v i) → φ pt = φ x₀ + A v
  range_A : LinearMap.range A =
    vectorSpan ℝ (Set.range fun a : (S.homeomorph.symm x₀).1.support ↦ φ (S.vertexPos a.1))

private lemma exists_local_simplex_bary_param {n : ℕ}
    {φ : (SimplexSkel n).Realization → EuclideanSpace ℝ (Fin (2 * n))}
    (S : SimplicialSubdivision (SimplexSkel n))
    (haff : ∀ x : S.complex.Realization,
      φ (S.homeomorph x) = ∑ a ∈ x.1.support, x.1 a • φ (S.vertexPos a))
    {x₀ : (SimplexSkel n).Realization}
    (hs_card : x₀.1.support.card = n + 1)
    (hτ_card : (S.homeomorph.symm x₀).1.support.card = n + 1) :
    Nonempty (LocalSimplexParam n φ S x₀) := by
  classical
  set s := x₀.1.support; set z₀ := S.homeomorph.symm x₀; set τ := z₀.1.support
  let es : Fin (n + 1) ≃ s := (Finset.equivFinOfCardEq hs_card).symm
  let eτ : Fin (n + 1) ≃ τ := (Finset.equivFinOfCardEq hτ_card).symm
  have hτ_union : τ.biUnion (fun a ↦ (S.vertexPos a).1.support) = s := by
    rw [← S.support_homeomorph]
    exact congrArg (fun p : (SimplexSkel n).Realization ↦ p.1.support)
      (S.homeomorph.apply_symm_apply x₀)
  have hmin_z : 0 < τ.inf' (Finset.card_pos.mp (by omega)) (fun a ↦ z₀.1 a) :=
    (Finset.lt_inf'_iff _).mpr fun a ha ↦ Realization.pos_of_mem_support S.complex z₀ ha
  let r : ℝ := (τ.inf' (Finset.card_pos.mp (by omega)) (fun a ↦ z₀.1 a)) / (n + 1 : ℝ)
  have hr_pos : 0 < r := div_pos hmin_z (by positivity)
  have hz₀_sum : ∑ k : Fin (n + 1), z₀.1 (eτ k).1 = 1 := by
    rw [eτ.sum_comp (fun a : τ ↦ z₀.1 a.1), Finset.sum_coe_sort τ]
    have h := Realization.sum_eq_one S.complex z₀; rwa [Finsupp.sum] at h
  let wt : EuclideanSpace ℝ (Fin n) → Fin (n + 1) → ℝ := fun v ↦
    Fin.lastCases (z₀.1 (eτ (Fin.last n)).1 - ∑ j : Fin n, v.ofLp j)
      (fun j ↦ z₀.1 (eτ j.castSucc).1 + v.ofLp j)
  have hwt_sum : ∀ v, ∑ k : Fin (n + 1), wt v k = 1 := fun v ↦ by
    rw [Fin.sum_univ_castSucc]
    simp only [wt, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc] at hz₀_sum
    linarith
  have hwt_pos : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ k : Fin (n + 1), 0 < wt v k := fun v hv k ↦ by
    have hv_lt : ‖v‖ < r := mem_ball_zero_iff.mp hv
    have hcoord : ∀ j : Fin n, |v.ofLp j| < r := fun j ↦
      lt_of_le_of_lt (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v j) hv_lt
    have hinf_le : ∀ k : Fin (n + 1), (n + 1 : ℝ) * r ≤ z₀.1 (eτ k).1 := fun k ↦ by
      dsimp only [r]; rw [mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]
      exact Finset.inf'_le (fun a ↦ z₀.1 a) (eτ k).2
    refine Fin.lastCases (motive := fun k ↦ 0 < wt v k) ?_ (fun j ↦ ?_) k
    · simp only [wt, Fin.lastCases_last]
      have hsum_le : ∑ j : Fin n, v.ofLp j ≤ (n : ℝ) * r := by
        calc ∑ j : Fin n, v.ofLp j ≤ ∑ _j : Fin n, r :=
              Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hcoord j).le
          _ = (n : ℝ) * r := by simp
      linarith [hinf_le (Fin.last n)]
    · simp only [wt, Fin.lastCases_castSucc]
      have hle : r ≤ (n + 1 : ℝ) * r := by nlinarith [hr_pos]
      linarith [neg_le_abs (v.ofLp j), hcoord j, hinf_le j.castSucc]
  let mkSub : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, S.complex.Realization :=
    fun v hv ↦
      let f : S.Vertex →₀ ℝ := ∑ k : Fin (n + 1), Finsupp.single (eτ k).1 (wt v k)
      have hf_apply : ∀ a : S.Vertex,
          f a = if ha : a ∈ τ then wt v (eτ.symm ⟨a, ha⟩) else 0 := fun a ↦ by
        dsimp [f]; rw [Finset.sum_apply']
        by_cases ha : a ∈ τ
        · rw [dite_eq_left ha, Finset.sum_eq_single (eτ.symm ⟨a, ha⟩)]
          · simp
          · intro k _ hk
            exact Finsupp.single_eq_of_ne fun h ↦ hk (eτ.symm_apply_eq.mpr (Subtype.ext h)).symm
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [dite_eq_right ha]
          exact Finset.sum_eq_zero fun k _ ↦
            Finsupp.single_eq_of_ne fun h ↦ ha (h ▸ (eτ k).2)
      have hf_supp : f.support = τ := by
        ext a; rw [Finsupp.mem_support_iff, hf_apply]
        by_cases ha : a ∈ τ
        · simp only [ha, ↓reduceDIte, iff_true]; exact (hwt_pos v hv _).ne'
        · simp [ha]
      ⟨f, mem_realization_iff.mpr ⟨τ, support_mem S.complex z₀, by
        have hms : f ∈ convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (τ : Set S.Vertex)) := by
          rw [mem_standardSimplex_iff]
          refine ⟨fun a ↦ ?_, ?_, fun a ha ↦ hf_supp ▸ ha⟩
          · rw [hf_apply]; split_ifs with h
            · exact (hwt_pos v hv _).le
            · exact le_rfl
          · rw [Finsupp.sum, hf_supp, ← Finset.sum_coe_sort τ, ← eτ.sum_comp]
            have ht : ∀ k, f (eτ k).1 = wt v k := fun k ↦ by
              rw [hf_apply, dite_eq_left (eτ k).2]; congr 1; simp
            simp_rw [ht]; exact hwt_sum v
        convert hms using 2
        ext u; simp⟩⟩
  have hmkSub_apply : ∀ (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Metric.ball 0 r)
      (k : Fin (n + 1)), (mkSub v hv).1 (eτ k).1 = wt v k := fun v hv k ↦ by
    change (∑ j : Fin (n + 1), Finsupp.single (eτ j).1 (wt v j)) (eτ k).1 = wt v k
    rw [Finset.sum_apply', Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      exact Finsupp.single_eq_of_ne fun h ↦ hjk (eτ.injective (Subtype.ext h.symm))
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hmkSub_supp : ∀ (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Metric.ball 0 r),
      (mkSub v hv).1.support = τ := fun v hv ↦ by
    ext a
    by_cases ha : a ∈ τ
    · have ha' : (eτ (eτ.symm ⟨a, ha⟩)).1 = a := by simp
      refine iff_of_true ?_ ha
      rw [Finsupp.mem_support_iff, ← ha', hmkSub_apply v hv]
      exact (hwt_pos v hv _).ne'
    · refine iff_of_false (fun hm ↦ ha ?_) ha
      change a ∈ (∑ k : Fin (n + 1), Finsupp.single (eτ k).1 (wt v k)).support at hm
      rw [Finsupp.mem_support_iff, Finset.sum_apply'] at hm
      exfalso; apply hm
      exact Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne fun h ↦ ha (h ▸ (eτ k).2)
  have hmkSub_zero : mkSub 0 (Metric.mem_ball_self hr_pos) = z₀ := by
    apply Subtype.ext; ext a
    by_cases ha : a ∈ τ
    · have h1 := hmkSub_apply 0 (Metric.mem_ball_self hr_pos) (eτ.symm ⟨a, ha⟩)
      rw [show (eτ (eτ.symm ⟨a, ha⟩)).1 = a by simp] at h1
      rw [h1]
      refine Fin.lastCases (motive := fun k ↦ eτ.symm ⟨a, ha⟩ = k → wt 0 k = z₀.1 a)
        (fun hk ↦ ?_) (fun j hk ↦ ?_) (eτ.symm ⟨a, ha⟩) rfl
      · have heq : (eτ (Fin.last n)).1 = a := by rw [← hk]; simp
        simp [wt, heq]
      · have heq : (eτ j.castSucc).1 = a := by rw [← hk]; simp
        simp [wt, heq]
    · rw [Finsupp.notMem_support_iff.mp (hmkSub_supp 0 (Metric.mem_ball_self hr_pos) ▸ ha),
        Finsupp.notMem_support_iff.mp ha]
  let p_last : Fin (2 * n + 3) → ℝ := fun i ↦ (S.vertexPos (eτ (Fin.last n)).1).1 i
  let p_dir : Fin n → Fin (2 * n + 3) → ℝ := fun j i ↦
    (S.vertexPos (eτ j.castSucc).1).1 i - p_last i
  let ψ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ := fun v i ↦
    x₀.1 i + ∑ j : Fin n, v.ofLp j * p_dir j i
  have hsum_aff : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (q : S.Vertex → E)
      (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Metric.ball 0 r),
      ∑ a ∈ (mkSub v hv).1.support, (mkSub v hv).1 a • q a =
        (∑ a ∈ z₀.1.support, z₀.1 a • q a) +
          ∑ j : Fin n, v.ofLp j • (q (eτ j.castSucc).1 - q (eτ (Fin.last n)).1) := by
    intro E _ _ q v hv
    rw [hmkSub_supp v hv, ← Finset.sum_coe_sort τ, ← eτ.sum_comp,
      show ∑ a ∈ z₀.1.support, z₀.1 a • q a = ∑ k : Fin (n + 1), z₀.1 (eτ k).1 • q (eτ k).1 by
        rw [← Finset.sum_coe_sort τ, ← eτ.sum_comp]]
    simp_rw [hmkSub_apply v hv]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [wt, Fin.lastCases_castSucc, Fin.lastCases_last, add_smul, sub_smul, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul]
    abel
  have hψ_eq_S : ∀ (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Metric.ball 0 r) (i : Fin (2 * n + 3)),
      ψ v i = (S.homeomorph (mkSub v hv)).1 i := fun v hv i ↦ by
    have hval := S.homeomorph_val (mkSub v hv)
    rw [hsum_aff (fun a ↦ (S.vertexPos a).1) v hv, ← S.homeomorph_val z₀,
      S.homeomorph.apply_symm_apply x₀] at hval
    simpa [ψ, p_last, p_dir, Finsupp.add_apply, Finset.sum_apply'] using
      (congrArg (fun f : Fin (2 * n + 3) →₀ ℝ ↦ f i) hval).symm
  have hsum_dir : ∀ j : Fin n, ∑ i : Fin (2 * n + 3), p_dir j i = 0 := fun j ↦ by
    have h1 : ∀ a : S.Vertex, ∑ i : Fin (2 * n + 3), (S.vertexPos a).1 i = 1 := fun a ↦ by
      have h := Realization.sum_eq_one (SimplexSkel n) (S.vertexPos a)
      rwa [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi] at h
    simp only [p_dir, p_last, Finset.sum_sub_distrib, h1, sub_self]
  have hx₀_sum : ∑ i : Fin (2 * n + 3), x₀.1 i = 1 := by
    have h := Realization.sum_eq_one (SimplexSkel n) x₀
    rwa [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi] at h
  have hψ_sum : ∀ v, ∑ i : Fin (2 * n + 3), ψ v i = 1 := fun v ↦ by
    simp only [ψ, Finset.sum_add_distrib, hx₀_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hsum_dir, mul_zero, Finset.sum_const_zero, add_zero]
  have hdir_zero_off : ∀ j : Fin n, ∀ i ∉ s, p_dir j i = 0 := fun j i hi ↦ by
    have hsub_a : ∀ a ∈ τ, (S.vertexPos a).1.support ⊆ s := fun a ha ↦ by
      rw [← hτ_union]
      exact Finset.subset_biUnion_of_mem (fun b : S.Vertex ↦ (S.vertexPos b).1.support) ha
    have h1 : (S.vertexPos (eτ j.castSucc).1).1 i = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ hi (hsub_a _ (eτ j.castSucc).2 h)
    have h2 : (S.vertexPos (eτ (Fin.last n)).1).1 i = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ hi (hsub_a _ (eτ (Fin.last n)).2 h)
    simp [p_dir, p_last, h1, h2]
  have hψ_zero_off : ∀ v, ∀ i ∉ s, ψ v i = 0 := fun v i hi ↦ by
    simp [ψ, Finsupp.notMem_support_iff.mp hi, hdir_zero_off _ i hi]
  let T_lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
      (LinearMap.pi fun i : Fin n ↦
        LinearMap.lsum ℝ (fun _ : Fin n ↦ ℝ) ℝ
          (fun j : Fin n ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (p_dir j (es i.castSucc).1))) ∘ₗ
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  have hT_apply : ∀ (v : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      (T_lin v).ofLp i = ∑ j : Fin n, v.ofLp j * p_dir j (es i.castSucc).1 := fun v i ↦ by
    simp [T_lin, LinearMap.lsum_apply]
  have hT_inj : Function.Injective T_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro d hd; rw [LinearMap.mem_ker] at hd; by_contra hd0
    let t : ℝ := (r / 2) / ‖d‖
    have ht_pos : 0 < t := div_pos (half_pos hr_pos) (norm_pos_iff.mpr hd0)
    have htd_ball : t • d ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]; rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd0)]; linarith
    have hψ_td_eq : ∀ i : Fin (2 * n + 3), ψ (t • d) i = x₀.1 i := by
      have hcast : ∀ i : Fin n, ψ (t • d) (es i.castSucc).1 = x₀.1 (es i.castSucc).1 := fun i ↦ by
        have h0 : (T_lin (t • d)).ofLp i = 0 := by rw [map_smul, hd, smul_zero]; rfl
        rw [hT_apply] at h0
        change x₀.1 (es i.castSucc).1 + ∑ j : Fin n, (t • d).ofLp j * p_dir j (es i.castSucc).1 = _
        rw [h0, add_zero]
      have hlast : ψ (t • d) (es (Fin.last n)).1 = x₀.1 (es (Fin.last n)).1 := by
        have hs1 : ∑ k : Fin (n + 1), ψ (t • d) (es k).1 = 1 :=
          (es.sum_comp (fun a : s ↦ ψ (t • d) a.1)).trans <| (Finset.sum_coe_sort s _).trans <|
            (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦
              hψ_zero_off _ i hi)).trans (hψ_sum _)
        have hs2 : ∑ k : Fin (n + 1), x₀.1 (es k).1 = 1 :=
          (es.sum_comp (fun a : s ↦ x₀.1 a.1)).trans <| (Finset.sum_coe_sort s _).trans <|
            (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦
              Finsupp.notMem_support_iff.mp hi)).trans hx₀_sum
        rw [Fin.sum_univ_castSucc] at hs1 hs2; simp_rw [hcast] at hs1; linarith
      intro i
      by_cases hi : i ∈ s
      · refine Fin.lastCases (motive := fun k ↦ es.symm ⟨i, hi⟩ = k → _) ?_ (fun j ↦ ?_)
          (es.symm ⟨i, hi⟩) rfl
        · intro hk
          rw [show i = (es (Fin.last n)).1 by simpa using congrArg (fun a ↦ (es a).1) hk]
          exact hlast
        · intro hk
          rw [show i = (es j.castSucc).1 by simpa using congrArg (fun a ↦ (es a).1) hk]
          exact hcast j
      · rw [hψ_zero_off _ i hi, Finsupp.notMem_support_iff.mp hi]
    have hpt_eq : mkSub (t • d) htd_ball = z₀ := S.homeomorph.injective <| by
      apply Subtype.ext; ext i
      rw [← hψ_eq_S _ htd_ball i, hψ_td_eq i, S.homeomorph.apply_symm_apply]
    have htd0 : t • d = 0 := by
      ext j
      have h1 := congrArg (fun p : S.complex.Realization ↦ p.1 (eτ j.castSucc).1) hpt_eq
      rw [hmkSub_apply _ htd_ball j.castSucc] at h1
      simp only [wt, Fin.lastCases_castSucc] at h1
      simp only [PiLp.zero_apply]; linarith
    exact hd0 ((smul_eq_zero.mp htd0).resolve_left ht_pos.ne')
  let T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjectiveEndo T_lin hT_inj).toContinuousLinearEquiv
  let q_last := φ (S.vertexPos (eτ (Fin.last n)).1)
  let q_dir : Fin n → EuclideanSpace ℝ (Fin (2 * n)) := fun j ↦
    φ (S.vertexPos (eτ j.castSucc).1) - q_last
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    LinearMap.lsum ℝ (fun _ : Fin n ↦ ℝ) ℝ
      (fun j : Fin n ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (q_dir j)) ∘ₗ
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  have hA_apply : ∀ v : EuclideanSpace ℝ (Fin n), A v = ∑ j : Fin n, v.ofLp j • q_dir j :=
    fun v ↦ by simp [A, LinearMap.lsum_apply]
  have hcont_ψ : Continuous ψ :=
    continuous_pi fun i ↦ continuous_const.add <|
      continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const
  refine ⟨⟨r, ψ, A, T, es, hr_pos, hcont_ψ, hψ_sum, hψ_zero_off, fun i ↦ by simp [ψ],
    ?_, fun v i ↦ ?_, ?_, ?_⟩⟩
  · intro v hv i hi
    rw [hψ_eq_S v hv i]
    exact Realization.pos_of_mem_support (SimplexSkel n) _
      (by rw [S.support_homeomorph, hmkSub_supp v hv, hτ_union]; exact hi)
  · change x₀.1 (es i.castSucc).1 + ∑ j : Fin n, v.ofLp j * p_dir j (es i.castSucc).1 =
      x₀.1 (es i.castSucc).1 + (T_lin v).ofLp i
    rw [hT_apply]
  · intro v hv pt hpt
    have hpt_eq : pt = S.homeomorph (mkSub v hv) := by
      apply Subtype.ext; ext i; rw [hpt i, hψ_eq_S v hv i]
    rw [hpt_eq, haff, hsum_aff (fun a ↦ φ (S.vertexPos a)) v hv, ← haff z₀,
      S.homeomorph.apply_symm_apply x₀, hA_apply]
  · rw [← eτ.surjective.range_comp (fun a : τ ↦ φ (S.vertexPos a.1))]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; rw [hA_apply]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      exact vsub_mem_vectorSpan ℝ ⟨j.castSucc, rfl⟩ ⟨Fin.last n, rfl⟩
    · rw [vectorSpan_eq_span_vsub_set_right ℝ (⟨Fin.last n, rfl⟩ : q_last ∈ Set.range _),
        Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · change q_last -ᵥ q_last ∈ LinearMap.range A; rw [vsub_self]; exact Submodule.zero_mem _
      · refine ⟨EuclideanSpace.single j 1, ?_⟩
        rw [hA_apply, Finset.sum_eq_single j]
        · simp [q_dir]
        · intro j' _ hj'; simp [EuclideanSpace.single, hj']
        · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma sum_univ_split_three {n : ℕ} {s₁ s₂ : Finset (Fin (2 * n + 3))}
    {q₀ : Fin (2 * n + 3)} (hdisj : Disjoint s₁ s₂) (hq₀ : (s₁ ∪ s₂)ᶜ = {q₀})
    (f : Fin (2 * n + 3) → ℝ) :
    ∑ i : Fin (2 * n + 3), f i = (∑ i ∈ s₁, f i) + (∑ i ∈ s₂, f i) + f q₀ := by
  have hq_not : q₀ ∉ s₁ ∪ s₂ := Finset.mem_compl.mp (hq₀ ▸ Finset.mem_singleton_self q₀)
  have huniv : insert q₀ (s₁ ∪ s₂) = Finset.univ := by
    ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h : i ∈ s₁ ∪ s₂
    · exact Or.inr (Finset.mem_union.mp h)
    · left
      have hm : i ∈ (s₁ ∪ s₂)ᶜ := Finset.mem_compl.mpr h
      rw [hq₀, Finset.mem_singleton] at hm; exact hm
  rw [← huniv, Finset.sum_insert hq_not, Finset.sum_union hdisj]; ring

private def chartRaw {n : ℕ} (s₁ s₂ : Finset (Fin (2 * n + 3)))
    (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (u : ℝ) (i : Fin (2 * n + 3)) : ℝ :=
  if i ∈ s₁ then ψ₁ v₁ i / 2 - max u 0 / (n + 1 : ℝ)
  else if i ∈ s₂ then -(ψ₂ v₂ i / 2) + max (-u) 0 / (n + 1 : ℝ)
  else u

private lemma chartRaw_s₁ {n : ℕ} {s₁ s₂ : Finset (Fin (2 * n + 3))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ}
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (u : ℝ) {i : Fin (2 * n + 3)} (hi : i ∈ s₁) :
    chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i = ψ₁ v₁ i / 2 - max u 0 / (n + 1 : ℝ) := by
  unfold chartRaw; exact ite_eq_left hi

private lemma chartRaw_s₂ {n : ℕ} {s₁ s₂ : Finset (Fin (2 * n + 3))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ}
    (hdisj : Disjoint s₁ s₂)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (u : ℝ) {i : Fin (2 * n + 3)} (hi : i ∈ s₂) :
    chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i = -(ψ₂ v₂ i / 2) + max (-u) 0 / (n + 1 : ℝ) := by
  unfold chartRaw; rw [ite_eq_right (Finset.disjoint_right.mp hdisj hi), ite_eq_left hi]

private lemma chartRaw_q₀ {n : ℕ} {s₁ s₂ : Finset (Fin (2 * n + 3))} {q₀ : Fin (2 * n + 3)}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ}
    (hq₁ : q₀ ∉ s₁) (hq₂ : q₀ ∉ s₂) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u q₀ = u := by
  unfold chartRaw; rw [ite_eq_right hq₁, ite_eq_right hq₂]

private lemma chartRaw_sum_s₁ {n : ℕ} {s₁ s₂ : Finset (Fin (2 * n + 3))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ}
    (hs₁ : s₁.card = n + 1) (hψ₁_sum : ∀ v, ∑ i, ψ₁ v i = 1)
    (hψ₁_off : ∀ v, ∀ i ∉ s₁, ψ₁ v i = 0)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    ∑ i ∈ s₁, chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i = 1 / 2 - max u 0 := by
  have h1 : ∑ i ∈ s₁, ψ₁ v₁ i = 1 :=
    (Finset.sum_subset (Finset.subset_univ s₁) (fun i _ hi ↦ hψ₁_off v₁ i hi)).trans (hψ₁_sum v₁)
  calc ∑ i ∈ s₁, chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i
      = ∑ i ∈ s₁, (ψ₁ v₁ i / 2 - max u 0 / (n + 1 : ℝ)) :=
        Finset.sum_congr rfl fun i hi ↦ chartRaw_s₁ v₁ v₂ u hi
    _ = (∑ i ∈ s₁, ψ₁ v₁ i) / 2 - (s₁.card : ℝ) * (max u 0 / (n + 1 : ℝ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    _ = 1 / 2 - max u 0 := by
        rw [h1, hs₁, Nat.cast_add, Nat.cast_one,
          mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]

private lemma chartRaw_sum_s₂ {n : ℕ} {s₁ s₂ : Finset (Fin (2 * n + 3))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ}
    (hdisj : Disjoint s₁ s₂) (hs₂ : s₂.card = n + 1) (hψ₂_sum : ∀ v, ∑ i, ψ₂ v i = 1)
    (hψ₂_off : ∀ v, ∀ i ∉ s₂, ψ₂ v i = 0)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    ∑ i ∈ s₂, chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i = -(1 / 2) + max (-u) 0 := by
  have h2 : ∑ i ∈ s₂, ψ₂ v₂ i = 1 :=
    (Finset.sum_subset (Finset.subset_univ s₂) (fun i _ hi ↦ hψ₂_off v₂ i hi)).trans (hψ₂_sum v₂)
  calc ∑ i ∈ s₂, chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i
      = ∑ i ∈ s₂, (-(ψ₂ v₂ i / 2) + max (-u) 0 / (n + 1 : ℝ)) :=
        Finset.sum_congr rfl fun i hi ↦ chartRaw_s₂ hdisj v₁ v₂ u hi
    _ = -((∑ i ∈ s₂, ψ₂ v₂ i) / 2) + (s₂.card : ℝ) * (max (-u) 0 / (n + 1 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
          Finset.sum_const, nsmul_eq_mul]
    _ = -(1 / 2) + max (-u) 0 := by
        rw [h2, hs₂, Nat.cast_add, Nat.cast_one,
          mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]

private lemma chartRaw_mem_l1ZeroSphere {n : ℕ} {s₁ s₂ : Finset (Fin (2 * n + 3))}
    {q₀ : Fin (2 * n + 3)}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ}
    (hdisj : Disjoint s₁ s₂) (hq₀ : (s₁ ∪ s₂)ᶜ = {q₀})
    (hs₁ : s₁.card = n + 1) (hs₂ : s₂.card = n + 1)
    (hψ₁_sum : ∀ v, ∑ i, ψ₁ v i = 1) (hψ₁_off : ∀ v, ∀ i ∉ s₁, ψ₁ v i = 0)
    (hψ₂_sum : ∀ v, ∑ i, ψ₂ v i = 1) (hψ₂_off : ∀ v, ∀ i ∉ s₂, ψ₂ v i = 0)
    {v₁ v₂ : EuclideanSpace ℝ (Fin n)} {u : ℝ}
    (hpos1 : ∀ i ∈ s₁, 0 < chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i)
    (hneg2 : ∀ i ∈ s₂, chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i < 0) :
    (∑ i : Fin (2 * n + 3), chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i = 0) ∧
    (∑ i : Fin (2 * n + 3), |chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i| = 1) := by
  have hq₁ : q₀ ∉ s₁ := fun h ↦
    Finset.mem_compl.mp (hq₀ ▸ Finset.mem_singleton_self q₀) (Finset.mem_union_left s₂ h)
  have hq₂ : q₀ ∉ s₂ := fun h ↦
    Finset.mem_compl.mp (hq₀ ▸ Finset.mem_singleton_self q₀) (Finset.mem_union_right s₁ h)
  have hsum1 := chartRaw_sum_s₁ (s₂ := s₂) (ψ₂ := ψ₂) hs₁ hψ₁_sum hψ₁_off v₁ v₂ u
  have hsum2 := chartRaw_sum_s₂ (ψ₁ := ψ₁) hdisj hs₂ hψ₂_sum hψ₂_off v₁ v₂ u
  constructor
  · rw [sum_univ_split_three hdisj hq₀, hsum1, hsum2, chartRaw_q₀ hq₁ hq₂]
    rcases le_total 0 u with hu | hu
    · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]; ring
    · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu)]; ring
  · rw [sum_univ_split_three hdisj hq₀, chartRaw_q₀ hq₁ hq₂]
    have habs1 : ∑ i ∈ s₁, |chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i| = 1 / 2 - max u 0 :=
      (Finset.sum_congr rfl fun i hi ↦ abs_of_pos (hpos1 i hi)).trans hsum1
    have habs2 : ∑ i ∈ s₂, |chartRaw s₁ s₂ ψ₁ ψ₂ v₁ v₂ u i| = 1 / 2 - max (-u) 0 := by
      have h := Finset.sum_congr rfl fun i hi ↦ abs_of_neg (hneg2 i hi)
      rw [h, Finset.sum_neg_distrib, hsum2]; ring
    rw [habs1, habs2]
    rcases le_total 0 u with hu | hu
    · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), abs_of_nonneg hu]; ring
    · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu), abs_of_nonpos hu]; ring

private lemma skelExcess_diff_of_chartRaw {n : ℕ} {s₁ s₂ : Finset (Fin (2 * n + 3))}
    {q₀ : Fin (2 * n + 3)} (_hdisj : Disjoint s₁ s₂) (hq₀ : (s₁ ∪ s₂)ᶜ = {q₀})
    (hs₁ : s₁.card = n + 1) (hs₂ : s₂.card = n + 1)
    {z : l1ZeroSphere n} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hz1 : ∀ i ∈ s₁, m₀ / 8 < z.1.1.ofLp i)
    (hz2 : ∀ i ∈ s₂, z.1.1.ofLp i < -(m₀ / 8))
    (hzq : |z.1.1.ofLp q₀| ≤ m₀ / 8) :
    skelExcess n (posBary n z) - skelExcess n (negBary n z) = 2 * z.1.1.ofLp q₀ := by
  have hq₁ : q₀ ∉ s₁ := fun h ↦
    Finset.mem_compl.mp (hq₀ ▸ Finset.mem_singleton_self q₀) (Finset.mem_union_left s₂ h)
  have hq₂ : q₀ ∉ s₂ := fun h ↦
    Finset.mem_compl.mp (hq₀ ▸ Finset.mem_singleton_self q₀) (Finset.mem_union_right s₁ h)
  have hpart : ∀ i : Fin (2 * n + 3), i ∈ s₁ ∨ i ∈ s₂ ∨ i = q₀ := fun i ↦ by
    by_cases h1 : i ∈ s₁
    · exact Or.inl h1
    · by_cases h2 : i ∈ s₂
      · exact Or.inr (Or.inl h2)
      · right; right
        have hm : i ∈ (s₁ ∪ s₂)ᶜ := by simp [h1, h2]
        rw [hq₀, Finset.mem_singleton] at hm; exact hm
  set u := z.1.1.ofLp q₀
  rcases le_total 0 u with hu0 | hu0
  · have hneg_supp : (negBary n z).1.support ⊆ s₂ := fun i hi ↦ by
      rw [Finsupp.mem_support_iff, negBary_apply] at hi
      rcases hpart i with h1 | h2 | hiq
      · exfalso
        have hp : 0 < z.1.1.ofLp i := lt_trans (by linarith) (hz1 i h1)
        exact hi (by rw [max_eq_right (neg_nonpos.mpr hp.le), mul_zero])
      · exact h2
      · exfalso; rw [hiq] at hi; exact hi (by rw [max_eq_right (neg_nonpos.mpr hu0), mul_zero])
    have hρ_neg : skelExcess n (negBary n z) = 0 :=
      (skelExcess_eq_zero_iff n _).mpr ((Finset.card_le_card hneg_supp).trans_eq hs₂)
    have hpos_supp : (posBary n z).1.support ⊆ insert q₀ s₁ := fun i hi ↦ by
      rw [Finsupp.mem_support_iff, posBary_apply] at hi
      rcases hpart i with h1 | h2 | hiq
      · exact Finset.mem_insert_of_mem h1
      · exfalso
        have hn2 : z.1.1.ofLp i < 0 := lt_trans (hz2 i h2) (by linarith)
        exact hi (by rw [max_eq_right hn2.le, mul_zero])
      · rw [hiq]; exact Finset.mem_insert_self q₀ s₁
    have hpos_min : ∀ i ∈ s₁, (posBary n z).1 q₀ ≤ (posBary n z).1 i := fun i hi ↦ by
      rw [posBary_apply, posBary_apply, max_eq_left hu0,
        max_eq_left (lt_trans (by linarith) (hz1 i hi)).le]
      linarith [le_abs_self u, hz1 i hi]
    have hρ_pos : skelExcess n (posBary n z) = 2 * u := by
      rw [skelExcess_eq_of_one_extra hs₁ hq₁ hpos_supp hpos_min, posBary_apply, max_eq_left hu0]
    rw [hρ_pos, hρ_neg, sub_zero]
  · have hpos_supp : (posBary n z).1.support ⊆ s₁ := fun i hi ↦ by
      rw [Finsupp.mem_support_iff, posBary_apply] at hi
      rcases hpart i with h1 | h2 | hiq
      · exact h1
      · exfalso
        have hn2 : z.1.1.ofLp i < 0 := lt_trans (hz2 i h2) (by linarith)
        exact hi (by rw [max_eq_right hn2.le, mul_zero])
      · exfalso; rw [hiq] at hi; exact hi (by rw [max_eq_right hu0, mul_zero])
    have hρ_pos : skelExcess n (posBary n z) = 0 :=
      (skelExcess_eq_zero_iff n _).mpr ((Finset.card_le_card hpos_supp).trans_eq hs₁)
    have hneg_supp : (negBary n z).1.support ⊆ insert q₀ s₂ := fun i hi ↦ by
      rw [Finsupp.mem_support_iff, negBary_apply] at hi
      rcases hpart i with h1 | h2 | hiq
      · exfalso
        have hp : 0 < z.1.1.ofLp i := lt_trans (by linarith) (hz1 i h1)
        exact hi (by rw [max_eq_right (neg_nonpos.mpr hp.le), mul_zero])
      · exact Finset.mem_insert_of_mem h2
      · rw [hiq]; exact Finset.mem_insert_self q₀ s₂
    have hneg_min : ∀ i ∈ s₂, (negBary n z).1 q₀ ≤ (negBary n z).1 i := fun i hi ↦ by
      rw [negBary_apply, negBary_apply, max_eq_left (neg_nonneg.mpr hu0),
        max_eq_left (neg_nonneg.mpr (lt_trans (hz2 i hi) (by linarith)).le)]
      linarith [neg_le_abs u, hz2 i hi]
    have hρ_neg : skelExcess n (negBary n z) = 2 * (-u) := by
      rw [skelExcess_eq_of_one_extra hs₂ hq₂ hneg_supp hneg_min, negBary_apply,
        max_eq_left (neg_nonneg.mpr hu0)]
    rw [hρ_pos, hρ_neg]; ring

private lemma continuous_chartRaw_vec {n : ℕ} {X : Type*} [TopologicalSpace X]
    {s₁ s₂ : Finset (Fin (2 * n + 3))} {q₀ : Fin (2 * n + 3)}
    (hdisj : Disjoint s₁ s₂) (hq₀ : (s₁ ∪ s₂)ᶜ = {q₀})
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → Fin (2 * n + 3) → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    {f₁ f₂ : X → EuclideanSpace ℝ (Fin n)} {fu : X → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hfu : Continuous fu) :
    Continuous (fun x : X ↦ WithLp.toLp 2 (chartRaw s₁ s₂ ψ₁ ψ₂ (f₁ x) (f₂ x) (fu x))) := by
  have hq₁ : q₀ ∉ s₁ := fun h ↦
    Finset.mem_compl.mp (hq₀ ▸ Finset.mem_singleton_self q₀) (Finset.mem_union_left s₂ h)
  have hq₂ : q₀ ∉ s₂ := fun h ↦
    Finset.mem_compl.mp (hq₀ ▸ Finset.mem_singleton_self q₀) (Finset.mem_union_right s₁ h)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases hi1 : i ∈ s₁
  · simp_rw [chartRaw_s₁ _ _ _ hi1]
    exact (((continuous_apply i).comp (hψ₁.comp hf₁)).div_const 2).sub
      ((hfu.max continuous_const).div_const _)
  · by_cases hi2 : i ∈ s₂
    · simp_rw [chartRaw_s₂ hdisj _ _ _ hi2]
      exact (((continuous_apply i).comp (hψ₂.comp hf₂)).div_const 2).neg.add
        ((hfu.neg.max continuous_const).div_const _)
    · have hiq : i = q₀ := by
        have hm : i ∈ (s₁ ∪ s₂)ᶜ := by simp [hi1, hi2]
        rw [hq₀, Finset.mem_singleton] at hm; exact hm
      rw [hiq]; simp_rw [chartRaw_q₀ hq₁ hq₂]; exact hfu

private lemma transverse_linearEquiv {n : ℕ}
    (A₁ A₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (htrans : LinearMap.range A₁ ⊔ LinearMap.range A₂ = ⊤) :
    ∃ M : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)),
      ∀ v : EuclideanSpace ℝ (Fin (2 * n + 1)),
        M v = (splitProdEquiv n).symm
          (A₁ (splitTripleEquiv n v).1.1 - A₂ (splitTripleEquiv n v).1.2,
            2 * (splitTripleEquiv n v).2) := by
  let M_lin : EuclideanSpace ℝ (Fin (2 * n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    (splitProdEquiv n).symm.toLinearMap ∘ₗ
      ((A₁.comp (LinearMap.fst ℝ _ _) - A₂.comp (LinearMap.snd ℝ _ _)).prodMap
        ((2 : ℝ) • LinearMap.id)) ∘ₗ
      (splitTripleEquiv n).toLinearMap
  have hM_apply : ∀ v : EuclideanSpace ℝ (Fin (2 * n + 1)),
      M_lin v = (splitProdEquiv n).symm
        (A₁ (splitTripleEquiv n v).1.1 - A₂ (splitTripleEquiv n v).1.2,
          2 * (splitTripleEquiv n v).2) := fun v ↦ by simp [M_lin]
  have hM_inj : Function.Injective M_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv; rw [LinearMap.mem_ker, hM_apply] at hv
    have hp : (A₁ (splitTripleEquiv n v).1.1 - A₂ (splitTripleEquiv n v).1.2,
        2 * (splitTripleEquiv n v).2) = 0 := by
      simpa using congrArg (splitProdEquiv n) hv
    have hu0 : (splitTripleEquiv n v).2 = 0 := by
      have h2 := congrArg Prod.snd hp; change 2 * (splitTripleEquiv n v).2 = 0 at h2; linarith
    have hAeq := sub_eq_zero.mp (congrArg Prod.fst hp)
    have hdim_le : ∀ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)),
        Module.finrank ℝ (LinearMap.range A) ≤ n := fun A ↦ by
      have h := LinearMap.finrank_range_le A; rwa [finrank_euclideanSpace_fin] at h
    have htop_dim : Module.finrank ℝ ↥(LinearMap.range A₁ ⊔ LinearMap.range A₂) = 2 * n := by
      rw [htrans, finrank_top, finrank_euclideanSpace_fin]
    have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A₁)
      (LinearMap.range A₂)
    have hinf_bot : LinearMap.range A₁ ⊓ LinearMap.range A₂ = ⊥ :=
      Submodule.finrank_eq_zero.mp (by have := hdim_le A₁; have := hdim_le A₂; omega)
    have hA1_inj : Function.Injective A₁ := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      have h := LinearMap.finrank_range_add_finrank_ker A₁
      have := hdim_le A₁; have := hdim_le A₂
      rw [finrank_euclideanSpace_fin] at h; omega
    have hA2_inj : Function.Injective A₂ := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      have h := LinearMap.finrank_range_add_finrank_ker A₂
      have := hdim_le A₁; have := hdim_le A₂
      rw [finrank_euclideanSpace_fin] at h; omega
    have hmem_inf : A₁ (splitTripleEquiv n v).1.1 ∈ LinearMap.range A₁ ⊓ LinearMap.range A₂ :=
      ⟨⟨_, rfl⟩, ⟨(splitTripleEquiv n v).1.2, hAeq.symm⟩⟩
    rw [hinf_bot] at hmem_inf
    have hv1_0 : (splitTripleEquiv n v).1.1 = 0 := hA1_inj (hmem_inf.trans (map_zero A₁).symm)
    have hv2_0 : (splitTripleEquiv n v).1.2 = 0 :=
      hA2_inj ((hAeq.symm.trans hmem_inf).trans (map_zero A₂).symm)
    exact (splitTripleEquiv n).injective
      ((Prod.ext (Prod.ext hv1_0 hv2_0) hu0).trans (map_zero _).symm)
  exact ⟨(LinearEquiv.ofInjectiveEndo M_lin hM_inj).toContinuousLinearEquiv, hM_apply⟩

private lemma exists_local_linear_homotopy_at_zero {n : ℕ}
    {φ : (SimplexSkel n).Realization → EuclideanSpace ℝ (Fin (2 * n))}
    {φExt : (SimplexTop n).Realization → EuclideanSpace ℝ (Fin (2 * n))}
    (hφExt_cont : Continuous φExt)
    (hExt : ∀ x : (SimplexSkel n).Realization,
      φExt (realizationMap ((SimplexTop n).skeleton_le n) x) = φ x)
    (hφ : IsGenericPLImmersion n (SimplexSkel n) φ)
    {z₀ : l1ZeroSphere n} (hz₀ : oddDoublePointMap n φExt z₀ = 0) :
    ∃ (δ : ℝ) (χ : EuclideanSpace ℝ (Fin (2 * n + 1)) → l1ZeroSphere n)
      (M : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)))
      (H : unitInterval × EuclideanSpace ℝ (Fin (2 * n + 1)) →
        EuclideanSpace ℝ (Fin (2 * n + 1))),
      0 < δ ∧
      Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict χ) ∧
      χ 0 = z₀ ∧
      ContinuousOn H (Set.univ ×ˢ Metric.ball 0 δ) ∧
      (∀ v ∈ Metric.ball 0 δ, H (0, v) = oddDoublePointMap n φExt (χ v)) ∧
      (∀ v ∈ Metric.ball 0 δ, H (1, v) = M v) ∧
      (∀ t : unitInterval, ∀ v ∈ Metric.ball 0 δ, v ≠ 0 → H (t, v) ≠ 0) := by
  classical
  obtain ⟨x₀, y₀, hx₀_incl, hy₀_incl, hφxy₀⟩ := (oddDoublePointMap_eq_zero_iff n hExt z₀).mp hz₀
  have hdisj_xy : Disjoint x₀.1.support y₀.1.support := by
    have h := disjoint_support_posBary_negBary n z₀
    rwa [← hx₀_incl, ← hy₀_incl, realizationMap_val, realizationMap_val] at h
  have hne_xy : x₀ ≠ y₀ := fun heq ↦ by
    have hne : x₀.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
      have h := Realization.sum_eq_one (SimplexSkel n) x₀; rw [h0] at h; simp at h
    obtain ⟨v, hv⟩ := hne
    exact Finset.disjoint_left.mp hdisj_xy hv (heq ▸ hv)
  obtain ⟨_, S, hS_aff, _, _, hS_double⟩ := isGenericPLImmersion_iff.mp hφ
  obtain ⟨hτ₁_card, hτ₂_card, hs₁_card, hs₂_card, _, htrans⟩ := hS_double x₀ y₀ hne_xy hφxy₀
  set s₁ := x₀.1.support; set s₂ := y₀.1.support
  have hcompl_card : (s₁ ∪ s₂)ᶜ.card = 1 := by
    have h1 := Finset.card_add_card_compl (s₁ ∪ s₂)
    rw [Finset.card_union_of_disjoint hdisj_xy, hs₁_card, hs₂_card, Fintype.card_fin] at h1; omega
  obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hq₀_not1 : q₀ ∉ s₁ := fun h ↦
    Finset.mem_compl.mp (hq₀_eq ▸ Finset.mem_singleton_self q₀) (Finset.mem_union_left s₂ h)
  have hq₀_not2 : q₀ ∉ s₂ := fun h ↦
    Finset.mem_compl.mp (hq₀_eq ▸ Finset.mem_singleton_self q₀) (Finset.mem_union_right s₁ h)
  have hpart : ∀ i : Fin (2 * n + 3), i ∈ s₁ ∨ i ∈ s₂ ∨ i = q₀ := fun i ↦ by
    by_cases h1 : i ∈ s₁
    · exact Or.inl h1
    · by_cases h2 : i ∈ s₂
      · exact Or.inr (Or.inl h2)
      · right; right
        have hm : i ∈ (s₁ ∪ s₂)ᶜ := by simp [h1, h2]
        rw [hq₀_eq, Finset.mem_singleton] at hm; exact hm
  obtain ⟨P₁⟩ := exists_local_simplex_bary_param S hS_aff hs₁_card hτ₁_card
  obtain ⟨P₂⟩ := exists_local_simplex_bary_param S hS_aff hs₂_card hτ₂_card
  set m₀ := min (s₁.inf' (Finset.card_pos.mp (by omega)) (fun i ↦ x₀.1 i))
      (s₂.inf' (Finset.card_pos.mp (by omega)) (fun i ↦ y₀.1 i))
  have hmin_pos : 0 < m₀ :=
    lt_min ((Finset.lt_inf'_iff _).mpr fun i hi ↦ Realization.pos_of_mem_support _ x₀ hi)
      ((Finset.lt_inf'_iff _).mpr fun i hi ↦ Realization.pos_of_mem_support _ y₀ hi)
  have hm₀_x : ∀ i ∈ s₁, m₀ ≤ x₀.1 i := fun i hi ↦
    le_trans (min_le_left _ _) (Finset.inf'_le (f := fun j ↦ x₀.1 j) hi)
  have hm₀_y : ∀ i ∈ s₂, m₀ ≤ y₀.1 i := fun i hi ↦
    le_trans (min_le_right _ _) (Finset.inf'_le (f := fun j ↦ y₀.1 j) hi)
  have hψ₁_near : ∀ᶠ v₁ in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ∀ i ∈ s₁, m₀ / 2 < P₁.ψ v₁ i := by
    rw [Filter.eventually_all_finset]; intro i hi
    have h0 : m₀ / 2 < P₁.ψ 0 i := by rw [P₁.at_zero i]; linarith [hm₀_x i hi, hmin_pos]
    exact (((continuous_apply i).comp P₁.cont).continuousAt).eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds h0)
  have hψ₂_near : ∀ᶠ v₂ in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ∀ i ∈ s₂, m₀ / 2 < P₂.ψ v₂ i := by
    rw [Filter.eventually_all_finset]; intro i hi
    have h0 : m₀ / 2 < P₂.ψ 0 i := by rw [P₂.at_zero i]; linarith [hm₀_y i hi, hmin_pos]
    exact (((continuous_apply i).comp P₂.cont).continuousAt).eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds h0)
  obtain ⟨r₁', hr₁'_pos, hr₁'_near⟩ := Metric.eventually_nhds_iff.mp hψ₁_near
  obtain ⟨r₂', hr₂'_pos, hr₂'_near⟩ := Metric.eventually_nhds_iff.mp hψ₂_near
  let ρ : ℝ := min (min (min P₁.r P₂.r) (min r₁' r₂')) (m₀ / 8)
  have hρ_pos : 0 < ρ :=
    lt_min (lt_min (lt_min P₁.r_pos P₂.r_pos) (lt_min hr₁'_pos hr₂'_pos)) (by linarith)
  have hC_op : 0 < ‖(splitTripleEquiv n).toContinuousLinearMap‖ + 1 := by positivity
  let δ : ℝ := ρ / (‖(splitTripleEquiv n).toContinuousLinearMap‖ + 1)
  have hδ_pos : 0 < δ := div_pos hρ_pos hC_op
  let coord := splitTripleEquiv n
  have hcoord_bound : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ,
      ‖(coord v).1.1‖ < ρ ∧ ‖(coord v).1.2‖ < ρ ∧ |(coord v).2| < ρ := fun v hv ↦ by
    have hcv : ‖coord v‖ < ρ := by
      have h1 := (splitTripleEquiv n).toContinuousLinearMap.le_opNorm v
      have hv_lt : ‖v‖ < δ := mem_ball_zero_iff.mp hv
      have h2 : ‖(splitTripleEquiv n).toContinuousLinearMap‖ * ‖v‖ <
          (‖(splitTripleEquiv n).toContinuousLinearMap‖ + 1) * δ := by
        have hle := mul_le_mul_of_nonneg_left hv_lt.le
          (norm_nonneg (splitTripleEquiv n).toContinuousLinearMap)
        nlinarith [hδ_pos]
      exact lt_of_le_of_lt h1 (h2.trans_eq (mul_div_cancel₀ ρ hC_op.ne'))
    exact ⟨lt_of_le_of_lt ((norm_fst_le (coord v).1).trans (norm_fst_le (coord v))) hcv,
      lt_of_le_of_lt ((norm_snd_le (coord v).1).trans (norm_fst_le (coord v))) hcv,
      (Real.norm_eq_abs _).symm ▸ lt_of_le_of_lt (norm_snd_le (coord v)) hcv⟩
  have hraw_signs : ∀ v₁ v₂ u, ‖v₁‖ < ρ → ‖v₂‖ < ρ → |u| < ρ →
      (∀ i ∈ s₁, m₀ / 8 < chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u i) ∧
      (∀ i ∈ s₂, chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u i < -(m₀ / 8)) := by
    intro v₁ v₂ u hv₁ hv₂ hu
    have hρ_r1' : ρ ≤ r₁' := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_r2' : ρ ≤ r₂' := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : ∀ i ∈ s₁, m₀ / 2 < P₁.ψ v₁ i :=
      hr₁'_near (by rw [dist_zero_right]; exact hv₁.trans_le hρ_r1')
    have h2 : ∀ i ∈ s₂, m₀ / 2 < P₂.ψ v₂ i :=
      hr₂'_near (by rw [dist_zero_right]; exact hv₂.trans_le hρ_r2')
    have hρ_m : ρ ≤ m₀ / 8 := min_le_right _ _
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    have hmu1 : max u 0 / (n + 1 : ℝ) ≤ m₀ / 8 :=
      (div_le_div_of_nonneg_left (le_max_right _ _) zero_lt_one hn1).trans <|
        (by rw [div_one]; exact (max_le (le_abs_self u) (abs_nonneg u)).trans (hu.le.trans hρ_m))
    have hmu2 : max (-u) 0 / (n + 1 : ℝ) ≤ m₀ / 8 :=
      (div_le_div_of_nonneg_left (le_max_right _ _) zero_lt_one hn1).trans <|
        (by rw [div_one]; exact (max_le (neg_le_abs u) (abs_nonneg u)).trans (hu.le.trans hρ_m))
    exact ⟨fun i hi ↦ by rw [chartRaw_s₁ _ _ _ hi]; linarith [h1 i hi],
      fun i hi ↦ by rw [chartRaw_s₂ hdisj_xy _ _ _ hi]; linarith [h2 i hi]⟩
  let mkPoint : ∀ v₁ v₂ u, ‖v₁‖ < ρ → ‖v₂‖ < ρ → |u| < ρ → l1ZeroSphere n :=
    fun v₁ v₂ u hv₁ hv₂ hu ↦
      have hsgn := hraw_signs v₁ v₂ u hv₁ hv₂ hu
      have hmem := chartRaw_mem_l1ZeroSphere hdisj_xy hq₀_eq hs₁_card hs₂_card
        P₁.sum_eq_one P₁.zero_off P₂.sum_eq_one P₂.zero_off
        (fun i hi ↦ lt_trans (by linarith [hmin_pos]) (hsgn.1 i hi))
        (fun i hi ↦ lt_trans (hsgn.2 i hi) (by linarith [hmin_pos]))
      ⟨⟨WithLp.toLp 2 (chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u), mem_zeroSumHyperplane.mpr hmem.1⟩,
        mem_l1ZeroSphere.mpr hmem.2⟩
  let χ : EuclideanSpace ℝ (Fin (2 * n + 1)) → l1ZeroSphere n := fun v ↦
    if hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ then
      let hb := hcoord_bound v hv
      mkPoint (coord v).1.1 (coord v).1.2 (coord v).2 hb.1 hb.2.1 hb.2.2
    else z₀
  have hχ_val : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ,
      ∀ i : Fin (2 * n + 3),
        (χ v).1.1.ofLp i = chartRaw s₁ s₂ P₁.ψ P₂.ψ (coord v).1.1 (coord v).1.2 (coord v).2 i :=
    fun v hv i ↦ by simp only [χ, dite_eq_left hv, mkPoint]
  have hχ0 : χ 0 = z₀ := by
    apply Subtype.ext; apply Subtype.ext; ext i
    rw [hχ_val 0 (Metric.mem_ball_self hδ_pos) i, l1ZeroSphere_coord_eq_half_sub n z₀ i,
      ← hx₀_incl, ← hy₀_incl, realizationMap_val, realizationMap_val,
      show coord 0 = ((0, 0), 0) from map_zero coord]
    rcases hpart i with hi | hi | rfl
    · rw [chartRaw_s₁ _ _ _ hi, P₁.at_zero i,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_xy hi)]; simp
    · rw [chartRaw_s₂ hdisj_xy _ _ _ hi, P₂.at_zero i,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj_xy hi)]; simp [neg_div]
    · rw [chartRaw_q₀ hq₀_not1 hq₀_not2, Finsupp.notMem_support_iff.mp hq₀_not1,
        Finsupp.notMem_support_iff.mp hq₀_not2]; simp
  let invToTriple : l1ZeroSphere n →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ := fun z ↦
    let u := z.1.1.ofLp q₀
    let w₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦
      2 * (z.1.1.ofLp (P₁.es j.castSucc).1 + max u 0 / (n + 1 : ℝ)) - x₀.1 (P₁.es j.castSucc).1
    let w₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦
      2 * (-z.1.1.ofLp (P₂.es j.castSucc).1 + max (-u) 0 / (n + 1 : ℝ)) - y₀.1 (P₂.es j.castSucc).1
    ((P₁.T.symm w₁, P₂.T.symm w₂), u)
  let invMap : l1ZeroSphere n → EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    fun z ↦ coord.symm (invToTriple z)
  have hinv_cont : Continuous invMap := by
    refine coord.symm.continuous.comp ?_
    have hcz : ∀ i : Fin (2 * n + 3), Continuous (fun z : l1ZeroSphere n ↦ z.1.1.ofLp i) :=
      fun i ↦ (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hu := hcz q₀
    have hw₁ : Continuous (fun z : l1ZeroSphere n ↦ WithLp.toLp 2 fun j : Fin n ↦
        2 * (z.1.1.ofLp (P₁.es j.castSucc).1 + max (z.1.1.ofLp q₀) 0 / (n + 1 : ℝ)) -
          x₀.1 (P₁.es j.castSucc).1) :=
      (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
        (continuous_const.mul ((hcz _).add ((hu.max continuous_const).div_const _))).sub
          continuous_const
    have hw₂ : Continuous (fun z : l1ZeroSphere n ↦ WithLp.toLp 2 fun j : Fin n ↦
        2 * (-z.1.1.ofLp (P₂.es j.castSucc).1 + max (-z.1.1.ofLp q₀) 0 / (n + 1 : ℝ)) -
          y₀.1 (P₂.es j.castSucc).1) :=
      (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
        (continuous_const.mul ((hcz _).neg.add ((hu.neg.max continuous_const).div_const _))).sub
          continuous_const
    exact ((P₁.T.symm.continuous.comp hw₁).prodMk (P₂.T.symm.continuous.comp hw₂)).prodMk hu
  have hinv_left : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ,
      invMap (χ v) = v := fun v hv ↦ by
    dsimp only [invMap]
    suffices h : invToTriple (χ v) = coord v by rw [h]; exact coord.symm_apply_apply v
    have hq : (χ v).1.1.ofLp q₀ = (coord v).2 := by
      rw [hχ_val v hv q₀, chartRaw_q₀ hq₀_not1 hq₀_not2]
    refine Prod.ext (Prod.ext ?_ ?_) hq
    · rw [P₁.T.symm_apply_eq]; ext j
      have hc := hχ_val v hv (P₁.es j.castSucc).1
      rw [chartRaw_s₁ _ _ _ (P₁.es j.castSucc).2, P₁.coord_eq] at hc
      change 2 * ((χ v).1.1.ofLp (P₁.es j.castSucc).1 +
          max ((χ v).1.1.ofLp q₀) 0 / (n + 1 : ℝ)) - x₀.1 (P₁.es j.castSucc).1 = _
      rw [hc, hq]; ring
    · rw [P₂.T.symm_apply_eq]; ext j
      have hc := hχ_val v hv (P₂.es j.castSucc).1
      rw [chartRaw_s₂ hdisj_xy _ _ _ (P₂.es j.castSucc).2, P₂.coord_eq] at hc
      change 2 * (-(χ v).1.1.ofLp (P₂.es j.castSucc).1 +
          max (-((χ v).1.1.ofLp q₀)) 0 / (n + 1 : ℝ)) - y₀.1 (P₂.es j.castSucc).1 = _
      rw [hc, hq]; ring
  let V_open : Set (l1ZeroSphere n) :=
    {z | ∀ i ∈ s₁, 0 < z.1.1.ofLp i} ∩ {z | ∀ i ∈ s₂, z.1.1.ofLp i < 0} ∩
      (invMap ⁻¹' Metric.ball 0 δ)
  have hV_open : IsOpen V_open := by
    have hcz : ∀ i : Fin (2 * n + 3), Continuous (fun z : l1ZeroSphere n ↦ z.1.1.ofLp i) :=
      fun i ↦ (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have h1 : IsOpen {z : l1ZeroSphere n | ∀ i ∈ s₁, 0 < z.1.1.ofLp i} := by
      rw [show {z : l1ZeroSphere n | ∀ i ∈ s₁, 0 < z.1.1.ofLp i} =
          ⋂ i ∈ s₁, {z | 0 < z.1.1.ofLp i} by ext; simp]
      exact isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const (hcz i)
    have h2 : IsOpen {z : l1ZeroSphere n | ∀ i ∈ s₂, z.1.1.ofLp i < 0} := by
      rw [show {z : l1ZeroSphere n | ∀ i ∈ s₂, z.1.1.ofLp i < 0} =
          ⋂ i ∈ s₂, {z | z.1.1.ofLp i < 0} by ext; simp]
      exact isOpen_biInter_finset fun i _ ↦ isOpen_lt (hcz i) continuous_const
    exact (h1.inter h2).inter (Metric.isOpen_ball.preimage hinv_cont)
  have hχ_mem_V : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ,
      χ v ∈ V_open := fun v hv ↦ by
    obtain ⟨hv₁, hv₂, hu⟩ := hcoord_bound v hv
    obtain ⟨hpos1, hneg2⟩ := hraw_signs _ _ _ hv₁ hv₂ hu
    refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
    · rw [hχ_val v hv i]; exact lt_trans (by linarith [hmin_pos]) (hpos1 i hi)
    · rw [hχ_val v hv i]; exact lt_trans (hneg2 i hi) (by linarith [hmin_pos])
    · change invMap (χ v) ∈ Metric.ball 0 δ; rw [hinv_left v hv]; exact hv
  have hinv_right : ∀ z ∈ V_open, χ (invMap z) = z := fun z ⟨⟨hz1, hz2⟩, hzb⟩ ↦ by
    have hc_inv : coord (invMap z) = invToTriple z := coord.apply_symm_apply _
    set u := z.1.1.ofLp q₀; set v₁ := (invToTriple z).1.1; set v₂ := (invToTriple z).1.2
    have hsum_z_s₁ : ∑ i ∈ s₁, z.1.1.ofLp i = 1 / 2 - max u 0 := by
      have hp : ∑ i : Fin (2 * n + 3), max (z.1.1.ofLp i) 0 = 1 / 2 := by
        have h1 : ∑ i : Fin (2 * n + 3), (posBary n z).1 i = 1 := by
          have h := Realization.sum_eq_one _ (posBary n z)
          rwa [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
            Finsupp.notMem_support_iff.mp hi] at h
        simp_rw [posBary_apply, ← Finset.mul_sum] at h1; linarith
      rw [sum_univ_split_three hdisj_xy hq₀_eq] at hp
      have h1 : ∑ i ∈ s₁, max (z.1.1.ofLp i) 0 = ∑ i ∈ s₁, z.1.1.ofLp i :=
        Finset.sum_congr rfl fun i hi ↦ max_eq_left (hz1 i hi).le
      have h2 : ∑ i ∈ s₂, max (z.1.1.ofLp i) 0 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ max_eq_right (hz2 i hi).le
      linarith
    have hsum_z_s₂ : ∑ i ∈ s₂, z.1.1.ofLp i = -(1 / 2) + max (-u) 0 := by
      have hn' : ∑ i : Fin (2 * n + 3), max (-z.1.1.ofLp i) 0 = 1 / 2 := by
        have h1 : ∑ i : Fin (2 * n + 3), (negBary n z).1 i = 1 := by
          have h := Realization.sum_eq_one _ (negBary n z)
          rwa [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
            Finsupp.notMem_support_iff.mp hi] at h
        simp_rw [negBary_apply, ← Finset.mul_sum] at h1; linarith
      rw [sum_univ_split_three hdisj_xy hq₀_eq] at hn'
      have h1 : ∑ i ∈ s₁, max (-z.1.1.ofLp i) 0 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ max_eq_right (neg_nonpos.mpr (hz1 i hi).le)
      have h2 : ∑ i ∈ s₂, max (-z.1.1.ofLp i) 0 = -∑ i ∈ s₂, z.1.1.ofLp i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ max_eq_left (neg_nonneg.mpr (hz2 i hi).le)
      linarith
    have hs1_cast : ∀ j : Fin n,
        chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u (P₁.es j.castSucc).1 =
          z.1.1.ofLp (P₁.es j.castSucc).1 := fun j ↦ by
      rw [chartRaw_s₁ _ _ _ (P₁.es j.castSucc).2, P₁.coord_eq v₁ j]
      have hT : (P₁.T v₁).ofLp j =
          2 * (z.1.1.ofLp (P₁.es j.castSucc).1 + max u 0 / (n + 1 : ℝ)) -
            x₀.1 (P₁.es j.castSucc).1 := by
        change (P₁.T (P₁.T.symm _)).ofLp j = _; rw [P₁.T.apply_symm_apply]
      rw [hT]; ring
    have hs2_cast : ∀ j : Fin n,
        chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u (P₂.es j.castSucc).1 =
          z.1.1.ofLp (P₂.es j.castSucc).1 := fun j ↦ by
      rw [chartRaw_s₂ hdisj_xy _ _ _ (P₂.es j.castSucc).2, P₂.coord_eq v₂ j]
      have hT : (P₂.T v₂).ofLp j =
          2 * (-z.1.1.ofLp (P₂.es j.castSucc).1 + max (-u) 0 / (n + 1 : ℝ)) -
            y₀.1 (P₂.es j.castSucc).1 := by
        change (P₂.T (P₂.T.symm _)).ofLp j = _; rw [P₂.T.apply_symm_apply]
      rw [hT]; ring
    have hs1_last : chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u (P₁.es (Fin.last n)).1 =
        z.1.1.ofLp (P₁.es (Fin.last n)).1 := by
      have h1 : ∑ k : Fin (n + 1), chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u (P₁.es k).1 = 1 / 2 - max u 0 :=
        (P₁.es.sum_comp (fun a : s₁ ↦ chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u a.1)).trans <|
          (Finset.sum_coe_sort s₁ _).trans
            (chartRaw_sum_s₁ hs₁_card P₁.sum_eq_one P₁.zero_off v₁ v₂ u)
      have h2 : ∑ k : Fin (n + 1), z.1.1.ofLp (P₁.es k).1 = 1 / 2 - max u 0 :=
        (P₁.es.sum_comp (fun a : s₁ ↦ z.1.1.ofLp a.1)).trans <|
          (Finset.sum_coe_sort s₁ _).trans hsum_z_s₁
      rw [Fin.sum_univ_castSucc] at h1 h2; simp_rw [hs1_cast] at h1; linarith
    have hs2_last : chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u (P₂.es (Fin.last n)).1 =
        z.1.1.ofLp (P₂.es (Fin.last n)).1 := by
      have h1 : ∑ k : Fin (n + 1), chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u (P₂.es k).1 =
          -(1 / 2) + max (-u) 0 :=
        (P₂.es.sum_comp (fun a : s₂ ↦ chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ u a.1)).trans <|
          (Finset.sum_coe_sort s₂ _).trans
            (chartRaw_sum_s₂ hdisj_xy hs₂_card P₂.sum_eq_one P₂.zero_off v₁ v₂ u)
      have h2 : ∑ k : Fin (n + 1), z.1.1.ofLp (P₂.es k).1 = -(1 / 2) + max (-u) 0 :=
        (P₂.es.sum_comp (fun a : s₂ ↦ z.1.1.ofLp a.1)).trans <|
          (Finset.sum_coe_sort s₂ _).trans hsum_z_s₂
      rw [Fin.sum_univ_castSucc] at h1 h2; simp_rw [hs2_cast] at h1; linarith
    apply Subtype.ext; apply Subtype.ext; ext i
    rw [hχ_val (invMap z) hzb i, hc_inv]
    rcases hpart i with hi | hi | rfl
    · refine Fin.lastCases (motive := fun k ↦ P₁.es.symm ⟨i, hi⟩ = k → _) ?_ (fun j ↦ ?_)
        (P₁.es.symm ⟨i, hi⟩) rfl
      · intro hk
        rw [show i = (P₁.es (Fin.last n)).1 by simpa using congrArg (fun a ↦ (P₁.es a).1) hk]
        exact hs1_last
      · intro hk
        rw [show i = (P₁.es j.castSucc).1 by simpa using congrArg (fun a ↦ (P₁.es a).1) hk]
        exact hs1_cast j
    · refine Fin.lastCases (motive := fun k ↦ P₂.es.symm ⟨i, hi⟩ = k → _) ?_ (fun j ↦ ?_)
        (P₂.es.symm ⟨i, hi⟩) rfl
      · intro hk
        rw [show i = (P₂.es (Fin.last n)).1 by simpa using congrArg (fun a ↦ (P₂.es a).1) hk]
        exact hs2_last
      · intro hk
        rw [show i = (P₂.es j.castSucc).1 by simpa using congrArg (fun a ↦ (P₂.es a).1) hk]
        exact hs2_cast j
    · exact chartRaw_q₀ hq₀_not1 hq₀_not2 v₁ v₂ u
  have hχ_cont :
      Continuous ((Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ).domRestrict χ) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hcv : Continuous (fun v : Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ ↦
        coord v.1) := coord.continuous.comp continuous_subtype_val
    have hc := continuous_chartRaw_vec hdisj_xy hq₀_eq P₁.cont P₂.cont
      (continuous_fst.comp (continuous_fst.comp hcv))
      (continuous_snd.comp (continuous_fst.comp hcv))
      (continuous_snd.comp hcv)
    exact hc.congr fun v ↦ by ext i; exact (hχ_val v.1 v.2 i).symm
  let e_chart : Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ ≃ₜ V_open :=
    { toFun := fun v ↦ ⟨χ v.1, hχ_mem_V v.1 v.2⟩
      invFun := fun z ↦ ⟨invMap z.1, z.2.2⟩
      left_inv := fun v ↦ Subtype.ext (hinv_left v.1 v.2)
      right_inv := fun z ↦ Subtype.ext (hinv_right z.1 z.2)
      continuous_toFun := hχ_cont.subtype_mk fun v ↦ hχ_mem_V v.1 v.2
      continuous_invFun := (hinv_cont.comp continuous_subtype_val).subtype_mk fun z ↦ z.2.2 }
  have hχ_emb : Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict χ) :=
    hV_open.isOpenEmbedding_subtypeVal.comp e_chart.isOpenEmbedding
  have hρ_diff : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ,
      skelExcess n (posBary n (χ v)) - skelExcess n (negBary n (χ v)) = 2 * (coord v).2 := by
    intro v hv
    obtain ⟨hv₁, hv₂, hu⟩ := hcoord_bound v hv
    obtain ⟨hpos1, hneg2⟩ := hraw_signs _ _ _ hv₁ hv₂ hu
    have hq_val : (χ v).1.1.ofLp q₀ = (coord v).2 := by
      rw [hχ_val v hv q₀, chartRaw_q₀ hq₀_not1 hq₀_not2]
    rw [← hq_val]
    exact skelExcess_diff_of_chartRaw hdisj_xy hq₀_eq hs₁_card hs₂_card hmin_pos
      (fun i hi ↦ by rw [hχ_val v hv i]; exact hpos1 i hi)
      (fun i hi ↦ by rw [hχ_val v hv i]; exact hneg2 i hi)
      (by rw [hq_val]; exact hu.le.trans (min_le_right _ _))
  have hφExt_u0 : ∀ (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (hv₁ : ‖v₁‖ < ρ) (hv₂ : ‖v₂‖ < ρ),
      φExt (posBary n (mkPoint v₁ v₂ 0 hv₁ hv₂ (by simpa using hρ_pos))) -
        φExt (negBary n (mkPoint v₁ v₂ 0 hv₁ hv₂ (by simpa using hρ_pos))) =
          P₁.A v₁ - P₂.A v₂ := by
    intro v₁ v₂ hv₁ hv₂
    have hv₁_r1 : v₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) P₁.r :=
      mem_ball_zero_iff.mpr (hv₁.trans_le
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hv₂_r2 : v₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) P₂.r :=
      mem_ball_zero_iff.mpr (hv₂.trans_le
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    set z_pt := mkPoint v₁ v₂ 0 hv₁ hv₂ (by simpa using hρ_pos)
    obtain ⟨hpos1, hneg2⟩ := hraw_signs v₁ v₂ 0 hv₁ hv₂ (by simpa using hρ_pos)
    have hpos_eq : ∀ i, (posBary n z_pt).1 i = P₁.ψ v₁ i := fun i ↦ by
      rw [posBary_apply]; change 2 * max (chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ 0 i) 0 = P₁.ψ v₁ i
      rcases hpart i with h1 | h2 | rfl
      · rw [chartRaw_s₁ _ _ _ h1]; simp only [max_self, zero_div, sub_zero]
        rw [max_eq_left (div_nonneg (P₁.pos_on_ball v₁ hv₁_r1 i h1).le zero_le_two)]; ring
      · rw [P₁.zero_off v₁ i (Finset.disjoint_right.mp hdisj_xy h2),
          max_eq_right (lt_trans (hneg2 i h2) (by linarith [hmin_pos])).le, mul_zero]
      · rw [P₁.zero_off v₁ i hq₀_not1, chartRaw_q₀ hq₀_not1 hq₀_not2]; simp
    have hneg_eq : ∀ i, (negBary n z_pt).1 i = P₂.ψ v₂ i := fun i ↦ by
      rw [negBary_apply]; change 2 * max (-chartRaw s₁ s₂ P₁.ψ P₂.ψ v₁ v₂ 0 i) 0 = P₂.ψ v₂ i
      rcases hpart i with h1 | h2 | rfl
      · rw [P₂.zero_off v₂ i (Finset.disjoint_left.mp hdisj_xy h1),
          max_eq_right (neg_nonpos.mpr (lt_trans (by linarith [hmin_pos]) (hpos1 i h1)).le),
          mul_zero]
      · rw [chartRaw_s₂ hdisj_xy _ _ _ h2]
        simp only [neg_zero, max_self, zero_div, add_zero, neg_neg]
        rw [max_eq_left (div_nonneg (P₂.pos_on_ball v₂ hv₂_r2 i h2).le zero_le_two)]; ring
      · rw [P₂.zero_off v₂ i hq₀_not2, chartRaw_q₀ hq₀_not1 hq₀_not2]; simp
    have hpos_card : (posBary n z_pt).1.support.card ≤ n + 1 :=
      (Finset.card_le_card fun i hi ↦ by
        rw [Finsupp.mem_support_iff, hpos_eq i] at hi
        by_contra hni; exact hi (P₁.zero_off v₁ i hni)).trans_eq hs₁_card
    have hneg_card : (negBary n z_pt).1.support.card ≤ n + 1 :=
      (Finset.card_le_card fun i hi ↦ by
        rw [Finsupp.mem_support_iff, hneg_eq i] at hi
        by_contra hni; exact hi (P₂.zero_off v₂ i hni)).trans_eq hs₂_card
    obtain ⟨px, hpx⟩ :
        posBary n z_pt ∈ Set.range (realizationMap ((SimplexTop n).skeleton_le n)) := by
      rw [range_realizationMap_skeleton]; exact hpos_card
    obtain ⟨py, hpy⟩ :
        negBary n z_pt ∈ Set.range (realizationMap ((SimplexTop n).skeleton_le n)) := by
      rw [range_realizationMap_skeleton]; exact hneg_card
    rw [← hpx, ← hpy, hExt px, hExt py,
      P₁.phi_eq v₁ hv₁_r1 px (fun i ↦ by rw [← hpos_eq i, ← hpx, realizationMap_val]),
      P₂.phi_eq v₂ hv₂_r2 py (fun i ↦ by rw [← hneg_eq i, ← hpy, realizationMap_val]), hφxy₀]
    abel
  obtain ⟨M, hM_apply⟩ := transverse_linearEquiv P₁.A P₂.A
    (by rw [P₁.range_A, P₂.range_A]; exact htrans)
  let shrink : unitInterval × EuclideanSpace ℝ (Fin (2 * n + 1)) → l1ZeroSphere n := fun p ↦
    if hv : p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ then
      let hb := hcoord_bound p.2 hv
      have hu' : |(1 - (p.1 : ℝ)) * (coord p.2).2| < ρ := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
        exact ((mul_le_mul_of_nonneg_right (by linarith [p.1.2.1]) (abs_nonneg _)).trans_eq
          (one_mul _)).trans_lt hb.2.2
      mkPoint (coord p.2).1.1 (coord p.2).1.2 ((1 - (p.1 : ℝ)) * (coord p.2).2) hb.1 hb.2.1 hu'
    else z₀
  have hshrink_val : ∀ (t : unitInterval) (v : EuclideanSpace ℝ (Fin (2 * n + 1))),
      v ∈ Metric.ball 0 δ → ∀ i : Fin (2 * n + 3),
        (shrink (t, v)).1.1.ofLp i =
          chartRaw s₁ s₂ P₁.ψ P₂.ψ (coord v).1.1 (coord v).1.2 ((1 - (t : ℝ)) * (coord v).2) i :=
    fun t v hv i ↦ by simp only [shrink, dite_eq_left hv, mkPoint]
  let H : unitInterval × EuclideanSpace ℝ (Fin (2 * n + 1)) →
      EuclideanSpace ℝ (Fin (2 * n + 1)) := fun p ↦
    (splitProdEquiv n).symm
      (φExt (posBary n (shrink p)) - φExt (negBary n (shrink p)), 2 * (coord p.2).2)
  have hshrink_cont : ContinuousOn shrink (Set.univ ×ˢ Metric.ball 0 δ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hp1 : Continuous (fun p : ↥((Set.univ : Set unitInterval) ×ˢ Metric.ball
        (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ) ↦ (p.1.1 : ℝ)) :=
      (continuous_subtype_val : Continuous fun t : unitInterval ↦ (t : ℝ)).comp
        (continuous_fst.comp continuous_subtype_val)
    have hp2 := coord.continuous.comp (continuous_snd.comp
      (continuous_subtype_val : Continuous fun p : ↥((Set.univ : Set unitInterval) ×ˢ Metric.ball
        (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ) ↦ p.1))
    have hc := continuous_chartRaw_vec hdisj_xy hq₀_eq P₁.cont P₂.cont
      (continuous_fst.comp (continuous_fst.comp hp2))
      (continuous_snd.comp (continuous_fst.comp hp2))
      (((continuous_const (y := (1 : ℝ))).sub hp1).mul (continuous_snd.comp hp2))
    exact hc.congr fun p ↦ by ext i; exact (hshrink_val p.1.1 p.1.2 p.2.2 i).symm
  have hH_cont : ContinuousOn H (Set.univ ×ˢ Metric.ball 0 δ) :=
    (splitProdEquiv n).symm.continuous.comp_continuousOn <|
      (((hφExt_cont.comp (continuous_posBary n)).comp_continuousOn hshrink_cont).sub
        ((hφExt_cont.comp (continuous_negBary n)).comp_continuousOn hshrink_cont)).prodMk
        (continuous_const.mul
          ((continuous_snd.comp coord.continuous).comp continuous_snd)).continuousOn
  refine ⟨δ, χ, M, H, hδ_pos, hχ_emb, hχ0, hH_cont, ?_, ?_, ?_⟩
  · intro v hv
    have hsh0 : shrink (0, v) = χ v := by
      apply Subtype.ext; apply Subtype.ext; ext i
      rw [hshrink_val 0 v hv i, hχ_val v hv i]; simp
    change (splitProdEquiv n).symm
        (φExt (posBary n (shrink (0, v))) - φExt (negBary n (shrink (0, v))), 2 * (coord v).2) = _
    rw [oddDoublePointMap_def, hsh0, ← hρ_diff v hv]
  · intro v hv
    have hb := hcoord_bound v hv
    have hsh1 : shrink (1, v) = mkPoint (coord v).1.1 (coord v).1.2 0 hb.1 hb.2.1
        (by simpa using hρ_pos) := by
      apply Subtype.ext; apply Subtype.ext; ext i
      rw [hshrink_val 1 v hv i]; simp [mkPoint]
    change (splitProdEquiv n).symm
        (φExt (posBary n (shrink (1, v))) - φExt (negBary n (shrink (1, v))), 2 * (coord v).2) = _
    rw [hsh1, hφExt_u0 _ _ hb.1 hb.2.1, hM_apply]
  · intro t v hv hv0 hH0
    have hp : (φExt (posBary n (shrink (t, v))) - φExt (negBary n (shrink (t, v))),
        2 * (coord v).2) = 0 := by
      simpa [H] using congrArg (splitProdEquiv n) hH0
    have hu0 : (coord v).2 = 0 := by
      have h2 := congrArg Prod.snd hp; change 2 * (coord v).2 = 0 at h2; linarith
    have hb := hcoord_bound v hv
    have hsh : shrink (t, v) = mkPoint (coord v).1.1 (coord v).1.2 0 hb.1 hb.2.1
        (by simpa using hρ_pos) := by
      apply Subtype.ext; apply Subtype.ext; ext i
      rw [hshrink_val t v hv i]
      change chartRaw s₁ s₂ P₁.ψ P₂.ψ (coord v).1.1 (coord v).1.2
          ((1 - (t : ℝ)) * (coord v).2) i =
        chartRaw s₁ s₂ P₁.ψ P₂.ψ (coord v).1.1 (coord v).1.2 0 i
      rw [hu0, mul_zero]
    have hA0 : P₁.A (coord v).1.1 - P₂.A (coord v).1.2 = 0 := by
      have h1 := congrArg Prod.fst hp
      change φExt (posBary n (shrink (t, v))) - φExt (negBary n (shrink (t, v))) = 0 at h1
      rwa [hsh, hφExt_u0 _ _ hb.1 hb.2.1] at h1
    have hMv0 : M v = 0 := by rw [hM_apply, hA0, hu0, mul_zero]; exact map_zero _
    exact hv0 (M.injective (hMv0.trans (map_zero M).symm))

end LocalChartAndHomotopy

/-! ### 4. Bijection between antipodal zero pairs and the van Kampen double-point sum -/

section ZeroPairBijection

private lemma exists_antipodalZeroRep_card_eq {n : ℕ}
    {φ : (SimplexSkel n).Realization → EuclideanSpace ℝ (Fin (2 * n))}
    {φExt : (SimplexTop n).Realization → EuclideanSpace ℝ (Fin (2 * n))}
    (hExt : ∀ x : (SimplexSkel n).Realization,
      φExt (realizationMap ((SimplexTop n).skeleton_le n) x) = φ x)
    (hφ : IsGenericPLImmersion n (SimplexSkel n) φ) :
    ∃ Z₀ : Finset (l1ZeroSphere n),
      (∀ z ∈ Z₀, oddDoublePointMap n φExt z = 0) ∧
      (∀ z ∈ Z₀, l1ZeroSphereInv n z ∉ Z₀) ∧
      (∀ z, oddDoublePointMap n φExt z = 0 → z ∈ Z₀ ∨ l1ZeroSphereInv n z ∈ Z₀) ∧
      Z₀.card = vanKampenDoublePointSum n (SimplexSkel n) φ := by
  classical
  let incl := realizationMap ((SimplexTop n).skeleton_le n)
  let pairs := disjointNSimplexPairs n (SimplexSkel n)
  have hrep : ∀ p : pairs, ∃ s s' : Finset (Fin (2 * n + 3)),
      p.1 = s(s, s') ∧ s.card = n + 1 ∧ s'.card = n + 1 ∧ Disjoint s s' := fun p ↦ by
    obtain ⟨s, s', hs⟩ : ∃ s s', s(s, s') = p.1 := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) p.1
    have hm := mem_disjointNSimplexPairs_mk.mp (hs ▸ p.2)
    exact ⟨s, s', hs.symm, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
  let fstSimp : pairs → Finset (Fin (2 * n + 3)) := fun p ↦ (hrep p).choose
  let sndSimp : pairs → Finset (Fin (2 * n + 3)) := fun p ↦ (hrep p).choose_spec.choose
  have hp_eq : ∀ p : pairs, p.1 = s(fstSimp p, sndSimp p) := fun p ↦
    (hrep p).choose_spec.choose_spec.1
  have hp_c1 : ∀ p : pairs, (fstSimp p).card = n + 1 := fun p ↦
    (hrep p).choose_spec.choose_spec.2.1
  have hp_c2 : ∀ p : pairs, (sndSimp p).card = n + 1 := fun p ↦
    (hrep p).choose_spec.choose_spec.2.2.1
  have hp_disj : ∀ p : pairs, Disjoint (fstSimp p) (sndSimp p) := fun p ↦
    (hrep p).choose_spec.choose_spec.2.2.2
  have hp_mem1 : ∀ p : pairs, fstSimp p ∈ SimplexSkel n := fun p ↦
    (mem_disjointNSimplexPairs_mk.mp (hp_eq p ▸ p.2)).1
  have hp_mem2 : ∀ p : pairs, sndSimp p ∈ SimplexSkel n := fun p ↦
    (mem_disjointNSimplexPairs_mk.mp (hp_eq p ▸ p.2)).2.1
  have hfin_dp : ∀ p : pairs, (doublePointSet φ (fstSimp p) (sndSimp p)).Finite := fun p ↦
    finite_doublePointSet_of_isGenericPLImmersion hφ (hp_mem1 p) (hp_mem2 p)
      (hp_c1 p) (hp_c2 p) (hp_disj p)
  have hdisj_xy : ∀ (p : pairs) (xy : doublePointSet φ (fstSimp p) (sndSimp p)),
      Disjoint (incl xy.1.1).1.support (incl xy.1.2).1.support := fun p xy ↦ by
    have hmem := mem_doublePointSet.mp xy.2
    rw [realizationMap_val, realizationMap_val]
    exact Disjoint.mono hmem.1 hmem.2.1 (hp_disj p)
  let pairToSphere : ∀ p : pairs, doublePointSet φ (fstSimp p) (sndSimp p) → l1ZeroSphere n :=
    fun p xy ↦ (l1ZeroSphere_of_disjoint_bary n (hdisj_xy p xy)).choose
  have hpair_pos : ∀ (p : pairs) (xy : doublePointSet φ (fstSimp p) (sndSimp p)),
      posBary n (pairToSphere p xy) = incl xy.1.1 := fun p xy ↦
    (l1ZeroSphere_of_disjoint_bary n (hdisj_xy p xy)).choose_spec.1.1
  have hpair_neg : ∀ (p : pairs) (xy : doublePointSet φ (fstSimp p) (sndSimp p)),
      negBary n (pairToSphere p xy) = incl xy.1.2 := fun p xy ↦
    (l1ZeroSphere_of_disjoint_bary n (hdisj_xy p xy)).choose_spec.1.2
  let Z_of : pairs → Finset (l1ZeroSphere n) := fun p ↦
    (hfin_dp p).toFinset.attach.image fun xy ↦
      pairToSphere p ⟨xy.1, (hfin_dp p).mem_toFinset.mp xy.2⟩
  have hZ_of_card : ∀ p : pairs, (Z_of p).card = doublePointCount φ (fstSimp p) (sndSimp p) := by
    intro p
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, doublePointCount_def, Set.ncard_eq_toFinset_card _ (hfin_dp p)]
    · intro a b hab
      apply Subtype.ext; apply Prod.ext
      · exact realizationMap_injective _ (by
          have h := congrArg (posBary n) hab; simpa [hpair_pos] using h)
      · exact realizationMap_injective _ (by
          have h := congrArg (negBary n) hab; simpa [hpair_neg] using h)
  have hZ_of_supp : ∀ (p : pairs) (z : l1ZeroSphere n), z ∈ Z_of p →
      (posBary n z).1.support = fstSimp p ∧ (negBary n z).1.support = sndSimp p := by
    intro p z hz
    obtain ⟨xy, _, rfl⟩ := Finset.mem_image.mp hz
    have hxy := (hfin_dp p).mem_toFinset.mp xy.2
    obtain ⟨hs1, hs2⟩ := support_eq_of_mem_doublePointSet_of_isGenericPLImmersion hφ
      (hp_c1 p) (hp_c2 p) (hp_disj p) hxy
    rw [hpair_pos, hpair_neg, realizationMap_val, realizationMap_val]
    exact ⟨hs1, hs2⟩
  have hZ_of_disj : ∀ p q : pairs, p ≠ q → Disjoint (Z_of p) (Z_of q) := by
    intro p q hpq; rw [Finset.disjoint_left]; intro z hzp hzq
    obtain ⟨hp1, hp2⟩ := hZ_of_supp p z hzp
    obtain ⟨hq1, hq2⟩ := hZ_of_supp q z hzq
    apply hpq; apply Subtype.ext; rw [hp_eq p, hp_eq q, ← hp1, ← hp2, hq1, hq2]
  let Z₀ : Finset (l1ZeroSphere n) := Finset.univ.biUnion Z_of
  refine ⟨Z₀, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨xy, _, rfl⟩ := Finset.mem_image.mp hzp
    have hxy := (hfin_dp p).mem_toFinset.mp xy.2
    exact (oddDoublePointMap_eq_zero_iff n hExt _).mpr
      ⟨xy.1.1, xy.1.2, (hpair_pos p ⟨xy.1, hxy⟩).symm, (hpair_neg p ⟨xy.1, hxy⟩).symm,
        (mem_doublePointSet.mp hxy).2.2⟩
  · intro z hz hinv
    obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨q, _, hzq⟩ := Finset.mem_biUnion.mp hinv
    obtain ⟨hp1, hp2⟩ := hZ_of_supp p z hzp
    obtain ⟨hq1, hq2⟩ := hZ_of_supp q (l1ZeroSphereInv n z) hzq
    rw [posBary_inv] at hq1; rw [negBary_inv] at hq2
    have hpq : p = q := Subtype.ext (by
      rw [hp_eq p, hp_eq q, ← hp1, ← hp2, hq1, hq2, Sym2.eq_swap])
    subst hpq
    have hEq : fstSimp p = sndSimp p := hp1.symm.trans hq2
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hp_c1 p]; omega)
    exact Finset.disjoint_left.mp (hp_disj p) hv (hEq ▸ hv)
  · intro z hz0
    obtain ⟨x, y, hx, hy, hφxy⟩ := (oddDoublePointMap_eq_zero_iff n hExt z).mp hz0
    have hdisj : Disjoint x.1.support y.1.support := by
      have h := disjoint_support_posBary_negBary n z
      rwa [← hx, ← hy, realizationMap_val, realizationMap_val] at h
    have hne : x ≠ y := fun heq ↦ by
      have hne_s : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
        have h := Realization.sum_eq_one (SimplexSkel n) x; rw [h0] at h; simp at h
      obtain ⟨v, hv⟩ := hne_s
      exact Finset.disjoint_left.mp hdisj hv (heq ▸ hv)
    obtain ⟨_, S, _, _, _, hS_double⟩ := isGenericPLImmersion_iff.mp hφ
    obtain ⟨_, _, hx_c, hy_c, _, _⟩ := hS_double x y hne hφxy
    have hp_mem : s(x.1.support, y.1.support) ∈ pairs :=
      mem_disjointNSimplexPairs_mk.mpr ⟨support_mem _ x, support_mem _ y, hx_c, hy_c, hdisj⟩
    let p : pairs := ⟨s(x.1.support, y.1.support), hp_mem⟩
    rcases Sym2.eq_iff.mp (hp_eq p) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, ?_⟩
      have hdp : (x, y) ∈ doublePointSet φ (fstSimp p) (sndSimp p) :=
        mem_doublePointSet.mpr ⟨h1.subset, h2.subset, hφxy⟩
      refine Finset.mem_image.mpr ⟨⟨(x, y), (hfin_dp p).mem_toFinset.mpr hdp⟩,
        Finset.mem_attach _ _, ?_⟩
      have hdisj' : Disjoint (incl x).1.support (incl y).1.support := by
        rwa [realizationMap_val, realizationMap_val]
      exact (l1ZeroSphere_of_disjoint_bary n hdisj').unique
        ⟨hpair_pos p ⟨(x, y), hdp⟩, hpair_neg p ⟨(x, y), hdp⟩⟩ ⟨hx.symm, hy.symm⟩
    · right
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, ?_⟩
      have hdp : (y, x) ∈ doublePointSet φ (fstSimp p) (sndSimp p) :=
        mem_doublePointSet.mpr ⟨h2.subset, h1.subset, hφxy.symm⟩
      refine Finset.mem_image.mpr ⟨⟨(y, x), (hfin_dp p).mem_toFinset.mpr hdp⟩,
        Finset.mem_attach _ _, ?_⟩
      have hdisj' : Disjoint (incl y).1.support (incl x).1.support := by
        rw [realizationMap_val, realizationMap_val]; exact hdisj.symm
      exact (l1ZeroSphere_of_disjoint_bary n hdisj').unique
        ⟨hpair_pos p ⟨(y, x), hdp⟩, hpair_neg p ⟨(y, x), hdp⟩⟩
        ⟨(posBary_inv n z).trans hy.symm, (negBary_inv n z).trans hx.symm⟩
  · rw [Finset.card_biUnion fun p _ q _ hpq ↦ hZ_of_disj p q hpq, vanKampenDoublePointSum_def,
      ← Finset.sum_coe_sort pairs]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hZ_of_card p, hp_eq p, Sym2.lift_mk]

end ZeroPairBijection

/-! ### 5. Main Van Kampen--Flores theorems for the `n`-skeleton of `Δ^{2n + 2}` -/

section MainTheorems

/-- **Van Kampen--Flores mod-`2` double-point parity theorem for `σ_{2n+2}^n`**:
for every `n : ℕ` and every generic PL immersion `φ` of the `n`-skeleton of `Δ^{2n + 2}`
into `EuclideanSpace ℝ (Fin (2 * n))`, the van Kampen double-point sum over unordered pairs of
disjoint `n`-simplices equals `1` in `ZMod 2`. -/
theorem vanKampenDoublePointSum_simplexSkeleton_zmod2 {n : ℕ}
    {φ : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization →
      EuclideanSpace ℝ (Fin (2 * n))}
    (hφ : IsGenericPLImmersion n ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n) φ) :
    (vanKampenDoublePointSum n
      ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n) φ : ZMod 2) = 1 := by
  obtain ⟨φExt, hφExt_cont, hExt⟩ := exists_tietze_extension_simplexSkeleton n hφ.continuous
  obtain ⟨Z₀, hZ₀_zero, hZ₀_asym, hZ₀_cover, hZ₀_card⟩ :=
    exists_antipodalZeroRep_card_eq hExt hφ
  rw [← hZ₀_card]
  exact card_antipodalZeroPairs_zmod2_eq_one_of_localLinearHomotopy
    (l1ZeroSphereHomeomorphSphere n)
    (l1ZeroSphereHomeomorphSphere_odd n)
    (continuous_oddDoublePointMap n hφExt_cont)
    (oddDoublePointMap_inv n φExt)
    Z₀ hZ₀_zero hZ₀_asym hZ₀_cover
    fun z₀ hz₀ ↦ exists_local_linear_homotopy_at_zero hφExt_cont hExt hφ (hZ₀_zero z₀ hz₀)

/-- **Van Kampen--Flores odd double-point parity theorem for `σ_{2n+2}^n`**:
for every `n : ℕ` and every generic PL immersion `φ` of the `n`-skeleton of `Δ^{2n + 2}`
into `EuclideanSpace ℝ (Fin (2 * n))`, the van Kampen double-point sum is odd. -/
theorem odd_vanKampenDoublePointSum_simplexSkeleton {n : ℕ}
    {φ : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization →
      EuclideanSpace ℝ (Fin (2 * n))}
    (hφ : IsGenericPLImmersion n ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n) φ) :
    Odd (vanKampenDoublePointSum n
      ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n) φ) := by
  have hz := vanKampenDoublePointSum_simplexSkeleton_zmod2 hφ
  rw [Nat.odd_iff]
  have h2 : ((vanKampenDoublePointSum n (SimplexSkel n) φ % 2 : ℕ) : ZMod 2) = 1 := by
    simpa [ZMod.natCast_mod] using hz
  have hlt : vanKampenDoublePointSum n (SimplexSkel n) φ % 2 < 2 := Nat.mod_lt _ two_pos
  interval_cases h : vanKampenDoublePointSum n (SimplexSkel n) φ % 2
  · simp at h2
  · rfl

private lemma isCompact_simplexSub {ι : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) (t : Finset ι) :
    IsCompact {x : K.Realization | x.1.support ⊆ t} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hclosed : IsClosed {x : K.Realization | x.1.support ⊆ t} := by
    have heq : {x : K.Realization | x.1.support ⊆ t} =
        ⋂ i ∈ tᶜ, {x : K.Realization | x.1 i = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_compl, Finset.subset_iff,
        Finsupp.mem_support_iff]
      exact ⟨fun h i hi ↦ by_contra fun hx ↦ hi (h hx),
        fun h i hi ↦ by_contra fun ht ↦ hi (h i ht)⟩
    rw [heq]
    exact isClosed_biInter fun i _ ↦ isClosed_eq
      ((continuous_apply i).comp K.continuous_realization_coe) continuous_const
  exact hclosed.isCompact

private lemma exists_pos_sep_disjoint_simplices {ι : Type*} [Finite ι]
    {K : AbstractSimplicialComplex ι} {E : Type*} [NormedAddCommGroup E]
    {f : K.Realization → E} (hf : Topology.IsEmbedding f)
    {s₀ s₀' : Finset ι} (hdisj : Disjoint s₀ s₀') :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : K.Realization, x.1.support ⊆ s₀ → y.1.support ⊆ s₀' → δ ≤ ‖f x - f y‖ := by
  have hdisj_img : Disjoint (f '' {x : K.Realization | x.1.support ⊆ s₀})
      (f '' {y : K.Realization | y.1.support ⊆ s₀'}) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq := hf.injective hxy
    have hne : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
      have hs := Realization.sum_eq_one K x; rw [h0, Finsupp.sum_zero_index] at hs
      exact zero_ne_one hs
    obtain ⟨v, hv⟩ := hne
    exact Finset.disjoint_left.mp hdisj (hx hv) (hy (heq ▸ hv))
  have hK1 : IsCompact (f '' {x : K.Realization | x.1.support ⊆ s₀}) :=
    (isCompact_simplexSub K s₀).image hf.continuous
  have hK2 : IsCompact (f '' {y : K.Realization | y.1.support ⊆ s₀'}) :=
    (isCompact_simplexSub K s₀').image hf.continuous
  by_cases h1 : (f '' {x : K.Realization | x.1.support ⊆ s₀}).Nonempty
  · by_cases h2 : (f '' {y : K.Realization | y.1.support ⊆ s₀'}).Nonempty
    · obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hmin⟩ :=
        (hK1.prod hK2).exists_isMinOn (h1.prod h2) continuous_dist.continuousOn
      have hpq : p ≠ q := fun heq ↦ Set.disjoint_left.mp hdisj_img hp (heq ▸ hq)
      exact ⟨dist p q, dist_pos.mpr hpq, fun x y hxs hys' ↦ by
        have hm := hmin (a := (f x, f y)) ⟨⟨x, hxs, rfl⟩, ⟨y, hys', rfl⟩⟩
        simpa [dist_eq_norm] using hm⟩
    · exact ⟨1, zero_lt_one, fun _ y _ hys' ↦ (h2 ⟨f y, y, hys', rfl⟩).elim⟩
  · exact ⟨1, zero_lt_one, fun x _ hxs _ ↦ (h1 ⟨f x, x, hxs, rfl⟩).elim⟩

/-- **Van Kampen--Flores non-embeddability theorem for `σ_{2n+2}^n`**:
for every `n ≥ 1`, there is no topological embedding of the geometric realization of the
`n`-skeleton of the `(2 * n + 2)`-simplex into `EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem not_exists_isEmbedding_simplexSkeleton {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ f : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization →
        EuclideanSpace ℝ (Fin (2 * n)),
      Topology.IsEmbedding f := by
  classical
  rintro ⟨f, hf⟩
  let K := SimplexSkel n
  let pairs := disjointNSimplexPairs n K
  have hpair_sep : ∀ p : pairs,
      ∃ δ : ℝ, 0 < δ ∧
        ∀ s s' : Finset (Fin (2 * n + 3)), p.1 = s(s, s') →
          ∀ x y : K.Realization, x.1.support ⊆ s → y.1.support ⊆ s' → δ ≤ ‖f x - f y‖ := by
    intro p
    obtain ⟨s₀, s₀', hp_eq⟩ : ∃ s₀ s₀', s(s₀, s₀') = p.1 := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) p.1
    have hm := mem_disjointNSimplexPairs_mk.mp (hp_eq ▸ p.2)
    obtain ⟨δp, hδp_pos, hδp_le⟩ := exists_pos_sep_disjoint_simplices hf hm.2.2.2.2
    refine ⟨δp, hδp_pos, fun s s' hss' x y hxs hys' ↦ ?_⟩
    rcases Sym2.eq_iff.mp (hp_eq.trans hss') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hδp_le x y hxs hys'
    · simpa [norm_sub_rev] using hδp_le y x hys' hxs
  let δ : ℝ :=
    if hne : (Finset.univ : Finset pairs).Nonempty then
      (Finset.univ : Finset pairs).inf' hne fun p ↦ (hpair_sep p).choose
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; exact fun p _ ↦ (hpair_sep p).choose_spec.1
    · exact zero_lt_one
  have hdim : ∀ s_face ∈ K, s_face.card ≤ n + 1 := fun _ hs ↦ (mem_skeleton.mp hs).2
  obtain ⟨φ, hφ_gen, hφ_near⟩ := exists_isGenericPLImmersion_near hn hdim hf.continuous
    (half_pos hδ_pos)
  have hsum_zero : vanKampenDoublePointSum n K φ = 0 := by
    rw [vanKampenDoublePointSum_def]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨s, s', rfl⟩ : ∃ s s', s(s, s') = p := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) p
    rw [Sym2.lift_mk]; change doublePointCount φ s s' = 0; rw [doublePointCount_def]
    have hempty : doublePointSet φ s s' = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_doublePointSet, mem_empty_iff_false, iff_false]
      rintro ⟨hxs, hys', hφeq⟩
      let q : pairs := ⟨s(s, s'), hp⟩
      have hδ_le : δ ≤ (hpair_sep q).choose := by
        have hne : (Finset.univ : Finset pairs).Nonempty := ⟨q, Finset.mem_univ _⟩
        simp only [δ, dite_eq_left hne]
        exact Finset.inf'_le (f := fun p : pairs ↦ (hpair_sep p).choose) (Finset.mem_univ q)
      have hsep := (hpair_sep q).choose_spec.2 s s' rfl x y hxs hys'
      have htri : ‖f x - f y‖ ≤ ‖φ x - f x‖ + ‖φ y - f y‖ := by
        rw [show f x - f y = (f x - φ x) + (φ y - f y) by rw [hφeq]; abel,
          ← norm_neg (φ x - f x), neg_sub]
        exact norm_add_le _ _
      linarith [hφ_near x, hφ_near y]
    rw [hempty, Set.ncard_empty]
  have hodd := odd_vanKampenDoublePointSum_simplexSkeleton hφ_gen
  rw [hsum_zero] at hodd
  exact Nat.not_odd_zero hodd

end MainTheorems

end AlgebraicTopology
