module

public import PaperLib.Geometry.BoundedSymmetricDomain.HarishChandraPolydisk
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Binary `L²` Product Jordan Triples and Harish-Chandra Domains

Orthogonal `L²` direct-product positive Hermitian Jordan triples `Complex.prodJordanTriple` on
`WithLp 2 (E₁ × E₂)`, equal-genus binary product Harish-Chandra bounded symmetric domains
`Complex.prodHarishChandraDomain`, spin-element reducibility
`Complex.not_isIrreducible_prodHarishChandraDomain`, and non-tautology witnesses for
`PaperLib.Complex.HarishChandraDomain.IsIrreducible`.

## Main declarations

* `Complex.prodJordanTriple`, `Complex.prodJordanTriple_triple_fst`,
  `Complex.prodJordanTriple_triple_snd`.
* `Complex.prodHarishChandraDomain`, `Complex.not_isIrreducible_prodHarishChandraDomain`,
  `Complex.exists_not_isIrreducible_harishChandraDomain_witness`.
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace Complex

open PaperLib.Complex

section BinaryProduct

private lemma withLp_prod_ext {E₁ E₂ : Type*} {x y : WithLp 2 (E₁ × E₂)} (h₁ : x.fst = y.fst)
    (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (E₁ × E₂)).injective (Prod.ext h₁ h₂)

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

private lemma withLp_prod_norm_sq (x : WithLp 2 (E₁ × E₂)) :
    ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
  have h := congrArg Complex.re (WithLp.prod_inner_apply (𝕜 := ℂ) x x)
  simpa [inner_self_eq_norm_sq_to_K, ← ofReal_pow, WithLp.ofLp_fst, WithLp.ofLp_snd] using h

private def mkProdTriple {V : Type*} [AddCommMonoid V] [Module ℂ V] (f : V → V → V → V)
    (ha₁ : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (hs₁ : ∀ (c : ℂ) u v w, f (c • u) v w = c • f u v w)
    (ha₂ : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (hs₂ : ∀ (c : ℂ) u v w, f u (c • v) w = starRingEnd ℂ c • f u v w)
    (ha₃ : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (hs₃ : ∀ (c : ℂ) u v w, f u v (c • w) = c • f u v w) : V →ₗ[ℂ] V →ₗ⋆[ℂ] V →ₗ[ℂ] V where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ f u v w, map_add' := ha₃ u v, map_smul' := fun c w ↦ hs₃ c u v w }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ ha₂ u v₁ v₂ w
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ hs₂ c u v w }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ha₁ u₁ u₂ v w
  map_smul' c u := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ hs₁ c u v w

/-- Orthogonal `L²` direct-product positive Hermitian Jordan triple on `WithLp 2 (E₁ × E₂)`. -/
noncomputable def prodJordanTriple (J₁ : HermitianJordanTriple E₁)
    (J₂ : HermitianJordanTriple E₂) : HermitianJordanTriple (WithLp 2 (E₁ × E₂)) where
  triple := mkProdTriple
    (fun u v w ↦ WithLp.toLp 2 (J₁.triple u.fst v.fst w.fst, J₂.triple u.snd v.snd w.snd))
    (fun _ _ _ _ ↦ withLp_prod_ext
      (by simp only [WithLp.toLp_fst, WithLp.add_fst, map_add, LinearMap.add_apply])
      (by simp only [WithLp.toLp_snd, WithLp.add_snd, map_add, LinearMap.add_apply]))
    (fun _ _ _ _ ↦ withLp_prod_ext
      (by simp only [WithLp.toLp_fst, WithLp.smul_fst, map_smul, LinearMap.smul_apply])
      (by simp only [WithLp.toLp_snd, WithLp.smul_snd, map_smul, LinearMap.smul_apply]))
    (fun _ _ _ _ ↦ withLp_prod_ext
      (by simp only [WithLp.toLp_fst, WithLp.add_fst, map_add, LinearMap.add_apply])
      (by simp only [WithLp.toLp_snd, WithLp.add_snd, map_add, LinearMap.add_apply]))
    (fun _ _ _ _ ↦ withLp_prod_ext
      (by simp only [WithLp.toLp_fst, WithLp.smul_fst, map_smulₛₗ, LinearMap.smul_apply])
      (by simp only [WithLp.toLp_snd, WithLp.smul_snd, map_smulₛₗ, LinearMap.smul_apply]))
    (fun _ _ _ _ ↦ withLp_prod_ext
      (by simp only [WithLp.toLp_fst, WithLp.add_fst, map_add])
      (by simp only [WithLp.toLp_snd, WithLp.add_snd, map_add]))
    (fun _ _ _ _ ↦ withLp_prod_ext
      (by simp only [WithLp.toLp_fst, WithLp.smul_fst, map_smul])
      (by simp only [WithLp.toLp_snd, WithLp.smul_snd, map_smul]))
  triple_symm u v w := withLp_prod_ext (J₁.triple_symm _ _ _) (J₂.triple_symm _ _ _)
  jordan_triple_id u v x y z := withLp_prod_ext
    (J₁.jordan_triple_id _ _ _ _ _) (J₂.jordan_triple_id _ _ _ _ _)
  inner_triple_left u v x y := by
    change inner ℂ (WithLp.toLp 2 (J₁.triple u.fst v.fst x.fst, J₂.triple u.snd v.snd x.snd)) y =
      inner ℂ x (WithLp.toLp 2 (J₁.triple v.fst u.fst y.fst, J₂.triple v.snd u.snd y.snd))
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      J₁.inner_triple_left, J₂.inner_triple_left]
  re_inner_triple_self_nonneg u x := by
    change 0 ≤ (inner ℂ x (WithLp.toLp 2 _)).re
    rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.toLp_fst,
      WithLp.toLp_snd, add_re]
    exact add_nonneg (J₁.re_inner_triple_self_nonneg _ _) (J₂.re_inner_triple_self_nonneg _ _)
  triple_self_eq_zero u hu := withLp_prod_ext
    (J₁.triple_self_eq_zero u.fst (congrArg WithLp.fst hu))
    (J₂.triple_self_eq_zero u.snd (congrArg WithLp.snd hu))

@[simp, grind =] theorem prodJordanTriple_triple_fst (J₁ : HermitianJordanTriple E₁)
    (J₂ : HermitianJordanTriple E₂) (u v w : WithLp 2 (E₁ × E₂)) :
    ((prodJordanTriple J₁ J₂).triple u v w).fst = J₁.triple u.fst v.fst w.fst := by rfl

@[simp, grind =] theorem prodJordanTriple_triple_snd (J₁ : HermitianJordanTriple E₁)
    (J₂ : HermitianJordanTriple E₂) (u v w : WithLp 2 (E₁ × E₂)) :
    ((prodJordanTriple J₁ J₂).triple u v w).snd = J₂.triple u.snd v.snd w.snd := by rfl

section FiniteDimProd

variable [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂]

private lemma prod_unitTripotent_pure (D₁ : HarishChandraDomain E₁) (D₂ : HarishChandraDomain E₂)
    {e : WithLp 2 (E₁ × E₂)} (he : (prodJordanTriple D₁.jordan D₂.jordan).IsUnitTripotent e) :
    (e.snd = 0 ∧ D₁.jordan.IsUnitTripotent e.fst) ∨
      (e.fst = 0 ∧ D₂.jordan.IsUnitTripotent e.snd) := by
  have hnorm : ‖e.fst‖ ^ 2 + ‖e.snd‖ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he.norm_eq_one; rwa [one_pow, withLp_prod_norm_sq] at h
  have ht1 : D₁.jordan.triple e.fst e.fst e.fst = (2 : ℂ) • e.fst := by
    simpa using congrArg WithLp.fst he.triple_self
  have ht2 : D₂.jordan.triple e.snd e.snd e.snd = (2 : ℂ) • e.snd := by
    simpa using congrArg WithLp.snd he.triple_self
  by_cases h2 : e.snd = 0
  · refine Or.inl ⟨h2, D₁.jordan.isUnitTripotent_iff.mpr ⟨?_, ht1⟩⟩
    rw [h2, norm_zero, zero_pow two_ne_zero, add_zero] at hnorm; nlinarith [norm_nonneg e.fst]
  · have h1 : e.fst = 0 := by
      by_contra h1
      linarith [D₁.one_le_norm_sq_of_triple_self_eq_two_smul h1 ht1,
        D₂.one_le_norm_sq_of_triple_self_eq_two_smul h2 ht2]
    refine Or.inr ⟨h1, D₂.jordan.isUnitTripotent_iff.mpr ⟨?_, ht2⟩⟩
    rw [h1, norm_zero, zero_pow two_ne_zero, zero_add] at hnorm; nlinarith [norm_nonneg e.snd]

private lemma prod_card_le_rank (D₁ : HarishChandraDomain E₁) (D₂ : HarishChandraDomain E₂)
    {m : ℕ} (e : Fin m → WithLp 2 (E₁ × E₂))
    (he : ∀ i, (prodJordanTriple D₁.jordan D₂.jordan).IsUnitTripotent (e i))
    (horth : ∀ i j, i ≠ j → (prodJordanTriple D₁.jordan D₂.jordan).IsBoxOrthogonal (e i) (e j)) :
    m ≤ D₁.rank + D₂.rank := by
  classical
  let S₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ (e i).snd = 0
  let S₂ : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬ (e i).snd = 0
  have hcard : S₁.card + S₂.card = m := by
    simpa [S₁, S₂] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin m ↦ (e i).snd = 0)
  let σ₁ := S₁.equivFin.symm; let σ₂ := S₂.equivFin.symm
  have h1 : S₁.card ≤ D₁.rank := D₁.card_le_rank_of_isUnitTripotent (fun a ↦ (e (σ₁ a)).fst)
    (fun a ↦ ((prod_unitTripotent_pure D₁ D₂ (he (σ₁ a))).resolve_right fun h ↦
      (he (σ₁ a)).ne_zero (withLp_prod_ext h.1 (Finset.mem_filter.mp (σ₁ a).2).2)).2)
    fun a b hab ↦ D₁.jordan.isBoxOrthogonal_iff.mpr <| by
      have ho := (prodJordanTriple D₁.jordan D₂.jordan).isBoxOrthogonal_iff.mp
        (horth (σ₁ a) (σ₁ b) fun h ↦ hab (σ₁.injective (Subtype.ext h)))
      simpa using congrArg WithLp.fst ho
  have h2 : S₂.card ≤ D₂.rank := D₂.card_le_rank_of_isUnitTripotent (fun a ↦ (e (σ₂ a)).snd)
    (fun a ↦ ((prod_unitTripotent_pure D₁ D₂ (he (σ₂ a))).resolve_left fun h ↦
      (Finset.mem_filter.mp (σ₂ a).2).2 h.1).2)
    fun a b hab ↦ D₂.jordan.isBoxOrthogonal_iff.mpr <| by
      have ho := (prodJordanTriple D₁.jordan D₂.jordan).isBoxOrthogonal_iff.mp
        (horth (σ₂ a) (σ₂ b) fun h ↦ hab (σ₂.injective (Subtype.ext h)))
      simpa using congrArg WithLp.snd ho
  omega

private lemma prod_exists_spectral_frame (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (z : WithLp 2 (E₁ × E₂)) :
    ∃ (e : Fin (D₁.rank + D₂.rank) → WithLp 2 (E₁ × E₂)) (s : Fin (D₁.rank + D₂.rank) → ℝ),
      (∀ i, (prodJordanTriple D₁.jordan D₂.jordan).IsUnitTripotent (e i)) ∧
      (∀ i j, i ≠ j → (prodJordanTriple D₁.jordan D₂.jordan).IsBoxOrthogonal (e i) (e j)) ∧
      (∀ i, 0 ≤ s i) ∧ z = ∑ i, (s i : ℂ) • e i ∧
      ((z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain) ↔ ∀ i, s i < 1) := by
  obtain ⟨e₁, s₁, he₁, ho₁, hs₁, hz₁, hd₁⟩ := D₁.exists_spectral_frame z.fst
  obtain ⟨e₂, s₂, he₂, ho₂, hs₂, hz₂, hd₂⟩ := D₂.exists_spectral_frame z.snd
  let eqv := finSumFinEquiv (m := D₁.rank) (n := D₂.rank)
  let e : Fin (D₁.rank + D₂.rank) → WithLp 2 (E₁ × E₂) := fun k ↦
    match eqv.symm k with
    | Sum.inl i => WithLp.toLp 2 (e₁ i, 0)
    | Sum.inr j => WithLp.toLp 2 (0, e₂ j)
  let s : Fin (D₁.rank + D₂.rank) → ℝ := fun k ↦
    match eqv.symm k with
    | Sum.inl i => s₁ i
    | Sum.inr j => s₂ j
  have he (k : Fin (D₁.rank + D₂.rank)) :
      (prodJordanTriple D₁.jordan D₂.jordan).IsUnitTripotent (e k) := by
    rw [HermitianJordanTriple.isUnitTripotent_iff]; dsimp only [e]
    cases eqv.symm k with
    | inl i =>
      refine ⟨?_, withLp_prod_ext (he₁ i).triple_self (by simp)⟩
      have hsq : ‖WithLp.toLp 2 (e₁ i, (0 : E₂))‖ ^ 2 = 1 := by
        rw [withLp_prod_norm_sq, WithLp.toLp_fst, WithLp.toLp_snd, (he₁ i).norm_eq_one]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 (e₁ i, (0 : E₂)))]
    | inr j =>
      refine ⟨?_, withLp_prod_ext (by simp) (he₂ j).triple_self⟩
      have hsq : ‖WithLp.toLp 2 ((0 : E₁), e₂ j)‖ ^ 2 = 1 := by
        rw [withLp_prod_norm_sq, WithLp.toLp_fst, WithLp.toLp_snd, (he₂ j).norm_eq_one]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E₁), e₂ j))]
  have horth (k₁ k₂ : Fin (D₁.rank + D₂.rank)) (hne : k₁ ≠ k₂) :
      (prodJordanTriple D₁.jordan D₂.jordan).IsBoxOrthogonal (e k₁) (e k₂) := by
    rw [HermitianJordanTriple.isBoxOrthogonal_iff]
    have hsum_ne : eqv.symm k₁ ≠ eqv.symm k₂ := fun h ↦ hne (eqv.symm.injective h)
    dsimp only [e]
    cases h₁ : eqv.symm k₁ <;> cases h₂ : eqv.symm k₂
    · rw [h₁, h₂] at hsum_ne
      exact withLp_prod_ext (D₁.jordan.isBoxOrthogonal_iff.mp
        (ho₁ _ _ fun h ↦ hsum_ne (congrArg Sum.inl h))) (by simp)
    · exact withLp_prod_ext (by simp) (by simp)
    · exact withLp_prod_ext (by simp) (by simp)
    · rw [h₁, h₂] at hsum_ne
      exact withLp_prod_ext (by simp) (D₂.jordan.isBoxOrthogonal_iff.mp
        (ho₂ _ _ fun h ↦ hsum_ne (congrArg Sum.inr h)))
  have hs_nn (k : Fin (D₁.rank + D₂.rank)) : 0 ≤ s k := by
    dsimp only [s]; cases eqv.symm k with | inl i => exact hs₁ i | inr j => exact hs₂ j
  have hfst_sum {n : ℕ} (f : Fin n → WithLp 2 (E₁ × E₂)) :
      (∑ a, f a).fst = ∑ a, (f a).fst := map_sum (WithLp.fstₗ 2 ℂ E₁ E₂) f Finset.univ
  have hsnd_sum {n : ℕ} (f : Fin n → WithLp 2 (E₁ × E₂)) :
      (∑ a, f a).snd = ∑ a, (f a).snd := map_sum (WithLp.sndₗ 2 ℂ E₁ E₂) f Finset.univ
  have hsum : z = ∑ k, (s k : ℂ) • e k := by
    rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]
    have hsplit : z = WithLp.toLp 2 (z.fst, 0) + WithLp.toLp 2 (0, z.snd) :=
      withLp_prod_ext (by simp [WithLp.add_fst]) (by simp [WithLp.add_snd])
    rw [hsplit]; congr 1
    · refine withLp_prod_ext ?_ ?_
      · simp only [WithLp.toLp_fst, hz₁, hfst_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [s, e, WithLp.smul_fst]
      · simp only [WithLp.toLp_snd, hsnd_sum]
        exact (Finset.sum_eq_zero fun i _ ↦ by simp [s, e, WithLp.smul_snd]).symm
    · refine withLp_prod_ext ?_ ?_
      · simp only [WithLp.toLp_fst, hfst_sum]
        exact (Finset.sum_eq_zero fun j _ ↦ by simp [s, e, WithLp.smul_fst]).symm
      · simp only [WithLp.toLp_snd, hz₂, hsnd_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [s, e, WithLp.smul_snd]
  refine ⟨e, s, he, horth, hs_nn, hsum, ?_⟩
  rw [hd₁, hd₂]
  refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun hall ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · dsimp only [s]; cases eqv.symm k with | inl i => exact h1 i | inr j => exact h2 j
  · simpa [s] using hall (eqv (Sum.inl i))
  · simpa [s] using hall (eqv (Sum.inr j))

private lemma prod_genericNorm_sum (D₁ : HarishChandraDomain E₁) (D₂ : HarishChandraDomain E₂)
    (e : Fin (D₁.rank + D₂.rank) → WithLp 2 (E₁ × E₂))
    (he : ∀ i, (prodJordanTriple D₁.jordan D₂.jordan).IsUnitTripotent (e i))
    (horth : ∀ i j, i ≠ j → (prodJordanTriple D₁.jordan D₂.jordan).IsBoxOrthogonal (e i) (e j))
    (ζ η : Fin (D₁.rank + D₂.rank) → ℂ) :
    D₁.genericNorm (∑ k, ζ k • e k).fst (∑ k, η k • e k).fst *
      D₂.genericNorm (∑ k, ζ k • e k).snd (∑ k, η k • e k).snd =
      ∏ k, (1 - ζ k * starRingEnd ℂ (η k)) := by
  classical
  let S₁ : Finset (Fin (D₁.rank + D₂.rank)) := Finset.univ.filter fun k ↦ (e k).snd = 0
  let S₂ : Finset (Fin (D₁.rank + D₂.rank)) := Finset.univ.filter fun k ↦ ¬ (e k).snd = 0
  have htot : S₁.card + S₂.card = D₁.rank + D₂.rank := by
    simpa [S₁, S₂] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k : Fin (D₁.rank + D₂.rank) ↦ (e k).snd = 0)
  let σ₁ := S₁.equivFin.symm; let σ₂ := S₂.equivFin.symm
  have he₁_ut (a : Fin S₁.card) : D₁.jordan.IsUnitTripotent (e (σ₁ a)).fst :=
    ((prod_unitTripotent_pure D₁ D₂ (he (σ₁ a))).resolve_right fun h ↦
      (he (σ₁ a)).ne_zero (withLp_prod_ext h.1 (Finset.mem_filter.mp (σ₁ a).2).2)).2
  have he₂_ut (a : Fin S₂.card) : D₂.jordan.IsUnitTripotent (e (σ₂ a)).snd :=
    ((prod_unitTripotent_pure D₁ D₂ (he (σ₂ a))).resolve_left fun h ↦
      (Finset.mem_filter.mp (σ₂ a).2).2 h.1).2
  have ho₁ (a b : Fin S₁.card) (hab : a ≠ b) :
      D₁.jordan.IsBoxOrthogonal (e (σ₁ a)).fst (e (σ₁ b)).fst :=
    D₁.jordan.isBoxOrthogonal_iff.mpr <| by
      have ho := (prodJordanTriple D₁.jordan D₂.jordan).isBoxOrthogonal_iff.mp
        (horth (σ₁ a) (σ₁ b) fun h ↦ hab (σ₁.injective (Subtype.ext h)))
      simpa using congrArg WithLp.fst ho
  have ho₂ (a b : Fin S₂.card) (hab : a ≠ b) :
      D₂.jordan.IsBoxOrthogonal (e (σ₂ a)).snd (e (σ₂ b)).snd :=
    D₂.jordan.isBoxOrthogonal_iff.mpr <| by
      have ho := (prodJordanTriple D₁.jordan D₂.jordan).isBoxOrthogonal_iff.mp
        (horth (σ₂ a) (σ₂ b) fun h ↦ hab (σ₂.injective (Subtype.ext h)))
      simpa using congrArg WithLp.snd ho
  have hc₁_le : S₁.card ≤ D₁.rank := D₁.card_le_rank_of_isUnitTripotent _ he₁_ut ho₁
  have hc₂_le : S₂.card ≤ D₂.rank := D₂.card_le_rank_of_isUnitTripotent _ he₂_ut ho₂
  have hc₁ : S₁.card = D₁.rank := by omega
  have hc₂ : S₂.card = D₂.rank := by omega
  let τ₁ : Fin D₁.rank ≃ S₁ := (finCongr hc₁.symm).trans σ₁
  let τ₂ : Fin D₂.rank ≃ S₂ := (finCongr hc₂.symm).trans σ₂
  have hfst_zero {k : Fin (D₁.rank + D₂.rank)} (hk : (e k).snd ≠ 0) : (e k).fst = 0 :=
    ((prod_unitTripotent_pure D₁ D₂ (he k)).resolve_left fun h ↦ hk h.1).1
  have hsum_fst (ξ : Fin (D₁.rank + D₂.rank) → ℂ) :
      (∑ k, ξ k • e k).fst = ∑ i : Fin D₁.rank, ξ (τ₁ i) • (e (τ₁ i)).fst := by
    have hm : (∑ k, ξ k • e k).fst = ∑ k, ξ k • (e k).fst := by
      have h := map_sum (WithLp.fstₗ 2 ℂ E₁ E₂) (fun k ↦ ξ k • e k) Finset.univ
      change (∑ k, ξ k • e k).fst = ∑ k, (ξ k • e k).fst at h
      simpa only [WithLp.smul_fst] using h
    rw [hm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ (e k).snd = 0)]
    have hz : ∑ k ∈ S₂, ξ k • (e k).fst = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hfst_zero (Finset.mem_filter.mp hk).2, smul_zero]
    change ∑ k ∈ S₁, _ + ∑ k ∈ S₂, _ = _
    rw [hz, add_zero, ← Finset.sum_attach S₁]
    exact (Equiv.sum_comp τ₁ fun x : S₁ ↦ ξ x.1 • (e x.1).fst).symm
  have hsum_snd (ξ : Fin (D₁.rank + D₂.rank) → ℂ) :
      (∑ k, ξ k • e k).snd = ∑ j : Fin D₂.rank, ξ (τ₂ j) • (e (τ₂ j)).snd := by
    have hm : (∑ k, ξ k • e k).snd = ∑ k, ξ k • (e k).snd := by
      have h := map_sum (WithLp.sndₗ 2 ℂ E₁ E₂) (fun k ↦ ξ k • e k) Finset.univ
      change (∑ k, ξ k • e k).snd = ∑ k, (ξ k • e k).snd at h
      simpa only [WithLp.smul_snd] using h
    rw [hm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ (e k).snd = 0)]
    have hz : ∑ k ∈ S₁, ξ k • (e k).snd = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, smul_zero]
    change ∑ k ∈ S₁, _ + ∑ k ∈ S₂, _ = _
    rw [hz, zero_add, ← Finset.sum_attach S₂]
    exact (Equiv.sum_comp τ₂ fun x : S₂ ↦ ξ x.1 • (e x.1).snd).symm
  rw [hsum_fst ζ, hsum_fst η, hsum_snd ζ, hsum_snd η,
    D₁.genericNorm_sum_isUnitTripotent (fun i ↦ (e (τ₁ i)).fst)
      (fun i ↦ he₁_ut (finCongr hc₁.symm i))
      (fun i j hij ↦ ho₁ _ _ ((finCongr hc₁.symm).injective.ne hij)),
    D₂.genericNorm_sum_isUnitTripotent (fun j ↦ (e (τ₂ j)).snd)
      (fun j ↦ he₂_ut (finCongr hc₂.symm j))
      (fun i j hij ↦ ho₂ _ _ ((finCongr hc₂.symm).injective.ne hij))]
  have hp1 : (∏ i : Fin D₁.rank, (1 - ζ (τ₁ i) * starRingEnd ℂ (η (τ₁ i)))) =
      ∏ k ∈ S₁, (1 - ζ k * starRingEnd ℂ (η k)) := by
    rw [← Finset.prod_attach S₁]
    exact Equiv.prod_comp τ₁ fun x : S₁ ↦ 1 - ζ x.1 * starRingEnd ℂ (η x.1)
  have hp2 : (∏ j : Fin D₂.rank, (1 - ζ (τ₂ j) * starRingEnd ℂ (η (τ₂ j)))) =
      ∏ k ∈ S₂, (1 - ζ k * starRingEnd ℂ (η k)) := by
    rw [← Finset.prod_attach S₂]
    exact Equiv.prod_comp τ₂ fun x : S₂ ↦ 1 - ζ x.1 * starRingEnd ℂ (η x.1)
  rw [hp1, hp2]
  exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ (e k).snd = 0) _

private lemma prod_re_genericNorm (D₁ : HarishChandraDomain E₁) (D₂ : HarishChandraDomain E₂)
    (z : WithLp 2 (E₁ × E₂)) :
    (D₁.genericNorm z.fst z.fst * D₂.genericNorm z.snd z.snd).re =
      (D₁.genericNorm z.fst z.fst).re * (D₂.genericNorm z.snd z.snd).re := by
  conv_lhs =>
    rw [← D₁.isSesquiPolynomial_genericNorm.ofReal_re_diag z.fst,
      ← D₂.isSesquiPolynomial_genericNorm.ofReal_re_diag z.snd, ← ofReal_mul, ofReal_re]

private lemma prod_leviForm_eq (D₁ : HarishChandraDomain E₁) (D₂ : HarishChandraDomain E₂)
    {z : WithLp 2 (E₁ × E₂)} (hz : z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain)
    (u v : WithLp 2 (E₁ × E₂)) :
    TauCeti.leviForm (fun w : WithLp 2 (E₁ × E₂) ↦
      -Real.log (D₁.genericNorm w.fst w.fst * D₂.genericNorm w.snd w.snd).re) z u v =
      D₁.kahlerMetric z.fst u.fst v.fst + D₂.kahlerMetric z.snd u.snd v.snd := by
  let pr₁ := WithLp.fstL 2 ℂ E₁ E₂; let pr₂ := WithLp.sndL 2 ℂ E₁ E₂
  have hopen : IsOpen {w : WithLp 2 (E₁ × E₂) | w.fst ∈ D₁.domain ∧ w.snd ∈ D₂.domain} :=
    (D₁.isOpen_domain.preimage pr₁.continuous).inter (D₂.isOpen_domain.preimage pr₂.continuous)
  have hev : (fun w : WithLp 2 (E₁ × E₂) ↦
      -Real.log (D₁.genericNorm w.fst w.fst * D₂.genericNorm w.snd w.snd).re) =ᶠ[𝓝 z]
      ((D₁.kahlerPotential ∘ pr₁) + (D₂.kahlerPotential ∘ pr₂)) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [prod_re_genericNorm, Real.log_mul (D₁.re_genericNorm_pos w.fst hw.1).ne'
      (D₂.re_genericNorm_pos w.snd hw.2).ne', neg_add, Pi.add_apply, Function.comp_apply,
      Function.comp_apply, D₁.kahlerPotential_def, D₂.kahlerPotential_def]
    rfl
  have hc₁ : ContDiffAt ℝ 2 D₁.kahlerPotential (pr₁ z) :=
    (D₁.contDiffOn_kahlerPotential.contDiffAt (D₁.isOpen_domain.mem_nhds hz.1)).of_le le_top
  have hc₂ : ContDiffAt ℝ 2 D₂.kahlerPotential (pr₂ z) :=
    (D₂.contDiffOn_kahlerPotential.contDiffAt (D₂.isOpen_domain.mem_nhds hz.2)).of_le le_top
  have hadd := TauCeti.leviForm_add (x := z)
    (hc₁.comp z ((pr₁.restrictScalars ℝ).contDiff.contDiffAt.of_le le_top))
    (hc₂.comp z ((pr₂.restrictScalars ℝ).contDiff.contDiffAt.of_le le_top))
  rw [congr($((TauCeti.leviForm_congr_of_eventuallyEq hev).trans hadd) u v),
    LinearMap.add_apply, LinearMap.add_apply,
    TauCeti.leviForm_comp_apply hc₁ (pr₁.contDiff.contDiffAt.of_le le_top),
    TauCeti.leviForm_comp_apply hc₂ (pr₂.contDiff.contDiffAt.of_le le_top),
    pr₁.fderiv, pr₂.fderiv, D₁.kahlerMetric_def, D₂.kahlerMetric_def]; rfl

private lemma prod_re_leviForm_leviForm_zero (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (u v : WithLp 2 (E₁ × E₂)) :
    (TauCeti.leviForm (fun z : WithLp 2 (E₁ × E₂) ↦
      (TauCeti.leviForm (fun w : WithLp 2 (E₁ × E₂) ↦
        -Real.log (D₁.genericNorm w.fst w.fst * D₂.genericNorm w.snd w.snd).re) z v v).re)
      0 u u).re =
      (inner ℂ v ((prodJordanTriple D₁.jordan D₂.jordan).triple u u v)).re := by
  let pr₁ := WithLp.fstL 2 ℂ E₁ E₂; let pr₂ := WithLp.sndL 2 ℂ E₁ E₂
  let g₁ : E₁ → ℝ := fun x ↦ (D₁.kahlerMetric x v.fst v.fst).re
  let g₂ : E₂ → ℝ := fun y ↦ (D₂.kahlerMetric y v.snd v.snd).re
  have hopen : IsOpen {w : WithLp 2 (E₁ × E₂) | w.fst ∈ D₁.domain ∧ w.snd ∈ D₂.domain} :=
    (D₁.isOpen_domain.preimage pr₁.continuous).inter (D₂.isOpen_domain.preimage pr₂.continuous)
  have h0 : (0 : WithLp 2 (E₁ × E₂)).fst ∈ D₁.domain ∧ (0 : WithLp 2 (E₁ × E₂)).snd ∈ D₂.domain :=
    ⟨D₁.zero_mem_domain, D₂.zero_mem_domain⟩
  have hev : (fun z : WithLp 2 (E₁ × E₂) ↦
      (TauCeti.leviForm (fun w : WithLp 2 (E₁ × E₂) ↦
        -Real.log (D₁.genericNorm w.fst w.fst * D₂.genericNorm w.snd w.snd).re) z v v).re) =ᶠ[𝓝 0]
      ((g₁ ∘ pr₁) + (g₂ ∘ pr₂)) := by
    filter_upwards [hopen.mem_nhds h0] with z hz
    rw [prod_leviForm_eq D₁ D₂ hz v v, add_re]; rfl
  have hc₁ : ContDiffAt ℝ 2 g₁ (pr₁ 0) :=
    Complex.reCLM.contDiff.contDiffAt.comp _
      ((D₁.contDiffAt_kahlerMetric_apply D₁.zero_mem_domain v.fst v.fst).of_le le_top)
  have hc₂ : ContDiffAt ℝ 2 g₂ (pr₂ 0) :=
    Complex.reCLM.contDiff.contDiffAt.comp _
      ((D₂.contDiffAt_kahlerMetric_apply D₂.zero_mem_domain v.snd v.snd).of_le le_top)
  have hadd := TauCeti.leviForm_add (x := (0 : WithLp 2 (E₁ × E₂)))
    (hc₁.comp 0 ((pr₁.restrictScalars ℝ).contDiff.contDiffAt.of_le le_top))
    (hc₂.comp 0 ((pr₂.restrictScalars ℝ).contDiff.contDiffAt.of_le le_top))
  rw [congr($((TauCeti.leviForm_congr_of_eventuallyEq hev).trans hadd) u u),
    LinearMap.add_apply, LinearMap.add_apply, add_re,
    TauCeti.leviForm_comp_apply hc₁ (pr₁.contDiff.contDiffAt.of_le le_top),
    TauCeti.leviForm_comp_apply hc₂ (pr₂.contDiff.contDiffAt.of_le le_top),
    pr₁.fderiv, pr₂.fderiv]
  change (TauCeti.leviForm g₁ 0 u.fst u.fst).re + (TauCeti.leviForm g₂ 0 u.snd u.snd).re = _
  have hg₁ : g₁ = fun x ↦
      (TauCeti.leviForm (fun w ↦ -Real.log (D₁.genericNorm w w).re) x v.fst v.fst).re :=
    funext fun x ↦ by
      rw [show g₁ x = (D₁.kahlerMetric x v.fst v.fst).re from rfl, D₁.kahlerMetric_def,
        show D₁.kahlerPotential = fun w ↦ -Real.log (D₁.genericNorm w w).re from
          funext D₁.kahlerPotential_def]
  have hg₂ : g₂ = fun y ↦
      (TauCeti.leviForm (fun w ↦ -Real.log (D₂.genericNorm w w).re) y v.snd v.snd).re :=
    funext fun y ↦ by
      rw [show g₂ y = (D₂.kahlerMetric y v.snd v.snd).re from rfl, D₂.kahlerMetric_def,
        show D₂.kahlerPotential = fun w ↦ -Real.log (D₂.genericNorm w w).re from
          funext D₂.kahlerPotential_def]
  rw [hg₁, hg₂, D₁.re_leviForm_leviForm_potential_zero, D₂.re_leviForm_leviForm_potential_zero]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    prodJordanTriple_triple_fst, prodJordanTriple_triple_snd, add_re]

private noncomputable def prodSymmetry (D₁ : HarishChandraDomain E₁) (D₂ : HarishChandraDomain E₂)
    (a z : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (D₁.symmetry a.fst z.fst, D₂.symmetry a.snd z.snd)

private lemma hasFDerivAt_prodSymmetry (D₁ : HarishChandraDomain E₁) (D₂ : HarishChandraDomain E₂)
    {a z : WithLp 2 (E₁ × E₂)} (ha : a.fst ∈ D₁.domain ∧ a.snd ∈ D₂.domain)
    (hz : z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain) :
    HasFDerivAt (prodSymmetry D₁ D₂ a)
      (((WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℂ E₁ E₂)).comp
        ((fderiv ℂ (D₁.symmetry a.fst) z.fst).comp (WithLp.fstL 2 ℂ E₁ E₂)) +
       ((WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℂ E₁ E₂)).comp
        ((fderiv ℂ (D₂.symmetry a.snd) z.snd).comp (WithLp.sndL 2 ℂ E₁ E₂))) z := by
  let i₁ : E₁ →L[ℂ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ E₁ E₂)
  let i₂ : E₂ →L[ℂ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ E₁ E₂)
  have hd₁ : DifferentiableAt ℂ (D₁.symmetry a.fst) z.fst :=
    (isBiholomorphicOn_iff.mp (D₁.isBiholomorphicOn_symmetry a.fst ha.1)).1.differentiableAt
      (D₁.isOpen_domain.mem_nhds hz.1)
  have hd₂ : DifferentiableAt ℂ (D₂.symmetry a.snd) z.snd :=
    (isBiholomorphicOn_iff.mp (D₂.isBiholomorphicOn_symmetry a.snd ha.2)).1.differentiableAt
      (D₂.isOpen_domain.mem_nhds hz.2)
  have h1 := i₁.hasFDerivAt.comp z (hd₁.hasFDerivAt.comp z (WithLp.fstL 2 ℂ E₁ E₂).hasFDerivAt)
  have h2 := i₂.hasFDerivAt.comp z (hd₂.hasFDerivAt.comp z (WithLp.sndL 2 ℂ E₁ E₂).hasFDerivAt)
  refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  exact withLp_prod_ext (by simp [prodSymmetry, i₁, i₂, WithLp.add_fst])
    (by simp [prodSymmetry, i₁, i₂, WithLp.add_snd])

private lemma fderiv_prodSymmetry_apply (D₁ : HarishChandraDomain E₁) (D₂ : HarishChandraDomain E₂)
    {a z : WithLp 2 (E₁ × E₂)} (ha : a.fst ∈ D₁.domain ∧ a.snd ∈ D₂.domain)
    (hz : z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain) (u : WithLp 2 (E₁ × E₂)) :
    fderiv ℂ (prodSymmetry D₁ D₂ a) z u =
      WithLp.toLp 2 (fderiv ℂ (D₁.symmetry a.fst) z.fst u.fst,
        fderiv ℂ (D₂.symmetry a.snd) z.snd u.snd) := by
  rw [(hasFDerivAt_prodSymmetry D₁ D₂ ha hz).fderiv]
  exact withLp_prod_ext (by simp [WithLp.add_fst]) (by simp [WithLp.add_snd])

private lemma prod_isBiholomorphicOn_symmetry (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) {a : WithLp 2 (E₁ × E₂)}
    (ha : a.fst ∈ D₁.domain ∧ a.snd ∈ D₂.domain) :
    IsBiholomorphicOn (prodSymmetry D₁ D₂ a)
      {z : WithLp 2 (E₁ × E₂) | z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain}
      {z : WithLp 2 (E₁ × E₂) | z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain} := by
  obtain ⟨_, hbij₁, g₁, hgd₁, hl₁, hr₁⟩ :=
    isBiholomorphicOn_iff.mp (D₁.isBiholomorphicOn_symmetry a.fst ha.1)
  obtain ⟨_, hbij₂, g₂, hgd₂, hl₂, hr₂⟩ :=
    isBiholomorphicOn_iff.mp (D₂.isBiholomorphicOn_symmetry a.snd ha.2)
  let U : Set (WithLp 2 (E₁ × E₂)) := {z | z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain}
  let i₁ : E₁ →L[ℂ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ E₁ E₂)
  let i₂ : E₂ →L[ℂ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ E₁ E₂)
  let g : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) :=
    fun w ↦ i₁ (g₁ ((WithLp.fstL 2 ℂ E₁ E₂) w)) + i₂ (g₂ ((WithLp.sndL 2 ℂ E₁ E₂) w))
  have hm₁ : MapsTo (WithLp.fstL 2 ℂ E₁ E₂) U D₁.domain := fun w hw ↦ hw.1
  have hm₂ : MapsTo (WithLp.sndL 2 ℂ E₁ E₂) U D₂.domain := fun w hw ↦ hw.2
  have hgd : DifferentiableOn ℂ g U :=
    (i₁.differentiable.comp_differentiableOn
      (hgd₁.comp (WithLp.fstL 2 ℂ E₁ E₂).differentiableOn hm₁)).add
    (i₂.differentiable.comp_differentiableOn
      (hgd₂.comp (WithLp.sndL 2 ℂ E₁ E₂).differentiableOn hm₂))
  refine isBiholomorphicOn_iff.mpr ⟨fun z hz ↦
    (hasFDerivAt_prodSymmetry D₁ D₂ ha hz).differentiableAt.differentiableWithinAt,
    ⟨fun z hz ↦ ⟨hbij₁.mapsTo hz.1, hbij₂.mapsTo hz.2⟩,
      fun x hx y hy hxy ↦ withLp_prod_ext
        (hbij₁.injOn hx.1 hy.1 (congrArg WithLp.fst hxy))
        (hbij₂.injOn hx.2 hy.2 (congrArg WithLp.snd hxy)),
      fun w hw ↦ ?_⟩, g, hgd, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨x₁, hx₁, hx₁_eq⟩ := hbij₁.surjOn hw.1
    obtain ⟨x₂, hx₂, hx₂_eq⟩ := hbij₂.surjOn hw.2
    exact ⟨WithLp.toLp 2 (x₁, x₂), ⟨hx₁, hx₂⟩, withLp_prod_ext hx₁_eq hx₂_eq⟩
  · exact withLp_prod_ext (by simpa [g, i₁, i₂, prodSymmetry, WithLp.add_fst] using hl₁ hz.1)
      (by simpa [g, i₁, i₂, prodSymmetry, WithLp.add_snd] using hl₂ hz.2)
  · exact withLp_prod_ext (by simpa [g, i₁, i₂, prodSymmetry, WithLp.add_fst] using hr₁ hw.1)
      (by simpa [g, i₁, i₂, prodSymmetry, WithLp.add_snd] using hr₂ hw.2)

private lemma prod_norm_det_fderiv_symmetry_sq (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (hpeirce : D₁.peirceDim = D₂.peirceDim)
    (a : WithLp 2 (E₁ × E₂)) (ha : a.fst ∈ D₁.domain ∧ a.snd ∈ D₂.domain) :
    ‖LinearMap.det (fderiv ℂ (prodSymmetry D₁ D₂ a) a).toLinearMap‖ ^ 2 =
      ((D₁.genericNorm a.fst a.fst * D₂.genericNorm a.snd a.snd).re) ^
        (-((D₁.peirceDim + 2 : ℕ) : ℝ)) := by
  let L₁ : E₁ →ₗ[ℂ] E₁ := (fderiv ℂ (D₁.symmetry a.fst) a.fst).toLinearMap
  let L₂ : E₂ →ₗ[ℂ] E₂ := (fderiv ℂ (D₂.symmetry a.snd) a.snd).toLinearMap
  let eqv : (E₁ × E₂) ≃ₗ[ℂ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toLinearEquiv
  have hL_eq : (fderiv ℂ (prodSymmetry D₁ D₂ a) a).toLinearMap =
      (eqv : (E₁ × E₂) →ₗ[ℂ] WithLp 2 (E₁ × E₂)) ∘ₗ LinearMap.prodMap L₁ L₂ ∘ₗ
        (eqv.symm : WithLp 2 (E₁ × E₂) →ₗ[ℂ] E₁ × E₂) := by
    ext u; simp [fderiv_prodSymmetry_apply D₁ D₂ ha ha u, eqv, L₁, L₂]
  have hdet : LinearMap.det (fderiv ℂ (prodSymmetry D₁ D₂ a) a).toLinearMap = L₁.det * L₂.det := by
    rw [hL_eq]
    exact (LinearMap.det_conj (LinearMap.prodMap L₁ L₂) eqv).trans (LinearMap.det_prodMap L₁ L₂)
  rw [hdet, norm_mul, mul_pow, D₁.norm_det_fderiv_symmetry_sq a.fst ha.1,
    D₂.norm_det_fderiv_symmetry_sq a.snd ha.2, ← hpeirce, prod_re_genericNorm,
    Real.mul_rpow (D₁.re_genericNorm_pos a.fst ha.1).le (D₂.re_genericNorm_pos a.snd ha.2).le]

/-- Equal-genus binary `L²` product Harish-Chandra bounded symmetric domain on
`WithLp 2 (E₁ × E₂)`. -/
noncomputable def prodHarishChandraDomain (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (hpeirce : D₁.peirceDim = D₂.peirceDim) :
    HarishChandraDomain (WithLp 2 (E₁ × E₂)) where
  jordan := prodJordanTriple D₁.jordan D₂.jordan
  domain := {z | z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain}
  rank := D₁.rank + D₂.rank
  genericNorm z w := D₁.genericNorm z.fst w.fst * D₂.genericNorm z.snd w.snd
  peirceDim := D₁.peirceDim
  symmetry := prodSymmetry D₁ D₂
  rank_pos := by have := D₁.rank_pos; omega
  isOpen_domain := (D₁.isOpen_domain.preimage (WithLp.fstL 2 ℂ E₁ E₂).continuous).inter
    (D₂.isOpen_domain.preimage (WithLp.sndL 2 ℂ E₁ E₂).continuous)
  isBounded_domain := by
    obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp D₁.isBounded_domain
    obtain ⟨R₂, hR₂⟩ := isBounded_iff_forall_norm_le.mp D₂.isBounded_domain
    refine isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (max R₁ 0 ^ 2 + max R₂ 0 ^ 2), fun z hz ↦ ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg z), withLp_prod_norm_sq]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · nlinarith [hR₁ z.fst hz.1, norm_nonneg z.fst, le_max_left R₁ 0, le_max_right R₁ 0]
    · nlinarith [hR₂ z.snd hz.2, norm_nonneg z.snd, le_max_left R₂ 0, le_max_right R₂ 0]
  convex_domain _ hx _ hy _ _ ha hb hab :=
    ⟨D₁.convex_domain hx.1 hy.1 ha hb hab, D₂.convex_domain hx.2 hy.2 ha hb hab⟩
  balanced_domain z hz c hc :=
    ⟨D₁.balanced_domain z.fst hz.1 c hc, D₂.balanced_domain z.snd hz.2 c hc⟩
  zero_mem_domain := ⟨D₁.zero_mem_domain, D₂.zero_mem_domain⟩
  isSesquiPolynomial_genericNorm :=
    (D₁.isSesquiPolynomial_genericNorm.comp_clm (WithLp.fstL 2 ℂ E₁ E₂)).mul
      (D₂.isSesquiPolynomial_genericNorm.comp_clm (WithLp.sndL 2 ℂ E₁ E₂))
  genericNorm_neg z := by
    simp [WithLp.neg_fst, WithLp.neg_snd, D₁.genericNorm_neg, D₂.genericNorm_neg]
  re_genericNorm_pos z hz := by
    rw [prod_re_genericNorm]
    exact mul_pos (D₁.re_genericNorm_pos z.fst hz.1) (D₂.re_genericNorm_pos z.snd hz.2)
  isCompact_sublevel ε hε := by
    let K₁ : Set E₁ := {x ∈ D₁.domain | ε ≤ (D₁.genericNorm x x).re}
    let K₂ : Set E₂ := {y ∈ D₂.domain | ε ≤ (D₂.genericNorm y y).re}
    let S : Set (WithLp 2 (E₁ × E₂)) := {z | z.fst ∈ K₁ ∧ z.snd ∈ K₂}
    have hS_eq : S = (WithLp.homeomorphProd 2 E₁ E₂).symm '' (K₁ ×ˢ K₂) := by
      ext z; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(z.fst, z.snd), ⟨h1, h2⟩, withLp_prod_ext rfl rfl⟩,
        fun ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩ ↦ ?_⟩
      rw [← heq]; exact ⟨hx, hy⟩
    have hK : IsCompact S := hS_eq ▸ ((D₁.isCompact_sublevel ε hε).prod
      (D₂.isCompact_sublevel ε hε)).image (WithLp.homeomorphProd 2 E₁ E₂).symm.continuous
    have hcont : Continuous (fun z : WithLp 2 (E₁ × E₂) ↦
        (D₁.genericNorm z.fst z.fst * D₂.genericNorm z.snd z.snd).re) := by
      simp_rw [prod_re_genericNorm]
      exact (D₁.isSesquiPolynomial_genericNorm.contDiff_diag.continuous.comp
        (WithLp.fstL 2 ℂ E₁ E₂).continuous).mul
        (D₂.isSesquiPolynomial_genericNorm.contDiff_diag.continuous.comp
          (WithLp.sndL 2 ℂ E₁ E₂).continuous)
    have hsub_eq : {z ∈ {z : WithLp 2 (E₁ × E₂) | z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain} |
        ε ≤ (D₁.genericNorm z.fst z.fst * D₂.genericNorm z.snd z.snd).re} =
        S ∩ {z | ε ≤ (D₁.genericNorm z.fst z.fst * D₂.genericNorm z.snd z.snd).re} := by
      ext z; refine ⟨fun ⟨⟨h1, h2⟩, hge⟩ ↦ ⟨⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩, hge⟩,
        fun ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hge⟩ ↦ ⟨⟨h1, h2⟩, hge⟩⟩
      · rw [prod_re_genericNorm] at hge
        nlinarith [D₁.re_genericNorm_pos z.fst h1, D₂.re_genericNorm_le_one h2]
      · rw [prod_re_genericNorm] at hge
        nlinarith [D₂.re_genericNorm_pos z.snd h2, D₁.re_genericNorm_le_one h1]
    rw [hsub_eq]
    exact hK.inter_right (isClosed_Ici.preimage hcont)
  card_le_rank_of_isUnitTripotent := prod_card_le_rank D₁ D₂
  exists_spectral_frame := prod_exists_spectral_frame D₁ D₂
  genericNorm_sum_isUnitTripotent := prod_genericNorm_sum D₁ D₂
  leviForm_potential_zero u v := by
    rw [prod_leviForm_eq D₁ D₂ (z := 0)
        ⟨by simpa using D₁.zero_mem_domain, by simpa using D₂.zero_mem_domain⟩,
      WithLp.zero_fst, WithLp.zero_snd, D₁.kahlerMetric_zero, D₂.kahlerMetric_zero]
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
  re_leviForm_leviForm_potential_zero := prod_re_leviForm_leviForm_zero D₁ D₂
  symmetry_self a ha := withLp_prod_ext (D₁.symmetry_self a.fst ha.1) (D₂.symmetry_self a.snd ha.2)
  symmetry_zero a ha := withLp_prod_ext (D₁.symmetry_zero a.fst ha.1) (D₂.symmetry_zero a.snd ha.2)
  isBiholomorphicOn_symmetry _ ha := prod_isBiholomorphicOn_symmetry D₁ D₂ ha
  leviForm_potential_symmetry a ha z hz u v := by
    have hsym_mem : (prodSymmetry D₁ D₂ a z).fst ∈ D₁.domain ∧
        (prodSymmetry D₁ D₂ a z).snd ∈ D₂.domain :=
      ⟨(isBiholomorphicOn_iff.mp (D₁.isBiholomorphicOn_symmetry a.fst ha.1)).2.1.mapsTo hz.1,
       (isBiholomorphicOn_iff.mp (D₂.isBiholomorphicOn_symmetry a.snd ha.2)).2.1.mapsTo hz.2⟩
    rw [prod_leviForm_eq D₁ D₂ hsym_mem, prod_leviForm_eq D₁ D₂ hz,
      fderiv_prodSymmetry_apply D₁ D₂ ha hz u, fderiv_prodSymmetry_apply D₁ D₂ ha hz v]
    simp only [prodSymmetry, WithLp.toLp_fst, WithLp.toLp_snd]
    exact congrArg₂ (· + ·)
      ((isHolomorphicIsometryOn_iff.mp (D₁.isHolomorphicIsometryOn_symmetry ha.1)).2.2
        z.fst hz.1 u.fst v.fst)
      ((isHolomorphicIsometryOn_iff.mp (D₂.isHolomorphicIsometryOn_symmetry ha.2)).2.2
        z.snd hz.2 u.snd v.snd)
  norm_det_fderiv_symmetry_sq := prod_norm_det_fderiv_symmetry_sq D₁ D₂ hpeirce

@[simp] theorem prodHarishChandraDomain_jordan (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (hpeirce : D₁.peirceDim = D₂.peirceDim) :
    (prodHarishChandraDomain D₁ D₂ hpeirce).jordan = prodJordanTriple D₁.jordan D₂.jordan := by rfl

@[simp] theorem prodHarishChandraDomain_domain (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (hpeirce : D₁.peirceDim = D₂.peirceDim) :
    (prodHarishChandraDomain D₁ D₂ hpeirce).domain =
      {z | z.fst ∈ D₁.domain ∧ z.snd ∈ D₂.domain} := by rfl

@[simp] theorem prodHarishChandraDomain_rank (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (hpeirce : D₁.peirceDim = D₂.peirceDim) :
    (prodHarishChandraDomain D₁ D₂ hpeirce).rank = D₁.rank + D₂.rank := by rfl

@[simp] theorem prodHarishChandraDomain_peirceDim (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (hpeirce : D₁.peirceDim = D₂.peirceDim) :
    (prodHarishChandraDomain D₁ D₂ hpeirce).peirceDim = D₁.peirceDim := by rfl

@[simp] theorem prodHarishChandraDomain_genus (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (hpeirce : D₁.peirceDim = D₂.peirceDim) :
    (prodHarishChandraDomain D₁ D₂ hpeirce).genus = D₁.genus := by
  rw [HarishChandraDomain.genus_def, HarishChandraDomain.genus_def,
    prodHarishChandraDomain_peirceDim]

@[simp] theorem prodHarishChandraDomain_genericNorm_apply (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (hpeirce : D₁.peirceDim = D₂.peirceDim)
    (z w : WithLp 2 (E₁ × E₂)) :
    (prodHarishChandraDomain D₁ D₂ hpeirce).genericNorm z w =
      D₁.genericNorm z.fst w.fst * D₂.genericNorm z.snd w.snd := by rfl

/-- Every binary product `prodHarishChandraDomain D₁ D₂ hpeirce` is not `IsIrreducible`. -/
theorem not_isIrreducible_prodHarishChandraDomain (D₁ : HarishChandraDomain E₁)
    (D₂ : HarishChandraDomain E₂) (hpeirce : D₁.peirceDim = D₂.peirceDim) :
    ¬ (prodHarishChandraDomain D₁ D₂ hpeirce).IsIrreducible := by
  classical
  intro hirr
  rw [HarishChandraDomain.isIrreducible_iff, prodHarishChandraDomain_jordan,
    prodHarishChandraDomain_rank] at hirr
  obtain ⟨e, _, he, horth, -⟩ := prod_exists_spectral_frame D₁ D₂ 0
  let S₁ : Finset (Fin (D₁.rank + D₂.rank)) := Finset.univ.filter fun k ↦ (e k).snd = 0
  let S₂ : Finset (Fin (D₁.rank + D₂.rank)) := Finset.univ.filter fun k ↦ ¬ (e k).snd = 0
  have htot : S₁.card + S₂.card = D₁.rank + D₂.rank := by
    simpa [S₁, S₂] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k : Fin (D₁.rank + D₂.rank) ↦ (e k).snd = 0)
  let σ₁ := S₁.equivFin.symm; let σ₂ := S₂.equivFin.symm
  have hc₁_le : S₁.card ≤ D₁.rank := D₁.card_le_rank_of_isUnitTripotent (fun a ↦ (e (σ₁ a)).fst)
    (fun a ↦ ((prod_unitTripotent_pure D₁ D₂ (he (σ₁ a))).resolve_right fun h ↦
      (he (σ₁ a)).ne_zero (withLp_prod_ext h.1 (Finset.mem_filter.mp (σ₁ a).2).2)).2)
    fun a b hab ↦ D₁.jordan.isBoxOrthogonal_iff.mpr <| by
      have ho := (prodJordanTriple D₁.jordan D₂.jordan).isBoxOrthogonal_iff.mp
        (horth (σ₁ a) (σ₁ b) fun h ↦ hab (σ₁.injective (Subtype.ext h)))
      simpa using congrArg WithLp.fst ho
  have hc₂_le : S₂.card ≤ D₂.rank := D₂.card_le_rank_of_isUnitTripotent (fun a ↦ (e (σ₂ a)).snd)
    (fun a ↦ ((prod_unitTripotent_pure D₁ D₂ (he (σ₂ a))).resolve_left fun h ↦
      (Finset.mem_filter.mp (σ₂ a).2).2 h.1).2)
    fun a b hab ↦ D₂.jordan.isBoxOrthogonal_iff.mpr <| by
      have ho := (prodJordanTriple D₁.jordan D₂.jordan).isBoxOrthogonal_iff.mp
        (horth (σ₂ a) (σ₂ b) fun h ↦ hab (σ₂.injective (Subtype.ext h)))
      simpa using congrArg WithLp.snd ho
  have h1_pos : 0 < S₁.card := by have := D₁.rank_pos; omega
  have h2_pos : 0 < S₂.card := by have := D₂.rank_pos; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp h1_pos
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp h2_pos
  have hik : i₀ ≠ k₀ := fun h ↦ (Finset.mem_filter.mp hk₀).2 (h ▸ (Finset.mem_filter.mp hi₀).2)
  obtain ⟨u, hu_i, hu_k, -, -, -, -, hu_ik, -⟩ := hirr e he horth i₀ k₀ hik
  have hek_fst : (e k₀).fst = 0 :=
    ((prod_unitTripotent_pure D₁ D₂ (he k₀)).resolve_left fun h ↦
      (Finset.mem_filter.mp hk₀).2 h.1).1
  have hu2 : u.snd = 0 := by
    have h := congrArg WithLp.snd hu_i
    rw [prodJordanTriple_triple_snd, (Finset.mem_filter.mp hi₀).2] at h; simpa using h.symm
  have hu1 : u.fst = 0 := by
    have h := congrArg WithLp.fst hu_k
    rw [prodJordanTriple_triple_fst, hek_fst] at h; simpa using h.symm
  have hu0 : u = 0 := withLp_prod_ext hu1 hu2
  have h0k : (0 : WithLp 2 (E₁ × E₂)) = (2 : ℂ) • e k₀ := by simpa [hu0] using hu_ik
  exact (he k₀).ne_zero ((smul_eq_zero.mp h0k.symm).resolve_left two_ne_zero)

/-- Negative non-tautology witness: for every nontrivial finite-dimensional complex Hilbert space
`E`, `WithLp 2 (E × E)` carries a non-irreducible `HarishChandraDomain`. -/
theorem exists_not_isIrreducible_harishChandraDomain_witness (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E] :
    ∃ D : HarishChandraDomain (WithLp 2 (E × E)), ¬ D.IsIrreducible :=
  ⟨prodHarishChandraDomain (unitBallHarishChandraDomain E) (unitBallHarishChandraDomain E) rfl,
    not_isIrreducible_prodHarishChandraDomain _ _ rfl⟩

end FiniteDimProd

end BinaryProduct

end Complex
end
