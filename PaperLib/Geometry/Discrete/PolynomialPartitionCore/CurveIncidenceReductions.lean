module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.PachSharir
public import Mathlib.Analysis.Complex.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Heavy/Light Component Reductions and Real-Point Complex Curve Bounds

Reduces general (possibly reducible) real algebraic plane curves and real point sets on complex
algebraic plane curves to the irreducible real Pach–Sharir theorem
(`PaperLib.PlanarIncidence.PolynomialPartitionCore.pach_sharir_real_irr_curve_incidences_core`),
and illustrates the Elekes grid lower bound for the `(2/3, 2/3)` incidence exponents under standard
Lean axioms.

## Main declarations

- `PaperLib.PlanarIncidence.PolynomialPartitionCore.pach_sharir_real_curve_incidences_core`:
  unconditional Pach–Sharir bound for general (possibly reducible) real plane curves.
- `pach_sharir_real_pts_complex_curve_incidences_core` (in
  `PaperLib.PlanarIncidence.PolynomialPartitionCore`):
  unconditional `O(|P|^{2/3} |𝒞|^{2/3} + |P| + |𝒞|)` bound for real points on complex curves.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

/-! ### 1. Heavy/Light Component Reduction and General Real Plane Curves -/

section GeneralRealCurves

private lemma mem_zeroLocus_span_singleton {K : Type*} [Field K] (g : MvPolynomial (Fin 2) K)
    (x : Fin 2 → K) :
    x ∈ MvPolynomial.zeroLocus K (Ideal.span {g}) ↔ MvPolynomial.eval x g = 0 := by
  rw [MvPolynomial.zeroLocus_span]; simp [MvPolynomial.aeval_eq_eval]

private lemma totalDegree_multiset_prod {K : Type*} [Field K]
    {m : Multiset (MvPolynomial (Fin 2) K)} (hm : ∀ u ∈ m, u ≠ 0) :
    m.prod.totalDegree = (m.map MvPolynomial.totalDegree).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha0 : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
    have hs0 : ∀ u ∈ s, u ≠ 0 := fun u hu ↦ hm u (Multiset.mem_cons_of_mem hu)
    have hsprod0 : s.prod ≠ 0 := fun h0 ↦ hs0 0 (Multiset.prod_eq_zero_iff.mp h0) rfl
    rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain ha0 hsprod0,
      Multiset.map_cons, Multiset.sum_cons, ih hs0]

private lemma totalDegree_eq_of_associated {K : Type*} [Field K]
    {f g : MvPolynomial (Fin 2) K} (h : Associated f g) :
    f.totalDegree = g.totalDegree := by
  rcases eq_or_ne f 0 with rfl | hf0
  · obtain ⟨u, hu⟩ := h; rw [zero_mul] at hu; subst hu; rfl
  · obtain ⟨u, rfl⟩ := h
    have hu0 : (u : MvPolynomial (Fin 2) K) ≠ 0 := u.ne_zero
    rw [MvPolynomial.totalDegree_mul_of_isDomain hf0 hu0,
      (MvPolynomial.isUnit_iff_totalDegree_eq_zero hu0).mp u.isUnit, add_zero]

private lemma exists_irreducible_components_of_isAlgebraicPlaneCurve {K : Type*} [Field K]
    {d : ℕ} {C : Set (Fin 2 → K)} (hC : IsAlgebraicPlaneCurve K d C) :
    ∃ comp : Finset (Set (Fin 2 → K)),
      comp.card ≤ d ∧
        (∀ γ ∈ comp, γ ⊆ C ∧ IsIrredAlgebraicPlaneCurve K d γ) ∧
        ∀ x ∈ C, ∃ γ ∈ comp, x ∈ γ := by
  classical
  rcases hC with ⟨g, hnonconst, hdeg_le, hC_eq⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hnonconst ⟨0, by simpa using h0.symm⟩
  let fac : Multiset (MvPolynomial (Fin 2) K) := UniqueFactorizationMonoid.factors g
  let comp : Finset (Set (Fin 2 → K)) :=
    fac.toFinset.image fun u ↦ MvPolynomial.zeroLocus K (Ideal.span {u})
  have hassoc : Associated fac.prod g := UniqueFactorizationMonoid.factors_prod hg0
  have hu_irr_ne (u : MvPolynomial (Fin 2) K) (hu : u ∈ fac) :
      Irreducible u ∧ u ≠ 0 ∧ 1 ≤ u.totalDegree := by
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor u hu
    refine ⟨hirr, hirr.ne_zero, ?_⟩
    by_contra h0
    exact hirr.not_isUnit
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hirr.ne_zero).mpr (by omega))
  have hsum_deg : (fac.map MvPolynomial.totalDegree).sum ≤ d := by
    rw [← totalDegree_multiset_prod fun u hu ↦ (hu_irr_ne u hu).2.1]
    exact (totalDegree_eq_of_associated hassoc).trans_le hdeg_le
  have hcard_fac : fac.card ≤ d :=
    (by simp : fac.card = (fac.map fun _ ↦ 1).sum).symm ▸
      (Multiset.sum_map_le_sum_map _ _ fun u hu ↦ (hu_irr_ne u hu).2.2).trans hsum_deg
  refine ⟨comp, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans hcard_fac), ?_, ?_⟩
  · intro γ hγ
    obtain ⟨u, hu_fin, rfl⟩ := Finset.mem_image.mp hγ
    have hu := Multiset.mem_toFinset.mp hu_fin
    have hu_dvd : u ∣ g := dvd_trans (Multiset.dvd_prod hu) hassoc.dvd
    refine ⟨fun x hx ↦ ?_, ⟨u, (hu_irr_ne u hu).1,
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hu)).trans hsum_deg, rfl⟩⟩
    rw [mem_zeroLocus_span_singleton] at hx; rw [hC_eq, mem_zeroLocus_span_singleton]
    rcases hu_dvd with ⟨q, hq⟩; rw [hq, map_mul, hx, zero_mul]
  · intro x hxC
    rw [hC_eq, mem_zeroLocus_span_singleton] at hxC
    obtain ⟨v, hv⟩ := hassoc
    have hprod_eval : MvPolynomial.eval x fac.prod = 0 := by
      have hev := congrArg (MvPolynomial.eval x) hv
      rw [hxC, map_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_right (v.isUnit.map (MvPolynomial.eval x)).ne_zero
    rw [map_multiset_prod] at hprod_eval
    obtain ⟨u, hu, huy⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod_eval)
    exact ⟨MvPolynomial.zeroLocus K (Ideal.span {u}),
      Finset.mem_image.mpr ⟨u, Multiset.mem_toFinset.mpr hu, rfl⟩,
      (mem_zeroLocus_span_singleton u x).mpr huy⟩

private lemma exists_heavy_irreducible_reduction {K : Type*} [Field K] {d M : ℕ}
    (hd : 1 ≤ d) (hM : 2 ≤ M) (P : Finset (Fin 2 → K)) (𝒞 : Finset (Set (Fin 2 → K)))
    (h𝒞 : ∀ C ∈ 𝒞, IsAlgebraicPlaneCurve K d C)
    (hfree : ¬ HasBipartiteSubgraph P 𝒞 2 M) :
    ∃ Γ : Finset (Set (Fin 2 → K)),
      (∀ γ ∈ Γ, IsIrredAlgebraicPlaneCurve K d γ) ∧
        Γ.card ≤ d * 𝒞.card ∧
        ¬ HasBipartiteSubgraph P Γ 2 (d * M + 1) ∧
        curvePointIncidences P 𝒞 ≤ d * 𝒞.card + (M - 1) * curvePointIncidences P Γ := by
  classical
  have _ := hd
  let comp : Set (Fin 2 → K) → Finset (Set (Fin 2 → K)) := fun C ↦
    if h : IsAlgebraicPlaneCurve K d C then
      (exists_irreducible_components_of_isAlgebraicPlaneCurve h).choose
    else ∅
  have hcomp {C : Set (Fin 2 → K)} (hC : C ∈ 𝒞) :
      (comp C).card ≤ d ∧
        (∀ γ ∈ comp C, γ ⊆ C ∧ IsIrredAlgebraicPlaneCurve K d γ) ∧
        ∀ x ∈ C, ∃ γ ∈ comp C, x ∈ γ := by
    have h := h𝒞 C hC; simp only [comp, h, ↓reduceDIte]
    exact (exists_irreducible_components_of_isAlgebraicPlaneCurve h).choose_spec
  let Γ : Finset (Set (Fin 2 → K)) :=
    (𝒞.biUnion comp).filter fun γ ↦ 2 ≤ (P.filter fun p ↦ p ∈ γ).card
  have hΓ_irr : ∀ γ ∈ Γ, IsIrredAlgebraicPlaneCurve K d γ := fun γ hγ ↦ by
    obtain ⟨C, hC, hγC⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hγ).1
    exact ((hcomp hC).2.1 γ hγC).2
  have hΓ_card : Γ.card ≤ d * 𝒞.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun C hC ↦ (hcomp hC).1).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])))
  have hparent_card (γ : Set (Fin 2 → K)) (hγ : γ ∈ Γ) :
      (𝒞.filter fun C ↦ γ ∈ comp C).card ≤ M - 1 := by
    obtain ⟨A, hAF, hA2⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hγ).2
    by_contra hgt
    obtain ⟨B, hBF, hBM⟩ := Finset.exists_subset_card_eq
      (show M ≤ (𝒞.filter fun C ↦ γ ∈ comp C).card by omega)
    refine hfree ⟨A, B, hAF.trans (Finset.filter_subset _ _),
      hBF.trans (Finset.filter_subset _ _), hA2, hBM, fun p hp C hCB ↦ ?_⟩
    obtain ⟨hC𝒞, hγ_comp⟩ := Finset.mem_filter.mp (hBF hCB)
    exact ((hcomp hC𝒞).2.1 γ hγ_comp).1 (Finset.mem_filter.mp (hAF hp)).2
  have hΓ_free : ¬ HasBipartiteSubgraph P Γ 2 (d * M + 1) := by
    rintro ⟨A, B, hAP, hBΓ, hA2, hBcard, hinc⟩
    let par : Set (Fin 2 → K) → Set (Fin 2 → K) := fun γ ↦
      if h : ∃ C ∈ 𝒞, γ ∈ comp C then h.choose else ∅
    have hpar_spec {γ : Set (Fin 2 → K)} (hγ : γ ∈ B) : par γ ∈ 𝒞 ∧ γ ∈ comp (par γ) := by
      have hex : ∃ C ∈ 𝒞, γ ∈ comp C := Finset.mem_biUnion.mp (Finset.mem_filter.mp (hBΓ hγ)).1
      simp only [par, hex, ↓reduceDIte]; exact hex.choose_spec
    let 𝒞' : Finset (Set (Fin 2 → K)) := B.image par
    have h𝒞'_sub : 𝒞' ⊆ 𝒞 := fun C hC ↦ by
      obtain ⟨γ, hγB, rfl⟩ := Finset.mem_image.mp hC; exact (hpar_spec hγB).1
    have h𝒞'_card : 𝒞'.card ≤ M - 1 := by
      by_contra hgt
      obtain ⟨B₀, hB₀, hB₀M⟩ := Finset.exists_subset_card_eq (show M ≤ 𝒞'.card by omega)
      refine hfree ⟨A, B₀, hAP, hB₀.trans h𝒞'_sub, hA2, hB₀M, fun p hp C hCB₀ ↦ ?_⟩
      obtain ⟨γ, hγB, rfl⟩ := Finset.mem_image.mp (hB₀ hCB₀)
      exact ((hcomp (hpar_spec hγB).1).2.1 γ (hpar_spec hγB).2).1 (hinc p hp γ hγB)
    have hB_le : B.card ≤ d * (M - 1) := by
      have hB_sub : B ⊆ 𝒞'.biUnion comp := fun γ hγB ↦
        Finset.mem_biUnion.mpr ⟨par γ, Finset.mem_image_of_mem par hγB, (hpar_spec hγB).2⟩
      calc
        B.card ≤ (𝒞'.biUnion comp).card := Finset.card_le_card hB_sub
        _ ≤ ∑ C ∈ 𝒞', (comp C).card := Finset.card_biUnion_le
        _ ≤ ∑ _C ∈ 𝒞', d := Finset.sum_le_sum fun C hC ↦ (hcomp (h𝒞'_sub hC)).1
        _ ≤ d * (M - 1) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left d h𝒞'_card
    have _ := hM
    have : d * (M - 1) < d * M + 1 :=
      (Nat.mul_le_mul_left d (Nat.sub_le M 1)).trans_lt (Nat.lt_succ_self _)
    omega
  have hinc_bound : curvePointIncidences P 𝒞 ≤ d * 𝒞.card + (M - 1) * curvePointIncidences P Γ := by
    have hC_split (C : Set (Fin 2 → K)) (hC : C ∈ 𝒞) :
        (P.filter fun p ↦ p ∈ C).card ≤
          d + ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card := by
      have hsub_bi : P.filter (fun p ↦ p ∈ C) ⊆
          (comp C).biUnion fun γ ↦ P.filter fun p ↦ p ∈ γ := fun p hp ↦ by
        obtain ⟨hpP, hpC⟩ := Finset.mem_filter.mp hp
        obtain ⟨γ, hγ_comp, hpγ⟩ := (hcomp hC).2.2 p hpC
        exact Finset.mem_biUnion.mpr ⟨γ, hγ_comp, Finset.mem_filter.mpr ⟨hpP, hpγ⟩⟩
      let light := (comp C).filter fun γ ↦ (P.filter fun p ↦ p ∈ γ).card ≤ 1
      let heavy := (comp C).filter fun γ ↦ 2 ≤ (P.filter fun p ↦ p ∈ γ).card
      have hpart : comp C = light ∪ heavy := by
        ext γ; simp only [light, heavy, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ if hle : (P.filter fun p ↦ p ∈ γ).card ≤ 1 then Or.inl ⟨h, hle⟩
          else Or.inr ⟨h, by omega⟩, fun h ↦ h.elim And.left And.left⟩
      have hdisj : Disjoint light heavy := by
        rw [Finset.disjoint_filter]; intro γ _ h1 h2; omega
      have hheavy_eq : heavy = Γ.filter fun γ ↦ γ ∈ comp C := by
        ext γ; simp only [heavy, Γ, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨hγC, h2⟩ ↦ ⟨⟨⟨C, hC, hγC⟩, h2⟩, hγC⟩, fun ⟨⟨_, h2⟩, hγC⟩ ↦ ⟨hγC, h2⟩⟩
      have hlight_le : ∑ γ ∈ light, (P.filter fun p ↦ p ∈ γ).card ≤ d :=
        (Finset.sum_le_sum fun _ hγ ↦ (Finset.mem_filter.mp hγ).2).trans
          (by simp only [Finset.sum_const, smul_eq_mul, mul_one]; exact
            (Finset.card_filter_le _ _).trans (hcomp hC).1)
      calc
        (P.filter fun p ↦ p ∈ C).card
          ≤ ((comp C).biUnion fun γ ↦ P.filter fun p ↦ p ∈ γ).card := Finset.card_le_card hsub_bi
        _ ≤ ∑ γ ∈ comp C, (P.filter fun p ↦ p ∈ γ).card := Finset.card_biUnion_le
        _ = (∑ γ ∈ light, (P.filter fun p ↦ p ∈ γ).card) +
              ∑ γ ∈ heavy, (P.filter fun p ↦ p ∈ γ).card := by rw [hpart, Finset.sum_union hdisj]
        _ ≤ d + ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card := by
            rw [← hheavy_eq]; exact Nat.add_le_add_right hlight_le _
    rw [curvePointIncidences_eq_sum_curves, curvePointIncidences_eq_sum_curves]
    have hswap : ∑ C ∈ 𝒞, ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card =
        ∑ γ ∈ Γ, (𝒞.filter fun C ↦ γ ∈ comp C).card * (P.filter fun p ↦ p ∈ γ).card := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    calc
      ∑ C ∈ 𝒞, (P.filter fun p ↦ p ∈ C).card
        ≤ ∑ C ∈ 𝒞, (d + ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card) :=
          Finset.sum_le_sum hC_split
      _ = d * 𝒞.card +
            ∑ γ ∈ Γ, (𝒞.filter fun C ↦ γ ∈ comp C).card * (P.filter fun p ↦ p ∈ γ).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm, hswap]
      _ ≤ d * 𝒞.card + ∑ γ ∈ Γ, (M - 1) * (P.filter fun p ↦ p ∈ γ).card :=
          Nat.add_le_add_left
            (Finset.sum_le_sum fun γ hγ ↦ Nat.mul_le_mul_right _ (hparent_card γ hγ)) _
      _ = d * 𝒞.card + (M - 1) * ∑ γ ∈ Γ, (P.filter fun p ↦ p ∈ γ).card := by rw [Finset.mul_sum]
  exact ⟨Γ, hΓ_irr, hΓ_card, hΓ_free, hinc_bound⟩

private lemma combine_heavy_rpow_bound {d M m n I I_Γ k : ℕ} {C₀ : ℝ}
    (hC₀ : 0 < C₀) (hk : k ≤ d * n) (hI_le : I ≤ d * n + (M - 1) * I_Γ)
    (hIΓ : (I_Γ : ℝ) ≤ C₀ * ((m : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (k : ℝ))) :
    (I : ℝ) ≤ ((d : ℝ) + (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1)) *
      ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
  have hk_real : (k : ℝ) ≤ (d : ℝ) * (n : ℝ) := by exact_mod_cast hk
  have hk_rpow : (k : ℝ) ^ (2 / 3 : ℝ) ≤ (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg k) hk_real (by norm_num)).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg n))
  have hm_rpow_nn : 0 ≤ (m : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hd_rpow_nn : 0 ≤ (d : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hn_rpow_nn : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hprod_nn : 0 ≤ (m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
    mul_nonneg hm_rpow_nn hn_rpow_nn
  have hIΓ' : (I_Γ : ℝ) ≤ C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1) *
      ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
    have hterm1 : (m : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) ≤
        (d : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
      calc
        (m : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ)
          ≤ (m : ℝ) ^ (2 / 3 : ℝ) * ((d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by gcongr
        _ = (d : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
    have hinner : (m : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (k : ℝ) ≤
        ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1) *
          ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
      nlinarith
    exact hIΓ.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hinner hC₀.le)
  have hM_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
  have hI_cast : (I : ℝ) ≤ (d : ℝ) * (n : ℝ) + ((M - 1 : ℕ) : ℝ) * (I_Γ : ℝ) := by
    exact_mod_cast hI_le
  have hM_mul : ((M - 1 : ℕ) : ℝ) * (I_Γ : ℝ) ≤ (M : ℝ) * (I_Γ : ℝ) :=
    mul_le_mul_of_nonneg_right hM_le (Nat.cast_nonneg _)
  have hM_IΓ : (M : ℝ) * (I_Γ : ℝ) ≤
      (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1) *
        ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hIΓ' (Nat.cast_nonneg M); linarith
  have hdn_le : (d : ℝ) * (n : ℝ) ≤
      (d : ℝ) * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
    nlinarith
  linarith

/-- **Pach–Sharir theorem for general (possibly reducible) real algebraic plane curves.** -/
theorem pach_sharir_real_curve_incidences_core (d M : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
        (∀ γ ∈ 𝒞, IsAlgebraicPlaneCurve ℝ d γ) →
        ¬ HasBipartiteSubgraph P 𝒞 2 M →
        (curvePointIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨1, one_pos, fun P 𝒞 h𝒞 _ ↦ ?_⟩
    rw [curvePointIncidences_eq_zero_of_deg_zero P 𝒞 h𝒞, Nat.cast_zero]; positivity
  by_cases hM1 : M ≤ 1
  · refine ⟨1, one_pos, fun P 𝒞 _ hfree ↦ ?_⟩
    have hle : (curvePointIncidences P 𝒞 : ℝ) ≤ (𝒞.card : ℝ) := by
      exact_mod_cast curvePointIncidences_le_card_curves_of_le_one P 𝒞 hM1 hfree
    have : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) := by
      positivity
    linarith
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hM : 2 ≤ M := by omega
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := pach_sharir_real_irr_curve_incidences_core d (d * M + 1)
  refine ⟨(d : ℝ) + (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1), by positivity,
    fun P 𝒞 h𝒞 hfree ↦ ?_⟩
  obtain ⟨Γ, hΓ_irr, hΓ_card, hΓ_free, hinc⟩ :=
    exists_heavy_irreducible_reduction hd hM P 𝒞 h𝒞 hfree
  exact combine_heavy_rpow_bound hC₀_pos hΓ_card hinc (hC₀ P Γ hΓ_irr hΓ_free)

end GeneralRealCurves

/-! ### 2. Real Point Sets on General Complex Plane Curves -/

section RealPointsComplexCurves

private lemma real_trace_isIrredAlgebraicPlaneCurve_of_many_real_pts {d : ℕ}
    {P : Finset (Fin 2 → ℂ)} (hP_real : ∀ p ∈ P, ∀ i : Fin 2, (p i).im = 0)
    {γ : Set (Fin 2 → ℂ)} (hγ : IsIrredAlgebraicPlaneCurve ℂ d γ)
    [DecidablePred (· ∈ γ)] (hlarge : d ^ 2 + 1 ≤ (P.filter fun p ↦ p ∈ γ).card) :
    IsIrredAlgebraicPlaneCurve ℝ d {x : Fin 2 → ℝ | (fun i ↦ (x i : ℂ)) ∈ γ} := by
  classical
  obtain ⟨g, hg_irr, hg_deg, hγ_eq⟩ := hγ
  let g_re : MvPolynomial (Fin 2) ℝ := ∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s).re
  let g_im : MvPolynomial (Fin 2) ℝ := ∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s).im
  have hg_re_deg : g_re.totalDegree ≤ d := (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun s hs ↦ (MvPolynomial.totalDegree_monomial_le _ _).trans
      ((MvPolynomial.le_totalDegree hs).trans hg_deg))
  have hg_im_deg : g_im.totalDegree ≤ d := (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun s hs ↦ (MvPolynomial.totalDegree_monomial_le _ _).trans
      ((MvPolynomial.le_totalDegree hs).trans hg_deg))
  have hg_decomp : g = g_re.map (algebraMap ℝ ℂ) +
      MvPolynomial.C Complex.I * g_im.map (algebraMap ℝ ℂ) := by
    rw [show g_re.map (algebraMap ℝ ℂ) + MvPolynomial.C Complex.I * g_im.map (algebraMap ℝ ℂ) =
        ∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s) from ?_]
    · exact g.as_sum
    · simp only [g_re, g_im, map_sum, MvPolynomial.map_monomial, Finset.mul_sum,
        MvPolynomial.C_mul_monomial, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by
        rw [← map_add]; congr 1
        simpa [mul_comm] using Complex.re_add_im (g.coeff s)
  have heval_map_real (q : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) (q.map (algebraMap ℝ ℂ)) =
        ((MvPolynomial.eval x q : ℝ) : ℂ) := by
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i ↦ algebraMap ℝ ℂ (x i)) q =
      algebraMap ℝ ℂ (MvPolynomial.eval₂ (RingHom.id ℝ) x q)
    exact (MvPolynomial.hom_eval₂ q (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm
  have heval_iff (x : Fin 2 → ℝ) : MvPolynomial.eval (fun i ↦ (x i : ℂ)) g = 0 ↔
      MvPolynomial.eval x g_re = 0 ∧ MvPolynomial.eval x g_im = 0 := by
    have hsplit : MvPolynomial.eval (fun i ↦ (x i : ℂ)) g = ((MvPolynomial.eval x g_re : ℝ) : ℂ) +
        Complex.I * ((MvPolynomial.eval x g_im : ℝ) : ℂ) := by
      conv_lhs => rw [hg_decomp]
      rw [map_add, map_mul, MvPolynomial.eval_C, heval_map_real, heval_map_real]
    rw [hsplit]; exact ⟨fun h0 ↦ ⟨by simpa using congrArg Complex.re h0,
      by simpa using congrArg Complex.im h0⟩, fun ⟨hre, him⟩ ↦ by simp [hre, him]⟩
  have hnot_rel : ¬ IsRelPrime g_re g_im := fun hrel ↦ by
    let π : (Fin 2 → ℂ) → (Fin 2 → ℝ) := fun p i ↦ (p i).re
    have hπ_inj : Set.InjOn π (P.filter fun p ↦ p ∈ γ) := fun p₁ hp₁ p₂ hp₂ hpq ↦ by
      ext i; exact Complex.ext (congrFun hpq i)
        (by rw [hP_real p₁ (Finset.mem_filter.mp hp₁).1 i,
          hP_real p₂ (Finset.mem_filter.mp hp₂).1 i])
    have hfin := MvPolynomial.IsRelPrime.finite_commonAffineZeros ℝ hrel
    have hnatCard := MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℝ hrel
    let S := (P.filter fun p ↦ p ∈ γ).image π
    have hS_sub : (S : Set (Fin 2 → ℝ)) ⊆
        {x : Fin 2 → ℝ | MvPolynomial.aeval x g_re = 0 ∧ MvPolynomial.aeval x g_im = 0} := by
      intro x hxS; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨hpP, hpγ⟩ := Finset.mem_filter.mp hp
      have hp_eq : (fun i ↦ ((π p i : ℝ) : ℂ)) = p := by
        ext i; exact Complex.ext (by simp [π]) (by simp [hP_real p hpP i])
      rw [← hp_eq, hγ_eq, mem_zeroLocus_span_singleton] at hpγ
      have ⟨hre0, him0⟩ := (heval_iff (π p)).mp hpγ
      exact ⟨by rw [MvPolynomial.aeval_eq_eval]; exact hre0,
        by rw [MvPolynomial.aeval_eq_eval]; exact him0⟩
    have hS_card : S.card = (P.filter fun p ↦ p ∈ γ).card := Finset.card_image_of_injOn hπ_inj
    have hS_le : S.card ≤ d ^ 2 := by
      have hncard := Set.ncard_le_ncard hS_sub hfin
      rw [Set.ncard_coe_finset, Set.ncard_def] at hncard
      exact hncard.trans (hnatCard.trans (by rw [sq]; exact Nat.mul_le_mul hg_re_deg hg_im_deg))
    omega
  have hex_nu : ∃ d₀ : MvPolynomial (Fin 2) ℝ, d₀ ∣ g_re ∧ d₀ ∣ g_im ∧ ¬ IsUnit d₀ := by
    by_contra! hall; exact hnot_rel fun d₀ h1 h2 ↦ hall d₀ h1 h2
  obtain ⟨d₀, hd₀_re, hd₀_im, hd₀_nu⟩ := hex_nu
  have hd₀_ne : d₀ ≠ 0 := by
    rintro rfl
    exact hg_irr.ne_zero (by simp [hg_decomp, zero_dvd_iff.mp hd₀_re, zero_dvd_iff.mp hd₀_im])
  obtain ⟨h, hh_irr, hhd₀⟩ := WfDvdMonoid.exists_irreducible_factor hd₀_nu hd₀_ne
  have hh_re : h ∣ g_re := dvd_trans hhd₀ hd₀_re
  have hh_im : h ∣ g_im := dvd_trans hhd₀ hd₀_im
  have hh_deg : h.totalDegree ≤ d := by
    rcases eq_or_ne g_re 0 with hre0 | hre_ne
    · have him_ne : g_im ≠ 0 := fun him0 ↦ hg_irr.ne_zero (by simp [hg_decomp, hre0, him0])
      rcases hh_im with ⟨q, hq⟩
      have := hq ▸ MvPolynomial.totalDegree_mul_of_isDomain hh_irr.ne_zero
        (right_ne_zero_of_mul (hq ▸ him_ne))
      omega
    · rcases hh_re with ⟨q, hq⟩
      have := hq ▸ MvPolynomial.totalDegree_mul_of_isDomain hh_irr.ne_zero
        (right_ne_zero_of_mul (hq ▸ hre_ne))
      omega
  let hC : MvPolynomial (Fin 2) ℂ := h.map (algebraMap ℝ ℂ)
  have hhC_ne : hC ≠ 0 := fun h0 ↦
    hh_irr.ne_zero (MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective (by simpa using h0))
  have hh_deg_pos : 1 ≤ h.totalDegree := by
    by_contra h0
    exact hh_irr.not_isUnit
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hh_irr.ne_zero).mpr (by omega))
  have hhC_nu : ¬ IsUnit hC := by
    rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hhC_ne]
    have hdeg_eq : hC.totalDegree = h.totalDegree := by
      rw [MvPolynomial.totalDegree,
        MvPolynomial.support_map_of_injective h (algebraMap ℝ ℂ).injective,
        MvPolynomial.totalDegree]
    omega
  have hassoc_hg : Associated hC g := by
    have hhC_dvd_g : hC ∣ g := by
      rw [hg_decomp]; exact dvd_add (map_dvd (MvPolynomial.map (algebraMap ℝ ℂ)) hh_re)
        (dvd_mul_of_dvd_right (map_dvd (MvPolynomial.map (algebraMap ℝ ℂ)) hh_im) _)
    rcases hhC_dvd_g with ⟨u, rfl⟩
    exact associated_mul_unit_right hC u ((hg_irr.isUnit_or_isUnit rfl).resolve_left hhC_nu)
  refine ⟨h, hh_irr, hh_deg, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq, hγ_eq, mem_zeroLocus_span_singleton]
  obtain ⟨u, hu⟩ := hassoc_hg
  constructor
  · intro hg0
    have hmul0 : MvPolynomial.eval (fun i ↦ (x i : ℂ)) hC *
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) (u : MvPolynomial (Fin 2) ℂ) = 0 := by
      rw [← map_mul, hu, hg0]
    have hhC0 := (mul_eq_zero.mp hmul0).resolve_right (u.isUnit.map (MvPolynomial.eval _)).ne_zero
    rw [heval_map_real] at hhC0; exact Complex.ofReal_eq_zero.mp hhC0
  · intro hh0; rw [← hu, map_mul, heval_map_real, hh0]; simp

private lemma exists_real_irr_reduction_of_complex_irr_curves {d M_Γ : ℕ}
    {P : Finset (Fin 2 → ℂ)} (hP_real : ∀ p ∈ P, ∀ i : Fin 2, (p i).im = 0)
    {Γ : Finset (Set (Fin 2 → ℂ))} (hΓ_irr : ∀ γ ∈ Γ, IsIrredAlgebraicPlaneCurve ℂ d γ)
    (hΓ_free : ¬ HasBipartiteSubgraph P Γ 2 M_Γ) :
    ∃ (P_R : Finset (Fin 2 → ℝ)) (Γ_R : Finset (Set (Fin 2 → ℝ))),
      P_R.card = P.card ∧ Γ_R.card ≤ Γ.card ∧
        (∀ γR ∈ Γ_R, IsIrredAlgebraicPlaneCurve ℝ d γR) ∧
        ¬ HasBipartiteSubgraph P_R Γ_R 2 M_Γ ∧
        curvePointIncidences P Γ ≤ d ^ 2 * Γ.card + curvePointIncidences P_R Γ_R := by
  classical
  let Γ_small := Γ.filter fun γ ↦ (P.filter fun p ↦ p ∈ γ).card ≤ d ^ 2
  let Γ_large := Γ.filter fun γ ↦ d ^ 2 + 1 ≤ (P.filter fun p ↦ p ∈ γ).card
  have hΓ_split : curvePointIncidences P Γ ≤ d ^ 2 * Γ.card + curvePointIncidences P Γ_large := by
    have hΓ_union : Γ = Γ_small ∪ Γ_large := by
      ext γ; simp only [Γ_small, Γ_large, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ if hle : (P.filter fun p ↦ p ∈ γ).card ≤ d ^ 2 then Or.inl ⟨h, hle⟩
        else Or.inr ⟨h, by omega⟩, fun h ↦ h.elim And.left And.left⟩
    have hsmall_le : curvePointIncidences P Γ_small ≤ d ^ 2 * Γ.card := by
      rw [curvePointIncidences_eq_sum_curves]
      exact (Finset.sum_le_sum fun _ hγ ↦ (Finset.mem_filter.mp hγ).2).trans
        (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]; exact
          Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))
    calc
      curvePointIncidences P Γ = curvePointIncidences P (Γ_small ∪ Γ_large) := by rw [← hΓ_union]
      _ ≤ curvePointIncidences P Γ_small + curvePointIncidences P Γ_large :=
        curvePointIncidences_union_right_le P Γ_small Γ_large
      _ ≤ d ^ 2 * Γ.card + curvePointIncidences P Γ_large := Nat.add_le_add_right hsmall_le _
  let ι : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun x i ↦ (x i : ℂ)
  let π : (Fin 2 → ℂ) → (Fin 2 → ℝ) := fun p i ↦ (p i).re
  let τ : Set (Fin 2 → ℂ) → Set (Fin 2 → ℝ) := fun γ ↦ {x : Fin 2 → ℝ | ι x ∈ γ}
  have hιπ {p : Fin 2 → ℂ} (hp : p ∈ P) : ι (π p) = p := by
    ext i; exact Complex.ext (by simp [ι, π]) (by simp [ι, hP_real p hp i])
  have hπ_inj : Set.InjOn π P := fun _ hp₁ _ hp₂ h ↦ by rw [← hιπ hp₁, ← hιπ hp₂, h]
  have hτ_inj : Set.InjOn τ Γ_large := fun γ₁ hγ₁ γ₂ hγ₂ hτ_eq ↦ by
    by_contra hne
    obtain ⟨A, hAF, hAcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hγ₁).2
    refine not_hasBipartiteSubgraph_of_irred_curves d P Γ hΓ_irr
      ⟨A, {γ₁, γ₂}, hAF.trans (Finset.filter_subset _ _), fun γ hγ ↦ ?_, hAcard,
        Finset.card_pair hne, fun p hp γ hγ ↦ ?_⟩
    · rcases Finset.mem_insert.mp hγ with rfl | hγ'
      · exact (Finset.mem_filter.mp hγ₁).1
      · rw [Finset.mem_singleton.mp hγ']; exact (Finset.mem_filter.mp hγ₂).1
    · obtain ⟨hpP, hpγ₁⟩ := Finset.mem_filter.mp (hAF hp)
      rcases Finset.mem_insert.mp hγ with rfl | hγ'
      · exact hpγ₁
      · rw [Finset.mem_singleton.mp hγ']
        have hmem_τ : π p ∈ τ γ₁ := by simpa [τ, hιπ hpP] using hpγ₁
        rw [hτ_eq] at hmem_τ; simpa [τ, hιπ hpP] using hmem_τ
  let P_R : Finset (Fin 2 → ℝ) := P.image π
  let Γ_R : Finset (Set (Fin 2 → ℝ)) := Γ_large.image τ
  have hΓR_irr : ∀ γR ∈ Γ_R, IsIrredAlgebraicPlaneCurve ℝ d γR := fun γR hγR ↦ by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγR
    exact real_trace_isIrredAlgebraicPlaneCurve_of_many_real_pts hP_real
      (hΓ_irr γ (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2
  have hΓR_free : ¬ HasBipartiteSubgraph P_R Γ_R 2 M_Γ := by
    rintro ⟨AR, BR, hAR, hBR, hAR2, hBR_card, hincR⟩
    let A := P.filter fun p ↦ π p ∈ AR
    let B := Γ_large.filter fun γ ↦ τ γ ∈ BR
    have hA_img : A.image π = AR := by
      ext x; refine ⟨fun hx ↦ let ⟨_, hp, hpx⟩ := Finset.mem_image.mp hx
          hpx ▸ (Finset.mem_filter.mp hp).2, fun hx ↦ ?_⟩
      obtain ⟨p, hpP, hpx⟩ := Finset.mem_image.mp (hAR hx)
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hpx.symm ▸ hx⟩, hpx⟩
    have hB_img : B.image τ = BR := by
      ext γR; refine ⟨fun hγR ↦ let ⟨_, hγ, hγeq⟩ := Finset.mem_image.mp hγR
          hγeq ▸ (Finset.mem_filter.mp hγ).2, fun hγR ↦ ?_⟩
      obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp (hBR hγR)
      exact Finset.mem_image.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, hγeq.symm ▸ hγR⟩, hγeq⟩
    refine hΓ_free ⟨A, B, Finset.filter_subset _ _,
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
      by rw [← Finset.card_image_of_injOn (hπ_inj.mono (Finset.filter_subset _ _)), hA_img, hAR2],
      by rw [← Finset.card_image_of_injOn (hτ_inj.mono (Finset.filter_subset _ _)), hB_img,
        hBR_card],
      fun p hp γ hγ ↦ by
        have hmem := hincR (π p) (Finset.mem_filter.mp hp).2 (τ γ) (Finset.mem_filter.mp hγ).2
        simpa [τ, hιπ (Finset.mem_filter.mp hp).1] using hmem⟩
  have hinc_eq : curvePointIncidences P Γ_large = curvePointIncidences P_R Γ_R := by
    rw [curvePointIncidences_eq_sum_curves, curvePointIncidences_eq_sum_curves,
      Finset.sum_image (fun _ h₁ _ h₂ h ↦ hτ_inj h₁ h₂ h)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have himg : (P.filter fun p ↦ p ∈ γ).image π = P_R.filter fun x ↦ x ∈ τ γ := by
      ext x; simp only [P_R, τ, Finset.mem_image, Finset.mem_filter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, ⟨hpP, hpγ⟩, rfl⟩
        exact ⟨⟨p, hpP, rfl⟩, by simpa [hιπ hpP] using hpγ⟩
      · rintro ⟨⟨p, hpP, rfl⟩, hx⟩
        exact ⟨p, ⟨hpP, by simpa [hιπ hpP] using hx⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injOn (hπ_inj.mono (Finset.filter_subset _ _))]
  exact ⟨P_R, Γ_R, Finset.card_image_of_injOn hπ_inj,
    (Finset.card_image_of_injOn hτ_inj).trans_le (Finset.card_filter_le _ _),
    hΓR_irr, hΓR_free, hinc_eq ▸ hΓ_split⟩

/-- **Pach–Sharir theorem for real point sets on general complex plane curves.** -/
theorem pach_sharir_real_pts_complex_curve_incidences_core (d M : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
        (∀ p ∈ P, ∀ i : Fin 2, (p i).im = 0) →
        (∀ γ ∈ 𝒞, IsAlgebraicPlaneCurve ℂ d γ) →
        ¬ HasBipartiteSubgraph P 𝒞 2 M →
        (curvePointIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨1, one_pos, fun P 𝒞 _ h𝒞 _ ↦ ?_⟩
    rw [curvePointIncidences_eq_zero_of_deg_zero P 𝒞 h𝒞, Nat.cast_zero]; positivity
  by_cases hM1 : M ≤ 1
  · refine ⟨1, one_pos, fun P 𝒞 _ _ hfree ↦ ?_⟩
    have hle : (curvePointIncidences P 𝒞 : ℝ) ≤ (𝒞.card : ℝ) := by
      exact_mod_cast curvePointIncidences_le_card_curves_of_le_one P 𝒞 hM1 hfree
    have : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) := by
      positivity
    linarith
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hM : 2 ≤ M := by omega
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := pach_sharir_real_irr_curve_incidences_core d (d * M + 1)
  refine ⟨(d : ℝ) + (M : ℝ) * (d : ℝ) ^ 3 +
      (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1), by positivity,
    fun P 𝒞 hP_real h𝒞 hfree ↦ ?_⟩
  obtain ⟨Γ, hΓ_irr, hΓ_card, hΓ_free, hinc_𝒞⟩ :=
    exists_heavy_irreducible_reduction hd hM P 𝒞 h𝒞 hfree
  obtain ⟨P_R, Γ_R, hPR_card, hΓR_le_Γ, hΓR_irr, hΓR_free, hΓ_split⟩ :=
    exists_real_irr_reduction_of_complex_irr_curves hP_real hΓ_irr hΓ_free
  have hPS := hC₀ P_R Γ_R hΓR_irr hΓR_free
  rw [hPR_card] at hPS
  have hlarge_bound := combine_heavy_rpow_bound (M := M)
    (I := d * 𝒞.card + (M - 1) * curvePointIncidences P_R Γ_R)
    hC₀_pos (hΓR_le_Γ.trans hΓ_card) le_rfl hPS
  have hsmall_nat : d ^ 2 * Γ.card ≤ d ^ 3 * 𝒞.card :=
    (Nat.mul_le_mul_left (d ^ 2) hΓ_card).trans_eq (by ring)
  have htot_nat : curvePointIncidences P 𝒞 ≤
      (M - 1) * (d ^ 3 * 𝒞.card) + (d * 𝒞.card + (M - 1) * curvePointIncidences P_R Γ_R) := by
    calc
      curvePointIncidences P 𝒞 ≤ d * 𝒞.card + (M - 1) * curvePointIncidences P Γ := hinc_𝒞
      _ ≤ d * 𝒞.card + (M - 1) * (d ^ 3 * 𝒞.card + curvePointIncidences P_R Γ_R) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _
          (hΓ_split.trans (Nat.add_le_add_right hsmall_nat _))) _
      _ = (M - 1) * (d ^ 3 * 𝒞.card) + (d * 𝒞.card + (M - 1) * curvePointIncidences P_R Γ_R) := by
        ring
  have htot_real : (curvePointIncidences P 𝒞 : ℝ) ≤
      (M : ℝ) * (d : ℝ) ^ 3 * (𝒞.card : ℝ) +
        ((d * 𝒞.card + (M - 1) * curvePointIncidences P_R Γ_R : ℕ) : ℝ) := by
    have h1 : (curvePointIncidences P 𝒞 : ℝ) ≤
        ((M - 1 : ℕ) : ℝ) * ((d ^ 3 * 𝒞.card : ℕ) : ℝ) +
          ((d * 𝒞.card + (M - 1) * curvePointIncidences P_R Γ_R : ℕ) : ℝ) := by
      exact_mod_cast htot_nat
    have hM_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    have hmul : ((M - 1 : ℕ) : ℝ) * ((d ^ 3 * 𝒞.card : ℕ) : ℝ) ≤
        (M : ℝ) * (d : ℝ) ^ 3 * (𝒞.card : ℝ) :=
      (mul_le_mul_of_nonneg_right hM_le (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)
    linarith
  have hsmall_real : (M : ℝ) * (d : ℝ) ^ 3 * (𝒞.card : ℝ) ≤ ((M : ℝ) * (d : ℝ) ^ 3) *
      ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) + (𝒞.card : ℝ)) := by
    have : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) := by
      positivity
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ)) (pow_nonneg hd_nn 3)]
  linarith

end RealPointsComplexCurves

/-! ### 3. Non-Degenerate Elekes Tightness Witness -/

section TightnessWitness

private lemma irreducible_of_totalDegree_eq_one {K : Type*} [Field K]
    {g : MvPolynomial (Fin 2) K} (hg : g.totalDegree = 1) : Irreducible g := by
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
  refine ⟨fun hu ↦ by have := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hg0).mp hu; omega,
    fun u v huv ↦ ?_⟩
  have hu0 : u ≠ 0 := left_ne_zero_of_mul (huv ▸ hg0)
  have hv0 : v ≠ 0 := right_ne_zero_of_mul (huv ▸ hg0)
  have hsum : u.totalDegree + v.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0, ← huv, hg]
  rcases (show u.totalDegree = 0 ∨ v.totalDegree = 0 by omega) with hu_deg | hv_deg
  · exact Or.inl ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hu0).mpr hu_deg)
  · exact Or.inr ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hv0).mpr hv_deg)

example {k : ℕ} (hk : 1 ≤ k) :
    ∃ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
      P.Nonempty ∧ P.card = 2 * k ^ 3 ∧ 𝒞.card = k ^ 3 ∧
        (∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℝ 1 γ) ∧
        ¬ HasBipartiteSubgraph P 𝒞 2 2 ∧
        k ^ 4 ≤ curvePointIncidences P 𝒞 ∧
        (1 / 2 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) ≤
          (curvePointIncidences P 𝒞 : ℝ) := by
  classical
  let pt : ℕ × ℕ → (Fin 2 → ℝ) := fun xy ↦ ![(xy.1 : ℝ), (xy.2 : ℝ)]
  let linePoly : ℕ × ℕ → MvPolynomial (Fin 2) ℝ := fun ab ↦
    MvPolynomial.X 1 - MvPolynomial.C (ab.1 : ℝ) * MvPolynomial.X 0 - MvPolynomial.C (ab.2 : ℝ)
  let lineSet : ℕ × ℕ → Set (Fin 2 → ℝ) :=
    fun ab ↦ MvPolynomial.zeroLocus ℝ (Ideal.span {linePoly ab})
  have hpt_inj : Function.Injective pt := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
    have hx : x₁ = x₂ := Nat.cast_injective (R := ℝ) (by simpa [pt] using congrFun h 0)
    have hy : y₁ = y₂ := Nat.cast_injective (R := ℝ) (by simpa [pt] using congrFun h 1)
    subst hx hy; rfl
  have hmem_line (ab : ℕ × ℕ) (v : Fin 2 → ℝ) :
      v ∈ lineSet ab ↔ v 1 = (ab.1 : ℝ) * v 0 + (ab.2 : ℝ) := by
    rw [mem_zeroLocus_span_singleton]
    simp only [linePoly, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    constructor <;> intro h <;> linarith
  have hline_inj : Function.Injective lineSet := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have hb : b₁ = b₂ := by
      have h0 : ![0, (b₁ : ℝ)] ∈ lineSet (a₁, b₁) := (hmem_line _ _).mpr (by simp)
      rw [h, hmem_line] at h0; exact Nat.cast_injective (R := ℝ) (by simpa using h0)
    subst hb
    have ha : a₁ = a₂ := by
      have h1 : ![1, (a₁ : ℝ) + (b₁ : ℝ)] ∈ lineSet (a₁, b₁) := (hmem_line _ _).mpr (by simp)
      rw [h, hmem_line] at h1
      exact Nat.cast_injective (R := ℝ) (by
        have h1' : (a₁ : ℝ) + (b₁ : ℝ) = (a₂ : ℝ) * 1 + (b₁ : ℝ) := by simpa using h1
        linarith)
    subst ha; rfl
  let P : Finset (Fin 2 → ℝ) := (Finset.range k ×ˢ Finset.range (2 * k ^ 2)).image pt
  let 𝒞 : Finset (Set (Fin 2 → ℝ)) := (Finset.range k ×ˢ Finset.range (k ^ 2)).image lineSet
  have hP_card : P.card = 2 * k ^ 3 := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_product, Finset.card_range,
      Finset.card_range]; ring
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by rw [hP_card]; positivity)
  have h𝒞_card : 𝒞.card = k ^ 3 := by
    rw [Finset.card_image_of_injective _ hline_inj, Finset.card_product, Finset.card_range,
      Finset.card_range]; ring
  have h𝒞_irr : ∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℝ 1 γ := fun γ hγ ↦ by
    obtain ⟨ab, -, rfl⟩ := Finset.mem_image.mp hγ
    have hdeg_le : (linePoly ab).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X _).le
          ((MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))))
        (by rw [MvPolynomial.totalDegree_C]; omega))
    have hdeg_eq : (linePoly ab).totalDegree = 1 := le_antisymm hdeg_le (by
      by_contra hlt
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (show (linePoly ab).totalDegree = 0 by omega)
      have h0 := congrArg (MvPolynomial.eval ![0, 0]) hc
      have h1 := congrArg (MvPolynomial.eval ![0, 1]) hc
      simp [linePoly] at h0 h1; linarith)
    exact ⟨linePoly ab, irreducible_of_totalDegree_eq_one hdeg_eq, hdeg_le, rfl⟩
  have hfree : ¬ HasBipartiteSubgraph P 𝒞 2 2 := by
    simpa using not_hasBipartiteSubgraph_of_irred_curves 1 P 𝒞 h𝒞_irr
  have hinc_lb : k ^ 4 ≤ curvePointIncidences P 𝒞 := by
    rw [curvePointIncidences_eq_sum_curves]
    have hline_pts (ab : ℕ × ℕ) (hab : ab ∈ Finset.range k ×ˢ Finset.range (k ^ 2)) :
        k ≤ (P.filter fun p ↦ p ∈ lineSet ab).card := by
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab; rw [Finset.mem_range] at ha hb
      let φ : ℕ → (Fin 2 → ℝ) := fun x ↦ pt (x, ab.1 * x + ab.2)
      have hφ_inj : Function.Injective φ := fun _ _ h ↦ congrArg Prod.fst (hpt_inj h)
      have hφ_sub : (Finset.range k).image φ ⊆ P.filter fun p ↦ p ∈ lineSet ab := by
        intro p hp; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp; rw [Finset.mem_range] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, ab.1 * x + ab.2),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr ?_⟩, rfl⟩, ?_⟩
        · have hax : ab.1 * x < k ^ 2 := by rw [sq]; exact Nat.mul_lt_mul'' ha hx
          omega
        · rw [hmem_line]; simp [φ, pt]
      calc
        k = ((Finset.range k).image φ).card := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_range]
        _ ≤ (P.filter fun p ↦ p ∈ lineSet ab).card := Finset.card_le_card hφ_sub
    calc
      k ^ 4 = 𝒞.card * k := by rw [h𝒞_card]; ring
      _ = ∑ _γ ∈ 𝒞, k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ γ ∈ 𝒞, (P.filter fun p ↦ p ∈ γ).card := Finset.sum_le_sum fun γ hγ ↦
        let ⟨ab, hab, h⟩ := Finset.mem_image.mp hγ; h ▸ hline_pts ab hab
  have hrpow_cube : (((k : ℝ) ^ (3 : ℕ)) ^ (2 / 3 : ℝ)) = (k : ℝ) ^ (2 : ℕ) := by
    have hexp : ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg k), hexp, Real.rpow_natCast]
  have hP_rpow : (P.card : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
    rw [hP_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity), hrpow_cube]
  have h𝒞_rpow : (𝒞.card : ℝ) ^ (2 / 3 : ℝ) = (k : ℝ) ^ 2 := by
    rw [h𝒞_card, Nat.cast_pow, hrpow_cube]
  have htwo_le : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have hle : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hle; linarith
  have hreal_lb : (1 / 2 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) ≤
      (curvePointIncidences P 𝒞 : ℝ) := by
    rw [hP_rpow, h𝒞_rpow]
    calc
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ 2) * (k : ℝ) ^ 2
        = ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) * (k : ℝ) ^ 4 := by ring
      _ ≤ 1 * (k : ℝ) ^ 4 := mul_le_mul_of_nonneg_right htwo_le (by positivity)
      _ = ((k ^ 4 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (curvePointIncidences P 𝒞 : ℝ) := by exact_mod_cast hinc_lb
  exact ⟨P, 𝒞, hP_ne, hP_card, h𝒞_card, h𝒞_irr, hfree, hinc_lb, hreal_lb⟩

end TightnessWitness

end PaperLib.PlanarIncidence.PolynomialPartitionCore
