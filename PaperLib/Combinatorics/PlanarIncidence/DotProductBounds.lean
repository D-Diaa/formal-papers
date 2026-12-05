module

public import PaperLib.Combinatorics.PlanarIncidence.RadialConfiguration
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.PlanarIncidence.CircleConfiguration
import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter

/-!
# Szemerédi–Trotter Supporting-Line Bounds and the Distinct Dot Products Conjecture

Proves the Hanson–Roche-Newton–Senger supporting-line bound (`exists_card_image_inner_ge_hanson` and
`mul_card_supportingLines_le_sq_card_dotProductSet`) from the Szemerédi–Trotter point–line incidence
theorem, derives the elementary `|P| ≤ 2 |D(P)|^2` and two-thirds-exponent `Ω(|P|^(2/3))` lower
bounds, states `DistinctDotProductsConjecture` together with its uniform linear equivalence and
small-set bounds, and provides non-vacuity and hypothesis-sharpness counterexamples. All results are
proved under standard Lean axioms.

## Main declarations

- **Hanson–Roche-Newton–Senger Lemma 3.1**:
  `PlanarDotProducts.exists_card_image_inner_ge_hanson`,
  `PlanarDotProducts.mul_card_supportingLines_le_sq_card_dotProductSet`.
- **Polynomial lower bounds and small-set bounds**:
  `PlanarDotProducts.card_le_two_mul_sq_card_dotProductSet`,
  `PlanarDotProducts.card_dotProductSet_ge_two_thirds`,
  `PlanarDotProducts.card_dotProductSet_ge_half_of_card_le_four`.
- **Distinct Dot Products Conjecture**:
  `PlanarDotProducts.DistinctDotProductsConjecture`,
  `PlanarDotProducts.distinctDotProductsConjecture_def`,
  `PlanarDotProducts.distinctDotProductsConjecture_iff`,
  `PlanarDotProducts.distinctDotProductsConjecture_iff_exists_pos`,
  `PlanarDotProducts.distinctDotProductsConjecture_iff_uniform`.
- **Non-vacuity and sharpness counterexamples**:
  `PlanarDotProducts.exists_hanson_dotProduct_witness`,
  `PlanarDotProducts.exists_counterexample_line_bound_finrank_two`,
  `PlanarDotProducts.exists_counterexample_geomProg_neg_one`.
-/

public section

namespace PlanarDotProducts

open scoped RealInnerProductSpace

private lemma rpow_half_mul_rpow_half_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ^ 2 = a * b := by
  have ha2 : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hb2 : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  rw [mul_pow, ha2, hb2]

private lemma eq_span_singleton_of_mem_of_finrank_eq_one
    {ℓ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : Module.finrank ℝ ℓ = 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hvℓ : v ∈ ℓ) (hv0 : v ≠ 0) :
    Submodule.span ℝ {v} = ℓ := by
  have hle : Submodule.span ℝ {v} ≤ ℓ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvℓ)
  have hfin : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
  have hfd : FiniteDimensional ℝ ℓ := Module.finite_of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hℓ.symm)

/-! ### 1. Hanson–Roche-Newton–Senger Supporting-Line Bound -/

section HansonLemma

private lemma span_eq_of_ker_innerSL_eq {q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hker : LinearMap.ker (innerSL ℝ q₁).toLinearMap =
      LinearMap.ker (innerSL ℝ q₂).toLinearMap) :
    Submodule.span ℝ {q₁} = Submodule.span ℝ {q₂} := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-q₁ 1, q₁ 0]
  have hv_eval : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪x, v⟫ = x 0 * (-q₁ 1) + x 1 * q₁ 0 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v, mul_comm]
  have hv₁ : v ∈ LinearMap.ker (innerSL ℝ q₁).toLinearMap := by
    change ⟪q₁, v⟫ = 0; rw [hv_eval q₁]; ring
  have hv₂ : q₂ 0 * (-q₁ 1) + q₂ 1 * q₁ 0 = 0 := by
    have hv' : v ∈ LinearMap.ker (innerSL ℝ q₂).toLinearMap := hker ▸ hv₁
    have hv'' : ⟪q₂, v⟫ = 0 := hv'
    rwa [hv_eval q₂] at hv''
  have hsmul : (q₁ 0 ^ 2 + q₁ 1 ^ 2) • q₂ = (q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1) • q₁ := by
    ext i; fin_cases i
    · change (q₁ 0 ^ 2 + q₁ 1 ^ 2) * q₂ 0 = (q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1) * q₁ 0
      linear_combination -(q₁ 1) * hv₂
    · change (q₁ 0 ^ 2 + q₁ 1 ^ 2) * q₂ 1 = (q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1) * q₁ 1
      linear_combination (q₁ 0) * hv₂
  have hnorm_ne : q₁ 0 ^ 2 + q₁ 1 ^ 2 ≠ 0 := by
    have hsq : ‖q₁‖ ^ 2 = q₁ 0 ^ 2 + q₁ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [← hsq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hq₁)
  have hq₂_mem : q₂ ∈ Submodule.span ℝ {q₁} := by
    rw [Submodule.mem_span_singleton]
    refine ⟨(q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1) / (q₁ 0 ^ 2 + q₁ 1 ^ 2), ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← hsmul, smul_smul, inv_mul_cancel₀ hnorm_ne, one_smul]
  exact (eq_span_singleton_of_mem_of_finrank_eq_one
    (finrank_span_singleton hq₁) hq₂_mem hq₂).symm

/-- **Hanson–Roche-Newton–Senger Lemma 3.1** (*J. Lond. Math. Soc.* 107 (2023), 1900–1923): for
every finite planar point set `P` with `2 ≤ P.card`, some point `p ∈ P` generates at least
`0.01 * |P|^(1/2) * |supportingLines P|^(1/2)` distinct pinned dot products `⟪p, q⟫`. -/
theorem exists_card_image_inner_ge_hanson [DecidableEq ℝ]
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : 2 ≤ P.card) :
    ∃ p ∈ P, (P.card : ℝ) ^ (1 / 2 : ℝ) * ((supportingLines P).card : ℝ) ^ (1 / 2 : ℝ) ≤
      100 * ((P.image (⟪p, ·⟫)).card : ℝ) := by
  classical
  set n := P.card
  set m := (supportingLines P).card
  have hm1 : 1 ≤ m := one_le_card_supportingLines_of_two_le_card hP
  have hmn : m ≤ n := card_supportingLines_le_card P
  have hcore : ∃ p ∈ P, (n : ℝ) * (m : ℝ) ≤ 10000 * ((P.image (⟪p, ·⟫)).card : ℝ) ^ 2 := by
    by_cases hm12 : m ≤ 12
    · obtain ⟨ℓ, hℓ, L, hL_iff, hpop⟩ := exists_popular_supportingLine_card hP
      obtain ⟨p, hp, hp0, hℓ_eq⟩ := mem_supportingLines_iff.mp hℓ
      have hP_sub : (L : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ := fun _ hx ↦
        ((hL_iff _).mp hx).2
      have hp_mem : p ∈ L := (hL_iff p).mpr ⟨hp, by
        rw [hℓ_eq]; exact Submodule.mem_span_singleton_self p⟩
      have himg_eq : (L.image (⟪p, ·⟫)).card = L.card :=
        card_image_inner_eq_card_of_subset_line (finrank_eq_one_of_mem_supportingLines hℓ)
          hP_sub hp_mem hp0
      have himg_le : L.card ≤ (P.image (⟪p, ·⟫)).card := by
        rw [← himg_eq]
        exact Finset.card_le_card (Finset.image_subset_image fun _ hx ↦ ((hL_iff _).mp hx).1)
      have hpop' : n ≤ (P.image (⟪p, ·⟫)).card * m :=
        hpop.trans (Nat.mul_le_mul_right m himg_le)
      have hm3 : m ^ 3 ≤ 10000 * n := by
        have h1728 : m ^ 3 ≤ 12 ^ 3 := Nat.pow_le_pow_left hm12 3
        omega
      have hnat : n * m * m ^ 2 ≤ (10000 * (P.image (⟪p, ·⟫)).card ^ 2) * m ^ 2 := by
        calc n * m * m ^ 2 = n * m ^ 3 := by ring
          _ ≤ n * (10000 * n) := Nat.mul_le_mul_left n hm3
          _ = 10000 * n ^ 2 := by ring
          _ ≤ 10000 * ((P.image (⟪p, ·⟫)).card * m) ^ 2 :=
              Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hpop' 2)
          _ = (10000 * (P.image (⟪p, ·⟫)).card ^ 2) * m ^ 2 := by ring
      have hnm : n * m ≤ 10000 * (P.image (⟪p, ·⟫)).card ^ 2 :=
        Nat.le_of_mul_le_mul_right hnat (Nat.pow_pos hm1)
      have hreal : (n : ℝ) * (m : ℝ) ≤ 10000 * ((P.image (⟪p, ·⟫)).card : ℝ) ^ 2 := by
        exact_mod_cast hnm
      refine ⟨p, hp, ?_⟩
      convert hreal using 4
    · have hm13 : 13 ≤ m := by omega
      let rep : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun ℓ ↦
        if h : ℓ ∈ supportingLines P then Classical.choose (mem_supportingLines_iff.mp h) else 0
      have hrep_spec : ∀ {ℓ}, ℓ ∈ supportingLines P →
          rep ℓ ∈ P ∧ rep ℓ ≠ 0 ∧ ℓ = Submodule.span ℝ {rep ℓ} := fun h ↦ by
        simp only [rep, h, ↓reduceDIte]
        exact Classical.choose_spec (mem_supportingLines_iff.mp h)
      have hrep_inj : Set.InjOn rep (supportingLines P : Set _) := fun ℓ₁ h₁ ℓ₂ h₂ heq ↦
        (hrep_spec h₁).2.2.trans ((congrArg (fun x ↦ Submodule.span ℝ {x}) heq).trans
          (hrep_spec h₂).2.2.symm)
      let Q : Finset (EuclideanSpace ℝ (Fin 2)) := (supportingLines P).image rep
      have hQ_card : Q.card = m := Finset.card_image_of_injOn hrep_inj
      have hQ_sub : Q ⊆ P := fun q hq ↦ by
        obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hq; exact (hrep_spec hℓ).1
      have hQ_ne0 : ∀ q ∈ Q, q ≠ 0 := fun q hq ↦ by
        obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hq; exact (hrep_spec hℓ).2.1
      have hQ_span_inj : ∀ q₁ q₂, q₁ ∈ Q → q₂ ∈ Q →
          Submodule.span ℝ {q₁} = Submodule.span ℝ {q₂} → q₁ = q₂ := by
        intro q₁ q₂ hq₁ hq₂ hsp
        obtain ⟨ℓ₁, hℓ₁, rfl⟩ := Finset.mem_image.mp hq₁
        obtain ⟨ℓ₂, hℓ₂, rfl⟩ := Finset.mem_image.mp hq₂
        have hℓ_eq : ℓ₁ = ℓ₂ := (hrep_spec hℓ₁).2.2.trans (hsp.trans (hrep_spec hℓ₂).2.2.symm)
        rw [hℓ_eq]
      have hQ_ne : Q.Nonempty := Finset.card_pos.mp (hQ_card ▸ hm1)
      obtain ⟨p, hpQ, hp_max⟩ := Finset.exists_max_image Q (fun q ↦ (P.image (⟪q, ·⟫)).card) hQ_ne
      set K := (P.image (⟪p, ·⟫)).card
      let pairs : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
        Q.biUnion fun q ↦ (P.image (⟪q, ·⟫)).image fun d ↦ (q, d)
      let L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
        pairs.image fun qd ↦ AffineSubspace.innerEqLine qd.1 qd.2
      have hpairs_mem : ∀ {qd}, qd ∈ pairs → qd.1 ∈ Q ∧ qd.2 ∈ P.image (⟪qd.1, ·⟫) := by
        intro ⟨q, d⟩ hqd
        obtain ⟨q', hq', hmem⟩ := Finset.mem_biUnion.mp hqd
        obtain ⟨d', hd', hpair⟩ := Finset.mem_image.mp hmem
        have hqq : q' = q := congrArg Prod.fst hpair
        have hdd : d' = d := congrArg Prod.snd hpair
        exact ⟨hqq ▸ hq', hqq ▸ hdd ▸ hd'⟩
      have hinj_line : Set.InjOn (fun qd : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          AffineSubspace.innerEqLine qd.1 qd.2) (pairs : Set _) := by
        rintro ⟨q₁, d₁⟩ h₁ ⟨q₂, d₂⟩ h₂ hline
        dsimp only at hline
        have hq₁Q := (hpairs_mem h₁).1
        have hq₂Q := (hpairs_mem h₂).1
        have hq₁0 := hQ_ne0 q₁ hq₁Q
        have hq₂0 := hQ_ne0 q₂ hq₂Q
        have hker : LinearMap.ker (innerSL ℝ q₁).toLinearMap =
            LinearMap.ker (innerSL ℝ q₂).toLinearMap := by
          rw [← AffineSubspace.direction_innerEqLine hq₁0 d₁,
            ← AffineSubspace.direction_innerEqLine hq₂0 d₂, hline]
        have hq_eq : q₁ = q₂ :=
          hQ_span_inj q₁ q₂ hq₁Q hq₂Q (span_eq_of_ker_innerSL_eq hq₁0 hq₂0 hker)
        subst hq_eq
        obtain ⟨x, hx⟩ := AffineSubspace.innerEqLine_nonempty hq₁0 d₁
        have hx₁ : ⟪q₁, x⟫ = d₁ := (AffineSubspace.mem_innerEqLine_iff q₁ x d₁).mp hx
        have hx₂ : ⟪q₁, x⟫ = d₂ :=
          (AffineSubspace.mem_innerEqLine_iff q₁ x d₂).mp (hline ▸ hx)
        exact Prod.ext rfl (hx₁.symm.trans hx₂)
      have hL_card : L.card ≤ m * K := by
        have hdisj : (Q : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
            (fun q ↦ (P.image (⟪q, ·⟫)).image fun d ↦ (q, d)) := by
          intro q₁ _ q₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h₁ h₂
          obtain ⟨d₁, _, h₁'⟩ := Finset.mem_image.mp h₁
          obtain ⟨d₂, _, h₂'⟩ := Finset.mem_image.mp h₂
          exact hne ((congrArg Prod.fst h₁').trans (congrArg Prod.fst h₂').symm)
        have hL_eq : L.card = pairs.card := Finset.card_image_of_injOn hinj_line
        calc L.card = pairs.card := hL_eq
          _ = ∑ q ∈ Q, ((P.image (⟪q, ·⟫)).image fun d ↦ (q, d)).card :=
              Finset.card_biUnion hdisj
          _ = ∑ q ∈ Q, (P.image (⟪q, ·⟫)).card := by
              refine Finset.sum_congr rfl fun q _ ↦ Finset.card_image_of_injective _ ?_
              intro d₁ d₂ hd; exact congrArg Prod.snd hd
          _ ≤ ∑ _ ∈ Q, K := Finset.sum_le_sum fun q hq ↦ hp_max q hq
          _ = m * K := by rw [Finset.sum_const, smul_eq_mul, hQ_card]
      have hL_dim : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 := fun ℓ hℓ ↦ by
        obtain ⟨qd, hqd, rfl⟩ := Finset.mem_image.mp hℓ
        exact AffineSubspace.finrank_direction_innerEqLine (hQ_ne0 qd.1 (hpairs_mem hqd).1) qd.2
      have hinc : AffineSubspace.pointLineIncidences P L = n * m := by
        rw [AffineSubspace.pointLineIncidences_def]
        have hbij : (P ×ˢ Q).card =
            ((P ×ˢ L).filter fun pl ↦ pl.1 ∈ pl.2).card := by
          refine Finset.card_bij
            (fun (xq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) _ ↦
              (xq.1, AffineSubspace.innerEqLine xq.2 ⟪xq.2, xq.1⟫)) ?_ ?_ ?_
          · rintro ⟨x, q⟩ hxq
            rw [Finset.mem_product] at hxq
            have hmemL : AffineSubspace.innerEqLine q ⟪q, x⟫ ∈ L := by
              refine Finset.mem_image.mpr ⟨(q, ⟪q, x⟫), Finset.mem_biUnion.mpr ⟨q, hxq.2, ?_⟩, rfl⟩
              exact Finset.mem_image.mpr ⟨⟪q, x⟫, Finset.mem_image_of_mem _ hxq.1, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxq.1, hmemL⟩,
              (AffineSubspace.mem_innerEqLine_iff q x ⟪q, x⟫).mpr rfl⟩
          · rintro ⟨x₁, q₁⟩ h₁ ⟨x₂, q₂⟩ h₂ heq
            rw [Finset.mem_product] at h₁ h₂
            have hx : x₁ = x₂ := congrArg Prod.fst heq
            have hqd₁ : (q₁, ⟪q₁, x₁⟫) ∈ pairs := Finset.mem_biUnion.mpr ⟨q₁, h₁.2,
              Finset.mem_image.mpr ⟨⟪q₁, x₁⟫, Finset.mem_image_of_mem _ h₁.1, rfl⟩⟩
            have hqd₂ : (q₂, ⟪q₂, x₂⟫) ∈ pairs := Finset.mem_biUnion.mpr ⟨q₂, h₂.2,
              Finset.mem_image.mpr ⟨⟪q₂, x₂⟫, Finset.mem_image_of_mem _ h₂.1, rfl⟩⟩
            have hq : q₁ = q₂ := congrArg Prod.fst (hinj_line hqd₁ hqd₂ (congrArg Prod.snd heq))
            exact Prod.ext hx hq
          · rintro ⟨x, ℓ⟩ hxℓ
            simp only [Finset.mem_filter, Finset.mem_product] at hxℓ
            obtain ⟨⟨hxP, ℓmem⟩, hx_in⟩ := hxℓ
            obtain ⟨⟨q, d⟩, hqd, rfl⟩ := Finset.mem_image.mp ℓmem
            have hqQ : q ∈ Q := (hpairs_mem hqd).1
            have hd_eq : ⟪q, x⟫ = d := (AffineSubspace.mem_innerEqLine_iff q x d).mp hx_in
            exact ⟨(x, q), Finset.mem_product.mpr ⟨hxP, hqQ⟩, by simp [hd_eq]⟩
        rw [← hbij, Finset.card_product, hQ_card]
      have hst := AffineSubspace.pointLineIncidences_le_szemerediTrotter P L hL_dim
      rw [hinc] at hst
      change ((n * m : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (n : ℝ) + (L.card : ℝ) at hst
      rw [Nat.cast_mul] at hst
      have hL_real : (L.card : ℝ) ≤ (m : ℝ) * (K : ℝ) := by exact_mod_cast hL_card
      have hL_rpow : (L.card : ℝ) ^ (2 / 3 : ℝ) ≤ ((m : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hL_real (by norm_num)
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hst' : (n : ℝ) * (m : ℝ) ≤
          4 * (n : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ) +
            4 * (n : ℝ) + (m : ℝ) * (K : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hL_rpow (show (0 : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) by
          positivity)
        linarith
      have h4n : 4 * (n : ℝ) ≤ (4 / 13 : ℝ) * ((n : ℝ) * (m : ℝ)) := by
        have hm13r : (13 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm13
        nlinarith
      have hred : (9 / 13 : ℝ) * ((n : ℝ) * (m : ℝ)) ≤
          4 * (n : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ) + (m : ℝ) * (K : ℝ) := by
        linarith
      have hnm_real : (n : ℝ) * (m : ℝ) ≤ 10000 * (K : ℝ) ^ 2 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rcases le_total ((m : ℝ) * (K : ℝ))
            (4 * (n : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) with hbig | hbig
        · have hdom : (9 / 26 : ℝ) * ((n : ℝ) * (m : ℝ)) ≤
              4 * (n : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ) := by linarith
          have hcube : ((9 / 26 : ℝ) * ((n : ℝ) * (m : ℝ))) ^ 3 ≤
              (4 * (n : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hdom 3
          have hn23 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]; norm_num
          have hmK23 : (((m : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) =
              ((m : ℝ) * (K : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have hrhs : (4 * (n : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 =
              64 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
            rw [mul_pow, mul_pow, hn23, hmK23]; ring
          rw [hrhs] at hcube
          have hlhs : ((9 / 26 : ℝ) * ((n : ℝ) * (m : ℝ))) ^ 3 =
              ((729 / 17576 : ℝ) * ((n : ℝ) * (m : ℝ))) * ((n : ℝ) ^ 2 * (m : ℝ) ^ 2) := by ring
          rw [hlhs] at hcube
          have hfac : (64 * (K : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (m : ℝ) ^ 2) =
              64 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * (K : ℝ) ^ 2 := by ring
          rw [← hfac] at hcube
          have hdiv := le_of_mul_le_mul_right hcube
            (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 * (m : ℝ) ^ 2)
          nlinarith [sq_nonneg (K : ℝ)]
        · have hdom : (9 / 26 : ℝ) * ((n : ℝ) * (m : ℝ)) ≤ (m : ℝ) * (K : ℝ) := by linarith
          have hn_le_K : (9 / 26 : ℝ) * (n : ℝ) ≤ (K : ℝ) :=
            le_of_mul_le_mul_right (by linarith) hm_pos
          have hmnr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          nlinarith [sq_nonneg (K : ℝ)]
      refine ⟨p, hQ_sub hpQ, ?_⟩
      convert hnm_real using 4
  obtain ⟨p, hp, hsq⟩ := hcore
  refine ⟨p, hp, ?_⟩
  have hsq' : ((n : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤
      (100 * ((P.image (⟪p, ·⟫)).card : ℝ)) ^ 2 := by
    rw [rpow_half_mul_rpow_half_sq (Nat.cast_nonneg n) (Nat.cast_nonneg m), mul_pow]
    linarith
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) by positivity,
    show (0 : ℝ) ≤ 100 * ((P.image (⟪p, ·⟫)).card : ℝ) by positivity]

/-- Consequence of Hanson–Roche-Newton–Senger Lemma 3.1: for `2 ≤ P.card`,
`(P.card : ℝ) * ((supportingLines P).card : ℝ) ≤ 10000 * ((dotProductSet P).card : ℝ) ^ 2`. -/
theorem mul_card_supportingLines_le_sq_card_dotProductSet
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : 2 ≤ P.card) :
    (P.card : ℝ) * ((supportingLines P).card : ℝ) ≤
      10000 * ((dotProductSet P).card : ℝ) ^ 2 := by
  classical
  obtain ⟨p, hp, hle⟩ := exists_card_image_inner_ge_hanson hP
  have himg : ((P.image (⟪p, ·⟫)).card : ℝ) ≤ ((dotProductSet P).card : ℝ) := by
    exact_mod_cast card_image_inner_le_card_dotProductSet hp
  have hle' : (P.card : ℝ) ^ (1 / 2 : ℝ) * ((supportingLines P).card : ℝ) ^ (1 / 2 : ℝ) ≤
      100 * ((dotProductSet P).card : ℝ) := hle.trans (by linarith)
  have hsq : ((P.card : ℝ) ^ (1 / 2 : ℝ) * ((supportingLines P).card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤
      (100 * ((dotProductSet P).card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle' 2
  rw [rpow_half_mul_rpow_half_sq (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_pow] at hsq
  linarith

end HansonLemma

/-! ### 2. Two-Thirds Lower Bound, Small Sets, and the Distinct Dot Products Conjecture -/

section TwoThirdsAndConjecture

/-- Elementary circle-pigeonhole lower bound:
`(P.card : ℝ) ≤ 2 * ((dotProductSet P).card : ℝ) ^ 2`. -/
theorem card_le_two_mul_sq_card_dotProductSet (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (P.card : ℝ) ≤ 2 * ((dotProductSet P).card : ℝ) ^ 2 := by
  classical
  have hnat : P.card ≤ 2 * (dotProductSet P).card ^ 2 := by
    by_cases hP : P.Nonempty
    · obtain ⟨S, hS, C, hC_iff, hpop⟩ := exists_popular_supportingCircle hP
      obtain ⟨p, _, rfl⟩ := mem_supportingCircles_iff.mp hS
      have hsub : (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ‖p‖ := fun _ hx ↦
        ((hC_iff _).mp hx).2
      have hcircle := card_le_two_mul_card_dotProductSet_of_subset_sphere (norm_nonneg p) hsub
      have hmono : (dotProductSet C).card ≤ (dotProductSet P).card :=
        Finset.card_le_card (dotProductSet_mono fun _ hx ↦ ((hC_iff _).mp hx).1)
      have hcs := card_supportingCircles_le_card_dotProductSet P
      calc P.card ≤ C.card * (supportingCircles P).card := hpop
        _ ≤ (2 * (dotProductSet P).card) * (dotProductSet P).card :=
            Nat.mul_le_mul (hcircle.trans (Nat.mul_le_mul_left 2 hmono)) hcs
        _ = 2 * (dotProductSet P).card ^ 2 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hP]; simp
  exact_mod_cast hnat

/-- Hanson–Roche-Newton–Senger two-thirds exponent lower bound:
`(1 / 100 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) ≤ ((dotProductSet P).card : ℝ)`. -/
theorem card_dotProductSet_ge_two_thirds (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (1 / 100 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) ≤ ((dotProductSet P).card : ℝ) := by
  classical
  rcases Nat.lt_trichotomy P.card 1 with h0 | h1 | h2
  · have hcard0 : P.card = 0 := by omega
    rw [hcard0]; simp [Real.zero_rpow]
  · have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    have hD1 : (1 : ℝ) ≤ ((dotProductSet P).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (dotProductSet_nonempty_iff.mpr hPne)
    rw [h1]; norm_num; linarith
  · have hm1 : 1 ≤ (supportingLines P).card := one_le_card_supportingLines_of_two_le_card h2
    have hn_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (by omega : 0 < P.card)
    rcases le_total ((P.card : ℝ) ^ (1 / 3 : ℝ)) ((supportingLines P).card : ℝ) with hbig | hsmall
    · have h43 : ((P.card : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤
          10000 * ((dotProductSet P).card : ℝ) ^ 2 := by
        have hmul : (P.card : ℝ) * (P.card : ℝ) ^ (1 / 3 : ℝ) ≤
            (P.card : ℝ) * ((supportingLines P).card : ℝ) :=
          mul_le_mul_of_nonneg_left hbig hn_pos.le
        have hhan := mul_card_supportingLines_le_sq_card_dotProductSet h2
        have hpow : ((P.card : ℝ) ^ (2 / 3 : ℝ)) ^ (2 : ℕ) =
            (P.card : ℝ) * (P.card : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          conv_rhs => lhs; rw [← Real.rpow_one (P.card : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hpow]; exact hmul.trans hhan
      have hsq : ((1 / 100 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤
          ((dotProductSet P).card : ℝ) ^ 2 := by
        rw [mul_pow]; linarith
      nlinarith [show (0 : ℝ) ≤ (1 / 100 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) by positivity,
        show (0 : ℝ) ≤ ((dotProductSet P).card : ℝ) by positivity]
    · obtain ⟨ℓ, hℓ, L, hL_iff, hpop⟩ := exists_popular_supportingLine_card h2
      have hline : L.card ≤ (dotProductSet P).card :=
        (card_le_card_dotProductSet_of_subset_line (finrank_eq_one_of_mem_supportingLines hℓ)
          (fun _ hx ↦ ((hL_iff _).mp hx).2)).trans
          (Finset.card_le_card (dotProductSet_mono fun _ hx ↦ ((hL_iff _).mp hx).1))
      have hpop_real : (P.card : ℝ) ≤
          ((dotProductSet P).card : ℝ) * ((supportingLines P).card : ℝ) := by
        exact_mod_cast hpop.trans (Nat.mul_le_mul_right _ hline)
      have hmul : ((dotProductSet P).card : ℝ) * ((supportingLines P).card : ℝ) ≤
          ((dotProductSet P).card : ℝ) * (P.card : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
      have hadd : (P.card : ℝ) = (P.card : ℝ) ^ (2 / 3 : ℝ) * (P.card : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h1 : (P.card : ℝ) ≤ ((dotProductSet P).card : ℝ) * (P.card : ℝ) ^ (1 / 3 : ℝ) :=
        hpop_real.trans hmul
      conv_lhs at h1 => rw [hadd]
      have hle : (P.card : ℝ) ^ (2 / 3 : ℝ) ≤ ((dotProductSet P).card : ℝ) :=
        le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hn_pos _)
      have hnonneg : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn_pos.le _
      linarith

/-- Every finite point set `P` in a real inner product space with `P.card ≤ 4` satisfies
`(P.card : ℝ) ≤ 2 * ((dotProductSet P).card : ℝ)`. -/
theorem card_dotProductSet_ge_half_of_card_le_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (hP : P.card ≤ 4) :
    (P.card : ℝ) ≤ 2 * ((dotProductSet P).card : ℝ) := by
  have hnat : P.card ≤ 2 * (dotProductSet P).card := by
    rcases Nat.lt_trichotomy P.card 1 with h0 | h1 | h2
    · omega
    · have hD1 : 1 ≤ (dotProductSet P).card :=
        Finset.card_pos.mpr (dotProductSet_nonempty_iff.mpr (Finset.card_pos.mp (by omega)))
      omega
    · have h1lt : 1 < P.card := by omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1lt
      have hD2 : 2 ≤ (dotProductSet P).card := by
        by_contra hlt
        have hD1 : 1 ≤ (dotProductSet P).card :=
          Finset.card_pos.mpr (dotProductSet_nonempty_iff.mpr ⟨p, hp⟩)
        have hDeq1 : (dotProductSet P).card = 1 := by omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hDeq1
        have hpp : ⟪p, p⟫ = x := by
          have hm := inner_mem_dotProductSet hp hp; rw [hx] at hm; exact Finset.mem_singleton.mp hm
        have hpq_eq : ⟪p, q⟫ = x := by
          have hm := inner_mem_dotProductSet hp hq; rw [hx] at hm; exact Finset.mem_singleton.mp hm
        have hqp_eq : ⟪q, p⟫ = x := by rw [real_inner_comm]; exact hpq_eq
        have hqq : ⟪q, q⟫ = x := by
          have hm := inner_mem_dotProductSet hq hq; rw [hx] at hm; exact Finset.mem_singleton.mp hm
        have hdiff : ‖p - q‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            hpp, hpq_eq, hqp_eq, hqq]; ring
        exact hpq (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))
      omega
  exact_mod_cast hnat

/-- The Distinct Dot Products Conjecture in the Euclidean plane (Hanson, Roche-Newton, and Senger,
*J. Lond. Math. Soc.* 107 (2023), 1900–1923): every family of finite planar point sets `P n` with
`(P n).card = n` determines at least `Ω(n)` distinct pairwise dot products. -/
def DistinctDotProductsConjecture : Prop :=
  ∀ P : ℕ → Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ n, (P n).card = n) →
      (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] fun n ↦ ((dotProductSet (P n)).card : ℝ)

/-- Definitional expansion of `PlanarDotProducts.DistinctDotProductsConjecture`. -/
theorem distinctDotProductsConjecture_def :
    DistinctDotProductsConjecture =
      (∀ P : ℕ → Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ n, (P n).card = n) →
          (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] fun n ↦ ((dotProductSet (P n)).card : ℝ)) := by
  rfl

/-- Characterization equivalence for `PlanarDotProducts.DistinctDotProductsConjecture`. -/
@[simp, grind =]
theorem distinctDotProductsConjecture_iff :
    DistinctDotProductsConjecture ↔
      ∀ P : ℕ → Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ n, (P n).card = n) →
          (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] fun n ↦ ((dotProductSet (P n)).card : ℝ) := by
  rfl

/-- Explicit positive-constant lower-bound formulation of `DistinctDotProductsConjecture`. -/
theorem distinctDotProductsConjecture_iff_exists_pos :
    DistinctDotProductsConjecture ↔
      ∀ P : ℕ → Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ n, (P n).card = n) →
          ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, c * (n : ℝ) ≤ ((dotProductSet (P n)).card : ℝ) := by
  constructor
  · intro h P hP; obtain ⟨C, hC⟩ := (h P hP).bound; rw [Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC; have h1 := hN (max N 1) (le_max_left N 1)
    rw [Real.norm_natCast, Real.norm_natCast] at h1
    have hmax_pos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max N 1)
    have hCpos : 0 < C := by
      by_contra hCle; push Not at hCle
      have hcard_nonneg : (0 : ℝ) ≤ ((dotProductSet (P (max N 1))).card : ℝ) := by positivity
      linarith [mul_nonpos_of_nonpos_of_nonneg hCle hcard_nonneg]
    refine ⟨C⁻¹, inv_pos.mpr hCpos, N, fun n hn ↦ ?_⟩
    have hn' := hN n hn; rw [Real.norm_natCast, Real.norm_natCast] at hn'
    exact (inv_mul_le_iff₀ hCpos).mpr hn'
  · intro h P hP; obtain ⟨c, hc, N, hN⟩ := h P hP
    refine Asymptotics.isBigO_iff.mpr ⟨c⁻¹, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_natCast, Real.norm_natCast]; exact (le_inv_mul_iff₀ hc).mpr (hN n hn)

/-- Equivalence between `DistinctDotProductsConjecture` (sequential `Ω(n)` formulation) and a
uniform linear lower bound `∃ c > 0, ∀ P, c * P.card ≤ (dotProductSet P).card`. -/
theorem distinctDotProductsConjecture_iff_uniform :
    DistinctDotProductsConjecture ↔
      ∃ c > (0 : ℝ), ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        c * (P.card : ℝ) ≤ ((dotProductSet P).card : ℝ) := by
  classical
  rw [distinctDotProductsConjecture_iff_exists_pos]
  constructor
  · intro h
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have harb : ∀ n : ℕ, ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q.card = n := fun n ↦ by
      refine ⟨(Finset.range n).image fun j : ℕ ↦ (j : ℝ) • e₀, ?_⟩
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro j₁ j₂ hj
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hj
      dsimp [e₀] at h0; rw [Pi.single_eq_same, mul_one, mul_one] at h0
      exact Nat.cast_injective h0
    have hex : ∀ n : ℕ, ∃ m : ℕ, ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
        Q.card = n ∧ (dotProductSet Q).card = m := fun n ↦
      let ⟨Q, hQ⟩ := harb n; ⟨(dotProductSet Q).card, Q, hQ, rfl⟩
    let minD : ℕ → ℕ := fun n ↦ Nat.find (hex n)
    let Pmin : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) := fun n ↦
      Classical.choose (Nat.find_spec (hex n))
    have hPmin_card : ∀ n : ℕ, (Pmin n).card = n := fun n ↦
      (Classical.choose_spec (Nat.find_spec (hex n))).1
    have hPmin_dot : ∀ n : ℕ, (dotProductSet (Pmin n)).card = minD n := fun n ↦
      (Classical.choose_spec (Nat.find_spec (hex n))).2
    have hPmin_le : ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)),
        (dotProductSet (Pmin Q.card)).card ≤ (dotProductSet Q).card := fun Q ↦ by
      rw [hPmin_dot]; exact Nat.find_min' (hex Q.card) ⟨Q, rfl, rfl⟩
    obtain ⟨c, hc, N, hN⟩ := h Pmin hPmin_card
    let M : ℕ := max N 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    refine ⟨min c (1 / (M : ℝ)), lt_min hc (div_pos one_pos hM_pos), fun Q ↦ ?_⟩
    by_cases hQ0 : Q.card = 0
    · rw [hQ0]; simp
    · by_cases hQN : Q.card < N
      · have hQne : Q.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hQ0)
        have hD1 : (1 : ℝ) ≤ ((dotProductSet Q).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (dotProductSet_nonempty_iff.mpr hQne)
        have hQM : (Q.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Q.card ≤ M)
        calc min c (1 / (M : ℝ)) * (Q.card : ℝ)
            ≤ (1 / (M : ℝ)) * (Q.card : ℝ) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
          _ ≤ (1 / (M : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_left hQM (by positivity)
          _ = 1 := one_div_mul_cancel hM_pos.ne'
          _ ≤ ((dotProductSet Q).card : ℝ) := hD1
      · have hge : N ≤ Q.card := Nat.le_of_not_lt hQN
        have h1 : c * (Q.card : ℝ) ≤ ((dotProductSet (Pmin Q.card)).card : ℝ) := hN Q.card hge
        have h2 : ((dotProductSet (Pmin Q.card)).card : ℝ) ≤ ((dotProductSet Q).card : ℝ) := by
          exact_mod_cast hPmin_le Q
        calc min c (1 / (M : ℝ)) * (Q.card : ℝ)
            ≤ c * (Q.card : ℝ) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
          _ ≤ ((dotProductSet Q).card : ℝ) := h1.trans h2
  · rintro ⟨c, hc, hAll⟩ P hP
    refine ⟨c, hc, 0, fun n _ ↦ ?_⟩
    have h1 := hAll (P n)
    rwa [hP n] at h1

end TwoThirdsAndConjecture

/-! ### 3. Non-Vacuity Witnesses and Hypothesis Sharpness -/

section BoundsWitnesses

private noncomputable def e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

private lemma e0_ne_zero : e0 ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e0] at h0

private lemma e1_ne_zero : e1 ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; simp [e1] at h1

private lemma e0_ne_e1 : e0 ≠ e1 := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e0, e1] at h0

private lemma inner_e0_e0 : ⟪e0, e0⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0]

private lemma inner_e1_e1 : ⟪e1, e1⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e1]

private lemma inner_e0_e1 : ⟪e0, e1⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0, e1]

/-- Nontrivial 2-dimensional witness for `exists_card_image_inner_ge_hanson` and
`card_dotProductSet_ge_two_thirds`: the orthogonal pair `{e₀, e₁}` has `P.card = 2`,
`(supportingLines P).card = 2`, `(dotProductSet P).card = 2`, and `p = e₀ ∈ P` with
`(P.image (⟪e₀, ·⟫)).card = 2`. -/
theorem exists_hanson_dotProduct_witness [DecidableEq ℝ] :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = 2 ∧ (supportingLines P).card = 2 ∧ (dotProductSet P).card = 2 ∧
        (1 / 100 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) ≤ ((dotProductSet P).card : ℝ) ∧
        ∃ p ∈ P, (P.image (⟪p, ·⟫)).card = 2 ∧
          (P.card : ℝ) ^ (1 / 2 : ℝ) * ((supportingLines P).card : ℝ) ^ (1 / 2 : ℝ) ≤
            100 * ((P.image (⟪p, ·⟫)).card : ℝ) := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {e0, e1}
  have hPcard : P.card = 2 := Finset.card_pair e0_ne_e1
  have hspan_ne : Submodule.span ℝ {e0} ≠ Submodule.span ℝ {e1} := fun h ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self e1)
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ht; simp [e0, e1] at h1
  have hlines_eq : supportingLines P = {Submodule.span ℝ {e0}, Submodule.span ℝ {e1}} := by
    ext ℓ; simp only [mem_supportingLines_iff, P, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨p, hp, _, hℓ⟩ ↦ hp.elim (fun h ↦ Or.inl (hℓ.trans (h ▸ rfl)))
        (fun h ↦ Or.inr (hℓ.trans (h ▸ rfl))),
      fun h ↦ h.elim (fun hℓ ↦ ⟨e0, Or.inl rfl, e0_ne_zero, hℓ⟩)
        (fun hℓ ↦ ⟨e1, Or.inr rfl, e1_ne_zero, hℓ⟩)⟩
  have hlines_card : (supportingLines P).card = 2 := by
    rw [hlines_eq, Finset.card_pair hspan_ne]
  have hdots_eq : dotProductSet P = {0, 1} := by
    ext x; simp only [mem_dotProductSet_iff, P, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl, q, rfl | rfl, rfl⟩
      · exact Or.inr inner_e0_e0
      · exact Or.inl inner_e0_e1
      · exact Or.inl (by rw [real_inner_comm, inner_e0_e1])
      · exact Or.inr inner_e1_e1
    · rintro (rfl | rfl)
      · exact ⟨e0, Or.inl rfl, e1, Or.inr rfl, inner_e0_e1⟩
      · exact ⟨e0, Or.inl rfl, e0, Or.inl rfl, inner_e0_e0⟩
  have hdots_card : (dotProductSet P).card = 2 := by
    rw [hdots_eq, Finset.card_pair (by norm_num)]
  have himg_eq : P.image (⟪e0, ·⟫) = {0, 1} := by
    ext x; simp only [Finset.mem_image, P, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨q, rfl | rfl, rfl⟩
      · exact Or.inr inner_e0_e0
      · exact Or.inl inner_e0_e1
    · rintro (rfl | rfl)
      · exact ⟨e1, Or.inr rfl, inner_e0_e1⟩
      · exact ⟨e0, Or.inl rfl, inner_e0_e0⟩
  have himg_card : (P.image (⟪e0, ·⟫)).card = 2 := by
    have h1 : (P.image (⟪e0, ·⟫)).card = ({0, 1} : Finset ℝ).card := by congr 1
    rw [h1, Finset.card_pair (by norm_num)]
  have hhan_bound : (P.card : ℝ) ^ (1 / 2 : ℝ) * ((supportingLines P).card : ℝ) ^ (1 / 2 : ℝ) ≤
      100 * ((P.image (⟪e0, ·⟫)).card : ℝ) := by
    rw [hPcard, hlines_card, himg_card]
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤
        (100 * (2 : ℝ)) ^ 2 := by
      rw [rpow_half_mul_rpow_half_sq (by norm_num) (by norm_num)]; norm_num
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) by positivity]
  exact ⟨P, hPcard, hlines_card, hdots_card, card_dotProductSet_ge_two_thirds P,
    e0, Finset.mem_insert_self _ _, himg_card, hhan_bound⟩

/-- Sharpness counterexample showing `Module.finrank ℝ ℓ = 1` cannot be relaxed to `2` in
`card_le_card_dotProductSet_of_subset_line`: the rotated unit square `{e₀, e₁, -e₀, -e₁}` inside
`⊤` has `P.card = 4` and `(dotProductSet P).card = 3 < 4`. -/
theorem exists_counterexample_line_bound_finrank_two :
    ∃ (ℓ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (P : Finset (EuclideanSpace ℝ (Fin 2))),
      Module.finrank ℝ ℓ = 2 ∧ (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ ∧
        P.card = 4 ∧ (dotProductSet P).card = 3 ∧ (dotProductSet P).card < P.card := by
  obtain ⟨P, hcard, -, -, -, hdots⟩ := isEquallySpacedOnOriginCircle_unitSquare_witness
  refine ⟨⊤, P, ?_, fun _ _ ↦ Submodule.mem_top, hcard, hdots, by omega⟩
  rw [finrank_top, finrank_euclideanSpace_fin]

/-- Sharpness counterexample showing `r ≠ -1` cannot be dropped from
`card_dotProductSet_of_isGeomProgOnOriginLine_ne`: `L = {e₀, -e₀}` satisfies
`IsGeomProgOnOriginLine (-1) L` and `L.Nonempty` with `L.card = 2`, yet
`(dotProductSet L).card = 2 ≠ 2 * L.card - 1`. -/
theorem exists_counterexample_geomProg_neg_one :
    ∃ L : Finset (EuclideanSpace ℝ (Fin 2)),
      IsGeomProgOnOriginLine (-1 : ℝ) L ∧ L.Nonempty ∧
        L.card = 2 ∧ (dotProductSet L).card = 2 ∧ (dotProductSet L).card ≠ 2 * L.card - 1 := by
  classical
  let L : Finset (EuclideanSpace ℝ (Fin 2)) := {e0, -e0}
  have he0_neg : e0 ≠ -e0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e0] at h0; linarith
  have hLcard : L.card = 2 := Finset.card_pair he0_neg
  have hgeom : IsGeomProgOnOriginLine (-1 : ℝ) L := by
    refine isGeomProgOnOriginLine_iff.mpr ⟨e0, e0_ne_zero, ?_⟩
    rw [hLcard]; ext x
    simp only [L, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      interval_cases j
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
  have hdots_eq : dotProductSet L = {1, -1} := by
    ext x; simp only [mem_dotProductSet_iff, L, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl, q, rfl | rfl, rfl⟩ <;>
        simp only [inner_neg_left, inner_neg_right, neg_neg, inner_e0_e0] <;> norm_num
    · rintro (rfl | rfl)
      · exact ⟨e0, Or.inl rfl, e0, Or.inl rfl, inner_e0_e0⟩
      · exact ⟨e0, Or.inl rfl, -e0, Or.inr rfl, by rw [inner_neg_right, inner_e0_e0]⟩
  have hdots_card : (dotProductSet L).card = 2 := by
    rw [hdots_eq, Finset.card_pair (by norm_num)]
  exact ⟨L, hgeom, ⟨e0, Finset.mem_insert_self _ _⟩, hLcard, hdots_card, by omega⟩

end BoundsWitnesses

end PlanarDotProducts
