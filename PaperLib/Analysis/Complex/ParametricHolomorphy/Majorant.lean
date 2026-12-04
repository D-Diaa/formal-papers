module

public import PaperLib.Analysis.Complex.ParametricHolomorphy.Basic
public import PaperLib.Analysis.Complex.ParametricHolomorphy.MultivariateChebyshev

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Cohen–DeVore $\ell^p$-Summable Chebyshev Majorant for $(b, p, \varepsilon)$-Holomorphic Maps

This module constructs the dimension-independent $\ell^p$-summable multi-index bound
`Analysis.exists_cohenDeVore_majorant` on the countable finitely supported multi-index space
`ℕ →₀ ℕ` for any $(b, p, \varepsilon)$-holomorphic Banach-space-valued map
$u \colon [-1, 1]^{\mathbb{N}} \to X$ ($0 < p < 1$), together with the truncation projection
`Analysis.finsuppToFin` and finite-product power helper `Analysis.prod_rpow_eq_finset`.

## Main declarations

* `Analysis.prod_rpow_eq_finset`
* `Analysis.finsuppToFin`
* `Analysis.exists_cohenDeVore_majorant`
-/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace Analysis

private lemma rpow_add_le_rpow_add_rpow {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  simpa using Real.rpow_add_le_add_rpow ha hb hp0 hp1

/-- Distributivity of real powers over finite products of nonnegative factors. -/
theorem prod_rpow_eq_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]


private lemma multiChebyshevCoeff_trunc_norm_le_of_bpe {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {b : ℕ → ℝ} {ε C_ε : ℝ}
    {u : (ℕ → ℝ) → X} (hC : 0 < C_ε)
    (hu : ∀ ρ : ℕ → ℝ, IsBpeAdmissible b ε ρ →
      ∃ uExt : (ℕ → ℂ) → X,
        (∀ y ∈ paramCube, uExt (fun j ↦ (y j : ℂ)) = u y) ∧
        ContinuousOn uExt (Complex.polyBernsteinEllipse ρ) ∧
        (∀ z ∈ Complex.polyTubeNhd ρ, ∀ j : ℕ,
          DifferentiableAt ℂ (fun ζ : ℂ ↦ uExt (Function.update z j ζ)) (z j)) ∧
        (∀ z ∈ Complex.polyBernsteinEllipse ρ, ‖uExt z‖ ≤ C_ε))
    {ρ : ℕ → ℝ} (hρ : IsBpeAdmissible b ε ρ) (m : ℕ) (ν : Fin m → ℕ) :
    ‖multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ u (paramZeroPad m y)) ν‖ ≤
      C_ε * (2 : ℝ) ^ ({j : Fin m | ν j ≠ 0}.toFinset.card) *
        ∏ j : Fin m, (ρ j.1) ^ (-(ν j : ℤ)) := by
  classical
  obtain ⟨uExt, hext, hcont, hdiff, hbnd⟩ := hu ρ hρ
  have hlim_rhs : Filter.Tendsto (fun r : Fin m → ℝ ↦
        C_ε * (2 : ℝ) ^ ({j : Fin m | ν j ≠ 0}.toFinset.card) *
          ∏ j : Fin m, (r j) ^ (-(ν j : ℤ)))
      (Filter.pi fun j : Fin m ↦ 𝓝[<] (ρ j.1))
      (𝓝 (C_ε * (2 : ℝ) ^ ({j : Fin m | ν j ≠ 0}.toFinset.card) *
        ∏ j : Fin m, (ρ j.1) ^ (-(ν j : ℤ)))) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    exact ((continuousAt_zpow₀ (ρ j.1) (-(ν j : ℤ))
      (Or.inl (zero_lt_one.trans (hρ.1 j.1)).ne')).tendsto.mono_left nhdsWithin_le_nhds).comp
      (Filter.tendsto_pi.mp tendsto_id j)
  have h_ev : ∀ᶠ r : Fin m → ℝ in (Filter.pi fun j : Fin m ↦ 𝓝[<] (ρ j.1)),
      ‖multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ u (paramZeroPad m y)) ν‖ ≤
        C_ε * (2 : ℝ) ^ ({j : Fin m | ν j ≠ 0}.toFinset.card) *
          ∏ j : Fin m, (r j) ^ (-(ν j : ℤ)) := by
    have hmem : ∀ j : Fin m, Set.Ioo (1 : ℝ) (ρ j.1) ∈ 𝓝[<] (ρ j.1) :=
      fun j ↦ Ioo_mem_nhdsLT (hρ.1 j.1)
    have hpi_ev : ∀ᶠ r : Fin m → ℝ in (Filter.pi fun j : Fin m ↦ 𝓝[<] (ρ j.1)),
        ∀ j : Fin m, r j ∈ Set.Ioo (1 : ℝ) (ρ j.1) :=
      Filter.eventually_pi fun j ↦ hmem j
    filter_upwards [hpi_ev] with r hr
    have hr1 : ∀ j : Fin m, 1 < r j := fun j ↦ (hr j).1
    have hrρ : ∀ j : Fin m, r j < ρ j.1 := fun j ↦ (hr j).2
    have hmap_K := embedPoly_mapsTo_closed hρ.1 fun j ↦ (hrρ j).le
    have hmap_E := embedPoly_mapsTo_open hρ.1 hr1 fun j ↦ (hrρ j).le
    have hG_cont : ContinuousOn (fun z : Fin m → ℂ ↦ uExt (embedPoly m z))
        (Set.pi Set.univ fun j : Fin m ↦ Complex.closedBernsteinEllipse (r j)) :=
      hcont.comp (continuous_embedPoly m).continuousOn hmap_K
    have hG_diff : ∀ z ∈ Set.pi Set.univ fun j : Fin m ↦ Complex.bernsteinEllipse (r j),
        ∀ j : Fin m,
          DifferentiableAt ℂ (fun ζ ↦ uExt (embedPoly m (Function.update z j ζ))) (z j) :=
      fun z hz j ↦ embedPoly_update_differentiableAt hρ.1 hr1 (fun j ↦ (hrρ j).le) hdiff hz j
    have hG_bnd : ∀ z ∈ Set.pi Set.univ fun j : Fin m ↦ Complex.bernsteinEllipse (r j),
        ‖uExt (embedPoly m z)‖ ≤ C_ε := fun z hz ↦ hbnd _ (hmap_E hz)
    have hcongr_real : Set.EqOn
        (fun y : Fin m → ℝ ↦ u (paramZeroPad m y))
        (fun y : Fin m → ℝ ↦ uExt (embedPoly m (fun j ↦ (y j : ℂ))))
        (truncParamCube m) := fun y hy ↦ by
      have hp := hext (paramZeroPad m y) (paramZeroPad_mem_paramCube hy)
      dsimp only; rw [embedPoly_ofReal_eq_paramZeroPad, hp]
    rw [multiChebyshevCoeff_congr hcongr_real ν]
    exact (norm_multiChebyshevCoeff_le_and_hasSum m r hr1 (fun z ↦ uExt (embedPoly m z)) C_ε hC.le
      hG_cont hG_diff hG_bnd).1 ν
  have : ∀ j : Fin m, (𝓝[<] (ρ j.1)).NeBot := fun _ ↦ inferInstance
  exact ge_of_tendsto hlim_rhs h_ev

/-- Restriction of a finitely supported multi-index on `ℕ` to `Fin m`. -/
@[expose] noncomputable def finsuppToFin {m : ℕ} (ν : ℕ →₀ ℕ) : Fin m → ℕ :=
  fun j ↦ ν j.1

theorem finsuppToFin_def {m : ℕ} (ν : ℕ →₀ ℕ) :
    finsuppToFin (m := m) ν = fun j ↦ ν j.1 := rfl

@[simp, grind =]
theorem finsuppToFin_apply {m : ℕ} (ν : ℕ →₀ ℕ) (j : Fin m) :
    finsuppToFin (m := m) ν j = ν j.1 := rfl

private lemma finsuppToFin_eq_zero_of_lt_not_mem {m : ℕ} {ν : ℕ →₀ ℕ}
    (hm : ∀ j ∈ ν.support, j < m) :
    {j : Fin m | finsuppToFin (m := m) ν j ≠ 0}.toFinset.card = ν.support.card := by
  classical
  have hbij : Finset.image (fun j : Fin m ↦ j.1)
      ({j : Fin m | finsuppToFin (m := m) ν j ≠ 0}.toFinset) = ν.support := by
    ext k; simp only [Finset.mem_image, finsuppToFin, Finsupp.mem_support_iff, ne_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact (Set.mem_toFinset.mp hj)
    · intro hk
      exact ⟨⟨k, hm k (Finsupp.mem_support_iff.mpr hk)⟩, Set.mem_toFinset.mpr hk, rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ Fin.val_injective]

private lemma prod_finsuppToFin_eq_finsupp_prod {m : ℕ} (ρ : ℕ → ℝ) (ν : ℕ →₀ ℕ)
    (hm : ∀ j ∈ ν.support, j < m) :
    (∏ j : Fin m, (ρ j.1) ^ (-(finsuppToFin (m := m) ν j : ℤ))) =
      ν.prod (fun j d ↦ (ρ j) ^ (-(d : ℤ))) := by
  classical
  rw [Finsupp.prod]
  let S : Finset (Fin m) := ({j : Fin m | finsuppToFin (m := m) ν j ≠ 0}.toFinset)
  have h1 : (∏ j : Fin m, (ρ j.1) ^ (-(finsuppToFin (m := m) ν j : ℤ))) =
      ∏ j ∈ S, (ρ j.1) ^ (-(finsuppToFin (m := m) ν j : ℤ)) := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    intro j _ hjS
    have h0 : ν j.1 = 0 := by
      by_contra hnz
      exact hjS (Set.mem_toFinset.mpr hnz)
    simp [finsuppToFin, h0]
  rw [h1]
  refine Finset.prod_nbij (fun j : Fin m ↦ j.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
  · intro j hj
    exact Finsupp.mem_support_iff.mpr (Set.mem_toFinset.mp hj)
  · intro k hk
    exact ⟨⟨k, hm k hk⟩, Set.mem_toFinset.mpr (Finsupp.mem_support_iff.mp hk), rfl⟩
  · intro j _; rfl

private lemma multinomial_finsupp_ge_one (ν : ℕ →₀ ℕ) :
    (1 : ℝ) ≤ ((ν.sum fun _ d ↦ d).factorial : ℝ) /
      (ν.prod fun _ d ↦ (d.factorial : ℝ)) := by
  have hden_pos : (0 : ℝ) < ν.prod fun _ d ↦ (d.factorial : ℝ) := by
    rw [Finsupp.prod]
    exact Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [one_le_div hden_pos]
  have hdvd : (∏ j ∈ ν.support, (ν j).factorial) ∣ (∑ j ∈ ν.support, ν j).factorial :=
    Nat.prod_factorial_dvd_factorial_sum ν.support ν
  have hle : (∏ j ∈ ν.support, (ν j).factorial) ≤ (∑ j ∈ ν.support, ν j).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  exact_mod_cast hle

private lemma finset_multinomial_sum_le_pow {c : ℕ → ℝ} (hc0 : ∀ j, 0 ≤ c j)
    (hc_sum : Summable c) (k : ℕ) (F : Finset {ν : ℕ →₀ ℕ // (ν.sum fun _ d ↦ d) = k}) :
    (∑ x ∈ F, ((k.factorial : ℝ) *
      x.1.prod fun j d ↦ (c j) ^ d / (d.factorial : ℝ))) ≤ (∑' j, c j) ^ k := by
  classical
  let suppOf : {ν : ℕ →₀ ℕ // (ν.sum fun _ d ↦ d) = k} → Finset ℕ := fun x ↦ x.1.support
  let S : Finset ℕ := F.biUnion suppOf
  let embed : {ν : ℕ →₀ ℕ // (ν.sum fun _ d ↦ d) = k} → (ℕ → ℕ) := fun x j ↦ x.1 j
  have hinj : Function.Injective embed := fun x y hxy ↦
    Subtype.ext (Finsupp.ext fun j ↦ congrFun hxy j)
  have hmap : Finset.image embed F ⊆ Finset.piAntidiag S k := by
    rintro g hg
    rcases Finset.mem_image.mp hg with ⟨⟨ν, hν⟩, hmem, rfl⟩
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun j hj ↦ Finset.mem_biUnion.mpr ⟨⟨ν, hν⟩, hmem, Finsupp.mem_support_iff.mpr hj⟩⟩
    have hsub : ν.support ⊆ S := Finset.subset_biUnion_of_mem suppOf hmem
    have hsum_k : ∑ j ∈ ν.support, ν j = k := hν
    calc ∑ j ∈ S, embed ⟨ν, hν⟩ j = ∑ j ∈ S, ν j := rfl
      _ = ∑ j ∈ ν.support, ν j := (Finset.sum_subset hsub fun j _ hj0 ↦
            Finsupp.notMem_support_iff.mp hj0).symm
      _ = k := hsum_k
  have hw_eq : ∀ x ∈ F,
      ((k.factorial : ℝ) * x.1.prod fun j d ↦ (c j) ^ d / (d.factorial : ℝ)) =
      (Nat.multinomial S (embed x) : ℝ) * ∏ j ∈ S, (c j) ^ (embed x j) := fun ⟨ν, hν⟩ hxF ↦ by
    have hsub : ν.support ⊆ S := Finset.subset_biUnion_of_mem suppOf hxF
    have hfac_prod : ν.prod (fun j d ↦ (c j) ^ d / (d.factorial : ℝ)) =
        (∏ j ∈ S, (c j) ^ (ν j)) / (∏ j ∈ S, ((ν j).factorial : ℝ)) := by
      rw [Finsupp.prod]
      have hsub_eq : (∏ j ∈ ν.support, (c j) ^ (ν j) / ((ν j).factorial : ℝ)) =
          ∏ j ∈ S, (c j) ^ (ν j) / ((ν j).factorial : ℝ) :=
        Finset.prod_subset hsub fun j _ hj0 ↦ by simp [Finsupp.notMem_support_iff.mp hj0]
      rw [hsub_eq, Finset.prod_div_distrib]
    have hsum_k : ∑ j ∈ S, ν j = k := by
      have hsum0 : ∑ j ∈ ν.support, ν j = k := hν
      calc ∑ j ∈ S, ν j = ∑ j ∈ ν.support, ν j :=
            (Finset.sum_subset hsub fun j _ hj0 ↦ Finsupp.notMem_support_iff.mp hj0).symm
        _ = k := hsum0
    have hspec : (∏ j ∈ S, ((ν j).factorial : ℝ)) * (Nat.multinomial S ν : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast (Nat.multinomial_spec S ν).trans (congrArg Nat.factorial hsum_k)
    have hden_pos : (0 : ℝ) < ∏ j ∈ S, ((ν j).factorial : ℝ) :=
      Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hfac_prod, ← hspec]
    field_simp [hden_pos.ne']
    rfl
  let term : (ℕ → ℕ) → ℝ := fun g ↦ (Nat.multinomial S g : ℝ) * ∏ j ∈ S, (c j) ^ (g j)
  have h_sum_le : ∑ x ∈ F, ((k.factorial : ℝ) *
        x.1.prod fun j d ↦ (c j) ^ d / (d.factorial : ℝ)) ≤
      ∑ g ∈ Finset.piAntidiag S k, term g := by
    calc ∑ x ∈ F, ((k.factorial : ℝ) *
            x.1.prod fun j d ↦ (c j) ^ d / (d.factorial : ℝ))
        = ∑ x ∈ F, term (embed x) := Finset.sum_congr rfl hw_eq
      _ = ∑ g ∈ Finset.image embed F, term g :=
          (Finset.sum_image (f := term) (g := embed) fun _ _ _ _ h ↦ hinj h).symm
      _ ≤ ∑ g ∈ Finset.piAntidiag S k, term g :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap fun g _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hc0 j) _)
  have h_mult := (Finset.sum_pow_eq_sum_piAntidiag S c k).symm
  have hS_le : ∑ j ∈ S, c j ≤ ∑' j, c j :=
    hc_sum.sum_le_tsum S fun j _ ↦ hc0 j
  calc ∑ x ∈ F, ((k.factorial : ℝ) *
          x.1.prod fun j d ↦ (c j) ^ d / (d.factorial : ℝ))
      ≤ (∑ j ∈ S, c j) ^ k := h_sum_le.trans h_mult.le
    _ ≤ (∑' j, c j) ^ k :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hc0 j) hS_le k

private lemma summable_finsupp_multinomial_prod_pow {c : ℕ → ℝ} (hc0 : ∀ j, 0 ≤ c j)
    (hc_sum : Summable c) (hc_lt : (∑' j, c j) < 1) :
    Summable (fun ν : ℕ →₀ ℕ ↦
      ((ν.sum fun _ d ↦ d).factorial : ℝ) * ν.prod fun j d ↦ (c j) ^ d / (d.factorial : ℝ)) := by
  classical
  let w : (ℕ →₀ ℕ) → ℝ := fun ν ↦
    ((ν.sum fun _ d ↦ d).factorial : ℝ) * ν.prod fun j d ↦ (c j) ^ d / (d.factorial : ℝ)
  have hw_nn : ∀ ν, 0 ≤ w ν := fun ν ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ div_nonneg (pow_nonneg (hc0 j) _) (Nat.cast_nonneg _))
  let part : (Σ k : ℕ, {ν : ℕ →₀ ℕ // (ν.sum fun _ d ↦ d) = k}) ≃ (ℕ →₀ ℕ) :=
    { toFun := fun x ↦ x.2.1
      invFun := fun ν ↦ ⟨ν.sum fun _ d ↦ d, ν, rfl⟩
      left_inv := fun ⟨k, ⟨ν, hk⟩⟩ ↦ by subst hk; rfl
      right_inv := fun _ ↦ rfl }
  have hk_bound : ∀ (k : ℕ) (F : Finset {ν : ℕ →₀ ℕ // (ν.sum fun _ d ↦ d) = k}),
      ∑ x ∈ F, w x.1 ≤ (∑' j, c j) ^ k := fun k F ↦ by
    have heq : ∑ x ∈ F, w x.1 = ∑ x ∈ F,
        ((k.factorial : ℝ) * x.1.prod fun j d ↦ (c j) ^ d / (d.factorial : ℝ)) :=
      Finset.sum_congr rfl fun ⟨ν, hν⟩ _ ↦ by dsimp [w]; rw [hν]
    rw [heq]
    exact finset_multinomial_sum_le_pow hc0 hc_sum k F
  have hk_summ : ∀ k : ℕ, Summable (fun x : {ν : ℕ →₀ ℕ // (ν.sum fun _ d ↦ d) = k} ↦ w x.1) :=
    fun k ↦ summable_of_sum_le (fun x ↦ hw_nn x.1) (hk_bound k)
  have hk_tsum : ∀ k : ℕ, (∑' x : {ν : ℕ →₀ ℕ // (ν.sum fun _ d ↦ d) = k}, w x.1) ≤
      (∑' j, c j) ^ k := fun k ↦
    Real.tsum_le_of_sum_le (fun x ↦ hw_nn x.1) (hk_bound k)
  have hgeom : Summable (fun k : ℕ ↦ (∑' j, c j) ^ k) :=
    summable_geometric_of_lt_one (tsum_nonneg hc0) hc_lt
  have houter : Summable (fun k : ℕ ↦
      ∑' x : {ν : ℕ →₀ ℕ // (ν.sum fun _ d ↦ d) = k}, w x.1) :=
    Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun x ↦ hw_nn x.1) hk_tsum hgeom
  rw [← part.summable_iff]
  let f : (Σ k : ℕ, {ν : ℕ →₀ ℕ // (ν.sum fun _ d ↦ d) = k}) → ℝ := fun x ↦ w x.2.1
  have hsig : Summable f := (summable_sigma_of_nonneg (f := f) fun x ↦ hw_nn x.2.1).mpr
    ⟨hk_summ, houter⟩
  exact hsig.congr fun ⟨k, ν, hk⟩ ↦ rfl

private lemma summable_finsupp_tail_geom_split (M : ℕ) {η : ℝ} (hη : 1 < η)
    {γ : ℕ → ℝ} (hγ0 : ∀ j, 0 ≤ γ j) (hγ_sum : Summable γ)
    (hγ_lt : (∑' j : ℕ, γ (M + j)) < 1) :
    Summable (fun p : (Fin M → ℕ) × (ℕ →₀ ℕ) ↦
      (∏ j : Fin M, η ^ (-(p.1 j : ℤ))) *
        (((p.2.sum fun _ d ↦ d).factorial : ℝ) *
          p.2.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ))) := by
  classical
  have hgeom1 : Summable (fun μ : Fin M → ℕ ↦ ∏ j : Fin M, η ^ (-(μ j : ℤ))) := by
    refine (summable_prod_inv_pow (fun _ : Fin M ↦ η) (fun _ ↦ hη)).congr fun μ ↦ ?_
    exact Finset.prod_congr rfl fun j _ ↦ by rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  have hγ_shift : Summable (fun j : ℕ ↦ γ (M + j)) :=
    ((summable_nat_add_iff M).mpr hγ_sum).congr fun j ↦ by rw [add_comm]
  have hw_sum := summable_finsupp_multinomial_prod_pow (c := fun j ↦ γ (M + j))
    (fun j ↦ hγ0 (M + j)) hγ_shift hγ_lt
  exact hgeom1.mul_of_nonneg hw_sum
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (zero_lt_one.trans hη).le _)
    (fun ν ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun j _ ↦ div_nonneg (pow_nonneg (hγ0 (M + j)) _) (Nat.cast_nonneg _)))

/-- **Cohen–DeVore $\ell^p$-summable Chebyshev majorant**: any $(b, p, \varepsilon)$-holomorphic
Banach-space-valued map admits a nonnegative $\ell^p(\mathbb{N}^{(\mathbb{N})})$-summable
majorant $B_\nu$ dominating all finite-dimensional Chebyshev coefficients
`multiChebyshevCoeff m`. -/
theorem exists_cohenDeVore_majorant {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {b : ℕ → ℝ} {p ε C_ε : ℝ}
    {u : (ℕ → ℝ) → X} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hC : 0 < C_ε)
    (hb : ∀ j, 0 ≤ b j) (hbs : Summable (fun j ↦ (b j) ^ p))
    (hu : ∀ ρ : ℕ → ℝ, IsBpeAdmissible b ε ρ →
      ∃ uExt : (ℕ → ℂ) → X,
        (∀ y ∈ paramCube, uExt (fun j ↦ (y j : ℂ)) = u y) ∧
        ContinuousOn uExt (Complex.polyBernsteinEllipse ρ) ∧
        (∀ z ∈ Complex.polyTubeNhd ρ, ∀ j : ℕ,
          DifferentiableAt ℂ (fun ζ : ℂ ↦ uExt (Function.update z j ζ)) (z j)) ∧
        (∀ z ∈ Complex.polyBernsteinEllipse ρ, ‖uExt z‖ ≤ C_ε)) :
    ∃ B : (ℕ →₀ ℕ) → ℝ, (∀ ν, 0 ≤ B ν) ∧ Summable (fun ν ↦ (B ν) ^ p) ∧ Summable B ∧
      ∀ (ν : ℕ →₀ ℕ) (m : ℕ), (∀ j ∈ ν.support, j < m) →
        ‖multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ u (paramZeroPad m y)) (finsuppToFin ν)‖ ≤
          B ν := by
  classical
  let bPlus : ℕ → ℝ := fun j ↦ b j + ((1 / 2 : ℝ) ^ (j + 1)) ^ (1 / p)
  have hbPlus_pos : ∀ j, 0 < bPlus j := fun j ↦ by
    dsimp [bPlus]
    have h2 : 0 < ((1 / 2 : ℝ) ^ (j + 1)) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
    linarith [hb j]
  have hbPlus_rpow : ∀ j, (bPlus j) ^ p ≤ (b j) ^ p + (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
    dsimp [bPlus]
    have hpow : (((1 / 2 : ℝ) ^ (j + 1)) ^ (1 / p)) ^ p = (1 / 2 : ℝ) ^ (j + 1) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    calc (b j + ((1 / 2 : ℝ) ^ (j + 1)) ^ (1 / p)) ^ p
        ≤ (b j) ^ p + (((1 / 2 : ℝ) ^ (j + 1)) ^ (1 / p)) ^ p :=
          rpow_add_le_rpow_add_rpow hp0.le hp1.le (hb j) (Real.rpow_nonneg (by positivity) _)
      _ = (b j) ^ p + (1 / 2 : ℝ) ^ (j + 1) := by rw [hpow]
  have hbs_plus : Summable (fun j ↦ (bPlus j) ^ p) :=
    Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (hbPlus_pos j).le p) hbPlus_rpow
      (hbs.add (summable_geometric_two.mul_left (1 / 2 : ℝ) |>.congr fun j ↦ by ring))
  have hbPlus_sum : Summable bPlus :=
    summable_of_summable_rpow hp0 hp1 (fun j ↦ (hbPlus_pos j).le) hbs_plus
  let Kconst : ℝ := 8 * Real.exp 1 / ε
  have hK_pos : 0 < Kconst := by positivity
  let γ : ℕ → ℝ := fun j ↦ Kconst * bPlus j
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ mul_pos hK_pos (hbPlus_pos j)
  have hγ_p_sum : Summable (fun j ↦ (γ j) ^ p) := by
    refine (hbs_plus.mul_left (Kconst ^ p)).congr fun j ↦ ?_
    dsimp [γ]; rw [Real.mul_rpow hK_pos.le (hbPlus_pos j).le]
  have hγ_sum : Summable γ := hbPlus_sum.mul_left Kconst
  have htend0 : Filter.Tendsto (fun M : ℕ ↦ ∑' k : ℕ, (γ (k + M)) ^ p) atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun M : ℕ ↦ (∑' j : ℕ, (γ j) ^ p) - ∑ j ∈ Finset.range M, (γ j) ^ p)
        atTop (𝓝 ((∑' j : ℕ, (γ j) ^ p) - ∑' j : ℕ, (γ j) ^ p)) :=
      tendsto_const_nhds.sub hγ_p_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at h0
    refine h0.congr fun M ↦ ?_
    have heq := hγ_p_sum.sum_add_tsum_nat_add M
    linarith
  obtain ⟨M, hM_tail⟩ := Metric.tendsto_atTop.mp htend0 (1 / 2 : ℝ) (by norm_num)
  have hM_le : ∑' j : ℕ, (γ (M + j)) ^ p < 1 / 2 := by
    have hd := hM_tail M le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun j ↦ Real.rpow_nonneg (hγ_pos _).le _)] at hd
    simpa [add_comm M _] using hd
  have hM_ge1 : ∀ j, (γ (M + j)) ^ p < 1 / 2 := fun j ↦ by
    have hsj : Summable (fun k : ℕ ↦ (γ (M + k)) ^ p) :=
      ((summable_nat_add_iff M).mpr hγ_p_sum).congr fun k ↦ by rw [add_comm]
    have hle := hsj.le_tsum j fun k _ ↦ Real.rpow_nonneg (hγ_pos _).le p
    exact hle.trans_lt hM_le
  have hγ_tail_sum : Summable (fun j : ℕ ↦ γ (M + j)) :=
    ((summable_nat_add_iff M).mpr hγ_sum).congr fun j ↦ by rw [add_comm]
  have hγ_tail_lt : ∑' j : ℕ, γ (M + j) < 1 / 2 := by
    have hpt : ∀ j : ℕ, γ (M + j) ≤ (γ (M + j)) ^ p := fun j ↦ by
      have h1 : γ (M + j) ≤ 1 := by
        by_contra! hgt
        have h1p : (1 : ℝ) ≤ (γ (M + j)) ^ p := Real.one_le_rpow hgt.le hp0.le
        linarith [hM_ge1 j]
      have hle1 : (γ (M + j)) ^ (1 : ℝ) ≤ (γ (M + j)) ^ p :=
        Real.rpow_le_rpow_of_exponent_ge (hγ_pos _) h1 hp1.le
      rwa [Real.rpow_one] at hle1
    have hsj : Summable (fun k : ℕ ↦ (γ (M + k)) ^ p) :=
      ((summable_nat_add_iff M).mpr hγ_p_sum).congr fun k ↦ by rw [add_comm]
    have hle := Summable.tsum_le_tsum hpt hγ_tail_sum hsj
    exact hle.trans_lt hM_le
  let S_M : ℝ := ∑ j : Fin M, bPlus j.1
  have hSM_nn : 0 ≤ S_M := Finset.sum_nonneg fun j _ ↦ (hbPlus_pos j.1).le
  let η : ℝ := 1 + ε / (2 * (1 + S_M))
  have hη_gt1 : 1 < η := by dsimp [η]; linarith [show 0 < ε / (2 * (1 + S_M)) by positivity]
  let splitTail : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) := fun ν ↦
    Finsupp.onFinset (Finset.image (fun j ↦ j - M) (ν.support.filter (M ≤ ·)))
      (fun j ↦ ν (M + j)) (fun j hj ↦
        Finset.mem_image.mpr ⟨M + j, Finset.mem_filter.mpr
          ⟨Finsupp.mem_support_iff.mpr hj, Nat.le_add_right M j⟩, by omega⟩)
  have h_splitTail_apply : ∀ ν a, (splitTail ν) a = ν (M + a) := fun ν a ↦
    Finsupp.onFinset_apply
  let split_equiv : (ℕ →₀ ℕ) ≃ (Fin M → ℕ) × (ℕ →₀ ℕ) :=
    { toFun := fun ν ↦ (fun j : Fin M ↦ ν j.1, splitTail ν)
      invFun := fun q ↦
        (Finsupp.equivFunOnFinite.symm q.1).embDomain ⟨Fin.val, Fin.val_injective⟩ +
          q.2.embDomain ⟨(M + ·), add_right_injective M⟩
      left_inv := fun ν ↦ by
        ext k; dsimp only; rw [Finsupp.add_apply]
        by_cases hk : k < M
        · have h2 : ((splitTail ν).embDomain ⟨(M + ·), add_right_injective M⟩) k = 0 := by
            rw [Finsupp.embDomain_of_notMem_range]; rintro ⟨j, hj⟩; change M + j = k at hj; omega
          rw [h2, add_zero]
          have h1 : (((Finsupp.equivFunOnFinite.symm fun j : Fin M ↦ ν j.1).embDomain
              ⟨Fin.val, Fin.val_injective⟩)) ((⟨Fin.val, Fin.val_injective⟩ : Fin M ↪ ℕ) ⟨k, hk⟩) =
              (Finsupp.equivFunOnFinite.symm fun j : Fin M ↦ ν j.1) ⟨k, hk⟩ :=
            Finsupp.embDomain_apply_self _ _ _
          simpa using h1
        · have hM_le_k : M ≤ k := Nat.not_lt.mp hk
          have h1 : ((Finsupp.equivFunOnFinite.symm fun j : Fin M ↦ ν j.1).embDomain
              ⟨Fin.val, Fin.val_injective⟩) k = 0 := by
            rw [Finsupp.embDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact hk (hj ▸ j.2)
          rw [h1, zero_add]
          have h2 : ((splitTail ν).embDomain ⟨(M + ·), add_right_injective M⟩) k =
              (splitTail ν) (k - M) := by
            conv_lhs => rw [show k = M + (k - M) by omega]
            exact Finsupp.embDomain_apply_self _ _ _
          rw [h2, Finsupp.onFinset_apply]; congr 1; omega
      right_inv := fun ⟨μ, τ⟩ ↦ by
        ext j
        · change ((Finsupp.equivFunOnFinite.symm μ).embDomain ⟨Fin.val, Fin.val_injective⟩ +
              τ.embDomain ⟨(M + ·), add_right_injective M⟩) j.1 = μ j
          rw [Finsupp.add_apply]
          have h2 : (τ.embDomain ⟨(M + ·), add_right_injective M⟩) j.1 = 0 := by
            rw [Finsupp.embDomain_of_notMem_range]; rintro ⟨k, hk⟩; change M + k = j.1 at hk; omega
          rw [h2, add_zero]
          have h1 : ((Finsupp.equivFunOnFinite.symm μ).embDomain
              ⟨Fin.val, Fin.val_injective⟩) ((⟨Fin.val, Fin.val_injective⟩ : Fin M ↪ ℕ) j) =
              (Finsupp.equivFunOnFinite.symm μ) j :=
            Finsupp.embDomain_apply_self _ _ _
          simpa using h1
        · change (splitTail ((Finsupp.equivFunOnFinite.symm μ).embDomain
              ⟨Fin.val, Fin.val_injective⟩ +
              τ.embDomain ⟨(M + ·), add_right_injective M⟩)) j = τ j
          rw [Finsupp.onFinset_apply, Finsupp.add_apply]
          have h1 : ((Finsupp.equivFunOnFinite.symm μ).embDomain
              ⟨Fin.val, Fin.val_injective⟩) (M + j) = 0 := by
            rw [Finsupp.embDomain_of_notMem_range]
            rintro ⟨i, hi⟩; change i.1 = M + j at hi; omega
          rw [h1, zero_add]
          exact Finsupp.embDomain_apply_self _ _ _ }
  let B : (ℕ →₀ ℕ) → ℝ := fun ν ↦
    let μ := (split_equiv ν).1
    let τ := (split_equiv ν).2
    C_ε * (2 : ℝ) ^ M * (∏ j : Fin M, η ^ (-(μ j : ℤ))) *
      (((τ.sum fun _ d ↦ d).factorial : ℝ) *
        τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ))
  have hB_nn : ∀ ν, 0 ≤ B ν := fun ν ↦ by
    dsimp [B]
    refine mul_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (zero_lt_one.trans hη_gt1).le _)) ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun j _ ↦ div_nonneg (pow_nonneg (hγ_pos _).le _) (Nat.cast_nonneg _))
  have hB_sum : Summable B := by
    rw [← split_equiv.symm.summable_iff]
    refine ((summable_finsupp_tail_geom_split M hη_gt1 (fun j ↦ (hγ_pos j).le) hγ_sum
      (hγ_tail_lt.trans (by norm_num))).mul_left (C_ε * (2 : ℝ) ^ M)).congr fun q ↦ ?_
    dsimp [B]; rw [split_equiv.apply_symm_apply q]; ring
  have hB_rpow_sum : Summable (fun ν ↦ (B ν) ^ p) := by
    rw [← split_equiv.symm.summable_iff]
    let C_p : ℝ := (C_ε * (2 : ℝ) ^ M) ^ p
    let η_p : ℝ := η ^ p
    have hη_p_gt1 : 1 < η_p := Real.one_lt_rpow hη_gt1 hp0
    let γ_p : ℕ → ℝ := fun j ↦ (γ j) ^ p
    have hγ_p_nn : ∀ j, 0 ≤ γ_p j := fun j ↦ Real.rpow_nonneg (hγ_pos j).le p
    have hγ_p_lt : (∑' j : ℕ, γ_p (M + j)) < 1 := hM_le.trans (by norm_num)
    have hmaj := (summable_finsupp_tail_geom_split M hη_p_gt1 hγ_p_nn hγ_p_sum hγ_p_lt).mul_left C_p
    refine Summable.of_nonneg_of_le (fun q ↦ Real.rpow_nonneg (hB_nn _) p) (fun q ↦ ?_) hmaj
    dsimp [B]
    rw [split_equiv.apply_symm_apply q]
    set μ := q.1
    set τ := q.2
    have h_p1_nn : 0 ≤ ∏ j : Fin M, η ^ (-(μ j : ℤ)) :=
      Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (zero_lt_one.trans hη_gt1).le _
    have h_fac_le : (1 : ℝ) ≤ ((τ.sum fun _ d ↦ d).factorial : ℝ) /
        (τ.prod fun _ d ↦ (d.factorial : ℝ)) := multinomial_finsupp_ge_one τ
    have h_m_rpow : (((τ.sum fun _ d ↦ d).factorial : ℝ) /
        (τ.prod fun _ d ↦ (d.factorial : ℝ))) ^ p ≤
        ((τ.sum fun _ d ↦ d).factorial : ℝ) / (τ.prod fun _ d ↦ (d.factorial : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le h_fac_le hp1.le).trans_eq (Real.rpow_one _)
    have h_tau_eq : ((τ.sum fun _ d ↦ d).factorial : ℝ) *
        τ.prod (fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ)) =
        (((τ.sum fun _ d ↦ d).factorial : ℝ) / (τ.prod fun _ d ↦ (d.factorial : ℝ))) *
          (τ.prod fun j d ↦ (γ (M + j)) ^ d) := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finset.prod_div_distrib]; ring
    have h_tau_p_eq : ((τ.sum fun _ d ↦ d).factorial : ℝ) *
        τ.prod (fun j d ↦ (γ_p (M + j)) ^ d / (d.factorial : ℝ)) =
        (((τ.sum fun _ d ↦ d).factorial : ℝ) / (τ.prod fun _ d ↦ (d.factorial : ℝ))) *
          (τ.prod fun j d ↦ (γ_p (M + j)) ^ d) := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finset.prod_div_distrib]; ring
    have h_tau_prod_nn : 0 ≤ τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ) :=
      Finset.prod_nonneg fun j _ ↦ div_nonneg (pow_nonneg (hγ_pos _).le _) (Nat.cast_nonneg _)
    have h_tau_den_nn : 0 ≤ τ.prod fun _ d ↦ (d.factorial : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h_tau_num_nn : 0 ≤ τ.prod fun j d ↦ (γ (M + j)) ^ d :=
      Finset.prod_nonneg fun j _ ↦ pow_nonneg (hγ_pos _).le _
    rw [mul_assoc (C_ε * (2 : ℝ) ^ M), Real.mul_rpow (by positivity) (mul_nonneg h_p1_nn
      (mul_nonneg (Nat.cast_nonneg _) h_tau_prod_nn)),
      Real.mul_rpow h_p1_nn (mul_nonneg (Nat.cast_nonneg _) h_tau_prod_nn)]
    have h_prod_rpow1 : (∏ j : Fin M, η ^ (-(μ j : ℤ))) ^ p = ∏ j : Fin M, η_p ^ (-(μ j : ℤ)) := by
      rw [prod_rpow_eq_finset Finset.univ (fun _ _ ↦ zpow_nonneg (zero_lt_one.trans hη_gt1).le _) p]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [η_p]
      rw [← Real.rpow_intCast η, ← Real.rpow_intCast (η ^ p),
        ← Real.rpow_mul (zero_lt_one.trans hη_gt1).le,
        ← Real.rpow_mul (zero_lt_one.trans hη_gt1).le, mul_comm]
    have h_prod_rpow2 : (τ.prod fun j d ↦ (γ (M + j)) ^ d) ^ p =
        τ.prod fun j d ↦ (γ_p (M + j)) ^ d := by
      change (∏ j ∈ τ.support, (γ (M + j)) ^ (τ j)) ^ p =
        ∏ j ∈ τ.support, (γ_p (M + j)) ^ (τ j)
      rw [prod_rpow_eq_finset τ.support (fun j _ ↦ pow_nonneg (hγ_pos _).le _) p]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [γ_p]
      rw [← Real.rpow_natCast (γ (M + j)), ← Real.rpow_natCast ((γ (M + j)) ^ p),
        ← Real.rpow_mul (hγ_pos _).le, ← Real.rpow_mul (hγ_pos _).le, mul_comm]
    rw [h_tau_eq, Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) h_tau_den_nn) h_tau_num_nn,
      h_prod_rpow1, h_prod_rpow2, h_tau_p_eq]
    dsimp [C_p]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h_m_rpow (Finset.prod_nonneg fun _ _ ↦
        pow_nonneg (hγ_p_nn _) _))
      (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (zero_lt_one.trans hη_p_gt1).le _))
      (Real.rpow_nonneg (by positivity) _)
  refine ⟨B, hB_nn, hB_rpow_sum, hB_sum, fun ν m hm ↦ ?_⟩
  set μ : Fin M → ℕ := (split_equiv ν).1
  set τ : ℕ →₀ ℕ := (split_equiv ν).2
  set k : ℕ := τ.sum fun _ d ↦ d
  let ρ : ℕ → ℝ := fun j ↦
    if j < M then η
    else if k = 0 ∨ ν j = 0 then 1 + ε / (4 * (2 : ℝ) ^ (j + 1) * bPlus j)
    else 1 + ε * (ν j : ℝ) / (4 * (k : ℝ) * bPlus j)
  have hk_sum_eq : ∑ j ∈ ν.support.filter (M ≤ ·), ν j = k := by
    dsimp [k, τ, split_equiv, Finsupp.sum]
    have hsub : (Finset.image (fun j ↦ j - M) (ν.support.filter (M ≤ ·))) =
        (splitTail ν).support := by
      ext a
      simp only [splitTail, Finsupp.mem_support_iff, Finsupp.onFinset_apply, Finset.mem_image,
        Finset.mem_filter, ne_eq]
      constructor
      · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩; simpa [show M + (b - M) = b by omega] using hb1
      · intro ha; exact ⟨M + a, ⟨ha, Nat.le_add_right M a⟩, by omega⟩
    rw [← hsub, Finset.sum_image (by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      dsimp only at hab
      omega)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hMj := (Finset.mem_filter.mp hj).2
    have heq : M + (j - M) = j := by omega
    change ν j = (splitTail ν) (j - M)
    rw [h_splitTail_apply, heq]
  have hρ_gt1 : ∀ j, 1 < ρ j := fun j ↦ by
    dsimp [ρ]
    split_ifs with hj h0
    · exact hη_gt1
    · have : 0 < ε / (4 * (2 : ℝ) ^ (j + 1) * bPlus j) := div_pos hε (by positivity [hbPlus_pos j])
      linarith
    · push Not at h0
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
      have hν_pos : (0 : ℝ) < (ν j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2)
      have : 0 < ε * (ν j : ℝ) / (4 * (k : ℝ) * bPlus j) :=
        div_pos (mul_pos hε hν_pos) (by positivity [hbPlus_pos j])
      linarith
  let tail_term : ℕ → ℝ := fun j ↦
    ε / (4 * (2 : ℝ) ^ (j + 1)) +
      if M ≤ j ∧ k ≠ 0 then ε * (ν j : ℝ) / (4 * (k : ℝ)) else 0
  have h_bpe_maj : ∀ j, (ρ j - 1) * b j ≤
      if j < M then (ε / (2 * (1 + S_M))) * bPlus j else tail_term j := fun j ↦ by
    have hb_le : b j ≤ bPlus j := le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
    have hnn_sub : 0 ≤ ρ j - 1 := sub_nonneg.mpr (hρ_gt1 j).le
    calc (ρ j - 1) * b j ≤ (ρ j - 1) * bPlus j := mul_le_mul_of_nonneg_left hb_le hnn_sub
      _ ≤ if j < M then (ε / (2 * (1 + S_M))) * bPlus j else tail_term j := by
        by_cases hj : j < M
        · simp only [hj, ↓reduceIte, ρ, η, add_sub_cancel_left, le_refl]
        · have hMj : M ≤ j := Nat.not_lt.mp hj
          simp only [hj, ↓reduceIte, ρ, tail_term]
          by_cases h0 : k = 0 ∨ ν j = 0
          · rw [ite_eq_left h0, add_sub_cancel_left]
            have hdiv : ε / (4 * (2 : ℝ) ^ (j + 1) * bPlus j) * bPlus j =
                ε / (4 * (2 : ℝ) ^ (j + 1)) := by
              field_simp [(hbPlus_pos j).ne']
            rw [hdiv]
            refine le_add_of_le_of_nonneg le_rfl ?_
            split_ifs <;> positivity
          · have hk_ne : k ≠ 0 := fun hk ↦ h0 (Or.inl hk)
            rw [ite_eq_right h0, add_sub_cancel_left]
            have hdiv : ε * (ν j : ℝ) / (4 * (k : ℝ) * bPlus j) * bPlus j =
                ε * (ν j : ℝ) / (4 * (k : ℝ)) := by
              field_simp [(hbPlus_pos j).ne']
            rw [hdiv]
            simp only [hMj, hk_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            exact le_add_of_nonneg_of_le (by positivity) le_rfl
  have h_tail_sum1 : Summable (fun j : ℕ ↦ ε / (4 * (2 : ℝ) ^ (j + 1))) := by
    refine (summable_geometric_two.mul_left (ε / 8)).congr fun j ↦ ?_
    rw [pow_succ, one_div, inv_pow]; ring
  have h_tail_tsum1 : ∑' j : ℕ, ε / (4 * (2 : ℝ) ^ (j + 1)) = ε / 4 := by
    have hs : HasSum (fun j : ℕ ↦ ε / (4 * (2 : ℝ) ^ (j + 1))) (ε / 4) := by
      have h1 : HasSum (fun j : ℕ ↦ (ε / 8) * (1 / 2 : ℝ) ^ j) (ε / 4) := by
        simpa [show (ε / 8) * 2 = ε / 4 by ring] using
          hasSum_geometric_two.mul_left (ε / 8)
      exact h1.congr_fun fun j ↦ by rw [one_div, inv_pow, pow_succ]; ring
    exact hs.tsum_eq
  have h_tail_sum2 : Summable (fun j : ℕ ↦
      if M ≤ j ∧ k ≠ 0 then ε * (ν j : ℝ) / (4 * (k : ℝ)) else 0) :=
    summable_of_ne_finset_zero (s := ν.support.filter (M ≤ ·)) fun j hj ↦ by
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hj
      by_cases hc : M ≤ j ∧ k ≠ 0
      · have h0 : ν j = 0 := by
          by_contra hnz
          exact (hj hnz) hc.1
        simp [hc, h0]
      · simp [hc]
  have h_tail_tsum2 : (∑' j : ℕ, if M ≤ j ∧ k ≠ 0 then ε * (ν j : ℝ) / (4 * (k : ℝ)) else 0) ≤
      ε / 4 := by
    rw [tsum_eq_sum (s := ν.support.filter (M ≤ ·)) fun j hj ↦ by
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hj
      by_cases hc : M ≤ j ∧ k ≠ 0
      · have h0 : ν j = 0 := by
          by_contra hnz
          exact (hj hnz) hc.1
        simp [hc, h0]
      · simp [hc]]
    by_cases hk0 : k = 0
    · simp only [hk0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero]
      positivity
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      calc ∑ j ∈ ν.support.filter (M ≤ ·),
            (if M ≤ j ∧ k ≠ 0 then ε * (ν j : ℝ) / (4 * (k : ℝ)) else 0)
          = ∑ j ∈ ν.support.filter (M ≤ ·), ε * (ν j : ℝ) / (4 * (k : ℝ)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hMj : M ≤ j := (Finset.mem_filter.mp hj).2
            simp [hMj, hk0]
        _ = (ε / (4 * (k : ℝ))) * ∑ j ∈ ν.support.filter (M ≤ ·), (ν j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (ε / (4 * (k : ℝ))) * (k : ℝ) := by
            congr 1; exact_mod_cast hk_sum_eq
        _ = ε / 4 := by field_simp [hk_pos.ne']
      exact le_refl _
  have h_tail_summ : Summable tail_term := h_tail_sum1.add h_tail_sum2
  let maj : ℕ → ℝ := fun j ↦
    (if j < M then (ε / (2 * (1 + S_M))) * bPlus j else 0) + tail_term j
  have h_maj_head : Summable (fun j : ℕ ↦ if j < M then (ε / (2 * (1 + S_M))) * bPlus j else 0) :=
    summable_of_ne_finset_zero (s := Finset.range M) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; simp [Nat.not_lt.mpr hj]
  have h_maj_summ : Summable maj := h_maj_head.add h_tail_summ
  have h_bpe_maj2 : ∀ j, (ρ j - 1) * b j ≤ maj j := fun j ↦ by
    refine (h_bpe_maj j).trans ?_
    dsimp [maj]
    by_cases hj : j < M
    · simp only [hj, ↓reduceIte, le_add_iff_nonneg_right]
      dsimp [tail_term]
      refine add_nonneg (by positivity) ?_
      split_ifs <;> positivity
    · simp only [hj, ↓reduceIte, zero_add, le_refl]
  have h_bpe_summ : Summable (fun j ↦ (ρ j - 1) * b j) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sub_nonneg.mpr (hρ_gt1 j).le) (hb j))
      h_bpe_maj2 h_maj_summ
  have h_bpe_tsum : (∑' j, (ρ j - 1) * b j) ≤ ε := by
    have h1 := Summable.tsum_le_tsum h_bpe_maj2 h_bpe_summ h_maj_summ
    have h2 : ∑' j, maj j = (∑' j, if j < M then (ε / (2 * (1 + S_M))) * bPlus j else 0) +
        ∑' j, tail_term j := h_maj_head.tsum_add h_tail_summ
    have h3 : (∑' j, if j < M then (ε / (2 * (1 + S_M))) * bPlus j else 0) ≤ ε / 2 := by
      rw [tsum_eq_sum (s := Finset.range M) fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj; simp [Nat.not_lt.mpr hj]]
      calc ∑ j ∈ Finset.range M, (if j < M then (ε / (2 * (1 + S_M))) * bPlus j else 0)
          = ∑ j ∈ Finset.range M, (ε / (2 * (1 + S_M))) * bPlus j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
        _ = (ε / (2 * (1 + S_M))) * ∑ j : Fin M, bPlus j.1 := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
        _ = (ε / 2) * (S_M / (1 + S_M)) := by
            dsimp [S_M]; have hden : 1 + ∑ j : Fin M, bPlus j.1 ≠ 0 := by positivity
            field_simp [hden]
        _ ≤ (ε / 2) * 1 := by
            gcongr; exact (div_le_one (by linarith [hSM_nn])).mpr (by linarith)
        _ = ε / 2 := mul_one _
    have h4 : ∑' j, tail_term j ≤ ε / 2 := by
      dsimp [tail_term]
      rw [h_tail_sum1.tsum_add h_tail_sum2, h_tail_tsum1]
      linarith [h_tail_tsum2]
    linarith
  have hρ_adm : IsBpeAdmissible b ε ρ := ⟨hρ_gt1, h_bpe_summ, h_bpe_tsum⟩
  have h_coeff := multiChebyshevCoeff_trunc_norm_le_of_bpe hC hu hρ_adm m (finsuppToFin ν)
  have h_card : ({j : Fin m | finsuppToFin (m := m) ν j ≠ 0}.toFinset.card) ≤
      M + k := by
    have h_eq_card : ({j : Fin m | finsuppToFin (m := m) ν j ≠ 0}.toFinset.card) =
        ν.support.card := finsuppToFin_eq_zero_of_lt_not_mem hm
    have h_split_card : ν.support.card = (ν.support.filter (· < M)).card +
        (ν.support.filter (M ≤ ·)).card := by
      simpa only [not_lt] using
        (Finset.card_filter_add_card_filter_not (· < M) (s := ν.support)).symm
    have h_head_card : (ν.support.filter (· < M)).card ≤ M := by
      have hsub : ν.support.filter (· < M) ⊆ Finset.range M := fun j hj ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
    have h_tail_card : (ν.support.filter (M ≤ ·)).card ≤ k := by
      rw [← hk_sum_eq]
      calc (ν.support.filter (M ≤ ·)).card = ∑ _j ∈ ν.support.filter (M ≤ ·), 1 := by simp
        _ ≤ ∑ j ∈ ν.support.filter (M ≤ ·), ν j := Finset.sum_le_sum fun j hj ↦
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1)
    have h_sum_le : ν.support.card ≤ M + k := by
      rw [h_split_card]
      exact add_le_add h_head_card h_tail_card
    exact h_eq_card.le.trans h_sum_le
  have h_2pow : (2 : ℝ) ^ ({j : Fin m | finsuppToFin (m := m) ν j ≠ 0}.toFinset.card) ≤
      (2 : ℝ) ^ M * (2 : ℝ) ^ k := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) h_card
  rw [prod_finsuppToFin_eq_finsupp_prod ρ ν hm] at h_coeff
  have h_prod_split : ν.prod (fun j d ↦ (ρ j) ^ (-(d : ℤ))) =
      (∏ j : Fin M, η ^ (-(μ j : ℤ))) *
        τ.prod (fun j d ↦ (ρ (M + j)) ^ (-(d : ℤ))) := by
    have hsupp_split : ν.support = (ν.support.filter (· < M)) ∪ (ν.support.filter (M ≤ ·)) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj; rcases lt_or_ge j M with hlt | hge
        · exact Or.inl ⟨hj, hlt⟩
        · exact Or.inr ⟨hj, hge⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hdisj : Disjoint (ν.support.filter (· < M)) (ν.support.filter (M ≤ ·)) :=
      Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega
    rw [Finsupp.prod, hsupp_split, Finset.prod_union hdisj]
    congr 1
    · have h1 : (∏ j ∈ ν.support.filter (· < M), (ρ j) ^ (-(ν j : ℤ))) =
          ∏ j ∈ Finset.range M, η ^ (-(ν j : ℤ)) := by
        have hsub : ν.support.filter (· < M) ⊆ Finset.range M := fun j hj ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        refine (Finset.prod_subset hsub fun j hj hjnot ↦ ?_).trans
          (Finset.prod_congr rfl fun j hj ↦ by simp [ρ, Finset.mem_range.mp hj])
        have hjlt := Finset.mem_range.mp hj
        have h0 : ν j = 0 := by
          by_contra hnz
          exact hjnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hnz, hjlt⟩)
        simp [h0]
      rw [h1, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun j _ ↦ rfl
    · refine Finset.prod_nbij' (fun j ↦ j - M) (fun j ↦ M + j) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq] at hj
        simp only [Finsupp.mem_support_iff, ne_eq]
        change (splitTail ν) (j - M) ≠ 0
        rw [h_splitTail_apply, show M + (j - M) = j by omega]
        exact hj.1
      · intro j hj
        simp only [Finsupp.mem_support_iff, ne_eq] at hj
        change (splitTail ν) j ≠ 0 at hj
        rw [h_splitTail_apply] at hj
        exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hj, Nat.le_add_right M j⟩
      · intro j hj; have hMj := (Finset.mem_filter.mp hj).2; omega
      · intro j _; omega
      · intro j hj
        have hMj := (Finset.mem_filter.mp hj).2
        have heq : M + (j - M) = j := by omega
        change ρ j ^ (-(ν j : ℤ)) = ρ (M + (j - M)) ^ (-(splitTail ν (j - M) : ℤ))
        rw [h_splitTail_apply, heq]
  have h_prod_tail_le : (τ.prod fun j d ↦ (ρ (M + j)) ^ (-(d : ℤ))) ≤
      ((k.factorial : ℝ) * τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ)) / (2 : ℝ) ^ k := by
    by_cases hk0 : k = 0
    · have hτ0 : τ = 0 := by
        ext j
        have hsum0 : ∑ i ∈ τ.support, τ i = 0 := hk0
        by_contra hnz
        have hpos := Finset.single_le_sum (f := fun j ↦ τ j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hnz)
        have hle0 : τ j ≤ 0 := hpos.trans_eq hsum0
        exact hnz (Nat.eq_zero_of_le_zero hle0)
      simp [hk0, hτ0]
    · have hpt_le : ∀ j ∈ τ.support, (ρ (M + j)) ^ (-(τ j : ℤ)) ≤
          ((γ (M + j) / (2 * Real.exp 1)) ^ (τ j) / ((τ j).factorial : ℝ)) *
            (k : ℝ) ^ (τ j) := fun j hj ↦ by
        have hτj_ne : τ j ≠ 0 := Finsupp.mem_support_iff.mp hj
        have hν_eq : ν (M + j) = τ j := (h_splitTail_apply ν j).symm
        have hν_ne : ν (M + j) ≠ 0 := hν_eq ▸ hτj_ne
        have hρ_eq : ρ (M + j) = 1 + ε * (τ j : ℝ) / (4 * (k : ℝ) * bPlus (M + j)) := by
          dsimp [ρ]
          have hnot1 : ¬ M + j < M := by omega
          have hnot2 : ¬ (k = 0 ∨ ν (M + j) = 0) := by rintro (h1 | h2) <;> contradiction
          rw [ite_eq_right (fun h ↦ False.elim (hnot1 h)),
            ite_eq_right (fun h ↦ False.elim (hnot2 h)), hν_eq]
        let c : ℝ := ε * (τ j : ℝ) / (4 * (k : ℝ) * bPlus (M + j))
        have hc0 : 0 < c := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          have hτ_pos : (0 : ℝ) < (τ j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hτj_ne)
          exact div_pos (mul_pos hε hτ_pos) (by positivity [hbPlus_pos (M + j)])
        have hc_inv : c⁻¹ = (γ (M + j) / (2 * Real.exp 1)) * ((k : ℝ) / (τ j : ℝ)) := by
          dsimp [c, γ, Kconst]
          have hτ_pos : (0 : ℝ) < (τ j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hτj_ne)
          have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          field_simp [hε.ne', (hbPlus_pos (M + j)).ne', hτ_pos.ne', hexp_ne]; ring
        have h_1c_le : (1 + c) ^ (-(τ j : ℤ)) ≤ (c⁻¹) ^ (τ j) := by
          rw [zpow_neg, zpow_natCast, inv_pow]
          exact inv_anti₀ (pow_pos hc0 (τ j)) (pow_le_pow_left₀ hc0.le (by linarith) (τ j))
        have h_fac_le : ((τ j).factorial : ℝ) ≤ ((τ j : ℝ)) ^ (τ j) := by
          exact_mod_cast Nat.factorial_le_pow (τ j)
        rw [hρ_eq]
        calc (1 + c) ^ (-(τ j : ℤ))
            ≤ (c⁻¹) ^ (τ j) := h_1c_le
          _ = (γ (M + j) / (2 * Real.exp 1)) ^ (τ j) *
                ((k : ℝ) ^ (τ j) / ((τ j : ℝ)) ^ (τ j)) := by rw [hc_inv, mul_pow, div_pow, div_pow]
          _ ≤ (γ (M + j) / (2 * Real.exp 1)) ^ (τ j) *
                ((k : ℝ) ^ (τ j) / ((τ j).factorial : ℝ)) := by
              refine mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) _)
                  (Nat.cast_pos.mpr (Nat.factorial_pos _)) h_fac_le)
                (pow_nonneg (div_nonneg (hγ_pos _).le (by positivity)) _)
          _ = ((γ (M + j) / (2 * Real.exp 1)) ^ (τ j) / ((τ j).factorial : ℝ)) *
                (k : ℝ) ^ (τ j) := by ring
      have hprod_fin : τ.prod (fun j d ↦ (ρ (M + j)) ^ (-(d : ℤ))) ≤
          τ.prod fun j d ↦ ((γ (M + j) / (2 * Real.exp 1)) ^ d / (d.factorial : ℝ)) *
            (k : ℝ) ^ d := by
        rw [Finsupp.prod, Finsupp.prod]
        exact Finset.prod_le_prod₀ (fun j _ ↦ zpow_nonneg (zero_lt_one.trans (hρ_gt1 _)).le _)
          hpt_le
      have h_eq1 : (τ.prod fun j d ↦ ((γ (M + j) / (2 * Real.exp 1)) ^ d / (d.factorial : ℝ)) *
            (k : ℝ) ^ d) =
          (τ.prod fun j d ↦ (γ (M + j) / (2 * Real.exp 1)) ^ d / (d.factorial : ℝ)) *
            (k : ℝ) ^ k := by
        rw [Finsupp.prod, Finsupp.prod, Finset.prod_mul_distrib]
        have hk_sum : ∑ j ∈ τ.support, τ j = k := rfl
        rw [Finset.prod_pow_eq_pow_sum, hk_sum]
      have h_eq2 : (τ.prod fun j d ↦ (γ (M + j) / (2 * Real.exp 1)) ^ d / (d.factorial : ℝ)) =
          (τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ)) / (2 * Real.exp 1) ^ k := by
        rw [Finsupp.prod, Finsupp.prod]
        have hk_sum : ∑ j ∈ τ.support, τ j = k := rfl
        have h_pow2 : (∏ j ∈ τ.support, (2 * Real.exp 1) ^ (τ j)) = (2 * Real.exp 1) ^ k := by
          rw [Finset.prod_pow_eq_pow_sum, hk_sum]
        calc ∏ j ∈ τ.support, (γ (M + j) / (2 * Real.exp 1)) ^ (τ j) / ((τ j).factorial : ℝ)
            = ∏ j ∈ τ.support,
                (((γ (M + j)) ^ (τ j) / ((τ j).factorial : ℝ)) / (2 * Real.exp 1) ^ (τ j)) := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [div_pow]; ring
          _ = (∏ j ∈ τ.support, (γ (M + j)) ^ (τ j) / ((τ j).factorial : ℝ)) /
                ∏ j ∈ τ.support, (2 * Real.exp 1) ^ (τ j) := by rw [Finset.prod_div_distrib]
          _ = (∏ j ∈ τ.support, (γ (M + j)) ^ (τ j) / ((τ j).factorial : ℝ)) /
                (2 * Real.exp 1) ^ k := by rw [h_pow2]
      have h_k_pow : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
        have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
        have hk0' : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        rw [div_le_iff₀ hk0'] at h1
        have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
          rw [← Real.exp_nat_mul]; ring_nf
        exact h1.trans_eq (by rw [hexp, mul_comm])
      calc τ.prod (fun j d ↦ (ρ (M + j)) ^ (-(d : ℤ)))
          ≤ (τ.prod fun j d ↦ (γ (M + j) / (2 * Real.exp 1)) ^ d / (d.factorial : ℝ)) *
              (k : ℝ) ^ k := hprod_fin.trans_eq h_eq1
        _ = ((τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ)) / (2 * Real.exp 1) ^ k) *
              (k : ℝ) ^ k := by rw [h_eq2]
        _ ≤ ((τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ)) / (2 * Real.exp 1) ^ k) *
              ((Real.exp 1) ^ k * (k.factorial : ℝ)) := by
            gcongr
            exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ div_nonneg
              (pow_nonneg (hγ_pos _).le _) (Nat.cast_nonneg _)) (by positivity)
        _ = ((k.factorial : ℝ) * τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ)) /
              (2 : ℝ) ^ k := by
            have hexp_ne : (Real.exp 1) ^ k ≠ 0 := (pow_pos (Real.exp_pos 1) k).ne'
            rw [mul_pow]; field_simp [hexp_ne]
  calc ‖multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ u (paramZeroPad m y)) (finsuppToFin ν)‖
      ≤ C_ε * (2 : ℝ) ^ ({j : Fin m | finsuppToFin (m := m) ν j ≠ 0}.toFinset.card) *
          ν.prod (fun j d ↦ (ρ j) ^ (-(d : ℤ))) := h_coeff
    _ ≤ C_ε * ((2 : ℝ) ^ M * (2 : ℝ) ^ k) *
          ((∏ j : Fin M, η ^ (-(μ j : ℤ))) *
            (((k.factorial : ℝ) * τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ)) /
              (2 : ℝ) ^ k)) := by
        rw [h_prod_split]
        gcongr
        exact mul_nonneg
          (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (zero_lt_one.trans hη_gt1).le _)
          (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (zero_lt_one.trans (hρ_gt1 _)).le _)
    _ = C_ε * (2 : ℝ) ^ M * (∏ j : Fin M, η ^ (-(μ j : ℤ))) *
          (((τ.sum fun _ d ↦ d).factorial : ℝ) *
            τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ)) := by
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        change _ = C_ε * (2 : ℝ) ^ M * (∏ j : Fin M, η ^ (-(μ j : ℤ))) *
          ((k.factorial : ℝ) * τ.prod fun j d ↦ (γ (M + j)) ^ d / (d.factorial : ℝ))
        field_simp [h2k]
    _ = B ν := rfl

end Analysis
