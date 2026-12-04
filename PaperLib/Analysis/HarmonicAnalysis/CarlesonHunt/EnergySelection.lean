module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.MassSelection

/-!
# Energy Tree Selection Lemma

This module proves the greedy energy tree-selection lemma `exists_energy_decomposition`:
for `f ∈ L^2(ℝ)`, threshold `E > 0`, and any finite tile collection `P` satisfying
`HasEnergyBound P f (2 * E)`, decomposes `P` into a remainder `P_rem` satisfying
`HasEnergyBound P_rem f E` and a disjoint list of trees whose top lengths sum to at most
`energySelectConst * (E ^ 2)⁻¹ * ∫ x, ‖f x‖ ^ 2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 3. The Energy Tree Selection Lemma -/

/-- The universal constant in the energy tree selection lemma. -/
def energySelectConst : ℝ :=
  16 * phiDecayConst 2 * phiDecayConst 4 + 1296 * phiDecayConst 4 * phiDecayConst 6

lemma energySelectConst_pos : 0 < energySelectConst := by
  rw [energySelectConst]
  positivity [phiDecayConst_pos 2, phiDecayConst_pos 4, phiDecayConst_pos 6]

private lemma sum_inv_sq_succ_le_es (n : ℕ) :
    ∑ r ∈ Finset.range n, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ k =>
      have ht : ∑ r ∈ Finset.range (k + 2), (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤
          2 - 1 / ((k : ℝ) + 2) := by
        clear ih
        induction k with
        | zero => norm_num [Finset.sum_range_succ]
        | succ j ihj =>
          rw [Finset.sum_range_succ]
          have hstep : (1 : ℝ) / (((j + 2 : ℕ) : ℝ) + 1) ^ 2 ≤
              1 / ((j : ℝ) + 2) - 1 / (((j + 1 : ℕ) : ℝ) + 2) := by
            push_cast
            have h1 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
            have h2 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
            field_simp [h1.ne', h2.ne']
            nlinarith
          linarith
      linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) by positivity]

/-- Exterior decay of the `weight 4` integral summed over a `2`-tree. -/
private lemma sum_twoTree_integral_weight4_compl_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTwoTree T kTop nTop ξTop) :
    ∑ P ∈ T, ∫ x in (dyadicInt kTop nTop)ᶜ, P.weight 4 x ≤ 16 * (2 : ℝ) ^ kTop := by
  have hk_le : ∀ P ∈ T, P.k ≤ kTop := fun P hP => tree_scale_le hT.1 hP
  let D : Finset ℕ := T.image (fun P => (kTop - P.k).toNat)
  have hmaps : ∀ P ∈ T, (kTop - P.k).toNat ∈ D := fun P hP => Finset.mem_image_of_mem _ hP
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P => (kTop - P.k).toNat) (t := D) hmaps]
  have hslice : ∀ d ∈ D,
      ∑ P ∈ T.filter (fun P => (kTop - P.k).toNat = d),
          ∫ x in (dyadicInt kTop nTop)ᶜ, P.weight 4 x ≤
        8 * (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ kTop := fun d _ => by
    let k : ℤ := kTop - (d : ℤ)
    let S := T.filter (fun P => (kTop - P.k).toNat = d)
    have hSk : ∀ P ∈ S, P.k = k := fun P hP => by
      have h1 := hk_le P (Finset.mem_filter.mp hP).1
      have h2 := (Finset.mem_filter.mp hP).2
      omega
    have hSn : ∀ P ∈ S, nTop * (2 : ℤ) ^ d ≤ P.n ∧ P.n < (nTop + 1) * (2 : ℤ) ^ d := fun P hP => by
      have hPT := (Finset.mem_filter.mp hP).1
      have hPk := hSk P hP
      have hmem : P.spatialCenter ∈ dyadicInt kTop nTop := by
        have h0 : P.spatialCenter ∈ P.spatialInt := by
          rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
        exact (hT.1 P hPT).1 h0
      rw [Tile.spatialCenter_eq, dyadicCenter_def, dyadicInt_def, Set.mem_Ico, hPk] at hmem
      have hpow : (2 : ℝ) ^ kTop = (2 : ℝ) ^ d * (2 : ℝ) ^ k := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
      rw [hpow] at hmem
      have hlo : ((nTop * (2 : ℤ) ^ d : ℤ) : ℝ) < (P.n : ℝ) + 1 := by push_cast; nlinarith
      have hhi : (P.n : ℝ) < (((nTop + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := by push_cast; nlinarith
      have hloZ : nTop * (2 : ℤ) ^ d < P.n + 1 := by exact_mod_cast hlo
      have hhiZ : P.n < (nTop + 1) * (2 : ℤ) ^ d := by exact_mod_cast hhi
      omega
    have hterm : ∀ P ∈ S,
        ∫ x in (dyadicInt kTop nTop)ᶜ, P.weight 4 x ≤
          2 * (2 : ℝ) ^ k *
            (1 / (((P.n - nTop * (2 : ℤ) ^ d).toNat : ℝ) + 1) ^ 2 +
             1 / ((((nTop + 1) * (2 : ℤ) ^ d - 1 - P.n).toNat : ℝ) + 1) ^ 2) := fun P hP => by
      have hPk := hSk P hP
      have hbounds := hSn P hP
      let rL : ℕ := (P.n - nTop * (2 : ℤ) ^ d).toNat
      let rR : ℕ := ((nTop + 1) * (2 : ℤ) ^ d - 1 - P.n).toNat
      have hrL_cast : (rL : ℝ) = (P.n : ℝ) - (nTop : ℝ) * (2 : ℝ) ^ d := by
        have h : (rL : ℤ) = P.n - nTop * (2 : ℤ) ^ d := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h
      have hrR_cast : (rR : ℝ) = ((nTop : ℝ) + 1) * (2 : ℝ) ^ d - 1 - (P.n : ℝ) := by
        have h : (rR : ℤ) = (nTop + 1) * (2 : ℤ) ^ d - 1 - P.n := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h
      have hpow : (2 : ℝ) ^ kTop = (2 : ℝ) ^ d * (2 : ℝ) ^ k := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
      have hpt : ∀ x ∈ (dyadicInt kTop nTop)ᶜ,
          P.weight 4 x ≤
            (1 / ((rL : ℝ) + 1) ^ 2 + 1 / ((rR : ℝ) + 1) ^ 2) * P.weight 2 x := fun x hx => by
        rw [Set.mem_compl_iff, dyadicInt_def, Set.mem_Ico, not_and_or, not_le, not_lt] at hx
        have hsplit : P.weight 4 x = P.weight 2 x * P.weight 2 x := by
          simp only [Tile.weight_eq, bumpWeight_def]
          rw [← Real.rpow_add (by positivity)]; norm_num
        have hc : P.spatialCenter = ((P.n : ℝ) + 1 / 2) * (2 : ℝ) ^ k := by
          rw [Tile.spatialCenter_eq, dyadicCenter_def, hPk]
        have hw2_le : P.weight 2 x ≤ 1 / ((rL : ℝ) + 1) ^ 2 + 1 / ((rR : ℝ) + 1) ^ 2 := by
          rw [Tile.weight_eq, bumpWeight_def, hPk, Real.rpow_neg (by positivity), Real.rpow_natCast]
          rcases hx with hlt | hge
          · have hdist : ((rL : ℝ) + 1 / 2) * (2 : ℝ) ^ k ≤ |x - P.spatialCenter| := by
              rw [abs_sub_comm]
              have : ((rL : ℝ) + 1 / 2) * (2 : ℝ) ^ k ≤ P.spatialCenter - x := by
                rw [hc, hrL_cast]; rw [hpow] at hlt; nlinarith
              exact this.trans (le_abs_self _)
            have hbase : (rL : ℝ) + 1 ≤ 1 + |x - P.spatialCenter| / (2 : ℝ) ^ k := by
              have := (le_div_iff₀ h2k).mpr hdist; linarith
            have hinv : ((1 + |x - P.spatialCenter| / (2 : ℝ) ^ k) ^ 2)⁻¹ ≤
                1 / ((rL : ℝ) + 1) ^ 2 := by
              rw [one_div]
              exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase 2)
            linarith [show (0 : ℝ) ≤ 1 / ((rR : ℝ) + 1) ^ 2 by positivity]
          · have hdist : ((rR : ℝ) + 1 / 2) * (2 : ℝ) ^ k ≤ |x - P.spatialCenter| := by
              have : ((rR : ℝ) + 1 / 2) * (2 : ℝ) ^ k ≤ x - P.spatialCenter := by
                rw [hc, hrR_cast]; rw [hpow] at hge; nlinarith
              exact this.trans (le_abs_self _)
            have hbase : (rR : ℝ) + 1 ≤ 1 + |x - P.spatialCenter| / (2 : ℝ) ^ k := by
              have := (le_div_iff₀ h2k).mpr hdist; linarith
            have hinv : ((1 + |x - P.spatialCenter| / (2 : ℝ) ^ k) ^ 2)⁻¹ ≤
                1 / ((rR : ℝ) + 1) ^ 2 := by
              rw [one_div]
              exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase 2)
            linarith [show (0 : ℝ) ≤ 1 / ((rL : ℝ) + 1) ^ 2 by positivity]
        rw [hsplit]
        have hw0 : 0 ≤ P.weight 2 x := by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le
        exact mul_le_mul_of_nonneg_right hw2_le hw0
      have hint4 : Integrable (fun x => P.weight 4 x) volume := by
        simp_rw [Tile.weight_eq]; exact integrable_bumpWeight (by norm_num) P.k P.spatialCenter
      have hint2 : Integrable (fun x => P.weight 2 x) volume := by
        simp_rw [Tile.weight_eq]; exact integrable_bumpWeight (le_refl 2) P.k P.spatialCenter
      calc ∫ x in (dyadicInt kTop nTop)ᶜ, P.weight 4 x
          ≤ ∫ x in (dyadicInt kTop nTop)ᶜ,
              (1 / ((rL : ℝ) + 1) ^ 2 + 1 / ((rR : ℝ) + 1) ^ 2) * P.weight 2 x :=
            setIntegral_mono_on hint4.integrableOn (hint2.const_mul _).integrableOn
              (measurableSet_dyadicInt kTop nTop).compl hpt
        _ ≤ ∫ x, (1 / ((rL : ℝ) + 1) ^ 2 + 1 / ((rR : ℝ) + 1) ^ 2) * P.weight 2 x :=
            setIntegral_le_integral (hint2.const_mul _) (.of_forall fun x => by
              dsimp only
              rw [Tile.weight_eq]; positivity [bumpWeight_pos 2 P.k P.spatialCenter x])
        _ = (1 / ((rL : ℝ) + 1) ^ 2 + 1 / ((rR : ℝ) + 1) ^ 2) * (2 * (2 : ℝ) ^ k) := by
            rw [integral_const_mul]
            congr 1
            simp_rw [Tile.weight_eq, hPk]
            exact integral_bumpWeight_two k P.spatialCenter
        _ = 2 * (2 : ℝ) ^ k * (1 / ((rL : ℝ) + 1) ^ 2 + 1 / ((rR : ℝ) + 1) ^ 2) := by ring
    have hinj_n : Set.InjOn (fun P : Tile => P.n) ↑S := fun P₁ hP₁ P₂ hP₂ hn => by
      simp only [Finset.mem_coe] at hP₁ hP₂
      have hk12 : P₁.k = P₂.k := by rw [hSk P₁ hP₁, hSk P₂ hP₂]
      have hm12 : P₁.m = P₂.m := by
        have h1 : ξTop ∈ dyadicInt (-P₁.k) P₁.m := by
          rw [← Tile.freqInt_eq]; exact (hT.1 P₁ (Finset.mem_filter.mp hP₁).1).2
        have h2 : ξTop ∈ dyadicInt (-P₁.k) P₂.m := by
          rw [hk12, ← Tile.freqInt_eq]; exact (hT.1 P₂ (Finset.mem_filter.mp hP₂).1).2
        exact (existsUnique_mem_dyadicInt (-P₁.k) ξTop).unique h1 h2
      cases P₁; cases P₂; simp_all
    have hsumL : ∑ P ∈ S, (1 : ℝ) / (((P.n - nTop * (2 : ℤ) ^ d).toNat : ℝ) + 1) ^ 2 ≤ 2 := by
      let fL : Tile → ℕ := fun P => (P.n - nTop * (2 : ℤ) ^ d).toNat
      have hinjL : Set.InjOn fL ↑S := fun P₁ hP₁ P₂ hP₂ hEq => by
        have hb1 := hSn P₁ hP₁; have hb2 := hSn P₂ hP₂
        have hZ : (fL P₁ : ℤ) = (fL P₂ : ℤ) := by exact_mod_cast hEq
        simp only [fL, Int.toNat_of_nonneg (by omega : 0 ≤ P₁.n - nTop * (2 : ℤ) ^ d),
          Int.toNat_of_nonneg (by omega : 0 ≤ P₂.n - nTop * (2 : ℤ) ^ d)] at hZ
        exact hinj_n hP₁ hP₂ (by linarith)
      have hsub : S.image fL ⊆ Finset.range (2 ^ d) := fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨P, hP, rfl⟩
        have hb := hSn P hP
        rw [Finset.mem_range]
        have : (fL P : ℤ) < (2 : ℤ) ^ d := by
          simp only [fL, Int.toNat_of_nonneg (by omega : 0 ≤ P.n - nTop * (2 : ℤ) ^ d)]
          linarith
        exact_mod_cast this
      calc ∑ P ∈ S, (1 : ℝ) / ((fL P : ℝ) + 1) ^ 2
          = ∑ r ∈ S.image fL, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 :=
              (Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / ((r : ℝ) + 1) ^ 2) hinjL).symm
        _ ≤ ∑ r ∈ Finset.range (2 ^ d), (1 : ℝ) / ((r : ℝ) + 1) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 := sum_inv_sq_succ_le_es (2 ^ d)
    have hsumR : ∑ P ∈ S, (1 : ℝ) /
        ((((nTop + 1) * (2 : ℤ) ^ d - 1 - P.n).toNat : ℝ) + 1) ^ 2 ≤ 2 := by
      let fR : Tile → ℕ := fun P => ((nTop + 1) * (2 : ℤ) ^ d - 1 - P.n).toNat
      have hinjR : Set.InjOn fR ↑S := fun P₁ hP₁ P₂ hP₂ hEq => by
        have hb1 := hSn P₁ hP₁; have hb2 := hSn P₂ hP₂
        have hZ : (fR P₁ : ℤ) = (fR P₂ : ℤ) := by exact_mod_cast hEq
        simp only [fR, Int.toNat_of_nonneg (by omega : 0 ≤ (nTop + 1) * (2 : ℤ) ^ d - 1 - P₁.n),
          Int.toNat_of_nonneg (by omega : 0 ≤ (nTop + 1) * (2 : ℤ) ^ d - 1 - P₂.n)] at hZ
        exact hinj_n hP₁ hP₂ (by linarith)
      have hsub : S.image fR ⊆ Finset.range (2 ^ d) := fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨P, hP, rfl⟩
        have hb := hSn P hP
        rw [Finset.mem_range]
        have : (fR P : ℤ) < (2 : ℤ) ^ d := by
          simp only [fR, Int.toNat_of_nonneg (by omega : 0 ≤ (nTop + 1) * (2 : ℤ) ^ d - 1 - P.n)]
          linarith
        exact_mod_cast this
      calc ∑ P ∈ S, (1 : ℝ) / ((fR P : ℝ) + 1) ^ 2
          = ∑ r ∈ S.image fR, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 :=
              (Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / ((r : ℝ) + 1) ^ 2) hinjR).symm
        _ ≤ ∑ r ∈ Finset.range (2 ^ d), (1 : ℝ) / ((r : ℝ) + 1) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 := sum_inv_sq_succ_le_es (2 ^ d)
    have hk_eq : (2 : ℝ) ^ k = (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ kTop := by
      rw [inv_pow, ← zpow_natCast, ← div_eq_inv_mul, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    calc ∑ P ∈ S, ∫ x in (dyadicInt kTop nTop)ᶜ, P.weight 4 x
        ≤ ∑ P ∈ S, 2 * (2 : ℝ) ^ k *
            (1 / (((P.n - nTop * (2 : ℤ) ^ d).toNat : ℝ) + 1) ^ 2 +
             1 / ((((nTop + 1) * (2 : ℤ) ^ d - 1 - P.n).toNat : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 2 * (2 : ℝ) ^ k *
            ((∑ P ∈ S, (1 : ℝ) / (((P.n - nTop * (2 : ℤ) ^ d).toNat : ℝ) + 1) ^ 2) +
             (∑ P ∈ S, (1 : ℝ) / ((((nTop + 1) * (2 : ℤ) ^ d - 1 - P.n).toNat : ℝ) + 1) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (2 : ℝ) ^ k * (2 + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ kTop := by rw [hk_eq]; ring
  calc ∑ d ∈ D, ∑ P ∈ T.filter (fun P => (kTop - P.k).toNat = d),
          ∫ x in (dyadicInt kTop nTop)ᶜ, P.weight 4 x
      ≤ ∑ d ∈ D, 8 * (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ kTop := Finset.sum_le_sum hslice
    _ = (8 * (2 : ℝ) ^ kTop) * ∑ d ∈ D, (2 : ℝ)⁻¹ ^ d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (8 * (2 : ℝ) ^ kTop) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_two_pow_le D) (by positivity)
    _ = 16 * (2 : ℝ) ^ kTop := by ring

/-- Finite candidate top triples `(kTop, nTop, ξTop)` for `2`-trees inside `P`. -/
private def energyCandidates (P : Finset Tile) (kMax : ℤ) : Finset (ℤ × ℤ × ℝ) :=
  let ks_ns := P.biUnion fun Q =>
    (Finset.Icc Q.k kMax).image fun k => (k, dyadicAncestorIdx Q.k k Q.n)
  let ξs := P.image fun Q => dyadicCenter (-Q.k - 1) (2 * Q.m + 1)
  ks_ns.biUnion fun kn => ξs.image fun ξ => (kn.1, kn.2, ξ)

/-- Lower-scale strong-disjointness property for greedily selected `2`-trees ordered by minimal
top frequency `ξTop`. -/
private lemma strongly_disjoint_lower_scale {twoTrees : List SelectedTree}
    (h2 : ∀ t ∈ twoTrees, IsTwoTree t.tiles t.kTop t.nTop t.ξTop)
    (hpw_ord : twoTrees.Pairwise (fun t₁ t₂ =>
      t₁.ξTop ≤ t₂.ξTop ∧
      ∀ Q ∈ t₂.tiles, ¬ (Q.spatialInt ⊆ dyadicInt t₁.kTop t₁.nTop ∧ t₁.ξTop ∈ Q.freqInt)))
    {t₁ t₂ : SelectedTree} (ht₁ : t₁ ∈ twoTrees) (ht₂ : t₂ ∈ twoTrees)
    {P P' : Tile} (hP : P ∈ t₁.tiles) (hP' : P' ∈ t₂.tiles)
    (hk : P'.k < P.k) (hinter : (P.freqLeft ∩ P'.freqLeft).Nonempty) :
    t₁.ξTop < t₂.ξTop ∧ Disjoint P'.spatialInt (dyadicInt t₁.kTop t₁.nTop) := by
  have hfreq_sub : P.freqInt ⊆ P'.freqLeft := by
    rcases hinter with ⟨ξ, hξP, hξP'⟩
    have hξP_full : ξ ∈ P.freqInt := P.freqLeft_subset_freqInt hξP
    rw [Tile.freqInt_eq] at hξP_full ⊢
    rw [Tile.freqLeft_eq] at hξP' ⊢
    exact dyadicInt_subset_of_inter (by omega : -P.k ≤ -P'.k - 1) ⟨ξ, hξP_full, hξP'⟩
  have hξ1_in_left : t₁.ξTop ∈ P'.freqLeft :=
    hfreq_sub (P.freqRight_subset_freqInt ((h2 t₁ ht₁).2 P hP))
  have hξ2_in_right : t₂.ξTop ∈ P'.freqRight := (h2 t₂ ht₂).2 P' hP'
  have hlt : t₁.ξTop < t₂.ξTop := by
    rw [Tile.freqLeft_eq, dyadicInt_def, Set.mem_Ico] at hξ1_in_left
    rw [Tile.freqRight_eq, dyadicInt_def, Set.mem_Ico] at hξ2_in_right
    have h2pos : 0 < (2 : ℝ) ^ (-P'.k - 1) := two_zpow_pos (-P'.k - 1)
    have hle : ((2 * P'.m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-P'.k - 1) =
        (((2 * P'.m : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-P'.k - 1) := by push_cast; ring
    linarith
  have hne : t₁ ≠ t₂ := fun hEq => by subst hEq; exact lt_irrefl _ hlt
  have hnot_in : ¬ (P'.spatialInt ⊆ dyadicInt t₁.kTop t₁.nTop ∧ t₁.ξTop ∈ P'.freqInt) := by
    rcases List.pairwise_iff_getElem.mp hpw_ord with hget
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht₂
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
    · exact (hget i j hi hj hlt_ij).2 P' hP'
    · exfalso
      exact not_lt_of_ge (hget j i hj hi hgt_ij).1 hlt
  have hnot_sub : ¬ (P'.spatialInt ⊆ dyadicInt t₁.kTop t₁.nTop) :=
    fun hsub => hnot_in ⟨hsub, P'.freqLeft_subset_freqInt hξ1_in_left⟩
  have hk_top : P'.k < t₁.kTop := lt_of_lt_of_le hk (tree_scale_le (h2 t₁ ht₁).1 hP)
  refine ⟨hlt, ?_⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [Tile.spatialInt_eq] at hx1
  have hsub := dyadicInt_subset_of_inter hk_top.le ⟨x, hx1, hx2⟩
  exact hnot_sub (by simpa [Tile.spatialInt_eq] using hsub)

/-- Gram-matrix Bessel bound on the union of strongly disjoint selected `2`-trees. -/
private lemma integral_norm_sq_sum_strongly_disjoint_le
    {twoTrees : List SelectedTree} {f : ℝ → ℂ} {E : ℝ} (hE : 0 < E)
    (h2 : ∀ t ∈ twoTrees, IsTwoTree t.tiles t.kTop t.nTop t.ξTop)
    (hpw_disj : twoTrees.Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles))
    (hpw_ord : twoTrees.Pairwise (fun t₁ t₂ =>
      t₁.ξTop ≤ t₂.ξTop ∧
      ∀ Q ∈ t₂.tiles, ¬ (Q.spatialInt ⊆ dyadicInt t₁.kTop t₁.nTop ∧ t₁.ξTop ∈ Q.freqInt)))
    (hcoeff : ∀ P ∈ unionTiles twoTrees, ‖tileCoeff f P‖ ≤ 2 * E * (2 : ℝ) ^ ((P.k : ℝ) / 2))
    (hlow : ∀ t ∈ twoTrees, E ^ 2 * (2 : ℝ) ^ t.kTop ≤ ∑ P ∈ t.tiles, ‖tileCoeff f P‖ ^ 2) :
    ∫ x, ‖∑ P ∈ unionTiles twoTrees, tileCoeff f P * wavePacket P x‖ ^ 2 ≤
      energySelectConst * ∑ P ∈ unionTiles twoTrees, ‖tileCoeff f P‖ ^ 2 := by
  classical
  let U := unionTiles twoTrees
  let c : Tile → ℂ := tileCoeff f
  rw [integral_norm_sq_sum_wavePacket_eq_gram U c]
  have hre : (∑ P ∈ U, ∑ P' ∈ U, c P * star (c P') *
        ∫ x, wavePacket P x * star (wavePacket P' x)).re ≤
      ∑ P ∈ U, ∑ P' ∈ U, ‖c P‖ * ‖c P'‖ *
        ‖∫ x, wavePacket P x * star (wavePacket P' x)‖ := by
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le U _).trans (Finset.sum_le_sum fun P _ => ?_)
    refine (norm_sum_le U _).trans (Finset.sum_le_sum fun P' _ => ?_)
    simp
  refine hre.trans ?_
  let term : Tile → Tile → ℝ := fun P P' =>
    ‖c P‖ * ‖c P'‖ * ‖∫ x, wavePacket P x * star (wavePacket P' x)‖
  have hterm_sym : ∀ P P', term P P' = term P' P := fun P P' => by
    simp only [term]
    have hconj : ‖∫ x, wavePacket P x * star (wavePacket P' x)‖ =
        ‖∫ x, wavePacket P' x * star (wavePacket P x)‖ := by
      have hstar : star (∫ x, wavePacket P x * star (wavePacket P' x)) =
          ∫ x, wavePacket P' x * star (wavePacket P x) := by
        rw [Complex.star_def, ← integral_conj]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp [mul_comm]
      rw [← hstar, norm_star]
    rw [hconj]; ring
  have hsplit3 : ∑ P ∈ U, ∑ P' ∈ U, term P P' =
      (∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k = P.k), term P P') +
      2 * (∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k < P.k), term P P') := by
    have h1 : ∀ P ∈ U, ∑ P' ∈ U, term P P' =
        (∑ P' ∈ U.filter (fun Q => Q.k = P.k), term P P') +
        (∑ P' ∈ U.filter (fun Q => Q.k < P.k), term P P') +
        (∑ P' ∈ U.filter (fun Q => P.k < Q.k), term P P') := fun P _ => by
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P' _ => ?_
      rcases lt_trichotomy P'.k P.k with hlt | heq | hgt
      · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp [heq]
      · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hgt_eq : ∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => P.k < Q.k), term P P' =
        ∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k < P.k), term P P' := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun P' _ => ?_
      split_ifs <;> simp [hterm_sym]
    rw [hgt_eq]; ring
  rw [hsplit3]
  -- 1. Same-scale Schur bound (`P'.k = P.k`).
  have hdiag : ∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k = P.k), term P P' ≤
      (16 * phiDecayConst 2 * phiDecayConst 4) * ∑ P ∈ U, ‖c P‖ ^ 2 := by
    let K : ℝ := 2 * phiDecayConst 2 * phiDecayConst 4
    have hK_nonneg : 0 ≤ K := by positivity [phiDecayConst_pos 2, phiDecayConst_pos 4]
    have h1 : ∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k = P.k), term P P' ≤
        ∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m),
          ((‖c P‖ ^ 2 + ‖c P'‖ ^ 2) / 2) * (K * P.weight 2 P'.spatialCenter) := by
      refine Finset.sum_le_sum fun P _ => ?_
      have hsub : U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m) =
          (U.filter (fun Q => Q.k = P.k)).filter (fun Q => Q.m = P.m) := by
        ext Q; simp [and_assoc]
      rw [hsub]
      rw [Finset.sum_filter (s := U.filter (fun Q => Q.k = P.k))]
      refine Finset.sum_le_sum fun P' hP' => ?_
      have hk : P'.k = P.k := (Finset.mem_filter.mp hP').2
      split_ifs with hm
      · simp only [term]
        have hgram := norm_integral_wavePacket_mul_conj_le 2 (le_of_eq hk)
        have hpow0 : (2 : ℝ) ^ (((P'.k : ℝ) - (P.k : ℝ)) / 2) = 1 := by simp [hk]
        rw [hpow0, mul_one, ← Tile.weight_eq] at hgram
        have ham : ‖c P‖ * ‖c P'‖ ≤ (‖c P‖ ^ 2 + ‖c P'‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖c P‖ - ‖c P'‖)]
        exact mul_le_mul ham hgram (norm_nonneg _) (by positivity)
      · simp only [term]
        have hdisj : Disjoint P.freqLeft P'.freqLeft := by
          rw [Tile.freqLeft_eq, Tile.freqLeft_eq, hk]
          exact dyadicInt_disjoint_of_ne (by omega : 2 * P.m ≠ 2 * P'.m)
        rw [integral_wavePacket_mul_conj_eq_zero hdisj, norm_zero, mul_zero]
    refine h1.trans ?_
    have hsym_split : ∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m),
          ((‖c P‖ ^ 2 + ‖c P'‖ ^ 2) / 2) * (K * P.weight 2 P'.spatialCenter) =
        ∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m),
          ‖c P‖ ^ 2 * (K * P.weight 2 P'.spatialCenter) := by
      have hadd : ∀ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m),
            ((‖c P‖ ^ 2 + ‖c P'‖ ^ 2) / 2) * (K * P.weight 2 P'.spatialCenter) =
          (∑ P' ∈ U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m),
            (‖c P‖ ^ 2 / 2) * (K * P.weight 2 P'.spatialCenter)) +
          (∑ P' ∈ U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m),
            (‖c P'‖ ^ 2 / 2) * (K * P.weight 2 P'.spatialCenter)) := fun P _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P' _ => by ring
      rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib]
      have hswap : ∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m),
            (‖c P'‖ ^ 2 / 2) * (K * P.weight 2 P'.spatialCenter) =
          ∑ P' ∈ U, ∑ P ∈ U.filter (fun Q => Q.k = P'.k ∧ Q.m = P'.m),
            (‖c P'‖ ^ 2 / 2) * (K * P'.weight 2 P.spatialCenter) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P' _ => Finset.sum_congr rfl fun P _ => ?_
        split_ifs with h1 h2 h2
        · have hw : P.weight 2 P'.spatialCenter = P'.weight 2 P.spatialCenter := by
            simp only [Tile.weight_eq, bumpWeight_def, h1.1, abs_sub_comm]
          rw [hw]
        · exact (h2 ⟨h1.1.symm, h1.2.symm⟩).elim
        · exact (h1 ⟨h2.1.symm, h2.2.symm⟩).elim
        · rfl
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun P' _ => by ring
    rw [hsym_split]
    have hrow : ∀ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m),
          ‖c P‖ ^ 2 * (K * P.weight 2 P'.spatialCenter) ≤ (8 * K) * ‖c P‖ ^ 2 := fun P _ => by
      let S := U.filter (fun Q => Q.k = P.k ∧ Q.m = P.m)
      have hinj : Set.InjOn (fun Q : Tile => Q.n) ↑S := fun Q₁ hQ₁ Q₂ hQ₂ hn => by
        simp only [S, Finset.mem_coe, Finset.mem_filter] at hQ₁ hQ₂
        cases Q₁; cases Q₂; simp_all
      have hsum8 : ∑ P' ∈ S, P.weight 2 P'.spatialCenter ≤ 8 := by
        have hrew : ∑ P' ∈ S, P.weight 2 P'.spatialCenter =
            ∑ n' ∈ S.image (fun Q => Q.n),
              bumpWeight 2 P.k (dyadicCenter P.k n') P.spatialCenter := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun P' hP' => ?_
          have hk : P'.k = P.k := (Finset.mem_filter.mp hP').2.1
          simp only [Tile.weight_eq, Tile.spatialCenter_eq, bumpWeight_def, hk, abs_sub_comm]
        rw [hrew]
        exact sum_bumpWeight_dyadicCenter_le (le_refl 2) P.k P.spatialCenter (S.image fun Q => Q.n)
      calc ∑ P' ∈ S, ‖c P‖ ^ 2 * (K * P.weight 2 P'.spatialCenter)
          = (‖c P‖ ^ 2 * K) * ∑ P' ∈ S, P.weight 2 P'.spatialCenter := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (‖c P‖ ^ 2 * K) * 8 := mul_le_mul_of_nonneg_left hsum8 (by positivity)
        _ = (8 * K) * ‖c P‖ ^ 2 := by ring
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [← Finset.mul_sum]
    have hconst : 8 * K = 16 * phiDecayConst 2 * phiDecayConst 4 := by simp only [K]; ring
    rw [hconst]
  -- 2. Off-diagonal lower-scale bound (`P'.k < P.k`).
  have hoff : ∑ P ∈ U, ∑ P' ∈ U.filter (fun Q => Q.k < P.k), term P P' ≤
      (648 * phiDecayConst 4 * phiDecayConst 6) * ∑ P ∈ U, ‖c P‖ ^ 2 := by
    let K4 : ℝ := 2 * phiDecayConst 4 * phiDecayConst 6
    have hK4_nonneg : 0 ≤ K4 := by positivity [phiDecayConst_pos 4, phiDecayConst_pos 6]
    have hsum_U : ∀ g : Tile → ℝ,
        ∑ P ∈ U, g P = (twoTrees.map (fun t => ∑ P ∈ t.tiles, g P)).sum := by
      intro g
      have hgen : ∀ ts : List SelectedTree, ts.Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles) →
          ∑ P ∈ unionTiles ts, g P = (ts.map (fun t => ∑ P ∈ t.tiles, g P)).sum := by
        intro ts hts
        induction ts with
        | nil => simp
        | cons t rest ih =>
          rw [List.pairwise_cons] at hts
          have hd : Disjoint t.tiles (unionTiles rest) := by
            rw [Finset.disjoint_left]
            intro P h1 h2
            rcases mem_unionTiles_iff.mp h2 with ⟨t', ht', h2'⟩
            exact Finset.disjoint_left.mp (hts.1 t' ht') h1 h2'
          rw [unionTiles_cons, Finset.sum_union hd, List.map_cons, List.sum_cons, ih hts.2]
      exact hgen twoTrees hpw_disj
    rw [hsum_U (fun P => ∑ P' ∈ U.filter (fun Q => Q.k < P.k), term P P'),
      hsum_U (fun P => ‖c P‖ ^ 2)]
    have htree_le : ∀ t ∈ twoTrees,
        ∑ P ∈ t.tiles, ∑ P' ∈ U.filter (fun Q => Q.k < P.k), term P P' ≤
          (648 * phiDecayConst 4 * phiDecayConst 6) * ∑ P ∈ t.tiles, ‖c P‖ ^ 2 := fun t ht => by
      have hP_le : ∀ P ∈ t.tiles,
          ∑ P' ∈ U.filter (fun Q => Q.k < P.k), term P P' ≤
            (4 * K4 * (3 / 2 : ℝ) ^ 4 * E ^ 2) *
              ∫ x in (dyadicInt t.kTop t.nTop)ᶜ, P.weight 4 x := fun P hP => by
        let Slow := U.filter (fun Q => Q.k < P.k ∧ (P.freqLeft ∩ Q.freqLeft).Nonempty)
        have hdrop : ∑ P' ∈ U.filter (fun Q => Q.k < P.k), term P P' =
            ∑ P' ∈ Slow, term P P' := by
          have hfilt : Slow = (U.filter (fun Q => Q.k < P.k)).filter
              (fun Q => (P.freqLeft ∩ Q.freqLeft).Nonempty) := by ext Q; simp [Slow, and_assoc]
          rw [hfilt]
          rw [Finset.sum_filter (s := U.filter (fun Q => Q.k < P.k))]
          refine Finset.sum_congr rfl fun P' _ => ?_
          split_ifs with hinter
          · rfl
          · have hdisj : Disjoint P.freqLeft P'.freqLeft :=
              Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter)
            simp only [term]
            rw [integral_wavePacket_mul_conj_eq_zero hdisj, norm_zero, mul_zero]
        rw [hdrop]
        have hSlow_disj : (Slow : Set Tile).PairwiseDisjoint (fun P' => P'.spatialInt) := by
          intro P₁ hP₁ P₂ hP₂ hne
          simp only [Slow, Finset.mem_coe, Finset.mem_filter] at hP₁ hP₂
          rcases mem_unionTiles_iff.mp hP₁.1 with ⟨t₁, ht₁, hP₁t⟩
          rcases mem_unionTiles_iff.mp hP₂.1 with ⟨t₂, ht₂, hP₂t⟩
          rcases lt_trichotomy P₁.k P₂.k with hlt | heq | hgt
          · have hinter12 : (P₂.freqLeft ∩ P₁.freqLeft).Nonempty := by
              have hsub1 : P.freqLeft ⊆ P₁.freqLeft := by
                rcases hP₁.2.2 with ⟨ξ, hξP, hξ1⟩
                simp only [Tile.freqLeft_eq] at hξP hξ1 ⊢
                exact dyadicInt_subset_of_inter (by omega : -P.k - 1 ≤ -P₁.k - 1) ⟨ξ, hξP, hξ1⟩
              have hsub2 : P.freqLeft ⊆ P₂.freqLeft := by
                rcases hP₂.2.2 with ⟨ξ, hξP, hξ2⟩
                simp only [Tile.freqLeft_eq] at hξP hξ2 ⊢
                exact dyadicInt_subset_of_inter (by omega : -P.k - 1 ≤ -P₂.k - 1) ⟨ξ, hξP, hξ2⟩
              have hctr : P.freqLeftCenter ∈ P.freqLeft := by
                rw [Tile.freqLeft_eq, Tile.freqLeftCenter_eq]; exact dyadicCenter_mem_dyadicInt _ _
              exact ⟨P.freqLeftCenter, hsub2 hctr, hsub1 hctr⟩
            have hd := (strongly_disjoint_lower_scale h2 hpw_ord ht₂ ht₁ hP₂t hP₁t hlt hinter12).2
            exact hd.mono_right ((h2 t₂ ht₂).1 P₂ hP₂t).1
          · have hm : P₁.m = P₂.m := by
              have hsub1 : P.freqLeftCenter ∈ P₁.freqLeft := by
                rcases hP₁.2.2 with ⟨ξ, hξP, hξ1⟩
                simp only [Tile.freqLeft_eq] at hξP hξ1 ⊢
                exact dyadicInt_subset_of_inter (by omega : -P.k - 1 ≤ -P₁.k - 1) ⟨ξ, hξP, hξ1⟩
                  (by rw [Tile.freqLeftCenter_eq]; exact dyadicCenter_mem_dyadicInt _ _)
              have hsub2 : P.freqLeftCenter ∈ P₂.freqLeft := by
                rcases hP₂.2.2 with ⟨ξ, hξP, hξ2⟩
                simp only [Tile.freqLeft_eq] at hξP hξ2 ⊢
                exact dyadicInt_subset_of_inter (by omega : -P.k - 1 ≤ -P₂.k - 1) ⟨ξ, hξP, hξ2⟩
                  (by rw [Tile.freqLeftCenter_eq]; exact dyadicCenter_mem_dyadicInt _ _)
              simp only [Tile.freqLeft_eq] at hsub1 hsub2
              rw [heq] at hsub1
              have h2m := (existsUnique_mem_dyadicInt (-P₂.k - 1) P.freqLeftCenter).unique
                hsub1 hsub2
              omega
            have hn : P₁.n ≠ P₂.n := fun hnEq => hne (by cases P₁; cases P₂; simp_all)
            change Disjoint P₁.spatialInt P₂.spatialInt
            rw [Tile.spatialInt_eq, Tile.spatialInt_eq, heq]
            exact dyadicInt_disjoint_of_ne hn
          · have hinter21 : (P₁.freqLeft ∩ P₂.freqLeft).Nonempty := by
              have hsub1 : P.freqLeft ⊆ P₁.freqLeft := by
                rcases hP₁.2.2 with ⟨ξ, hξP, hξ1⟩
                simp only [Tile.freqLeft_eq] at hξP hξ1 ⊢
                exact dyadicInt_subset_of_inter (by omega : -P.k - 1 ≤ -P₁.k - 1) ⟨ξ, hξP, hξ1⟩
              have hsub2 : P.freqLeft ⊆ P₂.freqLeft := by
                rcases hP₂.2.2 with ⟨ξ, hξP, hξ2⟩
                simp only [Tile.freqLeft_eq] at hξP hξ2 ⊢
                exact dyadicInt_subset_of_inter (by omega : -P.k - 1 ≤ -P₂.k - 1) ⟨ξ, hξP, hξ2⟩
              have hctr : P.freqLeftCenter ∈ P.freqLeft := by
                rw [Tile.freqLeft_eq, Tile.freqLeftCenter_eq]; exact dyadicCenter_mem_dyadicInt _ _
              exact ⟨P.freqLeftCenter, hsub1 hctr, hsub2 hctr⟩
            have hd := (strongly_disjoint_lower_scale h2 hpw_ord ht₁ ht₂ hP₁t hP₂t hgt hinter21).2
            exact (hd.mono_right ((h2 t₁ ht₁).1 P₁ hP₁t).1).symm
        have hSlow_compl : ∀ P' ∈ Slow, P'.spatialInt ⊆ (dyadicInt t.kTop t.nTop)ᶜ :=
          fun P' hP' => by
            simp only [Slow, Finset.mem_filter] at hP'
            rcases mem_unionTiles_iff.mp hP'.1 with ⟨t', ht', hP't⟩
            have hd := (strongly_disjoint_lower_scale h2 hpw_ord ht ht' hP hP't
              hP'.2.1 hP'.2.2).2
            exact hd.subset_compl_right
        have hP'_le : ∀ P' ∈ Slow, term P P' ≤
            (4 * K4 * (3 / 2 : ℝ) ^ 4 * E ^ 2) * ∫ x in P'.spatialInt, P.weight 4 x :=
          fun P' hP' => by
          have hP'U : P' ∈ U := (Finset.mem_filter.mp hP').1
          have hPU : P ∈ U := mem_unionTiles_iff.mpr ⟨t, ht, hP⟩
          have hk' : P'.k < P.k := (Finset.mem_filter.mp hP').2.1
          have hgram := norm_integral_wavePacket_mul_conj_le 4 hk'.le
          rw [← Tile.weight_eq] at hgram
          have hc1 := hcoeff P hPU
          have hc2 := hcoeff P' hP'U
          have hpow_comb : (2 : ℝ) ^ ((P.k : ℝ) / 2) * (2 : ℝ) ^ ((P'.k : ℝ) / 2) *
              (2 : ℝ) ^ (((P'.k : ℝ) - (P.k : ℝ)) / 2) = (2 : ℝ) ^ P'.k := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_intCast]
            congr 1; ring
          have hw_int : (2 : ℝ) ^ P'.k * P.weight 4 P'.spatialCenter ≤
              (3 / 2 : ℝ) ^ 4 * ∫ x in P'.spatialInt, P.weight 4 x := by
            have hpt_w : ∀ x ∈ P'.spatialInt,
                P.weight 4 P'.spatialCenter ≤ (3 / 2 : ℝ) ^ 4 * P.weight 4 x := fun x hx => by
              have hdx : |x - P'.spatialCenter| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ P.k := by
                rw [Tile.spatialInt_eq, dyadicInt_def, Set.mem_Ico] at hx
                rw [Tile.spatialCenter_eq, dyadicCenter_def, abs_le]
                have h2le : (2 : ℝ) ^ P'.k ≤ (2 : ℝ) ^ P.k :=
                  zpow_le_zpow_right₀ (by norm_num) hk'.le
                constructor <;> nlinarith [two_zpow_pos P'.k]
              have h2P : 0 < (2 : ℝ) ^ P.k := two_zpow_pos P.k
              have hratio : 1 + |x - P.spatialCenter| / (2 : ℝ) ^ P.k ≤
                  (3 / 2 : ℝ) * (1 + |P'.spatialCenter - P.spatialCenter| / (2 : ℝ) ^ P.k) := by
                have htri : |x - P.spatialCenter| ≤
                    |x - P'.spatialCenter| + |P'.spatialCenter - P.spatialCenter| := by
                  simpa [sub_add_sub_cancel] using
                    abs_add_le (x - P'.spatialCenter) (P'.spatialCenter - P.spatialCenter)
                have hdiv : |x - P.spatialCenter| / (2 : ℝ) ^ P.k ≤
                    1 / 2 + |P'.spatialCenter - P.spatialCenter| / (2 : ℝ) ^ P.k := by
                  rw [← div_le_iff₀ h2P] at hdx
                  have := div_le_div_of_nonneg_right htri h2P.le
                  rw [add_div] at this
                  linarith
                have hnn : 0 ≤ |P'.spatialCenter - P.spatialCenter| / (2 : ℝ) ^ P.k := by positivity
                linarith
              rw [Tile.weight_eq, Tile.weight_eq, bumpWeight_def, bumpWeight_def,
                Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
                Real.rpow_natCast, Real.rpow_natCast]
              have hpow4 : (1 + |x - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ 4 ≤
                  (3 / 2 : ℝ) ^ 4 *
                    (1 + |P'.spatialCenter - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ 4 := by
                rw [← mul_pow]
                exact pow_le_pow_left₀ (by positivity) hratio 4
              have hinv := inv_anti₀ (by positivity) hpow4
              rw [mul_inv] at hinv
              have hpos32 : (0 : ℝ) < (3 / 2 : ℝ) ^ 4 := by positivity
              calc ((1 + |P'.spatialCenter - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ 4)⁻¹
                  = (3 / 2 : ℝ) ^ 4 * (((3 / 2 : ℝ) ^ 4)⁻¹ *
                      ((1 + |P'.spatialCenter - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ 4)⁻¹) := by
                    field_simp [hpos32.ne']
                _ ≤ (3 / 2 : ℝ) ^ 4 * ((1 + |x - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ 4)⁻¹ :=
                    mul_le_mul_of_nonneg_left hinv hpos32.le
            have hint4 : IntegrableOn (P.weight 4) P'.spatialInt volume := by
              have hbw : Integrable (fun x => P.weight 4 x) volume := by
                simp_rw [Tile.weight_eq]
                exact integrable_bumpWeight (by norm_num) P.k P.spatialCenter
              exact hbw.integrableOn
            have hmeasP' : MeasurableSet P'.spatialInt := by
              rw [Tile.spatialInt_eq]; exact measurableSet_dyadicInt _ _
            have hvolP' : volume.real P'.spatialInt = (2 : ℝ) ^ P'.k := by
              rw [Tile.spatialInt_eq, Measure.real, volume_dyadicInt,
                ENNReal.toReal_ofReal (two_zpow_pos P'.k).le]
            calc (2 : ℝ) ^ P'.k * P.weight 4 P'.spatialCenter
                = ∫ _x in P'.spatialInt, P.weight 4 P'.spatialCenter := by
                  rw [setIntegral_const, smul_eq_mul, hvolP']
              _ ≤ ∫ x in P'.spatialInt, (3 / 2 : ℝ) ^ 4 * P.weight 4 x :=
                  setIntegral_mono_on (integrableOn_const (by
                    rw [Tile.spatialInt_eq, volume_dyadicInt]; exact ENNReal.ofReal_ne_top))
                    (hint4.const_mul _) hmeasP' hpt_w
              _ = (3 / 2 : ℝ) ^ 4 * ∫ x in P'.spatialInt, P.weight 4 x :=
                  integral_const_mul _ _
          calc term P P'
              ≤ (2 * E * (2 : ℝ) ^ ((P.k : ℝ) / 2)) * (2 * E * (2 : ℝ) ^ ((P'.k : ℝ) / 2)) *
                  (K4 * (2 : ℝ) ^ (((P'.k : ℝ) - (P.k : ℝ)) / 2) *
                    P.weight 4 P'.spatialCenter) := by
                have hc1' : ‖c P‖ ≤ 2 * E * (2 : ℝ) ^ ((P.k : ℝ) / 2) := hc1
                have hc2' : ‖c P'‖ ≤ 2 * E * (2 : ℝ) ^ ((P'.k : ℝ) / 2) := hc2
                have hw0 : 0 ≤ P.weight 4 P'.spatialCenter := by
                  rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le
                have hgram' : ‖∫ x, wavePacket P x * star (wavePacket P' x)‖ ≤
                    K4 * (2 : ℝ) ^ (((P'.k : ℝ) - (P.k : ℝ)) / 2) *
                      P.weight 4 P'.spatialCenter := hgram
                dsimp only [term]
                gcongr
            _ = (4 * K4 * E ^ 2) * ((2 : ℝ) ^ P'.k * P.weight 4 P'.spatialCenter) := by
                rw [← hpow_comb]; ring
            _ ≤ (4 * K4 * E ^ 2) * ((3 / 2 : ℝ) ^ 4 * ∫ x in P'.spatialInt, P.weight 4 x) :=
                mul_le_mul_of_nonneg_left hw_int (by positivity)
            _ = (4 * K4 * (3 / 2 : ℝ) ^ 4 * E ^ 2) * ∫ x in P'.spatialInt, P.weight 4 x := by ring
        have hint4 : Integrable (fun x => P.weight 4 x) volume := by
          simp_rw [Tile.weight_eq]; exact integrable_bumpWeight (by norm_num) P.k P.spatialCenter
        have hsum_int : ∑ P' ∈ Slow, ∫ x in P'.spatialInt, P.weight 4 x ≤
            ∫ x in (dyadicInt t.kTop t.nTop)ᶜ, P.weight 4 x := by
          rw [← integral_biUnion_finset Slow (fun P' _ => by
            rw [Tile.spatialInt_eq]; exact measurableSet_dyadicInt _ _) hSlow_disj
            (fun P' _ => hint4.integrableOn)]
          refine setIntegral_mono_set hint4.integrableOn
            (.of_forall fun x => by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le) ?_
          exact Filter.Eventually.of_forall fun _ hx => Set.iUnion₂_subset hSlow_compl hx
        calc ∑ P' ∈ Slow, term P P'
            ≤ ∑ P' ∈ Slow, (4 * K4 * (3 / 2 : ℝ) ^ 4 * E ^ 2) *
                ∫ x in P'.spatialInt, P.weight 4 x := Finset.sum_le_sum hP'_le
          _ = (4 * K4 * (3 / 2 : ℝ) ^ 4 * E ^ 2) *
                ∑ P' ∈ Slow, ∫ x in P'.spatialInt, P.weight 4 x := (Finset.mul_sum _ _ _).symm
          _ ≤ (4 * K4 * (3 / 2 : ℝ) ^ 4 * E ^ 2) *
                ∫ x in (dyadicInt t.kTop t.nTop)ᶜ, P.weight 4 x :=
              mul_le_mul_of_nonneg_left hsum_int (by positivity)
      calc ∑ P ∈ t.tiles, ∑ P' ∈ U.filter (fun Q => Q.k < P.k), term P P'
          ≤ ∑ P ∈ t.tiles, (4 * K4 * (3 / 2 : ℝ) ^ 4 * E ^ 2) *
              ∫ x in (dyadicInt t.kTop t.nTop)ᶜ, P.weight 4 x := Finset.sum_le_sum hP_le
        _ = (4 * K4 * (3 / 2 : ℝ) ^ 4 * E ^ 2) *
              ∑ P ∈ t.tiles, ∫ x in (dyadicInt t.kTop t.nTop)ᶜ, P.weight 4 x :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (4 * K4 * (3 / 2 : ℝ) ^ 4 * E ^ 2) * (16 * (2 : ℝ) ^ t.kTop) :=
            mul_le_mul_of_nonneg_left (sum_twoTree_integral_weight4_compl_le (h2 t ht))
              (by positivity)
        _ = (648 * phiDecayConst 4 * phiDecayConst 6) * (E ^ 2 * (2 : ℝ) ^ t.kTop) := by
            simp only [K4]; ring
        _ ≤ (648 * phiDecayConst 4 * phiDecayConst 6) * ∑ P ∈ t.tiles, ‖c P‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hlow t ht)
              (by positivity [phiDecayConst_pos 4, phiDecayConst_pos 6])
    have hlist_le : ∀ (ts : List SelectedTree) (a b : SelectedTree → ℝ),
        (∀ t ∈ ts, a t ≤ b t) → (ts.map a).sum ≤ (ts.map b).sum := by
      intro ts a b hab
      induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hab t List.mem_cons_self)
          (ih fun t' ht' => hab t' (List.mem_cons_of_mem t ht'))
    have hmul_sum : ∀ (ts : List SelectedTree) (κ : ℝ) (b : SelectedTree → ℝ),
        (ts.map (fun t => κ * b t)).sum = κ * (ts.map b).sum := by
      intro ts κ b
      induction ts with
      | nil => simp
      | cons t rest ih => simp [ih, mul_add]
    refine (hlist_le twoTrees _ _ htree_le).trans_eq ?_
    exact hmul_sum twoTrees (648 * phiDecayConst 4 * phiDecayConst 6)
      (fun t => ∑ P ∈ t.tiles, ‖c P‖ ^ 2)
  rw [energySelectConst]
  linarith

/-- **Energy Tree Selection Lemma**: given `f ∈ L^2(ℝ)`, `E > 0`, and a finite tile collection `P`
with `HasEnergyBound P f (2 * E)`, decomposes `P` into a remainder `P_rem` satisfying
`HasEnergyBound P_rem f E` and a pairwise-disjoint list of trees whose top lengths sum to at most
`energySelectConst * (E ^ 2)⁻¹ * ∫ x, ‖f x‖ ^ 2`. -/
theorem exists_energy_decomposition {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (P : Finset Tile) {E : ℝ} (hE : 0 < E) (hE2 : HasEnergyBound P f (2 * E)) :
    ∃ (P_rem : Finset Tile) (trees : List SelectedTree),
      IsDisjointTreeDecomp P P_rem trees ∧
      HasEnergyBound P_rem f E ∧
      (trees.map (fun t => (2 : ℝ) ^ t.kTop)).sum ≤
        energySelectConst * (E ^ 2)⁻¹ * ∫ x, ‖f x‖ ^ 2 := by
  classical
  obtain ⟨kMaxNat, hkMax⟩ := exists_nat_gt ((∑ Q ∈ P, ‖tileCoeff f Q‖ ^ 2) / E ^ 2)
  let kMax : ℤ := kMaxNat
  have hkMax_bound : ∀ (T : Finset Tile) (k : ℤ), T ⊆ P →
      E ^ 2 * (2 : ℝ) ^ k < ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2 → k ≤ kMax := by
    intro T k hTP hgt
    have hsum_le : ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2 ≤ ∑ Q ∈ P, ‖tileCoeff f Q‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hTP fun _ _ _ => sq_nonneg _
    have hlt : (2 : ℝ) ^ k < (∑ Q ∈ P, ‖tileCoeff f Q‖ ^ 2) / E ^ 2 :=
      (lt_div_iff₀' (sq_pos_of_pos hE)).mpr (hgt.trans_le hsum_le)
    have hlt2 : (2 : ℝ) ^ k < (2 : ℝ) ^ kMax := by
      have h1 : (kMaxNat : ℝ) < (2 : ℝ) ^ kMaxNat := by exact_mod_cast Nat.lt_two_pow_self
      simpa [kMax] using hlt.trans (hkMax.trans h1)
    by_contra hnot
    push Not at hnot
    exact not_lt_of_ge (zpow_le_zpow_right₀ (by norm_num) hnot.le) hlt2
  let C := energyCandidates P kMax
  let twoSlice : Finset Tile → (ℤ × ℤ × ℝ) → Finset Tile := fun S top =>
    S.filter (fun Q => Q.spatialInt ⊆ dyadicInt top.1 top.2.1 ∧ top.2.2 ∈ Q.freqRight)
  let fullSlice : Finset Tile → (ℤ × ℤ × ℝ) → Finset Tile := fun S top =>
    S.filter (fun Q => Q.spatialInt ⊆ dyadicInt top.1 top.2.1 ∧ top.2.2 ∈ Q.freqInt)
  have hloop : ∀ (n : ℕ) (S : Finset Tile), S ⊆ P → S.card ≤ n →
      ∃ (P_rem : Finset Tile) (trees twoTrees : List SelectedTree),
        IsDisjointTreeDecomp S P_rem trees ∧
        HasEnergyBound P_rem f E ∧
        (∃ hlen : trees.length = twoTrees.length,
          ∀ i : ℕ, (hi : i < trees.length) →
            (trees[i]'hi).kTop = (twoTrees[i]'(hlen ▸ hi)).kTop) ∧
        (∀ t ∈ twoTrees, t.tiles ⊆ S ∧ IsTwoTree t.tiles t.kTop t.nTop t.ξTop ∧
          E ^ 2 * (2 : ℝ) ^ t.kTop < ∑ Q ∈ t.tiles, ‖tileCoeff f Q‖ ^ 2 ∧
          (t.kTop, t.nTop, t.ξTop) ∈ C) ∧
        twoTrees.Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles) ∧
        twoTrees.Pairwise (fun t₁ t₂ =>
          t₁.ξTop ≤ t₂.ξTop ∧
          ∀ Q ∈ t₂.tiles, ¬ (Q.spatialInt ⊆ dyadicInt t₁.kTop t₁.nTop ∧ t₁.ξTop ∈ Q.freqInt)) := by
    intro n
    induction n with
    | zero =>
      intro S _ hcard
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hS0
      refine ⟨∅, [], [], ⟨by simp, by simp, List.Pairwise.nil, by simp⟩,
        ⟨hE.le, fun T' k n ξ hT' _ => by
          have hT0 : T' = ∅ := Finset.subset_empty.mp hT'
          subst hT0; simp only [Finset.sum_empty]; positivity⟩,
        ⟨rfl, by simp⟩, by simp, List.Pairwise.nil, List.Pairwise.nil⟩
    | succ n ih =>
      intro S hSP hcard
      let cand := C.filter (fun top =>
        E ^ 2 * (2 : ℝ) ^ top.1 < ∑ Q ∈ twoSlice S top, ‖tileCoeff f Q‖ ^ 2)
      by_cases hne : cand.Nonempty
      · obtain ⟨top, htop_cand, htop_min⟩ := Finset.exists_min_image cand (fun x => x.2.2) hne
        have htop_C : top ∈ C := (Finset.mem_filter.mp htop_cand).1
        have htop_gt : E ^ 2 * (2 : ℝ) ^ top.1 < ∑ Q ∈ twoSlice S top, ‖tileCoeff f Q‖ ^ 2 :=
          (Finset.mem_filter.mp htop_cand).2
        let T₂ := twoSlice S top
        let Tf := fullSlice S top
        have hT₂_sub_Tf : T₂ ⊆ Tf := fun Q hQ => by
          simp only [T₂, Tf, twoSlice, fullSlice, Finset.mem_filter] at hQ ⊢
          exact ⟨hQ.1, hQ.2.1, Q.freqRight_subset_freqInt hQ.2.2⟩
        have hTf_ne : Tf.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hT₂_e : T₂ = ∅ := Finset.subset_empty.mp (hempty ▸ hT₂_sub_Tf)
          change E ^ 2 * (2 : ℝ) ^ top.1 < ∑ Q ∈ T₂, ‖tileCoeff f Q‖ ^ 2 at htop_gt
          rw [hT₂_e, Finset.sum_empty] at htop_gt
          exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ E ^ 2 * (2 : ℝ) ^ top.1) htop_gt
        let S' := S \ Tf
        have hS'_sub : S' ⊆ S := Finset.sdiff_subset
        have hS'_card : S'.card ≤ n := by
          have h1 : S'.card + Tf.card = S.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          have h2 : 0 < Tf.card := Finset.card_pos.mpr hTf_ne
          omega
        obtain ⟨P_rem, trees, twoTrees, hdec', hE', ⟨hlen', hkEq'⟩, h2', hdisj2', hord2'⟩ :=
          ih S' (hS'_sub.trans hSP) hS'_card
        let tF : SelectedTree := ⟨Tf, top.1, top.2.1, top.2.2⟩
        let t2 : SelectedTree := ⟨T₂, top.1, top.2.1, top.2.2⟩
        have htF_tree : IsTree Tf top.1 top.2.1 top.2.2 := fun Q hQ =>
          (Finset.mem_filter.mp hQ).2
        have ht2_tree : IsTwoTree T₂ top.1 top.2.1 top.2.2 :=
          ⟨fun Q hQ => htF_tree Q (hT₂_sub_Tf hQ), fun Q hQ => (Finset.mem_filter.mp hQ).2.2⟩
        have hTf_disj_S' : Disjoint Tf S' := Finset.disjoint_sdiff
        have hdec : IsDisjointTreeDecomp S P_rem (tF :: trees) := by
          have hPrem_sub : P_rem ⊆ S' := by rw [hdec'.2.1]; exact Finset.subset_union_left
          have hU_sub : unionTiles trees ⊆ S' := by rw [hdec'.2.1]; exact Finset.subset_union_right
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [unionTiles_cons, Finset.disjoint_union_right]
            exact ⟨(hTf_disj_S'.mono_right hPrem_sub).symm, hdec'.1⟩
          · rw [unionTiles_cons]
            have hSU : S = Tf ∪ S' := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
            rw [hdec'.2.1] at hSU
            rw [hSU, Finset.union_left_comm]
          · refine List.pairwise_cons.mpr ⟨fun t ht => ?_, hdec'.2.2.1⟩
            exact hTf_disj_S'.mono_right ((subset_unionTiles_of_mem ht).trans hU_sub)
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact htF_tree
            · exact hdec'.2.2.2 t ht'
        refine ⟨P_rem, tF :: trees, t2 :: twoTrees, hdec, hE', ⟨by simp [hlen'], ?_⟩, ?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => rfl
          | succ j => exact hkEq' j (by simpa using hi)
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨Finset.filter_subset _ _, ht2_tree, htop_gt, htop_C⟩
          · rcases h2' t ht' with ⟨hsub, htree, hgt, hC⟩
            exact ⟨hsub.trans hS'_sub, htree, hgt, hC⟩
        · refine List.pairwise_cons.mpr ⟨fun t ht => ?_, hdisj2'⟩
          exact (hTf_disj_S'.mono_left hT₂_sub_Tf).mono_right (h2' t ht).1
        · refine List.pairwise_cons.mpr ⟨fun t ht => ?_, hord2'⟩
          rcases h2' t ht with ⟨ht_S', ht_two, ht_gt, ht_C⟩
          have hξ_le : top.2.2 ≤ t.ξTop := by
            have hsub_two : t.tiles ⊆ twoSlice S (t.kTop, t.nTop, t.ξTop) := fun Q hQ =>
              Finset.mem_filter.mpr ⟨hS'_sub (ht_S' hQ), (ht_two.1 Q hQ).1, ht_two.2 Q hQ⟩
            have hsum_ge : ∑ Q ∈ t.tiles, ‖tileCoeff f Q‖ ^ 2 ≤
                ∑ Q ∈ twoSlice S (t.kTop, t.nTop, t.ξTop), ‖tileCoeff f Q‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_two fun _ _ _ => sq_nonneg _
            have ht_cand : (t.kTop, t.nTop, t.ξTop) ∈ cand :=
              Finset.mem_filter.mpr ⟨ht_C, ht_gt.trans_le hsum_ge⟩
            exact htop_min _ ht_cand
          refine ⟨hξ_le, fun Q hQt hbad => ?_⟩
          have hQS' : Q ∈ S' := ht_S' hQt
          have hQTf : Q ∈ Tf := Finset.mem_filter.mpr ⟨hS'_sub hQS', hbad⟩
          exact (Finset.mem_sdiff.mp hQS').2 hQTf
      · refine ⟨S, [], [], ⟨by simp, by simp, List.Pairwise.nil, by simp⟩,
          ⟨hE.le, ?_⟩, ⟨rfl, by simp⟩, by simp, List.Pairwise.nil, List.Pairwise.nil⟩
        intro T' k n ξ hT'S hT'two
        by_contra hgt
        push Not at hgt
        have hT'_ne : T'.Nonempty := by
          by_contra he
          rw [Finset.not_nonempty_iff_eq_empty] at he
          rw [he, Finset.sum_empty] at hgt
          exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ E ^ 2 * (2 : ℝ) ^ k) hgt
        obtain ⟨Qhi, hQhiT', hQhi_max⟩ := Finset.exists_max_image T' (fun Q => Q.k) hT'_ne
        let ξ' := dyadicCenter (-Qhi.k - 1) (2 * Qhi.m + 1)
        have hξ'_mem : ∀ Q ∈ T', ξ' ∈ Q.freqRight := fun Q hQ => by
          have hkQ : Q.k ≤ Qhi.k := hQhi_max Q hQ
          have hsub : Qhi.freqRight ⊆ Q.freqRight := by
            rw [Tile.freqRight_eq, Tile.freqRight_eq]
            exact dyadicInt_subset_of_inter (by omega : -Qhi.k - 1 ≤ -Q.k - 1)
              ⟨ξ, by simpa [Tile.freqRight_eq] using hT'two.2 Qhi hQhiT',
                  by simpa [Tile.freqRight_eq] using hT'two.2 Q hQ⟩
          exact hsub (by rw [Tile.freqRight_eq]; exact dyadicCenter_mem_dyadicInt _ _)
        have htop_mem : (k, n, ξ') ∈ C := by
          have hkQhi : Qhi.k ≤ k := tree_scale_le hT'two.1 hQhiT'
          have hkMax' : k ≤ kMax := hkMax_bound T' k (hT'S.trans hSP) hgt
          have hn_eq : n = dyadicAncestorIdx Qhi.k k Qhi.n := by
            have h1 : Qhi.spatialCenter ∈ dyadicInt k n :=
              (hT'two.1 Qhi hQhiT').1 (by
                rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
                exact dyadicCenter_mem_dyadicInt _ _)
            have h2 : Qhi.spatialCenter ∈ dyadicInt k (dyadicAncestorIdx Qhi.k k Qhi.n) := by
              rw [Tile.spatialCenter_eq]
              exact dyadicInt_subset_ancestor hkQhi (dyadicCenter_mem_dyadicInt _ _)
            exact (existsUnique_mem_dyadicInt k Qhi.spatialCenter).unique h1 h2
          simp only [C, energyCandidates, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
          refine ⟨(k, n), ⟨Qhi, hSP (hT'S hQhiT'), k, ⟨hkQhi, hkMax'⟩, by rw [hn_eq]⟩,
            ξ', ⟨Qhi, hSP (hT'S hQhiT'), rfl⟩, rfl⟩
        have hsub : T' ⊆ twoSlice S (k, n, ξ') := fun Q hQ =>
          Finset.mem_filter.mpr ⟨hT'S hQ, (hT'two.1 Q hQ).1, hξ'_mem Q hQ⟩
        have hcand_mem : (k, n, ξ') ∈ cand :=
          Finset.mem_filter.mpr ⟨htop_mem, hgt.trans_le
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)⟩
        exact hne ⟨(k, n, ξ'), hcand_mem⟩
  obtain ⟨P_rem, trees, twoTrees, hdec, hE_rem, ⟨hlen, hkEq⟩, h2_all, hdisj2, hord2⟩ :=
    hloop P.card P Subset.rfl le_rfl
  refine ⟨P_rem, trees, hdec, hE_rem, ?_⟩
  let U := unionTiles twoTrees
  have hU_sub : U ⊆ P := fun Q hQ => by
    rcases mem_unionTiles_iff.mp hQ with ⟨t, ht, hQt⟩
    exact (h2_all t ht).1 hQt
  have hcoeff : ∀ Q ∈ U, ‖tileCoeff f Q‖ ≤ 2 * E * (2 : ℝ) ^ ((Q.k : ℝ) / 2) := fun Q hQ =>
    norm_tileCoeff_le_of_energy hE2 (hU_sub hQ)
  have hgram := integral_norm_sq_sum_strongly_disjoint_le hE
    (fun t ht => (h2_all t ht).2.1) hdisj2 hord2 hcoeff (fun t ht => (h2_all t ht).2.2.1.le)
  let F : ℝ → ℂ := fun x => ∑ Q ∈ U, tileCoeff f Q * wavePacket Q x
  have hF_memLp : MemLp F 2 volume := by
    have haux : ∀ S : Finset Tile,
        MemLp (fun x => ∑ Q ∈ S, tileCoeff f Q * wavePacket Q x) 2 volume := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert Q S hQS ih =>
        have heq : (fun x => ∑ P ∈ insert Q S, tileCoeff f P * wavePacket P x) =
            (fun x => tileCoeff f Q * wavePacket Q x) +
            (fun x => ∑ P ∈ S, tileCoeff f P * wavePacket P x) := by
          ext x; simp [Finset.sum_insert hQS]
        rw [heq]
        exact ((memLp_two_wavePacket Q).const_mul (tileCoeff f Q)).add ih
    exact haux U
  have hsum_eq_inner : ∑ Q ∈ U, ‖tileCoeff f Q‖ ^ 2 = (∫ x, f x * star (F x)).re := by
    have hpt : ∀ x, f x * star (F x) =
        ∑ Q ∈ U, star (tileCoeff f Q) * (f x * star (wavePacket Q x)) := fun x => by
      simp only [F, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => by rw [star_mul']; ring
    have hint_Q : ∀ Q ∈ U, Integrable (fun x => f x * star (wavePacket Q x)) volume := fun Q _ => by
      have h1 : MemLp (fun x => star (wavePacket Q x)) 2 volume :=
        (memLp_two_wavePacket Q).star
      exact hf.integrable_mul h1
    have hint_sum : Integrable (fun x => f x * star (F x)) volume := by
      simp_rw [hpt]
      exact MeasureTheory.integrable_finsetSum U fun Q hQ => (hint_Q Q hQ).const_mul _
    have hre_int := integral_re hint_sum
    simp only [RCLike.re_eq_complex_re] at hre_int
    rw [← hre_int]
    simp_rw [hpt, Complex.re_sum]
    have hint_re : ∀ Q ∈ U, Integrable
        (fun x => (star (tileCoeff f Q) * (f x * star (wavePacket Q x))).re) volume :=
      fun Q hQ => by
        simpa [RCLike.re_eq_complex_re] using
          ((hint_Q Q hQ).const_mul (star (tileCoeff f Q))).re
    rw [MeasureTheory.integral_finsetSum U hint_re]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hreQ := integral_re ((hint_Q Q hQ).const_mul (star (tileCoeff f Q)))
    simp only [RCLike.re_eq_complex_re] at hreQ
    rw [hreQ, integral_const_mul, ← tileCoeff_def, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hCS : ∑ Q ∈ U, ‖tileCoeff f Q‖ ^ 2 ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (∫ x, ‖F x‖ ^ 2) := by
    have h1 : ∑ Q ∈ U, ‖tileCoeff f Q‖ ^ 2 ≤ ∫ x, ‖f x‖ * ‖F x‖ := by
      rw [hsum_eq_inner]
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp
    refine h1.trans ?_
    have h2' := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      Real.HolderConjugate.two_two
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
      (by simpa using hf.norm) (by simpa using hF_memLp.norm)
    simpa [Real.rpow_two, Real.sqrt_eq_rpow] using h2'
  have hsum_U_le : ∑ Q ∈ U, ‖tileCoeff f Q‖ ^ 2 ≤ energySelectConst * ∫ x, ‖f x‖ ^ 2 := by
    set Sval := ∑ Q ∈ U, ‖tileCoeff f Q‖ ^ 2
    have hS0 : 0 ≤ Sval := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hf0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hsq : Sval ^ 2 ≤ (energySelectConst * ∫ x, ‖f x‖ ^ 2) * Sval := by
      have hsqrt_F : Real.sqrt (∫ x, ‖F x‖ ^ 2) ≤ Real.sqrt (energySelectConst * Sval) :=
        Real.sqrt_le_sqrt hgram
      have hle : Sval ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (energySelectConst * Sval) :=
        hCS.trans (mul_le_mul_of_nonneg_left hsqrt_F (Real.sqrt_nonneg _))
      have hsq1 : Sval ^ 2 ≤
          (Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (energySelectConst * Sval)) ^ 2 :=
        pow_le_pow_left₀ hS0 hle 2
      rw [mul_pow, Real.sq_sqrt hf0, Real.sq_sqrt (by positivity [energySelectConst_pos])] at hsq1
      linarith
    by_cases hSpos : 0 < Sval
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hSpos
    · have hSzero : Sval = 0 := le_antisymm (not_lt.mp hSpos) hS0
      rw [hSzero]; positivity [energySelectConst_pos]
  have hsum_top_eq : (trees.map (fun t => (2 : ℝ) ^ t.kTop)).sum =
      (twoTrees.map (fun t => (2 : ℝ) ^ t.kTop)).sum := by
    have hmap : trees.map (fun t => (2 : ℝ) ^ t.kTop) = twoTrees.map (fun t => (2 : ℝ) ^ t.kTop) :=
      List.ext_get (by simp [hlen]) fun i hi1 hi2 => by
        simp only [List.get_eq_getElem, List.getElem_map]
        rw [hkEq i (by simpa using hi1)]
    rw [hmap]
  have hsum_two : E ^ 2 * (twoTrees.map (fun t => (2 : ℝ) ^ t.kTop)).sum ≤
      ∑ Q ∈ U, ‖tileCoeff f Q‖ ^ 2 := by
    have hgen : ∀ ts : List SelectedTree,
        ts.Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles) →
        (∀ t ∈ ts, E ^ 2 * (2 : ℝ) ^ t.kTop ≤ ∑ Q ∈ t.tiles, ‖tileCoeff f Q‖ ^ 2) →
        E ^ 2 * (ts.map (fun t => (2 : ℝ) ^ t.kTop)).sum ≤
          ∑ Q ∈ unionTiles ts, ‖tileCoeff f Q‖ ^ 2 := by
      intro ts hpw hlow'
      induction ts with
      | nil => simp
      | cons t rest ih =>
        rw [List.pairwise_cons] at hpw
        have hd : Disjoint t.tiles (unionTiles rest) := by
          rw [Finset.disjoint_left]
          intro Q h1 h2
          rcases mem_unionTiles_iff.mp h2 with ⟨t', ht', h2'⟩
          exact Finset.disjoint_left.mp (hpw.1 t' ht') h1 h2'
        rw [List.map_cons, List.sum_cons, mul_add, unionTiles_cons, Finset.sum_union hd]
        exact add_le_add (hlow' t List.mem_cons_self)
          (ih hpw.2 fun t' ht' => hlow' t' (List.mem_cons_of_mem t ht'))
    exact hgen twoTrees hdisj2 fun t ht => (h2_all t ht).2.2.1.le
  rw [hsum_top_eq]
  have hle : E ^ 2 * (twoTrees.map (fun t => (2 : ℝ) ^ t.kTop)).sum ≤
      energySelectConst * ∫ x, ‖f x‖ ^ 2 := hsum_two.trans hsum_U_le
  calc (twoTrees.map (fun t => (2 : ℝ) ^ t.kTop)).sum
      ≤ (energySelectConst * ∫ x, ‖f x‖ ^ 2) / E ^ 2 :=
        (le_div_iff₀' (sq_pos_of_pos hE)).mpr hle
    _ = energySelectConst * (E ^ 2)⁻¹ * ∫ x, ‖f x‖ ^ 2 := by ring

end CarlesonHunt

end
