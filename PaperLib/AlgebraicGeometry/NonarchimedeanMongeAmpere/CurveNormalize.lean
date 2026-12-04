module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefBase
public import PaperLib.AlgebraicGeometry.WeilDivisor.FinitePushforward

import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.RingTheory.UniversallyJapanese
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection

/-!
# Normalization Reduction and Finite Berkovich Compactness for Curves

Provides:
1. `IsFinite.compactSpace_berkovich`: if `φ : Y ⟶ X` is a finite `K`-morphism and
   `X.BerkovichAnalytification K` is compact, then `Y.BerkovichAnalytification K` is compact.
2. Normalization of an integral proper `1`-dimensional variety `X` over `K` to a regular proper
   integral curve `X̃` and descent of vertical nefness from dominating models of `X̃` to `X`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite Filter
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open scoped Topology

namespace AlgebraicGeometry

section FiniteBerkovichCompactness

variable {K : Type u} [NormedField K]

private lemma evalNorm_le_one_add_sum_of_isIntegral_aux
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (s : MulRingSeminorm B)
    (b : B) {P : Polynomial A} (hP : P.Monic) (hPb : Polynomial.aeval b P = 0) :
    s b ≤ 1 + ∑ j ∈ Finset.range P.natDegree, s (algebraMap A B (P.coeff j)) := by
  by_cases hb1 : s b ≤ 1
  · exact hb1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ apply_nonneg s _))
  · have hgt : 1 < s b := lt_of_not_ge hb1
    rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
    · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP hd0
      have hb0 : (1 : B) = 0 := by simpa [hP1] using hPb
      exfalso
      have hs1 := s.map_one'
      simp [hb0] at hs1
    · have hpow : b ^ P.natDegree =
          -∑ j ∈ Finset.range P.natDegree, algebraMap A B (P.coeff j) * b ^ j := by
        have ha : Polynomial.aeval b P =
            (∑ j ∈ Finset.range P.natDegree, algebraMap A B (P.coeff j) * b ^ j) +
              algebraMap A B (P.coeff P.natDegree) * b ^ P.natDegree := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ]
        rw [hPb, hP.coeff_natDegree, map_one, one_mul] at ha
        exact eq_neg_of_add_eq_zero_right ha.symm
      have hsb_pow : s b ^ P.natDegree ≤
          (∑ j ∈ Finset.range P.natDegree, s (algebraMap A B (P.coeff j))) *
            s b ^ (P.natDegree - 1) := by
        calc
          s b ^ P.natDegree = s (b ^ P.natDegree) := (map_pow s b P.natDegree).symm
          _ = s (-∑ j ∈ Finset.range P.natDegree, algebraMap A B (P.coeff j) * b ^ j) := by
            rw [hpow]
          _ = s (∑ j ∈ Finset.range P.natDegree, algebraMap A B (P.coeff j) * b ^ j) :=
            map_neg_eq_map s _
          _ ≤ ∑ j ∈ Finset.range P.natDegree, s (algebraMap A B (P.coeff j) * b ^ j) :=
            Finset.le_sum_of_subadditive s (map_zero s).le (map_add_le_add s) _ _
          _ = ∑ j ∈ Finset.range P.natDegree, s (algebraMap A B (P.coeff j)) * s b ^ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, map_pow]
          _ ≤ ∑ j ∈ Finset.range P.natDegree,
              s (algebraMap A B (P.coeff j)) * s b ^ (P.natDegree - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ P.natDegree - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgt.le hj_le) (apply_nonneg s _)
          _ = (∑ j ∈ Finset.range P.natDegree, s (algebraMap A B (P.coeff j))) *
              s b ^ (P.natDegree - 1) := (Finset.sum_mul _ _ _).symm
      have hpos_pow : 0 < s b ^ (P.natDegree - 1) := pow_pos (zero_lt_one.trans hgt) _
      have hpow_eq : s b ^ P.natDegree = s b * s b ^ (P.natDegree - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hdpos, pow_add, pow_one, mul_comm]
      rw [hpow_eq] at hsb_pow
      have hle : s b ≤ ∑ j ∈ Finset.range P.natDegree, s (algebraMap A B (P.coeff j)) :=
        le_of_mul_le_mul_right hsb_pow hpos_pow
      exact hle.trans (le_add_of_nonneg_left zero_le_one)

private lemma mulRingSeminorm_eq_of_sub_zero {B : Type u} [CommRing B] (L : MulRingSeminorm B)
    (hL : L.IsUltrametric) {x y : B} (hxy : L (x - y) = 0) : L x = L y := by
  have h1 : L x ≤ max (L (x - y)) (L y) := by
    simpa only [sub_add_cancel] using hL (x - y) y
  have h2 : L y ≤ max (L (y - x)) (L x) := by
    simpa only [sub_add_cancel] using hL (y - x) x
  have hyx : L (y - x) = 0 := by rw [← neg_sub x y, map_neg_eq_map, hxy]
  rw [hxy, max_eq_right (apply_nonneg L y)] at h1
  rw [hyx, max_eq_right (apply_nonneg L x)] at h2
  exact le_antisymm h1 h2

private noncomputable def evalNormSeminormAt {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (V : Y.Opens) (q : Y.BerkovichAnalytification K) (hq : q.point ∈ V) :
    MulRingSeminorm Γ(Y, V) where
  toFun b := Y.evalNorm K V b q
  map_zero' := Y.evalNorm_zero V q
  add_le' x y := (Y.evalNorm_add_le_max V x y q).trans (max_le_add_of_nonneg
    (Y.evalNorm_nonneg V x q) (Y.evalNorm_nonneg V y q))
  neg' x := by simp only [Y.evalNorm_of_mem _ hq, map_neg, map_neg_eq_map]
  map_one' := Y.evalNorm_one hq
  map_mul' x y := Y.evalNorm_mul V x y q

private lemma ultrafilter_lim_exists_of_eventually_bdd {α : Type*} (u : Ultrafilter α)
    (f : α → ℝ) {B : ℝ} (hf : ∀ᶠ x in u, f x ∈ Set.Icc (0 : ℝ) B) :
    ∃ r : ℝ, Tendsto f u (𝓝 r) := by
  have hB : IsCompact (Set.Icc (0 : ℝ) B) := isCompact_Icc
  obtain ⟨r, _, hr⟩ :=
    hB.ultrafilter_le_nhds (u.map f) (Filter.le_principal_iff.mpr (mem_map.mpr hf))
  exact ⟨r, hr⟩

private noncomputable def ultrafilterMulRingSeminorm {α : Type*} {B : Type u} [CommRing B]
    (u : Ultrafilter α) (mem : Set α) (hmem : mem ∈ u)
    (f : α → B → ℝ)
    (hnonneg : ∀ x ∈ mem, ∀ b, 0 ≤ f x b)
    (hzero : ∀ x ∈ mem, f x 0 = 0)
    (hone : ∀ x ∈ mem, f x 1 = 1)
    (hneg : ∀ x ∈ mem, ∀ b, f x (-b) = f x b)
    (hmul : ∀ x ∈ mem, ∀ a b, f x (a * b) = f x a * f x b)
    (hultra : ∀ x ∈ mem, ∀ a b, f x (a + b) ≤ max (f x a) (f x b))
    (hbound : ∀ b : B, ∃ C : ℝ, ∀ᶠ x in u, f x b ≤ C) :
    Σ' L : MulRingSeminorm B, L.IsUltrametric ∧ ∀ b : B, Tendsto (fun x ↦ f x b) u (𝓝 (L b)) := by
  have hex : ∀ b : B, ∃ r : ℝ, Tendsto (fun x ↦ f x b) u (𝓝 r) := fun b ↦ by
    obtain ⟨C, hC⟩ := hbound b
    refine ultrafilter_lim_exists_of_eventually_bdd u (fun x ↦ f x b) (B := C) ?_
    filter_upwards [hmem, hC] with x hx hle
    exact ⟨hnonneg x hx b, hle⟩
  let Lfun : B → ℝ := fun b ↦ Classical.choose (hex b)
  have hL_tend : ∀ b : B, Tendsto (fun x ↦ f x b) u (𝓝 (Lfun b)) :=
    fun b ↦ Classical.choose_spec (hex b)
  have hL_zero : Lfun 0 = 0 := by
    refine tendsto_nhds_unique (hL_tend 0) ?_
    exact tendsto_const_nhds.congr' (by filter_upwards [hmem] with x hx; exact (hzero x hx).symm)
  have hL_one : Lfun 1 = 1 := by
    refine tendsto_nhds_unique (hL_tend 1) ?_
    exact tendsto_const_nhds.congr' (by filter_upwards [hmem] with x hx; exact (hone x hx).symm)
  have hL_neg : ∀ b, Lfun (-b) = Lfun b := fun b ↦
    tendsto_nhds_unique (hL_tend (-b))
      ((hL_tend b).congr' (by filter_upwards [hmem] with x hx; exact (hneg x hx b).symm))
  have hL_mul : ∀ a b, Lfun (a * b) = Lfun a * Lfun b := fun a b ↦
    tendsto_nhds_unique (hL_tend (a * b))
      (((hL_tend a).mul (hL_tend b)).congr' (by
        filter_upwards [hmem] with x hx; exact (hmul x hx a b).symm))
  have hL_ultra : ∀ a b, Lfun (a + b) ≤ max (Lfun a) (Lfun b) := fun a b ↦ by
    refine le_of_tendsto_of_tendsto (hL_tend (a + b)) ((hL_tend a).max (hL_tend b)) ?_
    filter_upwards [hmem] with x hx
    exact hultra x hx a b
  have hL_nonneg : ∀ b, 0 ≤ Lfun b := fun b ↦
    ge_of_tendsto (hL_tend b) (by filter_upwards [hmem] with x hx; exact hnonneg x hx b)
  let L : MulRingSeminorm B :=
    { toFun := Lfun
      map_zero' := hL_zero
      add_le' := fun a b ↦ (hL_ultra a b).trans
        (max_le_add_of_nonneg (hL_nonneg a) (hL_nonneg b))
      neg' := hL_neg
      map_one' := hL_one
      map_mul' := hL_mul }
  exact ⟨L, hL_ultra, hL_tend⟩

private noncomputable def residueFieldSeminormOfZeroKernel {B : Type u} [CommRing B]
    (L : MulRingSeminorm B) (hL : L.IsUltrametric)
    (P : Ideal B) [P.IsPrime] (hP : ∀ b : B, b ∈ P ↔ L b = 0) :
    Σ' s : MulRingSeminorm P.ResidueField,
      s.IsUltrametric ∧ ∀ b : B, s (algebraMap B P.ResidueField b) = L b := by
  have hpos : ∀ t : P.primeCompl, 0 < L t.1 := fun t ↦
    lt_of_le_of_ne (apply_nonneg L t.1) fun h0 ↦ t.2 ((hP t.1).mpr h0.symm)
  have hloc_wd : ∀ {a₁ : B} {s₁ : P.primeCompl} {a₂ : B} {s₂ : P.primeCompl},
      Localization.r P.primeCompl (a₁, s₁) (a₂, s₂) → L a₁ / L s₁.1 = L a₂ / L s₂.1 := by
    intro a₁ s₁ a₂ s₂ heq
    rw [Localization.r_iff_exists] at heq
    obtain ⟨t, ht⟩ := heq
    have hmul0 : t.1 * (s₂.1 * a₁ - s₁.1 * a₂) = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact ht
    have hL0 : L t.1 * L (s₂.1 * a₁ - s₁.1 * a₂) = 0 := by
      rw [← map_mul, hmul0, map_zero]
    have hdiff0 : L (s₂.1 * a₁ - s₁.1 * a₂) = 0 :=
      (mul_eq_zero.mp hL0).resolve_left (hpos t).ne'
    have heq_mul := mulRingSeminorm_eq_of_sub_zero L hL hdiff0
    rw [map_mul, map_mul] at heq_mul
    rw [div_eq_div_iff (hpos s₁).ne' (hpos s₂).ne']
    linarith
  let Lloc : Localization.AtPrime P → ℝ := fun x ↦
    Localization.liftOn x (fun a s ↦ L a / L s.1) hloc_wd
  have hLloc_mk : ∀ a (s : P.primeCompl), Lloc (Localization.mk a s) = L a / L s.1 :=
    fun a s ↦ Localization.liftOn_mk (fun a s ↦ L a / L s.1) hloc_wd a s
  have hLloc_zero : Lloc 0 = 0 := by
    rw [← Localization.mk_zero 1, hLloc_mk, map_zero, zero_div]
  have hLloc_one : Lloc 1 = 1 := by
    rw [← Localization.mk_one, hLloc_mk, Submonoid.coe_one, map_one, div_one]
  have hLloc_neg : ∀ x, Lloc (-x) = Lloc x := fun x ↦ by
    induction x using Localization.induction_on with | H z =>
    rcases z with ⟨a, s⟩
    rw [Localization.neg_mk, hLloc_mk, hLloc_mk, map_neg_eq_map]
  have hLloc_mul : ∀ x y, Lloc (x * y) = Lloc x * Lloc y := fun x y ↦ by
    induction x using Localization.induction_on with | H zx =>
    induction y using Localization.induction_on with | H zy =>
    rcases zx with ⟨ax, sx⟩; rcases zy with ⟨ay, sy⟩
    rw [Localization.mk_mul, hLloc_mk, hLloc_mk, hLloc_mk, Submonoid.coe_mul, map_mul, map_mul]
    ring
  have hLloc_ultra : ∀ x y, Lloc (x + y) ≤ max (Lloc x) (Lloc y) := fun x y ↦ by
    induction x using Localization.induction_on with | H zx =>
    induction y using Localization.induction_on with | H zy =>
    rcases zx with ⟨ax, sx⟩; rcases zy with ⟨ay, sy⟩
    have hadd : Lloc (Localization.mk ax sx + Localization.mk ay sy) ≤
        max (Lloc (Localization.mk ax sx)) (Lloc (Localization.mk ay sy)) := by
      rw [Localization.add_mk, hLloc_mk, hLloc_mk, hLloc_mk, Submonoid.coe_mul, map_mul]
      have hdenom : 0 < L sx.1 * L sy.1 := mul_pos (hpos sx) (hpos sy)
      rw [div_le_iff₀ hdenom]
      calc L (sx.1 * ay + sy.1 * ax)
          ≤ max (L (sx.1 * ay)) (L (sy.1 * ax)) := hL _ _
        _ = max (L sx.1 * L ay) (L sy.1 * L ax) := by rw [map_mul, map_mul]
        _ ≤ max (L ax / L sx.1) (L ay / L sy.1) * (L sx.1 * L sy.1) := by
            rw [max_mul_of_nonneg _ _ (le_of_lt hdenom)]
            exact max_le
              (le_max_of_le_right (le_of_eq (by field_simp [(hpos sy).ne'])))
              (le_max_of_le_left (le_of_eq (by field_simp [(hpos sx).ne'])))
    exact hadd
  have hLloc_max : ∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P), Lloc x = 0 := by
    intro x hx
    induction x using Localization.induction_on with | H z =>
    rcases z with ⟨a, s⟩
    have haP : a ∈ P := by
      have hnot : ¬ IsUnit (Localization.mk a s) := hx
      rw [Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff _ P a s] at hnot
      simpa using hnot
    rw [hLloc_mk, (hP a).mp haP, zero_div]
  have hLloc_wd_res : ∀ x y : Localization.AtPrime P,
      IsLocalRing.residue (Localization.AtPrime P) x =
        IsLocalRing.residue (Localization.AtPrime P) y → Lloc x = Lloc y := by
    intro x y hxy
    have hsub : x - y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hxy, sub_self]
    have h0 := hLloc_max (x - y) hsub
    have h1 : Lloc x ≤ max (Lloc (x - y)) (Lloc y) := by
      simpa only [sub_add_cancel] using hLloc_ultra (x - y) y
    have h2 : Lloc y ≤ max (Lloc (y - x)) (Lloc x) := by
      simpa only [sub_add_cancel] using hLloc_ultra (y - x) x
    have hyx : Lloc (y - x) = 0 := by rw [← neg_sub x y, hLloc_neg, h0]
    have hnn : ∀ z, 0 ≤ Lloc z := fun z ↦ by
      induction z using Localization.induction_on with | H zz =>
      rcases zz with ⟨az, sz⟩
      rw [hLloc_mk]
      exact div_nonneg (apply_nonneg L az) (hpos sz).le
    rw [h0, max_eq_right (hnn y)] at h1
    rw [hyx, max_eq_right (hnn x)] at h2
    exact le_antisymm h1 h2
  let pick : P.ResidueField → Localization.AtPrime P := fun r ↦
    Classical.choose (IsLocalRing.residue_surjective r)
  have hpick : ∀ r, IsLocalRing.residue (Localization.AtPrime P) (pick r) = r := fun r ↦
    Classical.choose_spec (IsLocalRing.residue_surjective r)
  let sfun : P.ResidueField → ℝ := fun r ↦ Lloc (pick r)
  have hs_eq : ∀ x : Localization.AtPrime P,
      sfun (IsLocalRing.residue (Localization.AtPrime P) x) = Lloc x := fun x ↦
    hLloc_wd_res _ x (hpick _)
  have hsnn : ∀ r, 0 ≤ sfun r := fun r ↦ by
    dsimp only [sfun]
    induction pick r using Localization.induction_on with | H z =>
    rcases z with ⟨a, t⟩
    rw [hLloc_mk]
    exact div_nonneg (apply_nonneg L a) (hpos t).le
  have hs_ultra : ∀ r₁ r₂, sfun (r₁ + r₂) ≤ max (sfun r₁) (sfun r₂) := fun r₁ r₂ ↦ by
    obtain ⟨x₁, rfl⟩ := IsLocalRing.residue_surjective r₁
    obtain ⟨x₂, rfl⟩ := IsLocalRing.residue_surjective r₂
    rw [← map_add, hs_eq, hs_eq, hs_eq]
    exact hLloc_ultra x₁ x₂
  let s : MulRingSeminorm P.ResidueField :=
    { toFun := sfun
      map_zero' := by rw [← map_zero (IsLocalRing.residue _), hs_eq, hLloc_zero]
      add_le' := fun r₁ r₂ ↦ (hs_ultra r₁ r₂).trans
        (max_le_add_of_nonneg (hsnn r₁) (hsnn r₂))
      neg' := fun r ↦ by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
        rw [← map_neg, hs_eq, hs_eq, hLloc_neg]
      map_one' := by rw [← map_one (IsLocalRing.residue _), hs_eq, hLloc_one]
      map_mul' := fun r₁ r₂ ↦ by
        obtain ⟨x₁, rfl⟩ := IsLocalRing.residue_surjective r₁
        obtain ⟨x₂, rfl⟩ := IsLocalRing.residue_surjective r₂
        rw [← map_mul, hs_eq, hs_eq, hs_eq, hLloc_mul] }
  refine ⟨s, hs_ultra, fun b ↦ ?_⟩
  change sfun (algebraMap B P.ResidueField b) = L b
  have halg : algebraMap B P.ResidueField b =
      IsLocalRing.residue (Localization.AtPrime P) (algebraMap B (Localization.AtPrime P) b) := by
    rw [IsScalarTower.algebraMap_apply B (Localization.AtPrime P) P.ResidueField]
    rfl
  rw [halg, hs_eq]
  change Lloc (Localization.mk b 1) = L b
  rw [hLloc_mk, Submonoid.coe_one, map_one, div_one]

end FiniteBerkovichCompactness

/-- If `φ : Y ⟶ X` is a finite `K`-morphism and `X.BerkovichAnalytification K` is compact, then
`Y.BerkovichAnalytification K` is also compact. -/
theorem IsFinite.compactSpace_berkovich {K : Type u} [NormedField K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsFinite φ] :
    CompactSpace (Y.BerkovichAnalytification K) := by
  classical
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun u hu ↦ ?_⟩
  obtain ⟨p, -, hp_lim⟩ := isCompact_univ.ultrafilter_le_nhds (u.map (φ.berkovichMap K)) (by simp)
  obtain ⟨_, ⟨U_op, hU_aff, rfl⟩, hpU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p.point) isOpen_univ
  let U : X.affineOpens := ⟨U_op, hU_aff⟩
  have hV_aff : IsAffineOpen (φ ⁻¹ᵁ U.1) := U.2.preimage φ
  let V : Y.affineOpens := ⟨φ ⁻¹ᵁ U.1, hV_aff⟩
  let A := Γ(X, U.1)
  let B := Γ(Y, V.1)
  have hU_mem : {x : X.BerkovichAnalytification K | x.point ∈ U.1} ∈ u.map (φ.berkovichMap K) :=
    hp_lim ((Scheme.BerkovichAnalytification.isOpen_preimage_point U.1).mem_nhds hpU)
  let mem : Set (Y.BerkovichAnalytification K) :=
    {q : Y.BerkovichAnalytification K | q.point ∈ V.1}
  have hmem : mem ∈ u := hU_mem
  have hInt : (φ.app U.1).hom.IsIntegral :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType φ).mp inferInstance).1.isIntegral_app
      U.1 U.2
  let _ : Algebra A B := (φ.app U.1).hom.toAlgebra
  have hAlgInt : Algebra.IsIntegral A B := Algebra.isIntegral_def.mpr hInt
  have hbound : ∀ b : B, ∃ C : ℝ, ∀ᶠ q in u, Y.evalNorm K V.1 b q ≤ C := fun b ↦ by
    obtain ⟨P, hP_monic, hPb⟩ := hAlgInt.isIntegral b
    let C : ℝ := 2 + ∑ j ∈ Finset.range P.natDegree, X.evalNorm K U.1 (P.coeff j) p
    have hsum_tend : Tendsto (fun q : Y.BerkovichAnalytification K ↦
        ∑ j ∈ Finset.range P.natDegree,
          X.evalNorm K U.1 (P.coeff j) (φ.berkovichMap K q)) u
        (𝓝 (∑ j ∈ Finset.range P.natDegree, X.evalNorm K U.1 (P.coeff j) p)) := by
      induction (Finset.range P.natDegree) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        refine Tendsto.add ?_ ih
        have hcont : ContinuousOn (X.evalNorm K U.1 (P.coeff a))
            {x : X.BerkovichAnalytification K | x.point ∈ U.1} :=
          X.continuousOn_evalNorm U.1 (P.coeff a)
        have hnhds := hcont.continuousAt
          ((Scheme.BerkovichAnalytification.isOpen_preimage_point U.1).mem_nhds hpU)
        exact hnhds.tendsto.comp hp_lim
    refine ⟨C, ?_⟩
    filter_upwards [hmem, hsum_tend (Iio_mem_nhds (by linarith : _ < _ + (1 : ℝ)))] with
      q hqV hsum_lt
    let sq : MulRingSeminorm B := evalNormSeminormAt V.1 q hqV
    have hsq_bd := evalNorm_le_one_add_sum_of_isIntegral_aux sq b hP_monic hPb
    have hcoeff : ∀ j, sq (algebraMap A B (P.coeff j)) =
        X.evalNorm K U.1 (P.coeff j) (φ.berkovichMap K q) := fun j ↦ by
      change Y.evalNorm K V.1 (φ.app U.1 (P.coeff j)) q = _
      exact (Scheme.evalNorm_berkovichMap φ U.1 (P.coeff j) q).symm
    have hle : Y.evalNorm K V.1 b q ≤ 1 + ∑ j ∈ Finset.range P.natDegree,
        X.evalNorm K U.1 (P.coeff j) (φ.berkovichMap K q) := by
      simp only [hcoeff] at hsq_bd
      exact hsq_bd
    change _ < _ at hsum_lt
    linarith
  obtain ⟨L, hL_ultra, hL_tend⟩ := ultrafilterMulRingSeminorm u mem hmem
    (fun q b ↦ Y.evalNorm K V.1 b q)
    (fun q _ b ↦ Y.evalNorm_nonneg V.1 b q)
    (fun q _ ↦ Y.evalNorm_zero V.1 q)
    (fun q hq ↦ Y.evalNorm_one hq)
    (fun q hq b ↦ by
      have hq' : q.point ∈ V.1 := hq
      simp only [Y.evalNorm_of_mem _ hq', map_neg, map_neg_eq_map])
    (fun q _ a b ↦ Y.evalNorm_mul V.1 a b q)
    (fun q _ a b ↦ Y.evalNorm_add_le_max V.1 a b q)
    hbound
  let P : Ideal B :=
    { carrier := {b : B | L b = 0}
      zero_mem' := map_zero L
      add_mem' := fun {a b} ha hb ↦ by
        change L a = 0 at ha
        change L b = 0 at hb
        exact le_antisymm ((hL_ultra a b).trans (by rw [ha, hb, max_self])) (apply_nonneg L _)
      smul_mem' := fun c {x} hx ↦ by
        change L (c * x) = 0
        rw [map_mul, hx, mul_zero] }
  have hP_prime : P.IsPrime := by
    refine ⟨?_, fun {a b} hab ↦ ?_⟩
    · intro htop
      have h1 : (1 : B) ∈ P := htop ▸ Submodule.mem_top
      change L 1 = 0 at h1
      rw [map_one] at h1
      exact one_ne_zero h1
    · change L (a * b) = 0 at hab
      rw [map_mul] at hab
      exact mul_eq_zero.mp hab
  obtain ⟨sP, hsP_ultra, hsP_alg⟩ :=
    @residueFieldSeminormOfZeroKernel _ _ L hL_ultra P hP_prime (fun _ ↦ Iff.rfl)
  let ySpec : Spec (.of B) := ⟨P, hP_prime⟩
  have hySpec_pre : hV_aff.fromSpec ⁻¹ᵁ V.1 = ⊤ :=
    top_unique fun x _ ↦ hV_aff.range_fromSpec.le ⟨x, rfl⟩
  let y : Y := hV_aff.fromSpec ySpec
  have hyV : y ∈ V.1 := hV_aff.range_fromSpec.le ⟨ySpec, rfl⟩
  let e_res : Y.residueField y ≅ ↧ySpec.asIdeal.ResidueField :=
    asIso (hV_aff.fromSpec.residueFieldMap ySpec) ≪≫ Scheme.Spec.residueFieldIso (.of B) ySpec
  let s : MulRingSeminorm (Y.residueField y) := sP.comp e_res.hom.hom
  have hs_ultra : s.IsUltrametric := hsP_ultra.comp e_res.hom.hom
  have hs_eval : ∀ b : B, s (Y.evaluation V.1 y hyV b) = L b := fun b ↦ by
    have hev : e_res.hom (Y.evaluation V.1 y hyV b) =
        algebraMap B ySpec.asIdeal.ResidueField b := by
      have h1 : hV_aff.fromSpec.residueFieldMap ySpec (Y.evaluation V.1 y hyV b) =
          (Spec (.of B)).Γevaluation ySpec ((Scheme.ΓSpecIso (.of B)).inv b) := by
        have hnat := ConcreteCategory.congr_hom
          (Scheme.evaluation_naturality hV_aff.fromSpec ySpec hyV) b
        rw [hV_aff.fromSpec_app_self] at hnat
        have hgerm : (Spec (.of B)).presheaf.map (eqToHom hV_aff.fromSpec_preimage_self).op ≫
            (Spec (.of B)).evaluation (hV_aff.fromSpec ⁻¹ᵁ V.1) ySpec hyV =
            (Spec (.of B)).Γevaluation ySpec := by
          have h_eq : (eqToHom hV_aff.fromSpec_preimage_self).op =
              (homOfLE (le_top : hV_aff.fromSpec ⁻¹ᵁ V.1 ≤ ⊤)).op := rfl
          rw [h_eq]
          simp only [Scheme.evaluation, Scheme.Γevaluation, ← Category.assoc]
          congr 1
          exact TopCat.Presheaf.germ_res (Spec (.of B)).presheaf (homOfLE le_top) ySpec hyV
        exact hnat.trans (ConcreteCategory.congr_hom hgerm ((Scheme.ΓSpecIso (.of B)).inv b))
      dsimp only [e_res]
      change (Scheme.Spec.residueFieldIso (.of B) ySpec).hom
        (hV_aff.fromSpec.residueFieldMap ySpec (Y.evaluation V.1 y hyV b)) = _
      rw [h1]
      have hspec : (Scheme.ΓSpecIso (.of B)).inv ≫ (Spec (.of B)).Γevaluation ySpec ≫
          (Scheme.Spec.residueFieldIso (.of B) ySpec).hom =
          CommRingCat.ofHom (algebraMap B ySpec.asIdeal.ResidueField) := by
        have hg : (Spec (.of B)).Γevaluation ySpec =
            (Spec (.of B)).presheaf.germ ⊤ ySpec trivial ≫ (Spec (.of B)).residue ySpec := rfl
        rw [← Category.assoc, hg, ← Scheme.Spec.algebraMap_residueFieldIso_inv, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      exact ConcreteCategory.congr_hom hspec b
    change sP (e_res.hom (Y.evaluation V.1 y hyV b)) = L b
    rw [hev]
    exact hsP_alg b
  have hs_ext : ∀ c : K, s (Y.residueFieldFromBase K y c) = ‖c‖ := fun c ↦ by
    let b_c : B := Y.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op
      ((Y ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c))
    have hbc_eval : Y.evaluation V.1 y hyV b_c = Y.residueFieldFromBase K y c := by
      rw [Scheme.residueFieldFromBase_eq_Γevaluation]
      dsimp only [b_c, Scheme.evaluation, Scheme.Γevaluation]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      congr 1
      exact TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE le_top) y hyV _
    rw [← hbc_eval, hs_eval b_c]
    refine tendsto_nhds_unique (hL_tend b_c) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with q' hq'
    dsimp only [b_c]
    rw [Y.evalNorm_res le_top _ hq', Y.evalNorm_of_mem _ (Opens.mem_top _)]
    rw [← q'.extends_norm c, Scheme.residueFieldFromBase_eq_Γevaluation]
    rfl
  let q : Y.BerkovichAnalytification K :=
    { point := y
      seminorm := s
      isUltrametric := hs_ultra
      extends_norm := hs_ext }
  have hq_eval : ∀ b : B, Y.evalNorm K V.1 b q = L b := fun b ↦ by
    rw [Y.evalNorm_of_mem b hyV]
    exact hs_eval b
  refine ⟨q, Set.mem_univ q, ?_⟩
  rw [nhds_generateFrom, le_iInf₂_iff]
  rintro S ⟨hqS, hS_sub⟩
  rw [Filter.le_principal_iff]
  have exists_basic_nhd : ∀ (W : Y.Opens), y ∈ W →
      ∃ b : B, y ∈ Y.basicOpen b ∧ Y.basicOpen b ≤ V.1 ⊓ W := fun W hyW ↦ by
    have hySpec_preW : (ySpec : PrimeSpectrum B) ∈ hV_aff.fromSpec ⁻¹' (W : Set Y) := hyW
    obtain ⟨_, ⟨b, rfl⟩, hyb, hb_sub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hySpec_preW
        (hV_aff.fromSpec.continuous.isOpen_preimage W.1 W.2)
    have hpre : hV_aff.fromSpec ⁻¹ᵁ Y.basicOpen b = PrimeSpectrum.basicOpen b :=
      hV_aff.fromSpec_preimage_basicOpen b
    refine ⟨b, ?_, ?_⟩
    · have hyb' : ySpec ∈ (hV_aff.fromSpec ⁻¹ᵁ Y.basicOpen b : Opens (Spec (.of B))) := by
        rw [hpre]
        exact hyb
      exact hyb'
    · intro z hz
      have hzV : z ∈ V.1 := Y.basicOpen_le b hz
      obtain ⟨zSpec, rfl⟩ := hV_aff.range_fromSpec.ge hzV
      refine ⟨hzV, hb_sub ?_⟩
      have hz' : zSpec ∈ (hV_aff.fromSpec ⁻¹ᵁ Y.basicOpen b : Opens (Spec (.of B))) := hz
      rw [hpre] at hz'
      exact hz'
  rcases hS_sub with ⟨W, rfl⟩ | ⟨W, f, Ω, hΩ_open, rfl⟩
  · obtain ⟨b, hyb, hb_sub⟩ := exists_basic_nhd W hqS
    have hLb_pos : 0 < L b := by
      rw [← hq_eval b]
      exact Y.evalNorm_pos_of_mem_basicOpen b hyb
    have hpos_ev : ∀ᶠ q' in u, 0 < Y.evalNorm K V.1 b q' :=
      (hL_tend b) (Ioi_mem_nhds hLb_pos)
    filter_upwards [hpos_ev] with q' hq'
    exact (hb_sub ((Y.evalNorm_pos_iff b q').mp hq')).2
  · obtain ⟨b, hyb, hb_sub⟩ := exists_basic_nhd W hqS.1
    have hLb_pos : 0 < L b := by
      rw [← hq_eval b]
      exact Y.evalNorm_pos_of_mem_basicOpen b hyb
    have _ : IsLocalization.Away b Γ(Y, Y.basicOpen b) := hV_aff.isLocalization_basicOpen b
    let f_res : Γ(Y, Y.basicOpen b) :=
      Y.presheaf.map (homOfLE (fun z hz ↦ (hb_sub hz).2)).op f
    obtain ⟨⟨_, ⟨k, rfl⟩⟩, hgk⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (Submonoid.powers b) {f_res}
    obtain ⟨g, hg⟩ := hgk f_res (Finset.mem_singleton_self f_res)
    have hres_eq : Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op (b ^ k) * f_res =
        Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op g := by
      have hg' : Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op g = (b ^ k) • f_res := hg
      rw [Algebra.smul_def] at hg'
      exact hg'.symm
    have hnorm_eq : ∀ q' : Y.BerkovichAnalytification K, q'.point ∈ Y.basicOpen b →
        Y.evalNorm K W f q' = Y.evalNorm K V.1 g q' / (Y.evalNorm K V.1 b q') ^ k := fun q' hq' ↦ by
      have hbd_pos : 0 < (Y.evalNorm K V.1 b q') ^ k :=
        pow_pos (Y.evalNorm_pos_of_mem_basicOpen b hq') k
      have hpow_eval : (Y.evalNorm K V.1 b q') ^ k = Y.evalNorm K V.1 (b ^ k) q' := by
        rw [Y.evalNorm_of_mem _ (Y.basicOpen_le b hq'), Y.evalNorm_of_mem _ (Y.basicOpen_le b hq'),
          map_pow, map_pow]
      have hmul : (Y.evalNorm K V.1 b q') ^ k * Y.evalNorm K W f q' = Y.evalNorm K V.1 g q' := by
        calc (Y.evalNorm K V.1 b q') ^ k * Y.evalNorm K W f q'
            = Y.evalNorm K V.1 (b ^ k) q' * Y.evalNorm K W f q' := by rw [hpow_eval]
          _ = Y.evalNorm K (Y.basicOpen b)
                (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op (b ^ k)) q' *
              Y.evalNorm K (Y.basicOpen b) f_res q' := by
              rw [Y.evalNorm_res (Y.basicOpen_le b) (b ^ k) hq',
                Y.evalNorm_res (fun z hz ↦ (hb_sub hz).2) f hq']
          _ = Y.evalNorm K (Y.basicOpen b)
                (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op (b ^ k) * f_res) q' :=
              (Y.evalNorm_mul _ _ _ q').symm
          _ = Y.evalNorm K (Y.basicOpen b)
                (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op g) q' := by rw [hres_eq]
          _ = Y.evalNorm K V.1 g q' := Y.evalNorm_res (Y.basicOpen_le b) g hq'
      exact eq_div_of_mul_eq hbd_pos.ne'
        ((mul_comm (Y.evalNorm K W f q') ((Y.evalNorm K V.1 b q') ^ k)).trans hmul)
    have hdiv_tend : Tendsto (fun q' ↦ Y.evalNorm K V.1 g q' / (Y.evalNorm K V.1 b q') ^ k) u
        (𝓝 (L g / (L b) ^ k)) :=
      (hL_tend g).div ((hL_tend b).pow k) (pow_ne_zero k hLb_pos.ne')
    have hdiv_q : L g / (L b) ^ k = Y.evalNorm K W f q := by
      rw [← hq_eval g, ← hq_eval b, ← hnorm_eq q hyb]
    rw [hdiv_q] at hdiv_tend
    have hpos_ev : ∀ᶠ q' in u, 0 < Y.evalNorm K V.1 b q' :=
      (hL_tend b) (Ioi_mem_nhds hLb_pos)
    have hΩ_ev : ∀ᶠ q' in u,
        Y.evalNorm K V.1 g q' / (Y.evalNorm K V.1 b q') ^ k ∈ Ω :=
      hdiv_tend (hΩ_open.mem_nhds hqS.2)
    filter_upwards [hpos_ev, hΩ_ev] with q' hq' hqΩ
    have hq_basic : q'.point ∈ Y.basicOpen b := (Y.evalNorm_pos_iff b q').mp hq'
    exact ⟨(hb_sub hq_basic).2, by rwa [hnorm_eq q' hq_basic]⟩

section CurveNormalization

private lemma snapperIntersection_one_eq_eulerDegree (k : Type u) [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] (hC : C.varietyDim k = 1) (L : InvertibleSheaf C) :
    snapperIntersection k 1 (fun _ ↦ L) = L.eulerDegree k := by
  have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have htop : topologicalKrullDim C = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hC]; rfl
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mpr
      (by exact_mod_cast htop.le)
  have hcoher_triv : (InvertibleSheaf.trivial C).obj.IsCoherent :=
    Scheme.Modules.IsCoherent.of_iso (InvertibleSheaf.trivialObjIsoUnit C).symm
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    finiteDimensional_cohomology_of_isProper k _ 0
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    finiteDimensional_cohomology_of_isProper k _ 1
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {(0 : Fin 1)}} := by decide
  rw [snapperIntersection_def, huniv, Finset.sum_pair (by decide)]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, Finset.card_singleton,
    pow_one, neg_one_mul, Finset.prod_singleton]
  let M : InvertibleSheaf C := InvertibleSheaf.dual L
  have hM' : LineBundleClass.mk M = (LineBundleClass.mk L)⁻¹ :=
    (LineBundleClass.inv_mk L).symm
  have hMdeg : LineBundleClass.eulerCharThrough k 1 (LineBundleClass.mk M) -
      LineBundleClass.eulerCharThrough k 1 (1 : LineBundleClass C) = M.eulerDegree k := by
    rw [← LineBundleClass.mk_trivial, LineBundleClass.eulerCharThrough_def,
      LineBundleClass.eulerCharThrough_def, InvertibleSheaf.eulerDegree_eq_finrank_sub]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
      pow_one, neg_one_mul, PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank_def,
      LineBundleClass.lift_mk]
    ring
  rw [hM'] at hMdeg
  have hinv := LineBundleClass.eulerDegree_inv_of_isIntegral k (LineBundleClass.mk L)
  rw [LineBundleClass.eulerDegree_mk] at hinv
  have hM_inv : M.eulerDegree k = LineBundleClass.eulerDegree k (LineBundleClass.mk L)⁻¹ := by
    rw [← LineBundleClass.eulerDegree_mk k M, hM']
  linarith

lemma functionFieldDegree_pos_of_equal_dim_one (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] [IsProper g] [IsDominant g]
    (hdim : W.varietyDim k = V.varietyDim k) :
    0 < SchemeWeilDivisor.functionFieldDegree g := by
  classical
  obtain ⟨U₀, hηU₀, hfin₀⟩ := exists_open_isFinite_restrict_of_equal_dim k g hdim
  obtain ⟨_, ⟨U', hU', rfl⟩, hηU, hUU₀⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open hηU₀ U₀.isOpen
  let U : V.Opens := U'
  have hU : IsAffineOpen U := hU'
  have _ : Nonempty U := ⟨⟨genericPoint V, hηU⟩⟩
  have hW_ne : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint W, by
    change g (genericPoint W) ∈ U
    rw [g.genericPoint_eq_of_isDominant]
    exact hηU⟩⟩
  have hU_pre : IsAffineOpen (g ⁻¹ᵁ U) := by
    have _ : IsAffineHom (g ∣_ U₀) := inferInstance
    let W₀ : Opens (U₀ : Scheme.{u}) := U₀.ι ⁻¹ᵁ U
    have hW₀_eq : U₀.ι ''ᵁ W₀ = U := by
      ext x
      exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hUU₀ hx⟩, hx, by simp⟩⟩
    have hW₀_aff : IsAffineOpen W₀ := by
      rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U₀.ι, hW₀_eq]
      exact hU
    have hpre_aff : IsAffineOpen ((g ∣_ U₀) ⁻¹ᵁ W₀) := hW₀_aff.preimage (g ∣_ U₀)
    have hEq : (g ⁻¹ᵁ U₀).ι ''ᵁ ((g ∣_ U₀) ⁻¹ᵁ W₀) = g ⁻¹ᵁ U := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hcomp : ((g ∣_ U₀) ≫ U₀.ι) z = ((g ⁻¹ᵁ U₀).ι ≫ g) z :=
          congrArg (fun φ : (g ⁻¹ᵁ U₀).toScheme ⟶ V ↦ φ z) (morphismRestrict_ι g U₀)
        have hz' : ((g ∣_ U₀) ≫ U₀.ι) z ∈ U := hz
        rw [hcomp] at hz'
        exact hz'
      · intro hy
        have hgy₀ : y ∈ g ⁻¹ᵁ U₀ := hUU₀ hy
        refine ⟨⟨y, hgy₀⟩, ?_, rfl⟩
        have hcomp : ((g ∣_ U₀) ≫ U₀.ι) ⟨y, hgy₀⟩ = ((g ⁻¹ᵁ U₀).ι ≫ g) ⟨y, hgy₀⟩ :=
          congrArg (fun φ : (g ⁻¹ᵁ U₀).toScheme ⟶ V ↦ φ ⟨y, hgy₀⟩) (morphismRestrict_ι g U₀)
        change U₀.ι ((g ∣_ U₀) ⟨y, hgy₀⟩) ∈ U
        rw [show U₀.ι ((g ∣_ U₀) ⟨y, hgy₀⟩) = ((g ∣_ U₀) ≫ U₀.ι) ⟨y, hgy₀⟩ from rfl, hcomp]
        exact hy
    rw [← hEq]
    exact hpre_aff.image_of_isOpenImmersion (g ⁻¹ᵁ U₀).ι
  have hfin_U : IsFinite (g ∣_ U) := by
    let V' : Opens (U₀ : Scheme.{u}) := U₀.ι ⁻¹ᵁ U
    have hV'eq : U₀.ι ''ᵁ V' = U := by
      ext x
      exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hUU₀ hx⟩, hx, by simp⟩⟩
    have h1 : IsFinite ((g ∣_ U₀) ∣_ V') := inferInstance
    let e : Arrow.mk ((g ∣_ U₀) ∣_ V') ≅ Arrow.mk (g ∣_ U) :=
      morphismRestrictRestrict g U₀ V' ≪≫ morphismRestrictEq g hV'eq
    exact (MorphismProperty.arrow_mk_iso_iff @IsFinite e).mp h1
  have _ : IsAffine U := hU
  have _ : IsAffine (g ⁻¹ᵁ U) := isAffine_of_isAffineHom (g ∣_ U)
  have htop_fin : (g ∣_ U).appTop.hom.Finite := (g ∣_ U).finite_appTop
  have happ_fin : (g.app U).hom.Finite := by
    have h1 : (g ∣_ U).appTop =
        U.topIso.hom ≫ g.appLE U (g ⁻¹ᵁ U) le_rfl ≫ (g ⁻¹ᵁ U).topIso.inv := by
      have h := g.resLE_app_top (U := U) (V := g ⁻¹ᵁ U) le_rfl
      have heq : g.resLE U (g ⁻¹ᵁ U) le_rfl = g ∣_ U := g.resLE_eq_morphismRestrict
      have hcongr : ∀ {f₁ f₂ : (g ⁻¹ᵁ U).toScheme ⟶ U.toScheme}, f₁ = f₂ →
          f₁.appTop = f₂.appTop := by rintro f _ rfl; rfl
      exact (hcongr heq).symm.trans h
    have hfac : U.topIso.inv ≫ (g ∣_ U).appTop ≫ (g ⁻¹ᵁ U).topIso.hom = g.app U := by
      rw [h1, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp, ← g.app_eq_appLE]
    rw [← hfac]
    have hIso1 : U.topIso.inv.hom.Finite :=
      RingHom.Finite.of_surjective _ U.topIso.symm.commRingCatIsoToRingEquiv.surjective
    have hIso2 : (g ⁻¹ᵁ U).topIso.hom.hom.Finite :=
      RingHom.Finite.of_surjective _ (g ⁻¹ᵁ U).topIso.commRingCatIsoToRingEquiv.surjective
    exact (hIso2.comp htop_fin).comp hIso1
  let A := Γ(V, U)
  let B := Γ(W, g ⁻¹ᵁ U)
  let _ : Algebra A B := (g.app U).hom.toAlgebra
  have hfin_mod : Module.Finite A B := happ_fin
  have _ : IsDomain A := inferInstance
  have _ : IsDomain B := inferInstance
  have _ : IsFractionRing A V.functionField := functionField_isFractionRing_of_isAffineOpen V U hU
  have _ : IsFractionRing B W.functionField :=
    functionField_isFractionRing_of_isAffineOpen W (g ⁻¹ᵁ U) hU_pre
  let ιB : B →+* W.functionField := (W.germToFunctionField (g ⁻¹ᵁ U)).hom
  let ιV : V.functionField →+* W.functionField := g.functionFieldMap.hom
  let _ : Algebra V.functionField W.functionField := ιV.toAlgebra
  have hcompat : ∀ a : A, ιB (algebraMap A B a) = ιV (algebraMap A V.functionField a) := by
    intro a
    have hc := congr($(g.germToFunctionField_functionFieldMap U).hom a)
    exact hc.symm
  have hfin_FF : FiniteDimensional V.functionField W.functionField := by
    obtain ⟨S, hS⟩ := Module.finite_def.mp hfin_mod
    refine Module.finite_def.mpr ⟨S.image ιB, ?_⟩
    rw [Finset.coe_image, eq_top_iff]
    intro x _
    let M : Submodule V.functionField W.functionField :=
      Submodule.span V.functionField (ιB '' (S : Set B))
    have hmem_B : ∀ b : B, ιB b ∈ M := fun b ↦ by
      have hb : b ∈ Submodule.span A (S : Set B) := hS.symm ▸ Submodule.mem_top
      induction hb using Submodule.span_induction with
      | mem s hs => exact Submodule.subset_span (Set.mem_image_of_mem _ hs)
      | zero => exact (map_zero ιB).symm ▸ M.zero_mem
      | add _ _ _ _ hx hy => exact (map_add ιB _ _).symm ▸ M.add_mem hx hy
      | smul a y _ hy =>
        have hsm : ιB (a • y) = algebraMap A V.functionField a • ιB y := by
          rw [Algebra.smul_def, map_mul, hcompat a]
          rfl
        exact hsm.symm ▸ M.smul_mem _ hy
    obtain ⟨⟨b, s⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors B) x
    have hs0 : (s : B) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hιB_inj : Function.Injective ιB := IsFractionRing.injective B W.functionField
    have hs_alg0 : ιB (s : B) ≠ 0 := (map_ne_zero_iff ιB hιB_inj).mpr hs0
    have hx_eq : x = ιB b * (ιB (s : B))⁻¹ := by
      have h1 : x * ιB (s : B) = ιB b := hsurj
      exact eq_mul_inv_iff_mul_eq₀ hs_alg0 |>.mpr h1
    obtain ⟨P, hP_monic, hPs⟩ := (Algebra.IsIntegral.of_finite A B).isIntegral (s : B)
    let ιA : A →+* V.functionField := algebraMap A V.functionField
    let Q : Polynomial V.functionField := P.map ιA
    have hQ_ne : Q ≠ 0 := (hP_monic.map ιA).ne_zero
    have hQs : Polynomial.eval₂ ιV (ιB (s : B)) Q = 0 := by
      have h1 : ιB (Polynomial.eval₂ (algebraMap A B) (s : B) P) = 0 := by
        rw [hPs, map_zero]
      rw [Polynomial.hom_eval₂] at h1
      dsimp only [Q]
      rw [Polynomial.eval₂_map]
      have hring : ιV.comp ιA = ιB.comp (algebraMap A B) := by
        ext a; exact (hcompat a).symm
      rwa [hring]
    let n : ℕ := Q.rootMultiplicity 0
    obtain ⟨R, hQR⟩ := (show Polynomial.X ^ n ∣ Q by
      simpa only [map_zero, sub_zero] using Q.pow_rootMultiplicity_dvd 0)
    have hR0 : R.coeff 0 ≠ 0 := by
      intro hc
      obtain ⟨R', rfl⟩ := Polynomial.X_dvd_iff.mpr hc
      have hpow : (Polynomial.X - Polynomial.C (0 : V.functionField)) ^ (n + 1) ∣ Q := by
        rw [map_zero, sub_zero]
        refine ⟨R', ?_⟩
        calc Q = Polynomial.X ^ n * (Polynomial.X * R') := hQR
          _ = Polynomial.X ^ (n + 1) * R' := by rw [pow_succ, mul_assoc]
      have hle := (Polynomial.le_rootMultiplicity_iff hQ_ne).mpr hpow
      omega
    have hRs : Polynomial.eval₂ ιV (ιB (s : B)) R = 0 := by
      have hmul : (ιB (s : B)) ^ n * Polynomial.eval₂ ιV (ιB (s : B)) R = 0 := by
        have h := congrArg (Polynomial.eval₂ ιV (ιB (s : B))) hQR
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h
        exact h.symm.trans hQs
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hs_alg0)
    have h_inv_mem : (ιB (s : B))⁻¹ ∈ M := by
      let c₀ : W.functionField := ιV (R.coeff 0)
      have hc₀ : c₀ ≠ 0 := (map_ne_zero_iff ιV ιV.injective).mpr hR0
      have hsplit : Polynomial.eval₂ ιV (ιB (s : B)) R =
          c₀ + (ιB (s : B)) * ∑ j ∈ Finset.range R.natDegree,
            ιV (R.coeff (j + 1)) * (ιB (s : B)) ^ j := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsplit] at hRs
      have hsum_val : (ιB (s : B)) * ∑ j ∈ Finset.range R.natDegree,
            ιV (R.coeff (j + 1)) * (ιB (s : B)) ^ j = -c₀ :=
        eq_neg_of_add_eq_zero_right hRs
      have hsum_eq : (ιB (s : B))⁻¹ =
          (-(R.coeff 0)⁻¹) • ∑ j ∈ Finset.range R.natDegree,
            (R.coeff (j + 1)) • ιB ((s : B) ^ j) := by
        refine (eq_inv_of_mul_eq_one_right ?_).symm
        have hrhs : (-(R.coeff 0)⁻¹) • ∑ j ∈ Finset.range R.natDegree,
              (R.coeff (j + 1)) • ιB ((s : B) ^ j) =
            (ιV (-(R.coeff 0)⁻¹)) * ∑ j ∈ Finset.range R.natDegree,
              ιV (R.coeff (j + 1)) * (ιB (s : B)) ^ j := by
          rw [Algebra.smul_def, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.smul_def, map_pow]
          rfl
        rw [hrhs, mul_left_comm, hsum_val, map_neg, map_inv₀]
        change (-c₀⁻¹) * (-c₀) = 1
        rw [neg_mul_neg, inv_mul_cancel₀ hc₀]
      rw [hsum_eq]
      exact M.smul_mem _ (M.sum_mem fun j _ ↦ M.smul_mem _ (hmem_B ((s : B) ^ j)))
    rw [hx_eq]
    have hmul_b : ∀ y ∈ M, ιB b * y ∈ M := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨u₀, _, rfl⟩ := hu
        exact (map_mul ιB b u₀).symm ▸ hmem_B (b * u₀)
      | zero => exact (mul_zero (ιB b)).symm ▸ M.zero_mem
      | add _ _ _ _ hx hy => exact (mul_add (ιB b) _ _).symm ▸ M.add_mem hx hy
      | smul c y _ hy =>
        have hsm : ιB b * (c • y) = c • (ιB b * y) := by
          rw [Algebra.smul_def, Algebra.smul_def]
          ring
        exact hsm.symm ▸ M.smul_mem c hy
    exact hmul_b _ h_inv_mem
  have hfin_Fr : FiniteDimensional g.functionFieldMap.hom.fieldRange W.functionField := by
    let e : V.functionField ≃+* g.functionFieldMap.hom.fieldRange :=
      g.functionFieldMap.hom.rangeRestrictFieldEquiv
    obtain ⟨T, hT⟩ := Module.finite_def.mp hfin_FF
    refine Module.finite_def.mpr ⟨T, ?_⟩
    have hsub : ∀ x : W.functionField,
        x ∈ Submodule.span g.functionFieldMap.hom.fieldRange (T : Set W.functionField) := by
      intro x
      have hx : x ∈ Submodule.span V.functionField (T : Set W.functionField) :=
        hT.symm ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem t ht => exact Submodule.subset_span ht
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c y _ hy =>
        let c' : g.functionFieldMap.hom.fieldRange := e c
        have hc' : (c' : W.functionField) = ιV c := rfl
        have hsm : c • y = c' • y := by
          rw [Algebra.smul_def, Algebra.smul_def]
          exact congrArg (· * y) hc'.symm
        exact hsm.symm ▸ Submodule.smul_mem _ c' hy
    rw [eq_top_iff]
    exact fun x _ ↦ hsub x
  rw [SchemeWeilDivisor.functionFieldDegree_def]
  exact Module.finrank_pos

lemma exists_regular_curve_normalization_base (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (hdim : X.varietyDim k = 1) :
    ∃ (Xtilde : Scheme.{u}) (_ : Xtilde.Over (Spec (.of k))) (_ : IsIntegral Xtilde)
      (_ : IsRegular Xtilde) (_ : Xtilde.IsProperVarietyOver k)
      (ν : Xtilde ⟶ X) (_ : ν.IsOver (Spec (.of k))) (_ : IsFinite ν) (_ : IsModification ν),
      Xtilde.varietyDim k = 1 := by
  have _ : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstance
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let gX := X.fromSpecStalk (genericPoint X)
  have hν_fin : IsFinite gX.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_iff.mpr fun U hU _ ↦ by
      let φk : CommRingCat.of k ⟶ Γ(X, U) :=
        (Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top
      let _ : Algebra k Γ(X, U) := φk.hom.toAlgebra
      have : Algebra.FiniteType k Γ(X, U) := by
        rw [← RingHom.finiteType_algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp,
          RingHom.finiteType_respectsIso.cancel_left_isIso]
        exact (X ↘ Spec (.of k)).finiteType_appLE (isAffineOpen_top (Spec (.of k))) hU le_top
      have : TauCeti.Ring.IsJapanese Γ(X, U) :=
        TauCeti.Ring.IsUniversallyJapanese.isJapanese k Γ(X, U)
      infer_instance
  let ν := gX.fromNormalization
  let Xtilde := gX.normalization
  have hν_mod : IsModification ν := isModification_fromNormalization_fromSpecStalk_genericPoint
  let _ : Xtilde.Over (Spec (.of k)) := ⟨ν ≫ (X ↘ Spec (.of k))⟩
  have hν_over : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hXtilde_prop : IsProper (Xtilde ↘ Spec (.of k)) :=
    MorphismProperty.comp_mem _ ν (X ↘ Spec (.of k)) inferInstance inferInstance
  have htop_X : topologicalKrullDim X = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim]; rfl
  have hReg : IsRegular Xtilde := isRegular_normalization_fromSpecStalk_genericPoint htop_X.le
  have hXtilde_int : IsIntegral Xtilde := inferInstance
  obtain ⟨e⟩ := IsModification.birational ν
  have _ : Nonempty e.source := ⟨⟨_, e.dense_source.nonempty.some_mem⟩⟩
  have _ : Nonempty e.target := ⟨⟨_, e.dense_target.nonempty.some_mem⟩⟩
  have htop_Xtilde : topologicalKrullDim Xtilde = 1 := by
    rw [← topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (Xtilde ↘ Spec (.of k))
        e.source.ι.isOpenEmbedding,
      e.iso.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
      topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (X ↘ Spec (.of k))
        e.target.ι.isOpenEmbedding, htop_X]
  have hXtilde_dim : Xtilde.varietyDim k = 1 := by
    have h1 : (Xtilde.varietyDim k : WithBot ℕ∞) = (1 : ℕ) := by
      rw [← Scheme.topologicalKrullDim_eq_varietyDim k]
      exact htop_Xtilde
    exact Nat.cast_injective h1
  have hXtilde_var : Xtilde.IsProperVarietyOver k :=
    (Scheme.isProperVarietyOver_iff_isIntegral_and_isProper k).mpr
      ⟨hXtilde_int, hXtilde_prop⟩
  exact ⟨Xtilde, inferInstance, hXtilde_int, hReg, hXtilde_var, ν, hν_over,
    hν_fin, hν_mod, hXtilde_dim⟩

/-- Normalizing a `1`-dimensional proper integral `K`-variety `X` yields a regular `1`-dimensional
proper integral `K`-variety `X̃` with compact Berkovich analytification and a finite modification
`ν : X̃ ⟶ X` over `Spec K`. -/
theorem exists_regular_curve_normalization (K : Type u) [NontriviallyNormedField K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [hX : X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (hdim : X.varietyDim K = 1) :
    ∃ (Xtilde : Scheme.{u}) (_ : Xtilde.Over (Spec (.of K))) (_ : IsIntegral Xtilde)
      (_ : IsRegular Xtilde) (_ : Xtilde.IsProperVarietyOver K)
      (_ : CompactSpace (Xtilde.BerkovichAnalytification K))
      (ν : Xtilde ⟶ X) (_ : ν.IsOver (Spec (.of K))) (_ : IsFinite ν) (_ : IsModification ν),
      Xtilde.varietyDim K = 1 := by
  have _ : IsProper (X ↘ Spec (.of K)) := hX.toIsProper
  obtain ⟨Xtilde, _, hXtilde_int, hReg, hXtilde_var, ν, hν_over, hν_fin, hν_mod, hXtilde_dim⟩ :=
    exists_regular_curve_normalization_base K hdim
  have hXtilde_cmp : CompactSpace (Xtilde.BerkovichAnalytification K) :=
    IsFinite.compactSpace_berkovich ν
  exact ⟨Xtilde, inferInstance, hXtilde_int, hReg, hXtilde_var, hXtilde_cmp, ν, hν_over,
    hν_fin, hν_mod, hXtilde_dim⟩

private lemma ker_le_of_genericPoint_eq {𝒳 V C : Scheme.{u}}
    [IsIntegral V] [IsIntegral C]
    (ιV : V ⟶ 𝒳) (f : C ⟶ 𝒳)
    (hgenV : ιV (genericPoint V) = f (genericPoint C)) :
    ιV.ker ≤ f.ker := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U s hs ↦ ?_
  rw [RingHom.mem_ker]
  have hs0 : ιV.app U.1 s = 0 := RingHom.mem_ker.mp (ιV.ideal_ker_le U hs)
  by_cases hξU : f (genericPoint C) ∈ U.1
  · have hgV : ιV (genericPoint V) ∈ U.1 := hgenV.symm ▸ hξU
    have hgC : f (genericPoint C) ∈ U.1 := hξU
    have hstV : ιV.stalkMap (genericPoint V)
        (𝒳.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) = 0 := by
      rw [Scheme.Hom.germ_stalkMap_apply, hs0, map_zero]
    have hnuV : ¬ IsUnit (𝒳.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) := fun hu ↦
      not_isUnit_zero (hstV ▸ hu.map (ιV.stalkMap (genericPoint V)).hom)
    have hnuC : ¬ IsUnit (𝒳.presheaf.germ U.1 (f (genericPoint C)) hgC s) := by
      have hcongr : ∀ {a b : 𝒳} (h : a = b) (ha : a ∈ U.1) (hb : b ∈ U.1),
          ¬ IsUnit (𝒳.presheaf.germ U.1 a ha s) →
          ¬ IsUnit (𝒳.presheaf.germ U.1 b hb s) := by
        rintro a _ rfl ha hb; exact id
      exact hcongr hgenV hgV hgC hnuV
    have hstC : f.stalkMap (genericPoint C)
        (𝒳.presheaf.germ U.1 (f (genericPoint C)) hgC s) = 0 := by
      by_contra hne
      have hu : IsUnit (f.stalkMap (genericPoint C)
          (𝒳.presheaf.germ U.1 (f (genericPoint C)) hgC s)) :=
        isUnit_iff_ne_zero.mpr hne
      exact hnuC (isUnit_of_map_unit (f.stalkMap (genericPoint C)).hom _ hu)
    rw [Scheme.Hom.germ_stalkMap_apply] at hstC
    have h0 : C.presheaf.germ (f ⁻¹ᵁ U.1) (genericPoint C) hgC 0 = 0 := map_zero _
    exact germ_injective_of_isIntegral (X := C) (genericPoint C) hgC (hstC.trans h0.symm)
  · have hbot : f ⁻¹ᵁ U.1 = ⊥ := by
      apply Opens.ext
      exact Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
        have hgen_mem : genericPoint C ∈ f ⁻¹ᵁ U.1 :=
          ((genericPoint_spec C).mem_open_set_iff (f ⁻¹ᵁ U.1).isOpen).mpr ⟨c, trivial, hc⟩
        exact hξU hgen_mem
    have hsub : Subsingleton Γ(C, f ⁻¹ᵁ U.1) := hbot ▸ inferInstance
    exact Subsingleton.elim _ 0

private noncomputable def pullback_comp_congr_iso {W V 𝒳tilde 𝒳 : Scheme.{u}}
    (g : W ⟶ V) (ιV : V ⟶ 𝒳) (ιW : W ⟶ 𝒳tilde) (π : 𝒳tilde ⟶ 𝒳)
    (hsq : g ≫ ιV = ιW ≫ π) (ℒ : InvertibleSheaf 𝒳) :
    (InvertibleSheaf.pullback ιW).obj ((InvertibleSheaf.pullback π).obj ℒ) ≅
      (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ιV).obj ℒ) :=
  let eMod : ((InvertibleSheaf.pullback ιW).obj ((InvertibleSheaf.pullback π).obj ℒ)).obj ≅
      ((InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ιV).obj ℒ)).obj :=
    ((Scheme.Modules.pullbackComp ιW π).app ℒ.obj) ≪≫
    ((Scheme.Modules.pullbackCongr hsq.symm).app ℒ.obj) ≪≫
    ((Scheme.Modules.pullbackComp g ιV).app ℒ.obj).symm
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W) eMod

/-- Descent of vertical nefness along a proper dominant model morphism `π : 𝒳tilde ⟶ 𝒳`
covering a finite modification `ν : Xtilde ⟶ X` of `1`-dimensional proper integral `K`-varieties. -/
theorem isVerticallyNefOver_descent_of_normalization (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Xtilde 𝒳 𝒳tilde : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Xtilde (Spec (.of K))]
    [LocallyOfFiniteType (Xtilde ↘ Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳tilde (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Xtilde] [IsIntegral 𝒳] [IsIntegral 𝒳tilde]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {jtilde : Xtilde ⟶ 𝒳tilde} (h𝒳tilde : IsProperFlatModelOver K Xtilde 𝒳tilde jtilde)
    (ν : Xtilde ⟶ X) [IsModification ν]
    (π : 𝒳tilde ⟶ 𝒳) [IsProper π]
    (hπ_over : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳tilde ↘ Spec (.of (NormedField.valuationSubring K)))
    (hcomm : jtilde ≫ π = ν ≫ j)
    (hdimXtilde : Xtilde.varietyDim K = 1)
    {ℒ : InvertibleSheaf 𝒳}
    (hnef : IsVerticallyNefOver K 𝒳tilde ((InvertibleSheaf.pullback π).obj ℒ)) :
    IsVerticallyNefOver K 𝒳 ℒ := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have _ : IsProper (𝒳tilde ↘ Spec (.of R)) := h𝒳tilde.isProper_model
  rw [isVerticallyNefOver_iff]
  intro C _ _ _ _ hCdim f hf
  let ξ : 𝒳 := f (genericPoint C)
  have hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R := by
    change (f ≫ (𝒳 ↘ Spec (.of R))) (genericPoint C) = _
    rw [hf, Scheme.Hom.comp_apply]
    have hpt : (C ↘ Spec (.of κ)) (genericPoint C) = IsLocalRing.closedPoint κ :=
      Subsingleton.elim _ _
    rw [hpt]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  obtain ⟨V, _, _, ιV, _, hV_prop, hfacV, hgenV, hdimV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξ
  have _ : IsProper (V ↘ Spec (.of κ)) := hV_prop
  have hkerC : ιV.ker ≤ f.ker := ker_le_of_genericPoint_eq ιV f hgenV
  let fV : C ⟶ V := IsClosedImmersion.lift ιV f hkerC
  have hfV_comp : fV ≫ ιV = f := IsClosedImmersion.lift_fac ιV f hkerC
  have hfV_over : fV.IsOver (Spec (.of κ)) := by
    rw [Scheme.Hom.isOver_iff]
    apply (cancel_mono iκ).mp
    calc (fV ≫ (V ↘ Spec (.of κ))) ≫ iκ
        = fV ≫ ((V ↘ Spec (.of κ)) ≫ iκ) := Category.assoc _ _ _
      _ = fV ≫ (ιV ≫ (𝒳 ↘ Spec (.of R))) := by rw [← hfacV]
      _ = (fV ≫ ιV) ≫ (𝒳 ↘ Spec (.of R)) := (Category.assoc _ _ _).symm
      _ = f ≫ (𝒳 ↘ Spec (.of R)) := by rw [hfV_comp]
      _ = (C ↘ Spec (.of κ)) ≫ iκ := hf
  have hfV_gen : fV (genericPoint C) = genericPoint V := by
    apply ιV.isClosedEmbedding.injective
    have h1 : ιV (fV (genericPoint C)) = (fV ≫ ιV) (genericPoint C) := rfl
    rw [h1, hfV_comp, hgenV]
  have hfV_dom : IsDominant fV := ⟨by
    change Dense (Set.range fV)
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro v
    have hsub : ({genericPoint V} : Set V) ⊆ Set.range fV :=
      Set.singleton_subset_iff.mpr ⟨genericPoint C, hfV_gen⟩
    have hcl : closure ({genericPoint V} : Set V) = Set.univ := genericPoint_spec V
    exact closure_mono hsub (hcl.symm ▸ trivial)⟩
  have hV_le : V.varietyDim κ ≤ C.varietyDim κ :=
    Scheme.varietyDim_le_of_isDominant κ fV
  rw [hCdim] at hV_le
  by_cases hV0 : V.varietyDim κ = 0
  · have hsubV : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hV0
    let t₀ : V := genericPoint V
    have ht₀ : ∀ y : V, y ⤳ t₀ := fun y ↦ by rw [Subsingleton.elim y t₀]
    rw [LineBundleClass.intersectionNumber_eq_zero_of_eq_comp κ f fV ιV hfV_comp.symm ht₀
      (LineBundleClass.mk ℒ)]
  · have hV1 : V.varietyDim κ = 1 := by omega
    have _ : LocallyOfFiniteType (V ↘ Spec (.of κ)) := inferInstance
    have hπ_dom : IsDominant π := by
      have hν_dom : IsDominant ν := ⟨by
        obtain ⟨U, hU_dense, _, hU_iso⟩ :=
          IsModification.exists_isIso_morphismRestrict (f := ν)
        refine hU_dense.mono fun x hx ↦ ?_
        have _ := hU_iso
        let y := (asIso (ν ∣_ U)).inv ⟨x, hx⟩
        refine ⟨(ν ⁻¹ᵁ U).ι y, ?_⟩
        change ((ν ⁻¹ᵁ U).ι ≫ ν) y = x
        rw [← morphismRestrict_ι ν U, Scheme.Hom.comp_apply]
        have hpt := congrArg (fun φ : U.toScheme ⟶ U.toScheme ↦ φ ⟨x, hx⟩)
          (IsIso.inv_hom_id (ν ∣_ U))
        exact congrArg U.ι hpt⟩
      have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
      have hj_dom : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense
        ⟨j (genericPoint X), ⟨genericPoint X, rfl⟩⟩⟩
      have hcomp_dom : IsDominant (ν ≫ j) := inferInstance
      rw [← hcomm] at hcomp_dom
      have hdense : Dense (Set.range π) :=
        hcomp_dom.denseRange.mono (by rintro _ ⟨y, rfl⟩; exact ⟨jtilde y, rfl⟩)
      exact ⟨hdense⟩
    have hπ_surj : Function.Surjective π := by
      intro x
      have hcl : IsClosed (Set.range π) := by simp
      have hη_mem : genericPoint 𝒳 ∈ Set.range π :=
        ⟨genericPoint 𝒳tilde, π.genericPoint_eq_of_isDominant⟩
      have huniv : Set.range π = Set.univ := by
        rw [← hcl.closure_eq]
        exact subset_antisymm (Set.subset_univ _)
          ((genericPoint_spec 𝒳).symm ▸ closure_mono (Set.singleton_subset_iff.mpr hη_mem))
      change x ∈ Set.range π
      rw [huniv]
      trivial
    obtain ⟨η, hη_map⟩ := hπ_surj (ιV (genericPoint V))
    have hη : (𝒳tilde ↘ Spec (.of R)) η = IsLocalRing.closedPoint R := by
      rw [← hπ_over, Scheme.Hom.comp_apply, hη_map, hgenV]
      exact hξ
    obtain ⟨W, _, _, ιW, _, hW_prop, hfacW, hgenW, hdimW⟩ :=
      exists_integral_specialFiber_component K 𝒳tilde hη
    have _ : IsProper (W ↘ Spec (.of κ)) := hW_prop
    have hgen_eq : ιV (genericPoint V) = (ιW ≫ π) (genericPoint W) := by
      change ιV (genericPoint V) = π (ιW (genericPoint W))
      rw [hgenW, hη_map]
    have hkerW : ιV.ker ≤ (ιW ≫ π).ker := ker_le_of_genericPoint_eq ιV (ιW ≫ π) hgen_eq
    let g : W ⟶ V := IsClosedImmersion.lift ιV (ιW ≫ π) hkerW
    have hg_comp : g ≫ ιV = ιW ≫ π := IsClosedImmersion.lift_fac ιV (ιW ≫ π) hkerW
    have hg_over : g.IsOver (Spec (.of κ)) := by
      rw [Scheme.Hom.isOver_iff]
      apply (cancel_mono iκ).mp
      calc (g ≫ (V ↘ Spec (.of κ))) ≫ iκ
          = g ≫ ((V ↘ Spec (.of κ)) ≫ iκ) := Category.assoc _ _ _
        _ = g ≫ (ιV ≫ (𝒳 ↘ Spec (.of R))) := by rw [← hfacV]
        _ = (g ≫ ιV) ≫ (𝒳 ↘ Spec (.of R)) := (Category.assoc _ _ _).symm
        _ = (ιW ≫ π) ≫ (𝒳 ↘ Spec (.of R)) := by rw [hg_comp]
        _ = ιW ≫ (π ≫ (𝒳 ↘ Spec (.of R))) := Category.assoc _ _ _
        _ = ιW ≫ (𝒳tilde ↘ Spec (.of R)) := by rw [hπ_over]
        _ = (W ↘ Spec (.of κ)) ≫ iκ := hfacW
    have _ : IsProper (g ≫ (V ↘ Spec (.of κ))) := by rw [hg_over.1]; infer_instance
    have _ : IsProper g := IsProper.of_comp g (V ↘ Spec (.of κ))
    have _ : LocallyOfFiniteType (W ↘ Spec (.of κ)) := inferInstance
    have hg_gen : g (genericPoint W) = genericPoint V := by
      apply ιV.isClosedEmbedding.injective
      have h1 : ιV (g (genericPoint W)) = (g ≫ ιV) (genericPoint W) := rfl
      rw [h1, hg_comp, ← hgen_eq]
    have hg_dom : IsDominant g := ⟨by
      change Dense (Set.range g)
      rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
      intro v
      have hsub : ({genericPoint V} : Set V) ⊆ Set.range g :=
        Set.singleton_subset_iff.mpr ⟨genericPoint W, hg_gen⟩
      have hcl : closure ({genericPoint V} : Set V) = Set.univ := genericPoint_spec V
      exact closure_mono hsub (hcl.symm ▸ trivial)⟩
    have hW_le_Xtilde : (W.varietyDim κ : Cardinal) ≤ (Xtilde.varietyDim K : Cardinal) := by
      rw [hdimW]
      exact trdeg_residueField_le_varietyDim_of_model K h𝒳tilde hη
    have hW_le : W.varietyDim κ ≤ 1 := by
      rw [hdimXtilde, Nat.cast_one] at hW_le_Xtilde
      exact_mod_cast hW_le_Xtilde
    have hV_le_W : V.varietyDim κ ≤ W.varietyDim κ :=
      Scheme.varietyDim_le_of_isDominant κ g
    have hW1 : W.varietyDim κ = 1 := by omega
    obtain ⟨Wtilde, _, _, _, _, νW, _, _, hνW_mod, hWtilde_dim⟩ :=
      exists_regular_curve_normalization_base κ hW1
    have hνW_dom : IsDominant νW := ⟨by
      obtain ⟨U, hU_dense, _, hU_iso⟩ :=
        IsModification.exists_isIso_morphismRestrict (f := νW)
      refine hU_dense.mono fun x hx ↦ ?_
      have _ := hU_iso
      let y := (asIso (νW ∣_ U)).inv ⟨x, hx⟩
      refine ⟨(νW ⁻¹ᵁ U).ι y, ?_⟩
      change ((νW ⁻¹ᵁ U).ι ≫ νW) y = x
      rw [← morphismRestrict_ι νW U, Scheme.Hom.comp_apply]
      have hpt := congrArg (fun φ : U.toScheme ⟶ U.toScheme ↦ φ ⟨x, hx⟩)
        (IsIso.inv_hom_id (νW ∣_ U))
      exact congrArg U.ι hpt⟩
    let ιWtilde : Wtilde ⟶ 𝒳tilde := νW ≫ ιW
    have hfacWtilde : ιWtilde ≫ (𝒳tilde ↘ Spec (.of R)) = (Wtilde ↘ Spec (.of κ)) ≫ iκ := by
      rw [Category.assoc, hfacW, ← Category.assoc, (inferInstance : νW.IsOver (Spec (.of κ))).1]
    have hnef_Wtilde : 0 ≤ LineBundleClass.intersectionNumber κ ιWtilde
        (LineBundleClass.mk ((InvertibleSheaf.pullback π).obj ℒ)) :=
      (isVerticallyNefOver_iff ..).mp hnef Wtilde hWtilde_dim ιWtilde hfacWtilde
    let gtilde : Wtilde ⟶ V := νW ≫ g
    have hgtilde_comp : gtilde ≫ ιV = ιWtilde ≫ π := by
      rw [Category.assoc, hg_comp, Category.assoc]
    have hgtilde_over : gtilde.IsOver (Spec (.of κ)) := inferInstance
    have _ : IsProper gtilde := inferInstance
    have _ : LocallyOfFiniteType (Wtilde ↘ Spec (.of κ)) := inferInstance
    have _ : IsDominant gtilde := inferInstance
    let LV : InvertibleSheaf V := (InvertibleSheaf.pullback ιV).obj ℒ
    have hLV_nonneg : 0 ≤ (SchemeWeilDivisor.functionFieldDegree gtilde : ℤ) *
        LV.eulerDegree κ := by
      rw [← snapperIntersection_one_eq_eulerDegree κ hV1 LV,
        ← snapperIntersection_pullback_eq_degree_mul κ gtilde hWtilde_dim hV1 (fun _ ↦ LV),
        snapperIntersection_one_eq_eulerDegree κ hWtilde_dim
          ((InvertibleSheaf.pullback gtilde).obj LV),
        ← InvertibleSheaf.eulerDegree_congr κ
          ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Wtilde).ι.mapIso
            (pullback_comp_congr_iso gtilde ιV ιWtilde π hgtilde_comp ℒ))]
      simpa only [LineBundleClass.intersectionNumber_mk] using hnef_Wtilde
    have hdeg_g : 0 < (SchemeWeilDivisor.functionFieldDegree gtilde : ℤ) :=
      Int.natCast_pos.mpr
        (functionFieldDegree_pos_of_equal_dim_one κ gtilde (hWtilde_dim.trans hV1.symm))
    have hLV0 : 0 ≤ LV.eulerDegree κ := by nlinarith
    have _ : IsProper (fV ≫ (V ↘ Spec (.of κ))) := by rw [hfV_over.1]; infer_instance
    have _ : IsProper fV := IsProper.of_comp fV (V ↘ Spec (.of κ))
    rw [← hfV_comp, ← LineBundleClass.intersectionNumber_pullback,
      LineBundleClass.pullback_mk, LineBundleClass.intersectionNumber_mk,
      ← snapperIntersection_one_eq_eulerDegree κ hCdim ((InvertibleSheaf.pullback fV).obj LV),
      snapperIntersection_pullback_eq_degree_mul κ fV hCdim hV1 (fun _ ↦ LV),
      snapperIntersection_one_eq_eulerDegree κ hV1 LV]
    exact mul_nonneg (Int.natCast_nonneg _) hLV0

/-- To prove `gubler_local_semipositivity` for `1`-dimensional proper integral `K`-varieties, it
suffices to prove vertical nefness on a regular `1`-dimensional proper integral `K`-variety with a
fixed integral proper flat model. -/
theorem isVerticallyNefOver_curve_of_regular (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K]
    (hreg : ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] [IsRegular X]
      [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
      (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
      (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
      (L : InvertibleSheaf X) (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L)
      (m : ContinuousMetric K L),
      X.varietyDim K = 1 →
      IsInducedByModel h𝒳 ℒ e m →
      IsLocallyGloballySemipositive K m →
      IsVerticallyNefOver K 𝒳 ℒ)
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ℒ : InvertibleSheaf 𝒳} {L : InvertibleSheaf X}
    (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L)
    {m : ContinuousMetric K L} (hdim : X.varietyDim K = 1)
    (hind : IsInducedByModel h𝒳 ℒ e m) (hloc : IsLocallyGloballySemipositive K m) :
    IsVerticallyNefOver K 𝒳 ℒ := by
  obtain ⟨Xtilde, _, _, _, _, _, ν, _, _, _, hdimXtilde⟩ :=
    exists_regular_curve_normalization K hdim
  obtain ⟨𝒳tilde, _, _, jtilde, h𝒳tilde, π, _, hπ_over, hcomm⟩ :=
    exists_dominating_integral_model K ν h𝒳
  obtain ⟨etilde, hind_tilde⟩ := hind.pullback ν h𝒳 h𝒳tilde π hπ_over hcomm
  have hloc_tilde : IsLocallyGloballySemipositive K (m.pullback ν) :=
    _root_.AlgebraicGeometry.IsLocallyGloballySemipositive.pullback K ν hloc
  have hnef_tilde :=
    hreg Xtilde 𝒳tilde jtilde h𝒳tilde ((InvertibleSheaf.pullback π).obj ℒ)
      ((InvertibleSheaf.pullback ν).obj L) etilde (m.pullback ν) hdimXtilde hind_tilde hloc_tilde
  exact isVerticallyNefOver_descent_of_normalization K h𝒳 h𝒳tilde ν π hπ_over hcomm hdimXtilde
    hnef_tilde

end CurveNormalization

end AlgebraicGeometry
