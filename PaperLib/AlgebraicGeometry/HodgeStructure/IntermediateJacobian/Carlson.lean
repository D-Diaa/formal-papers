module

public import PaperLib.AlgebraicGeometry.HodgeStructure.IntermediateJacobian.Basic
public import TauCeti.Geometry.Hodge.Mixed.Morphism

import PaperLib.Geometry.Hodge.MixedNumber
import TauCeti.Geometry.Hodge.Mixed.Prod

/-!
# Carlson's Mixed Hodge Extension and Splitting Criteria

Carlson's mixed Hodge extension $0 \to H \to M_v \to \mathbb{Z}(0) \to 0$ attached to an integral
pure Hodge structure `hs` of weight `n ≤ -1` and a complex vector `v : Vℂ`, together with framed
integral isomorphism criteria in `IntermediateJacobian hℂ hs 0`, rational splitting criteria, and
nontrivial witnesses on `tate 1`:

1. **Carlson's extension construction and splitting**: `carlsonWeightFiltration`,
   `carlsonShearEquiv`, `carlsonHodgeFiltration`, `carlsonExtension`, `carlsonInl`, `carlsonSnd`,
   framed integral isomorphism iff agreement in `IntermediateJacobian hℂ hs 0`, and rational
   section criterion.
2. **Nontrivial witnesses on `tate 1`**: `not_exists_section_carlsonSnd_tate_one_I` and
   `exists_section_and_not_framedIntEquiv_carlsonExtension_tate_one_half`.

## Main declarations

* `TauCeti.Hodge.carlsonWeightFiltration`, `TauCeti.Hodge.carlsonShearEquiv`,
  `TauCeti.Hodge.carlsonHodgeFiltration`, `TauCeti.Hodge.carlsonExtension`,
  `TauCeti.Hodge.carlsonInl`, `TauCeti.Hodge.carlsonSnd`.
* `TauCeti.Hodge.exists_framedIntEquiv_carlsonExtension_iff`,
  `TauCeti.Hodge.exists_framedIntEquiv_carlsonExtension_iff_intermediateJacobianMk_eq`,
  `TauCeti.Hodge.exists_framedIntEquiv_carlsonExtension_zero_iff`,
  `TauCeti.Hodge.exists_section_carlsonSnd_iff`.
* `TauCeti.Hodge.not_exists_section_carlsonSnd_tate_one_I`,
  `TauCeti.Hodge.exists_section_and_not_framedIntEquiv_carlsonExtension_tate_one_half`.
-/

public section
namespace TauCeti.Hodge
open IsBaseChange
universe u v w

/-! ### 1. Carlson's extension construction and splitting criteria -/
section CarlsonExtension
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
  [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

variable (Vℚ) in
/-- Increasing rational weight filtration on `Vℚ × ℚ` for Carlson's extension of `ℤ(0)` by `hs`. -/
def carlsonWeightFiltration (n k : ℤ) : Submodule ℚ (Vℚ × ℚ) :=
  if k < n then ⊥ else if k < 0 then (⊤ : Submodule ℚ Vℚ).prod ⊥ else ⊤

variable (Vℚ) in
/-- Unfolding identity for `carlsonWeightFiltration`. -/
theorem carlsonWeightFiltration_def (n k : ℤ) :
    carlsonWeightFiltration Vℚ n k =
      if k < n then ⊥ else if k < 0 then (⊤ : Submodule ℚ Vℚ).prod ⊥ else ⊤ := by
  rw [carlsonWeightFiltration]

/-- Below weight `n`, `carlsonWeightFiltration Vℚ n k` is `⊥`. -/
@[simp] theorem carlsonWeightFiltration_of_lt {n k : ℤ} (h : k < n) :
    carlsonWeightFiltration Vℚ n k = ⊥ := by
  rw [carlsonWeightFiltration_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- For `n ≤ k < 0`, `carlsonWeightFiltration Vℚ n k` is the first factor `⊤ × ⊥`. -/
@[simp] theorem carlsonWeightFiltration_of_ge_of_neg {n k : ℤ} (hnk : n ≤ k) (hk0 : k < 0) :
    carlsonWeightFiltration Vℚ n k = (⊤ : Submodule ℚ Vℚ).prod ⊥ := by
  rw [carlsonWeightFiltration_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hnk),
    ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]

/-- For `n ≤ -1` and `0 ≤ k`, `carlsonWeightFiltration Vℚ n k` is `⊤`. -/
@[simp] theorem carlsonWeightFiltration_of_nonneg {n k : ℤ} (hn : n ≤ -1) (hk0 : 0 ≤ k) :
    carlsonWeightFiltration Vℚ n k = ⊤ := by
  rw [carlsonWeightFiltration_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk0)]

/-- Unipotent `ℂ`-linear automorphism $\tau_v(w, c) = (w - c \cdot v, c)$ on `Vℂ × ℂ`. -/
noncomputable def carlsonShearEquiv (v : Vℂ) : (Vℂ × ℂ) ≃ₗ[ℂ] (Vℂ × ℂ) where
  toFun x := (x.1 - x.2 • v, x.2)
  invFun x := (x.1 + x.2 • v, x.2)
  map_add' x y := Prod.ext (by simp [add_smul]; abel) rfl
  map_smul' c x := Prod.ext (by simp [mul_smul, smul_sub]) rfl
  left_inv x := Prod.ext (by simp) rfl
  right_inv x := Prod.ext (by simp) rfl

/-- Evaluation of `carlsonShearEquiv v` at `x : Vℂ × ℂ`. -/
@[simp, grind =] theorem carlsonShearEquiv_apply (v : Vℂ) (x : Vℂ × ℂ) :
    carlsonShearEquiv v x = (x.1 - x.2 • v, x.2) := by rw [carlsonShearEquiv]; rfl

/-- Evaluation of `(carlsonShearEquiv v).symm` at `x : Vℂ × ℂ`. -/
@[simp, grind =] theorem carlsonShearEquiv_symm_apply (v : Vℂ) (x : Vℂ × ℂ) :
    (carlsonShearEquiv v).symm x = (x.1 + x.2 • v, x.2) := by rw [carlsonShearEquiv]; rfl

/-- Decreasing complex Hodge filtration $F_v^p = \{(w - c v, c) \mid w \in F^p V_{\mathbb{C}},\,
c \in F^p_{\mathbb{Z}(0)} \mathbb{C}\}$ of Carlson's extension on `Vℂ × ℂ`. -/
noncomputable def carlsonHodgeFiltration {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : HodgeStructure hℂ n) (v : Vℂ) (p : ℤ) : Submodule ℂ (Vℂ × ℂ) :=
  ((hs.F p).prod ((tate 0).F p)).map (carlsonShearEquiv v).toLinearMap

/-- Unfolding identity for `carlsonHodgeFiltration`. -/
theorem carlsonHodgeFiltration_def {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : HodgeStructure hℂ n) (v : Vℂ) (p : ℤ) :
    carlsonHodgeFiltration hs v p =
      ((hs.F p).prod ((tate 0).F p)).map (carlsonShearEquiv v).toLinearMap := by
  rw [carlsonHodgeFiltration]

/-- Membership criterion for `carlsonHodgeFiltration hs v p`. -/
@[simp, grind =] theorem mem_carlsonHodgeFiltration_iff {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : HodgeStructure hℂ n) (v : Vℂ) (p : ℤ) (x : Vℂ × ℂ) :
    x ∈ carlsonHodgeFiltration hs v p ↔
      ∃ w ∈ hs.F p, ∃ c ∈ (tate 0).F p, (w - c • v, c) = x := by
  rw [carlsonHodgeFiltration_def]
  exact ⟨fun ⟨⟨w, c⟩, ⟨hw, hc⟩, h⟩ ↦ ⟨w, hw, c, hc, by simpa using h⟩,
    fun ⟨w, hw, c, hc, h⟩ ↦ ⟨(w, c), ⟨hw, hc⟩, by simpa using h⟩⟩

private theorem carlsonHodgeFiltration_of_pos {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : HodgeStructure hℂ n) (v : Vℂ) {p : ℤ} (hp : 0 < p) :
    carlsonHodgeFiltration hs v p = (hs.F p).prod ⊥ := by
  ext ⟨x, c⟩
  rw [mem_carlsonHodgeFiltration_iff, tate_F, neg_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp)]
  refine ⟨fun ⟨w, hw, c', hc', heq⟩ ↦ ?_, fun ⟨hx, hc⟩ ↦ ?_⟩
  · have hc0 : c' = 0 := hc'; subst hc0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨by simpa using hw, Submodule.zero_mem _⟩
  · have hc0 : c = 0 := hc; subst hc0; exact ⟨x, hx, 0, Submodule.zero_mem _, by simp⟩

private theorem isHodgeBigrading_carlson (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    IsHodgeBigrading
      (IsBaseChange.prodMap ιℚ (Algebra.linearMap ℤ ℚ) hℚ (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap)
      (carlsonWeightFiltration Vℚ n) (carlsonHodgeFiltration hs v)
      (fun pq ↦ (((MixedHodgeStructure.ofPure hℚ hℂ hs).deligneSplittingFamily pq).prod
        ((tateMixed 0).deligneSplittingFamily pq)).map (carlsonShearEquiv v).toLinearMap) := by
  let h0 := (MixedHodgeStructure.ofPure hℚ hℂ hs).isHodgeBigrading_deligneSplittingFamily.prod
    (tateMixed 0).isHodgeBigrading_deligneSplittingFamily
  let τ := (carlsonShearEquiv v).toLinearMap
  have hWQ : ∀ k, ((MixedHodgeStructure.ofPure hℚ hℂ hs).WQ k).prod ((tateMixed 0).WQ k) =
      carlsonWeightFiltration Vℚ n k := fun k ↦ by
    rw [MixedHodgeStructure.ofPure_WQ, tateMixed_WQ, mul_zero, carlsonWeightFiltration]
    split_ifs with hkn hk0
    · rw [concentratedWeightFiltration_of_lt hkn,
        concentratedWeightFiltration_of_lt (by omega), Submodule.prod_bot]
    · rw [concentratedWeightFiltration_of_le (not_lt.mp hkn),
        concentratedWeightFiltration_of_lt hk0]
    · rw [concentratedWeightFiltration_of_le (not_lt.mp hkn),
        concentratedWeightFiltration_of_le (not_lt.mp hk0), Submodule.prod_top]
  have hshear_WC : ∀ k, (rationalToComplexSubmodule
      (IsBaseChange.prodMap ιℚ (Algebra.linearMap ℤ ℚ) hℚ (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap)
      (carlsonWeightFiltration Vℚ n k)).map τ =
      rationalToComplexSubmodule
        (IsBaseChange.prodMap ιℚ (Algebra.linearMap ℤ ℚ) hℚ (IsBaseChange.linearMap ℤ ℚ))
        (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap)
        (carlsonWeightFiltration Vℚ n k) := fun k ↦ by
    simp only [carlsonWeightFiltration]; split_ifs
    · rw [rationalToComplexSubmodule_bot, Submodule.map_bot]
    · rw [rationalToComplexSubmodule_prod hℚ hℂ (IsBaseChange.linearMap ℤ ℚ)
        isBaseChange_tateLatticeMap, rationalToComplexSubmodule_top, rationalToComplexSubmodule_bot]
      refine le_antisymm ?_ fun ⟨x, c⟩ ⟨_, hc⟩ ↦ ?_
      · rintro _ ⟨⟨x, c⟩, ⟨_, hc⟩, rfl⟩; have hc0 : c = 0 := hc; subst hc0
        exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩
      · have hc0 : c = 0 := hc; subst hc0
        exact ⟨(x, 0), ⟨Submodule.mem_top, Submodule.zero_mem _⟩, by simp [τ]⟩
    · rw [rationalToComplexSubmodule_top, Submodule.map_top, LinearMap.range_eq_top]
      exact (carlsonShearEquiv v).surjective
  refine ⟨fun pq ↦ ?_, fun k ↦ ?_, fun p ↦ ?_, fun pq ↦ ?_⟩
  · rw [disjoint_iff]
    have heq : (⨆ j, ⨆ (_ : j ≠ pq),
        (((MixedHodgeStructure.ofPure hℚ hℂ hs).deligneSplittingFamily j).prod
          ((tateMixed 0).deligneSplittingFamily j)).map τ) =
        (⨆ j, ⨆ (_ : j ≠ pq),
          ((MixedHodgeStructure.ofPure hℚ hℂ hs).deligneSplittingFamily j).prod
            ((tateMixed 0).deligneSplittingFamily j)).map τ := by
      rw [Submodule.map_iSup]; exact iSup_congr fun _ ↦ (Submodule.map_iSup _ _).symm
    rw [heq, ← Submodule.map_inf _ (carlsonShearEquiv v).injective,
      disjoint_iff.mp (h0.iSupIndep pq), Submodule.map_bot]
  · rw [← hshear_WC k, ← hWQ k, h0.rationalToComplexSubmodule_eq_iSup k, Submodule.map_iSup]
    exact iSup_congr fun _ ↦ Submodule.map_iSup _ _
  · rw [carlsonHodgeFiltration, ← tateMixed_F 0 p,
      ← congrFun (MixedHodgeStructure.ofPure_F hℚ hℂ hs) p, h0.F_eq_iSup p, Submodule.map_iSup]
    exact iSup_congr fun _ ↦ Submodule.map_iSup _ _
  · rintro _ ⟨_, ⟨⟨x, c⟩, ⟨hx, hc⟩, rfl⟩, rfl⟩
    have hconj0 := fun z hz ↦ h0.map_latticeConj_le pq ⟨z, hz, rfl⟩
    rw [hWQ] at hconj0; change latticeConj _ (x - c • v, c) ∈ _
    rw [latticeConj_prodMap hℂ isBaseChange_tateLatticeMap, map_sub, map_smulₛₗ,
      latticeConj_tateLatticeMap]
    by_cases h00 : pq = (0, 0)
    · subst h00
      have hmid : ∀ y : Vℂ, (y, (0 : ℂ)) ∈ rationalToComplexSubmodule
          (IsBaseChange.prodMap ιℚ (Algebra.linearMap ℤ ℚ) hℚ (IsBaseChange.linearMap ℤ ℚ))
          (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap)
          (carlsonWeightFiltration Vℚ n ((0 : ℤ) + 0 - 1)) := fun _ ↦ by
        simp only [carlsonWeightFiltration, show ¬ (0 : ℤ) + 0 - 1 < n by omega,
          show (0 : ℤ) + 0 - 1 < 0 by omega, ↓reduceIte,
          rationalToComplexSubmodule_prod hℚ hℂ (IsBaseChange.linearMap ℤ ℚ)
            isBaseChange_tateLatticeMap, rationalToComplexSubmodule_top,
          rationalToComplexSubmodule_bot]
        exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩
      have hc_conj := hconj0 (0, c) ⟨Submodule.zero_mem _, hc⟩
      rw [latticeConj_prodMap hℂ isBaseChange_tateLatticeMap, map_zero,
        latticeConj_tateLatticeMap] at hc_conj
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hc_conj
      have hw2 : w.2 = 0 := by
        simp only [carlsonWeightFiltration, show ¬ (0 : ℤ) + 0 - 1 < n by omega,
          show (0 : ℤ) + 0 - 1 < 0 by omega, ↓reduceIte,
          rationalToComplexSubmodule_prod hℚ hℂ (IsBaseChange.linearMap ℤ ℚ)
            isBaseChange_tateLatticeMap, rationalToComplexSubmodule_top,
          rationalToComplexSubmodule_bot] at hw
        exact hw.2
      have hu2 : u.2 = (starRingEnd ℂ) c := by
        have h2 : u.2 + w.2 = (starRingEnd ℂ) c := congrArg Prod.snd huw
        rwa [hw2, add_zero] at h2
      have htot : (latticeConj hℂ x - (starRingEnd ℂ) c • latticeConj hℂ v, (starRingEnd ℂ) c) =
          τ u + (latticeConj hℂ x - u.1 - (starRingEnd ℂ) c • latticeConj hℂ v + u.2 • v, 0) :=
        Prod.ext (by simp [τ, carlsonShearEquiv]; abel) (by simp [τ, carlsonShearEquiv, hu2])
      rw [htot]; exact Submodule.add_mem_sup ⟨u, hu, rfl⟩ (hmid _)
    · have hc0 : c = 0 := by
        have hdel : (tateMixed 0).deligneSplittingFamily pq = ⊥ := by
          rw [MixedHodgeStructure.deligneSplittingFamily_apply,
            ← (tateMixed 0).hodgeNumber_eq_zero_iff, tateMixed_hodgeNumber, neg_zero]
          exact ite_eq_right_iff.mpr fun ⟨hp, hq⟩ ↦ absurd (Prod.ext hp hq) h00
        have hc' : c ∈ (tateMixed 0).deligneSplittingFamily pq := hc
        rwa [hdel, Submodule.mem_bot] at hc'
      subst hc0; simp only [zero_smul, sub_zero, map_zero]
      have hx_conj := hconj0 (x, 0) ⟨hx, Submodule.zero_mem _⟩
      rw [latticeConj_prodMap hℂ isBaseChange_tateLatticeMap, map_zero] at hx_conj
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hx_conj
      have htau_eq : (latticeConj hℂ x, (0 : ℂ)) = τ u + τ w := by
        rw [← map_add, huw]; simp [τ, carlsonShearEquiv]
      rw [htau_eq]; exact Submodule.add_mem_sup ⟨u, hu, rfl⟩ (hshear_WC _ ▸ ⟨w, hw, rfl⟩)

/-- **Carlson's mixed Hodge extension** $M_v = (W_\bullet, F_v^\bullet)$ on
`(Vℤ × ℤ, Vℚ × ℚ, Vℂ × ℂ)` attached to `hs` (`n ≤ -1`) and `v : Vℂ`. -/
noncomputable def carlsonExtension (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    MixedHodgeStructure
      (IsBaseChange.prodMap ιℚ (Algebra.linearMap ℤ ℚ) hℚ (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap) :=
  MixedHodgeStructure.ofIsHodgeBigrading (isHodgeBigrading_carlson hℚ hℂ hs hn v)
    ⟨0, carlsonWeightFiltration_of_nonneg hn le_rfl⟩
    ⟨n - 1, carlsonWeightFiltration_of_lt (by omega)⟩
    (by
      obtain ⟨p, hp⟩ := hs.F_top; refine ⟨min p 0, ?_⟩
      rw [carlsonHodgeFiltration_def, hs.F_eq_top_of_le hp (min_le_left _ _),
        show (tate 0).F (min p 0) = ⊤ by simp [tate_F, min_le_right p 0], Submodule.prod_top,
        Submodule.map_top, LinearMap.range_eq_top]
      exact (carlsonShearEquiv v).surjective)
    (by
      obtain ⟨p, hp⟩ := hs.F_bot
      exact ⟨max p 1, by rw [carlsonHodgeFiltration_of_pos hs v (by omega),
        hs.F_eq_bot_of_le hp (le_max_left _ _), Submodule.prod_bot]⟩)

/-- The rational weight filtration of `carlsonExtension` is `carlsonWeightFiltration Vℚ n`. -/
@[simp] theorem carlsonExtension_WQ (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    (carlsonExtension hℚ hℂ hs hn v).WQ = carlsonWeightFiltration Vℚ n := by
  rw [carlsonExtension, MixedHodgeStructure.ofIsHodgeBigrading_WQ]

/-- The Hodge filtration of `carlsonExtension` is `carlsonHodgeFiltration hs v`. -/
@[simp] theorem carlsonExtension_F (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    (carlsonExtension hℚ hℂ hs hn v).F = carlsonHodgeFiltration hs v := by
  rw [carlsonExtension, MixedHodgeStructure.ofIsHodgeBigrading_F]

/-- Canonical mixed Hodge inclusion $\iota : H \to M_v$ (`x ↦ (x, 0)`). -/
noncomputable def carlsonInl (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hℚ hℂ hs)
      (carlsonExtension hℚ hℂ hs hn v) where
  toRatLinearMap := LinearMap.inl ℚ Vℚ ℚ
  map_mem_WQ k x hx := by
    rw [MixedHodgeStructure.ofPure_WQ] at hx
    rcases lt_or_ge k n with hkn | hkn
    · rw [concentratedWeightFiltration_of_lt hkn, Submodule.mem_bot] at hx
      subst hx; exact Submodule.zero_mem _
    · rw [carlsonExtension_WQ, carlsonWeightFiltration_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hkn)]
      split_ifs <;> [exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩; exact Submodule.mem_top]
  map_mem_F p x hx := by
    rw [MixedHodgeStructure.ofPure_F] at hx
    rw [rationalMapToComplex_inl hℚ hℂ (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap,
      carlsonExtension_F, mem_carlsonHodgeFiltration_iff]
    exact ⟨x, hx, 0, Submodule.zero_mem _, by simp⟩

/-- The underlying rational linear map of `carlsonInl` is `LinearMap.inl ℚ Vℚ ℚ`. -/
@[simp, grind =] theorem carlsonInl_toRatLinearMap (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    (carlsonInl hℚ hℂ hs hn v).toRatLinearMap = LinearMap.inl ℚ Vℚ ℚ := by rw [carlsonInl]

/-- Evaluation of `carlsonInl` on complex vectors `x : Vℂ`. -/
@[simp, grind =] theorem carlsonInl_apply (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v x : Vℂ) :
    carlsonInl hℚ hℂ hs hn v x = (x, 0) := by
  rw [show carlsonInl hℚ hℂ hs hn v x = (carlsonInl hℚ hℂ hs hn v).toLinearMap x from rfl,
    MixedHodgeStructure.Hom.toLinearMap_def, carlsonInl_toRatLinearMap,
    rationalMapToComplex_inl hℚ hℂ (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap]
  rfl

/-- Canonical mixed Hodge projection $\pi : M_v \to \mathbb{Z}(0)$ (`(x, q) ↦ q`). -/
noncomputable def carlsonSnd (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    MixedHodgeStructure.Hom (carlsonExtension hℚ hℂ hs hn v) (tateMixed 0) where
  toRatLinearMap := LinearMap.snd ℚ Vℚ ℚ
  map_mem_WQ k x hx := by
    rw [tateMixed_WQ, mul_zero]
    rcases lt_or_ge k 0 with hk0 | hk0
    · rw [concentratedWeightFiltration_of_lt hk0, Submodule.mem_bot]
      rw [carlsonExtension_WQ, carlsonWeightFiltration_def] at hx
      split_ifs at hx with hkn
      · exact (Prod.ext_iff.mp ((Submodule.mem_bot _).mp hx)).2
      · exact hx.2
    · rw [concentratedWeightFiltration_of_le hk0]; exact Submodule.mem_top
  map_mem_F p x hx := by
    rw [tateMixed_F,
      rationalMapToComplex_snd hℚ hℂ (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap]
    rw [carlsonExtension_F, mem_carlsonHodgeFiltration_iff] at hx
    obtain ⟨_, _, c, hc, rfl⟩ := hx; exact hc

/-- The underlying rational linear map of `carlsonSnd` is `LinearMap.snd ℚ Vℚ ℚ`. -/
@[simp, grind =] theorem carlsonSnd_toRatLinearMap (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    (carlsonSnd hℚ hℂ hs hn v).toRatLinearMap = LinearMap.snd ℚ Vℚ ℚ := by rw [carlsonSnd]

/-- Evaluation of `carlsonSnd` on complex vectors `x : Vℂ × ℂ`. -/
@[simp, grind =] theorem carlsonSnd_apply (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) (x : Vℂ × ℂ) :
    carlsonSnd hℚ hℂ hs hn v x = x.2 := by
  rw [show carlsonSnd hℚ hℂ hs hn v x = (carlsonSnd hℚ hℂ hs hn v).toLinearMap x from rfl,
    MixedHodgeStructure.Hom.toLinearMap_def, carlsonSnd_toRatLinearMap,
    rationalMapToComplex_snd hℚ hℂ (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap]
  rfl

/-- Exactness at `M_v`: the composite `carlsonSnd ∘ carlsonInl` is zero. -/
@[simp] theorem carlsonSnd_comp_carlsonInl (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    (carlsonSnd hℚ hℂ hs hn v).comp (carlsonInl hℚ hℂ hs hn v) = 0 := by ext x; simp

private def intShearEquiv (l : Vℤ) : (Vℤ × ℤ) ≃ₗ[ℤ] (Vℤ × ℤ) where
  toFun y := (y.1 + y.2 • l, y.2)
  invFun y := (y.1 - y.2 • l, y.2)
  map_add' x y := Prod.ext (by simp [add_smul]; abel) rfl
  map_smul' m y := Prod.ext (by simp [mul_smul, smul_add]) rfl
  left_inv y := Prod.ext (by simp) rfl
  right_inv y := Prod.ext (by simp) rfl

private theorem integralMapToComplex_framed_apply (hℂ : IsBaseChange ℂ ιℂ)
    {Φ : (Vℤ × ℤ) ≃ₗ[ℤ] (Vℤ × ℤ)} (hfix : ∀ x : Vℤ, Φ (x, 0) = (x, 0))
    (hsnd : ∀ y : Vℤ × ℤ, (Φ y).2 = y.2) (z : Vℂ × ℂ) :
    integralMapToComplex (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap)
        (ιℂ.prodMap tateLatticeMap) Φ.toLinearMap z =
      (z.1 + z.2 • ιℂ (Φ (0, 1)).1, z.2) := by
  let ψ : (Vℂ × ℂ) →ₗ[ℂ] (Vℂ × ℂ) :=
    { toFun := fun z ↦ (z.1 + z.2 • ιℂ (Φ (0, 1)).1, z.2)
      map_add' := fun x y ↦ Prod.ext (by simp [add_smul]; abel) rfl
      map_smul' := fun c x ↦ Prod.ext (by simp [mul_smul, smul_add]) rfl }
  refine DFunLike.congr_fun ((IsBaseChange.prodMap ιℂ tateLatticeMap hℂ
    isBaseChange_tateLatticeMap).algHom_ext _ ψ fun ⟨x, m⟩ ↦ ?_) z
  rw [integralMapToComplex_apply_ι, LinearEquiv.coe_coe]
  have hΦ : Φ (x, m) = (x + m • (Φ (0, 1)).1, m) := by
    calc Φ (x, m) = Φ ((x, 0) + m • ((0 : Vℤ), (1 : ℤ))) := congrArg Φ (by ext <;> simp)
      _ = (x, 0) + m • Φ (0, 1) := by rw [map_add, map_zsmul, hfix x]
      _ = (x + m • (Φ (0, 1)).1, m) := Prod.ext (by simp) (by simp [hsnd (0, 1)])
  rw [hΦ]
  exact Prod.ext (by simp [ψ, map_add, Algebra.linearMap_apply, ← Int.cast_smul_eq_zsmul ℂ])
    (by simp [ψ])

/-- **Carlson's framed integral isomorphism criterion**: `v₁, v₂ : Vℂ` yield integrally isomorphic
framed extensions of `ℤ(0)` by `hs` iff `v₁ - v₂ ∈ intermediateJacobianSubgroup hℂ hs 0`. -/
theorem exists_framedIntEquiv_carlsonExtension_iff (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v₁ v₂ : Vℂ) :
    (∃ Φ : (Vℤ × ℤ) ≃ₗ[ℤ] (Vℤ × ℤ),
        (∀ x : Vℤ, Φ (x, 0) = (x, 0)) ∧ (∀ y : Vℤ × ℤ, (Φ y).2 = y.2) ∧
        ∀ p : ℤ,
          ((carlsonExtension hℚ hℂ hs hn v₁).F p).map
            (integralMapToComplex
              (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap)
              (ιℂ.prodMap tateLatticeMap) Φ.toLinearMap) =
          (carlsonExtension hℚ hℂ hs hn v₂).F p) ↔
      v₁ - v₂ ∈ intermediateJacobianSubgroup hℂ hs 0 := by
  refine ⟨fun ⟨Φ, hfix, hsnd, hF⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hm : (-v₁, (1 : ℂ)) ∈ (carlsonExtension hℚ hℂ hs hn v₁).F 0 := by
      rw [carlsonExtension_F, mem_carlsonHodgeFiltration_iff]
      exact ⟨0, (hs.F 0).zero_mem, 1, by simp [tate_F], by simp⟩
    have himg : integralMapToComplex
        (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap)
        (ιℂ.prodMap tateLatticeMap) Φ.toLinearMap (-v₁, 1) ∈
        (carlsonExtension hℚ hℂ hs hn v₂).F 0 := hF 0 ▸ Submodule.mem_map_of_mem hm
    rw [integralMapToComplex_framed_apply hℂ hfix hsnd, one_smul, carlsonExtension_F,
      mem_carlsonHodgeFiltration_iff] at himg
    obtain ⟨w, hw, c, _, heq⟩ := himg; obtain ⟨hfst, rfl⟩ := Prod.mk.inj heq
    rw [one_smul] at hfst; rw [mem_intermediateJacobianSubgroup_iff]
    refine ⟨-w, (hs.F 0).neg_mem hw, (Φ (0, 1)).1, ?_⟩
    have hfst' : w - v₂ = -v₁ + ιℂ (Φ (0, 1)).1 := hfst
    calc -w + ιℂ (Φ (0, 1)).1 = -(w - v₂) - v₂ + ιℂ (Φ (0, 1)).1 := by abel
      _ = -(-v₁ + ιℂ (Φ (0, 1)).1) - v₂ + ιℂ (Φ (0, 1)).1 := by rw [hfst']
      _ = v₁ - v₂ := by abel
  · rw [mem_intermediateJacobianSubgroup_iff] at hmem; obtain ⟨u, hu, l, hul⟩ := hmem
    have hfix : ∀ x : Vℤ, intShearEquiv l (x, 0) = (x, 0) := fun x ↦ by ext <;> simp [intShearEquiv]
    have hsnd : ∀ y : Vℤ × ℤ, (intShearEquiv l y).2 = y.2 := fun _ ↦ rfl
    have hl0 : (intShearEquiv l (0, 1)).1 = l := by simp [intShearEquiv]
    refine ⟨intShearEquiv l, hfix, hsnd, fun p ↦ ?_⟩
    rw [carlsonExtension_F, carlsonExtension_F]
    rcases lt_or_ge 0 p with hp | hp
    · rw [carlsonHodgeFiltration_of_pos hs v₁ hp, carlsonHodgeFiltration_of_pos hs v₂ hp]
      refine le_antisymm ?_ ?_
      · rintro _ ⟨⟨w, c⟩, ⟨hw, hc⟩, rfl⟩; have hc0 : c = 0 := hc; subst hc0
        rw [integralMapToComplex_framed_apply hℂ hfix hsnd, zero_smul, add_zero]
        exact ⟨hw, Submodule.zero_mem _⟩
      · rintro ⟨w, c⟩ ⟨hw, hc⟩; have hc0 : c = 0 := hc; subst hc0
        exact ⟨(w, 0), ⟨hw, Submodule.zero_mem _⟩, by
          rw [integralMapToComplex_framed_apply hℂ hfix hsnd, zero_smul, add_zero]⟩
    · have hu_p : u ∈ hs.F p := hs.F_antitone hp hu
      have hv1 : u + v₂ = v₁ - ιℂ l := by
        calc u + v₂ = (u + ιℂ l) + v₂ - ιℂ l := by abel
          _ = (v₁ - v₂) + v₂ - ιℂ l := by rw [hul]
          _ = v₁ - ιℂ l := by abel
      have hv2 : u - v₁ + ιℂ l = -v₂ := by
        calc u - v₁ + ιℂ l = (u + ιℂ l) - v₁ := by abel
          _ = (v₁ - v₂) - v₁ := by rw [hul]
          _ = -v₂ := by abel
      refine le_antisymm ?_ fun y hy ↦ ?_
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨w, hw, c, hc, rfl⟩ := (mem_carlsonHodgeFiltration_iff hs v₁ p y).mp hy
        rw [integralMapToComplex_framed_apply hℂ hfix hsnd, hl0, mem_carlsonHodgeFiltration_iff]
        refine ⟨w - c • u, Submodule.sub_mem _ hw ((hs.F p).smul_mem c hu_p), c, hc,
          Prod.ext ?_ rfl⟩
        calc (w - c • u) - c • v₂ = w - c • (u + v₂) := by rw [smul_add]; abel
          _ = w - c • (v₁ - ιℂ l) := by rw [hv1]
          _ = w - c • v₁ + c • ιℂ l := by rw [smul_sub]; abel
      · obtain ⟨w, hw, c, hc, rfl⟩ := (mem_carlsonHodgeFiltration_iff hs v₂ p y).mp hy
        refine ⟨(w + c • u - c • v₁, c), (mem_carlsonHodgeFiltration_iff hs v₁ p _).mpr
          ⟨w + c • u, Submodule.add_mem _ hw ((hs.F p).smul_mem c hu_p), c, hc, rfl⟩, ?_⟩
        rw [integralMapToComplex_framed_apply hℂ hfix hsnd, hl0]; refine Prod.ext ?_ rfl
        calc w + c • u - c • v₁ + c • ιℂ l = w + c • (u - v₁ + ιℂ l) := by
              rw [smul_add, smul_sub]; abel
          _ = w + c • (-v₂) := by rw [hv2]
          _ = w - c • v₂ := by rw [smul_neg, sub_eq_add_neg]

/-- Quotient-group form of Carlson's framed isomorphism criterion in $J^0(H)$. -/
theorem exists_framedIntEquiv_carlsonExtension_iff_intermediateJacobianMk_eq
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n)
    (hn : n ≤ -1) (v₁ v₂ : Vℂ) :
    (∃ Φ : (Vℤ × ℤ) ≃ₗ[ℤ] (Vℤ × ℤ),
        (∀ x : Vℤ, Φ (x, 0) = (x, 0)) ∧ (∀ y : Vℤ × ℤ, (Φ y).2 = y.2) ∧
        ∀ p : ℤ,
          ((carlsonExtension hℚ hℂ hs hn v₁).F p).map
            (integralMapToComplex
              (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap)
              (ιℂ.prodMap tateLatticeMap) Φ.toLinearMap) =
          (carlsonExtension hℚ hℂ hs hn v₂).F p) ↔
      intermediateJacobianMk hℂ hs 0 v₁ = intermediateJacobianMk hℂ hs 0 v₂ := by
  rw [exists_framedIntEquiv_carlsonExtension_iff, intermediateJacobianMk_eq_iff]

/-- Framed integral triviality criterion ($v_2 = 0$): `M_v` is integrally trivial iff
`intermediateJacobianMk hℂ hs 0 v = 0`. -/
theorem exists_framedIntEquiv_carlsonExtension_zero_iff (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    (∃ Φ : (Vℤ × ℤ) ≃ₗ[ℤ] (Vℤ × ℤ),
        (∀ x : Vℤ, Φ (x, 0) = (x, 0)) ∧ (∀ y : Vℤ × ℤ, (Φ y).2 = y.2) ∧
        ∀ p : ℤ,
          ((carlsonExtension hℚ hℂ hs hn v).F p).map
            (integralMapToComplex
              (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap)
              (ιℂ.prodMap tateLatticeMap) Φ.toLinearMap) =
          (carlsonExtension hℚ hℂ hs hn 0).F p) ↔
      intermediateJacobianMk hℂ hs 0 v = 0 := by
  rw [exists_framedIntEquiv_carlsonExtension_iff_intermediateJacobianMk_eq, map_zero]

private theorem rationalToComplexMap_tate_apply (q : ℚ) :
    rationalToComplexMap (IsBaseChange.linearMap ℤ ℚ) tateLatticeMap q = (q : ℂ) := by
  let φ : ℚ →+ ℂ :=
    (rationalToComplexMap (IsBaseChange.linearMap ℤ ℚ) tateLatticeMap).toAddMonoidHom
  have hint : ∀ m : ℤ, φ m = (m : ℂ) := fun m ↦ by
    simpa [φ] using rationalToComplexMap_apply_ι (IsBaseChange.linearMap ℤ ℚ) tateLatticeMap m
  have hden : (q.den : ℂ) * φ q = (q.num : ℂ) := by
    have hmul : (q.den : ℕ) • φ q = φ ((q.den : ℕ) • q) := (map_nsmul φ q.den q).symm
    have hq_eq : (q.den : ℕ) • q = (q.num : ℚ) := by
      rw [nsmul_eq_mul, mul_comm]; exact Rat.mul_den_eq_num q
    rw [hq_eq, hint q.num] at hmul; simpa [nsmul_eq_mul] using hmul
  rw [Rat.cast_def]
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr q.den_nz) (by rw [mul_comm]; exact hden)

private theorem rationalMapToComplex_tate_to_prod_apply (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (f : ℚ →ₗ[ℚ] Vℚ × ℚ) (z : ℂ) :
    rationalMapToComplex (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (IsBaseChange.prodMap ιℚ (Algebra.linearMap ℤ ℚ) hℚ (IsBaseChange.linearMap ℤ ℚ))
        (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap) f z =
      (z • rationalToComplexMap hℚ ιℂ (f 1).1, z * ((f 1).2 : ℂ)) := by
  have hz : z = z • rationalToComplexMap (IsBaseChange.linearMap ℤ ℚ) tateLatticeMap 1 := by
    rw [rationalToComplexMap_tate_apply, Rat.cast_one, smul_eq_mul, mul_one]
  conv_lhs => rw [hz]
  rw [map_smul, rationalMapToComplex_rationalToComplexMap,
    rationalToComplexMap_prodMap hℚ (IsBaseChange.linearMap ℤ ℚ)]
  ext <;> simp [rationalToComplexMap_tate_apply, smul_eq_mul]

/-- **Carlson's rational splitting criterion**: `carlsonSnd : M_v → ℤ(0)` admits a mixed-Hodge
section `s` iff $v \in F^0 V_{\mathbb{C}} + \iota_{\mathbb{Q}, \mathbb{C}}(V_{\mathbb{Q}})$. -/
theorem exists_section_carlsonSnd_iff (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (hn : n ≤ -1) (v : Vℂ) :
    (∃ s : MixedHodgeStructure.Hom (tateMixed 0) (carlsonExtension hℚ hℂ hs hn v),
        (carlsonSnd hℚ hℂ hs hn v).comp s = MixedHodgeStructure.Hom.id (tateMixed 0)) ↔
      v ∈ (hs.F 0).toAddSubgroup ⊔ (rationalToComplexMap hℚ ιℂ).toAddMonoidHom.range := by
  refine ⟨fun ⟨s, hs_sec⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hsnd1 : (s.toRatLinearMap 1).2 = 1 := by
      simpa using DFunLike.congr_fun (congrArg MixedHodgeStructure.Hom.toRatLinearMap hs_sec) 1
    have hsF := s.map_mem_F 0 1 (by rw [tateMixed_F]; simp [tate_F])
    rw [rationalMapToComplex_tate_to_prod_apply hℚ hℂ, hsnd1, one_smul, Rat.cast_one,
      mul_one, carlsonExtension_F, mem_carlsonHodgeFiltration_iff] at hsF
    obtain ⟨w, hw, c, _, heq⟩ := hsF; obtain ⟨hfst, rfl⟩ := Prod.mk.inj heq
    rw [one_smul] at hfst; rw [AddSubgroup.mem_sup]
    refine ⟨w, hw, -rationalToComplexMap hℚ ιℂ (s.toRatLinearMap 1).1,
      ⟨-(s.toRatLinearMap 1).1, map_neg _ _⟩, ?_⟩
    have hfst' : w - v = rationalToComplexMap hℚ ιℂ (s.toRatLinearMap 1).1 := hfst
    calc w + -rationalToComplexMap hℚ ιℂ (s.toRatLinearMap 1).1 = w - (w - v) := by
          rw [← hfst']; abel
      _ = v := by abel
  · rw [AddSubgroup.mem_sup] at hmem; obtain ⟨w, hw, _, ⟨x₀, rfl⟩, hwx⟩ := hmem
    have hwx' : w - v = -rationalToComplexMap hℚ ιℂ x₀ := by
      have hwx_val : w + rationalToComplexMap hℚ ιℂ x₀ = v := hwx
      calc w - v = w - (w + rationalToComplexMap hℚ ιℂ x₀) := by rw [hwx_val]
        _ = -rationalToComplexMap hℚ ιℂ x₀ := by abel
    let f : ℚ →ₗ[ℚ] Vℚ × ℚ := (LinearMap.toSpanSingleton ℚ Vℚ (-x₀)).prod LinearMap.id
    refine ⟨{
      toRatLinearMap := f
      map_mem_WQ := fun k q hq ↦ by
        rw [tateMixed_WQ, mul_zero] at hq
        rcases lt_or_ge k 0 with hk0 | hk0
        · rw [concentratedWeightFiltration_of_lt hk0, Submodule.mem_bot] at hq
          subst hq; rw [map_zero]; exact Submodule.zero_mem _
        · rw [carlsonExtension_WQ, carlsonWeightFiltration_of_nonneg hn hk0]
          exact Submodule.mem_top
      map_mem_F := fun p z hz ↦ by
        rw [tateMixed_F, tate_F, neg_zero] at hz
        rw [rationalMapToComplex_tate_to_prod_apply hℚ hℂ, show (f 1).1 = -x₀ by simp [f],
          show (f 1).2 = 1 by simp [f], map_neg, Rat.cast_one, mul_one, carlsonExtension_F,
          mem_carlsonHodgeFiltration_iff]
        split_ifs at hz with hp0
        · refine ⟨z • w, (hs.F p).smul_mem z (hs.F_antitone hp0 hw), z,
            by simp [tate_F, hp0], Prod.ext (by rw [← smul_sub, hwx', smul_neg]) rfl⟩
        · have hz0 : z = 0 := hz; subst hz0
          exact ⟨0, (hs.F p).zero_mem, 0, Submodule.zero_mem _, by simp⟩ }, by ext q; simp [f]⟩

/-! ### 2. Nontrivial witnesses on `tate 1` -/

/-- On `tate 1` (weight `-2 ≤ -1`), `v = Complex.I` gives a Carlson extension with **no** rational
mixed-Hodge section of `carlsonSnd`. -/
theorem not_exists_section_carlsonSnd_tate_one_I :
    ¬ ∃ s : MixedHodgeStructure.Hom (tateMixed 0)
        (carlsonExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
          (tate 1) (by decide) Complex.I),
      (carlsonSnd (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (tate 1) (by decide) Complex.I).comp s = MixedHodgeStructure.Hom.id (tateMixed 0) := by
  rw [exists_section_carlsonSnd_iff]; intro hmem; rw [AddSubgroup.mem_sup] at hmem
  obtain ⟨w, hw, _, ⟨q, hq⟩, heq⟩ := hmem
  have hw0 : w = 0 := by
    have hw' : w ∈ (tate 1).F 0 := hw
    rwa [show (tate 1).F 0 = ⊥ by simp [tate_F], Submodule.mem_bot] at hw'
  subst hw0; rw [zero_add] at heq
  change rationalToComplexMap (IsBaseChange.linearMap ℤ ℚ) tateLatticeMap q = _ at hq
  rw [rationalToComplexMap_tate_apply] at hq
  have him := congrArg Complex.im (hq.trans heq); simp at him

/-- On `tate 1` (weight `-2 ≤ -1`), `v = (1 / 2 : ℂ)` yields a Carlson extension that **splits
rationally** yet is **integrally non-trivial** (`intermediateJacobianMk ... (1 / 2) ≠ 0`). -/
theorem exists_section_and_not_framedIntEquiv_carlsonExtension_tate_one_half :
    (∃ s : MixedHodgeStructure.Hom (tateMixed 0)
        (carlsonExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
          (tate 1) (by decide) (1 / 2 : ℂ)),
      (carlsonSnd (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (tate 1) (by decide) (1 / 2 : ℂ)).comp s = MixedHodgeStructure.Hom.id (tateMixed 0)) ∧
    intermediateJacobianMk isBaseChange_tateLatticeMap (tate 1) 0 (1 / 2 : ℂ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [exists_section_carlsonSnd_iff, AddSubgroup.mem_sup]
    refine ⟨0, (tate 1).F 0 |>.zero_mem, (1 / 2 : ℂ), ⟨(1 / 2 : ℚ), ?_⟩, zero_add _⟩
    change rationalToComplexMap (IsBaseChange.linearMap ℤ ℚ) tateLatticeMap (1 / 2 : ℚ) = _
    rw [rationalToComplexMap_tate_apply]; push_cast; rfl
  · rw [ne_eq, intermediateJacobianMk_eq_zero_iff, mem_intermediateJacobianSubgroup_iff]
    rintro ⟨w, hw, m, hm⟩
    have hw0 : w = 0 := by rwa [show (tate 1).F 0 = ⊥ by simp [tate_F], Submodule.mem_bot] at hw
    subst hw0; rw [zero_add, Algebra.linearMap_apply, eq_intCast] at hm
    have hre := congrArg Complex.re hm; norm_num [Complex.intCast_re] at hre
    have hmul : 2 * (m : ℝ) = 1 := by rw [hre]; norm_num
    have hint : 2 * m = 1 := Int.cast_injective (α := ℝ) (by exact_mod_cast hmul)
    omega
end CarlsonExtension
end TauCeti.Hodge
