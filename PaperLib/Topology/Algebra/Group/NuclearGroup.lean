/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.ZMod
public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.Algebra.Group.Schwartz.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import PaperLib.Topology.Algebra.Group.ComfortRoss
import PaperLib.Topology.Algebra.Group.VectorSplitting

/-!
# Banaszczyk Nuclear Groups: Kolmogorov Diameters, Permanence, and Witnesses

Building on the canonical Banaszczyk nuclear abelian group class `IsNuclearGroup` and the
Kolmogorov diameter bound `Submodule.KolmogorovDiamLe` in
`PaperLib.Topology.Algebra.Group.Schwartz.Basic`, this module develops `ℝ≥0∞`-valued Kolmogorov
diameters, permanence under open subgroups and arbitrary products, and nuclearity of precompact and
locally compact Hausdorff abelian groups. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Submodule.kolmogorovDiameter`: the `ℝ≥0∞`-valued $k$-th Kolmogorov diameter $d_k(X, Y)$
  of $X \subseteq E$ relative to $Y \subseteq E$ defined from `Submodule.KolmogorovDiamLe`.

## Main results

* `Submodule.kolmogorovDiameter_le_iff`, `Submodule.kolmogorovDiameter_le_of_kolmogorovDiamLe`,
  `Submodule.kolmogorovDiameter_le_ofReal_iff`, `Submodule.kolmogorovDiameter_mono`, and
  `isNuclearGroup_iff_kolmogorovDiameter`: basic API and `ℝ≥0∞` Kolmogorov-diameter
  characterization of `IsNuclearGroup`.
* `IsNuclearGroup.of_openSubgroup`, `IsNuclearGroup.pi`, `instIsNuclearGroupPi`,
  `IsNuclearGroup.prod`, `instIsNuclearGroupProd`: permanence of `IsNuclearGroup` under open
  subgroups, arbitrary Tychonoff products, and binary products.
* `IsNuclearGroup.of_isPrecompact`, `IsNuclearGroup.of_locallyCompactSpace`: nuclearity of
  precompact abelian topological groups and locally compact Hausdorff abelian groups.
* `isNuclearGroup_unitAddCircle`, `instIsNuclearGroupUnitAddCircle`,
  `isNuclearGroup_pi_nat_real`, `isNuclearGroup_pi_nat_zmod_two`: concrete nuclearity witnesses
  for `UnitAddCircle`, `ℕ → ℝ`, and `ℕ → ZMod 2`.

## References

* W. Banaszczyk, *Additive Subgroups of Topological Vector Spaces*, Lecture Notes in
  Mathematics **1466**, Springer, Berlin, 1991, Chapter 7, `doi:10.1007/bfb0089147`.
* L. Außenhofer, *Contributions to the duality theory of abelian topological groups and to the
  theory of nuclear groups*, Dissertationes Math. **384** (1999), Zbl `0953.22001`.

## Tags

nuclear group, Kolmogorov diameter, topological abelian group, Tychonoff product,
locally compact abelian group, precompact group
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalAddGroup
open scoped ENNReal Pointwise

universe u v w

/-! ### Section 1: Kolmogorov Diameters in `ℝ≥0∞` and Witness Bridges -/

namespace Submodule

/-- The **$k$-th Kolmogorov diameter** $d_k(X, Y) \in [0, \infty]$ of a subset $X \subseteq E$
relative to $Y \subseteq E$, defined in `ℝ≥0∞` from `Submodule.KolmogorovDiamLe`. -/
@[expose] def kolmogorovDiameter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X Y : Set E) (k : ℕ) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r ≤ t ∧ KolmogorovDiamLe X Y k r}

/-- Definitional unfolding of `Submodule.kolmogorovDiameter`. -/
theorem kolmogorovDiameter_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X Y : Set E) (k : ℕ) :
    kolmogorovDiameter X Y k =
      sInf {t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r ≤ t ∧ KolmogorovDiamLe X Y k r} :=
  rfl

/-- Upper-bound characterization of `Submodule.kolmogorovDiameter` in `ℝ≥0∞`. -/
theorem kolmogorovDiameter_le_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X Y : Set E) (k : ℕ) (u : ℝ≥0∞) :
    kolmogorovDiameter X Y k ≤ u ↔
      ∀ v : ℝ≥0∞, u < v →
        ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r < v ∧ KolmogorovDiamLe X Y k r := by
  let S : Set ℝ≥0∞ :=
    {t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r ≤ t ∧ KolmogorovDiamLe X Y k r}
  change sInf S ≤ u ↔ _
  constructor
  · intro hle v hv
    obtain ⟨t, htS, htv⟩ := sInf_lt_iff.mp (hle.trans_lt hv)
    rcases htS with ⟨r, hr, hrt, hkb⟩
    exact ⟨r, hr, hrt.trans_lt htv, hkb⟩
  · intro hall
    by_contra hnot
    obtain ⟨r, hr, hrlt, hkb⟩ := hall (sInf S) (lt_of_not_ge hnot)
    exact not_lt_of_ge (sInf_le (⟨r, hr, le_rfl, hkb⟩ : ENNReal.ofReal r ∈ S)) hrlt

/-- Any `Submodule.KolmogorovDiamLe X Y k r` with `0 ≤ r` yields
`kolmogorovDiameter X Y k ≤ ENNReal.ofReal r`. -/
theorem kolmogorovDiameter_le_of_kolmogorovDiamLe {E : Type*} [AddCommGroup E]
    [Module ℝ E] {X Y : Set E} {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : KolmogorovDiamLe X Y k r) :
    kolmogorovDiameter X Y k ≤ ENNReal.ofReal r :=
  sInf_le ⟨r, hr, le_rfl, h⟩

/-- When `0 ≤ r` and `Y` is balanced, `kolmogorovDiameter X Y k ≤ ENNReal.ofReal r` is
equivalent to `Submodule.KolmogorovDiamLe X Y k r`. -/
theorem kolmogorovDiameter_le_ofReal_iff {E : Type*} [AddCommGroup E]
    [Module ℝ E] {X Y : Set E} (hY : Balanced ℝ Y) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    kolmogorovDiameter X Y k ≤ ENNReal.ofReal r ↔ KolmogorovDiamLe X Y k r := by
  refine ⟨fun hle ε hε ↦ ?_, kolmogorovDiameter_le_of_kolmogorovDiamLe hr⟩
  have hlt_enn : ENNReal.ofReal r < ENNReal.ofReal (r + ε / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨r', hr'0, hr'lt, hkd⟩ := (kolmogorovDiameter_le_iff X Y k _).mp hle _ hlt_enn
  have hr'_lt : r' < r + ε / 2 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hr'lt
  obtain ⟨L, hLfin, hLrk, hsub⟩ := hkd (ε / 2) (half_pos hε)
  refine ⟨L, hLfin, hLrk, hsub.trans (Set.add_subset_add Subset.rfl (hY.smul_mono ?_))⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith

/-- Monotonicity of `Submodule.kolmogorovDiameter` when `Y'` is balanced. -/
theorem kolmogorovDiameter_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X X' Y Y' : Set E} (hY' : Balanced ℝ Y') {k₁ k₂ : ℕ}
    (hX : X' ⊆ X) (hY : Y ⊆ Y') (hk : k₁ ≤ k₂) :
    kolmogorovDiameter X' Y' k₂ ≤ kolmogorovDiameter X Y k₁ :=
  sInf_le_sInf fun _ ⟨r, hr, hrt, hkd⟩ ↦ ⟨r, hr, hrt, hkd.mono hX hY hY' hk hr le_rfl⟩

end Submodule

/-- Equivalence between `_root_.IsNuclearGroup` and the `ℝ≥0∞`-valued Kolmogorov-diameter
decay condition `Submodule.kolmogorovDiameter X Y k ≤ ENNReal.ofReal (c / k)`. -/
theorem isNuclearGroup_iff_kolmogorovDiameter (G : Type u) [AddCommGroup G] [TopologicalSpace G] :
    IsNuclearGroup G ↔
      ∀ U ∈ 𝓝 (0 : G), ∀ c : ℝ, 0 < c →
        ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E)
          (X Y : Set E) (K : AddSubgroup E) (φ : K →+ G),
          Convex ℝ X ∧ Balanced ℝ X ∧ Convex ℝ Y ∧ Balanced ℝ Y ∧
          (∀ k : ℕ, 1 ≤ k →
            Submodule.kolmogorovDiameter X Y k ≤ ENNReal.ofReal (c / (k : ℝ))) ∧
          (φ '' {x : K | (x : E) ∈ X}) ∈ 𝓝 (0 : G) ∧
          (φ '' {x : K | (x : E) ∈ Y}) ⊆ U := by
  rw [isNuclearGroup_iff]
  refine ⟨fun h U hU c hc ↦ ?_, fun h U hU c hc ↦ ?_⟩
  · obtain ⟨E, _, _, X, Y, K, φ, hX_conv, hX_bal, hY_conv, hY_bal, hkd, hX_nhds, hY_sub⟩ :=
      h U hU c hc
    exact ⟨E, inferInstance, inferInstance, X, Y, K, φ, hX_conv, hX_bal, hY_conv, hY_bal,
      fun k hk1 ↦ (Submodule.kolmogorovDiameter_le_ofReal_iff hY_bal k
        (div_nonneg hc.le (Nat.cast_nonneg k))).mpr (hkd k hk1), hX_nhds, hY_sub⟩
  · obtain ⟨E, _, _, X, Y, K, φ, hX_conv, hX_bal, hY_conv, hY_bal, hkd, hX_nhds, hY_sub⟩ :=
      h U hU c hc
    exact ⟨E, inferInstance, inferInstance, X, Y, K, φ, hX_conv, hX_bal, hY_conv, hY_bal,
      fun k hk1 ↦ (Submodule.kolmogorovDiameter_le_ofReal_iff hY_bal k
        (div_nonneg hc.le (Nat.cast_nonneg k))).mp (hkd k hk1), hX_nhds, hY_sub⟩

section WitnessBridges

private def HasKolmogorovBound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X Y : Set E) (k : ℕ) (t : ℝ) : Prop :=
  ∃ L : Submodule ℝ E, Module.Finite ℝ L ∧ Module.finrank ℝ L < k ∧ X ⊆ t • Y + (L : Set E)

private lemma eq_bot_of_finite_finrank_lt_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℝ E) (_hfin : Module.Finite ℝ L) (hlt : Module.finrank ℝ L < 1) :
    L = ⊥ := by
  have hsub : Subsingleton L := Module.finrank_zero_iff.mp (Nat.lt_one_iff.mp hlt)
  rw [eq_bot_iff]
  exact fun x hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : L) 0)

private lemma hasKolmogorovBound_one_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X Y : Set E) (t : ℝ) :
    HasKolmogorovBound X Y 1 t ↔ X ⊆ t • Y := by
  constructor
  · rintro ⟨L, hfin, hlt, hsub⟩
    have hL : L = ⊥ := eq_bot_of_finite_finrank_lt_one L hfin hlt
    rw [hL] at hsub
    intro x hx
    rcases hsub hx with ⟨y, hy, l, hl, hyx⟩
    have hl0 : l = 0 := hl
    change y + l = x at hyx
    rw [hl0, add_zero] at hyx
    exact hyx ▸ hy
  · intro hsub
    refine ⟨⊥, inferInstance, by simp, fun x hx ↦ ⟨x, hsub hx, 0, rfl, add_zero x⟩⟩

private lemma smul_subset_smul_of_convex_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Y : Set E} (h0 : (0 : E) ∈ Y) (hconv : Convex ℝ Y) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    r₁ • Y ⊆ r₂ • Y := by
  rintro _ ⟨y, hy, rfl⟩
  rcases eq_or_lt_of_le (hr₁.trans hr) with hr₂0 | hr₂
  · have hr₁0 : r₁ = 0 := le_antisymm (hr.trans hr₂0.symm.le) hr₁
    rw [hr₁0, ← hr₂0]
    exact Set.smul_mem_smul_set hy
  · refine ⟨(r₁ / r₂) • y, hconv.smul_mem_of_zero_mem h0 hy
      ⟨div_nonneg hr₁ hr₂.le, (div_le_one hr₂).mpr hr⟩, ?_⟩
    change r₂ • ((r₁ / r₂) • y) = r₁ • y
    rw [smul_smul, mul_div_cancel₀ _ hr₂.ne']

private lemma balanced_of_convex_zero_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (h0 : (0 : E) ∈ X) (hsym : ∀ x ∈ X, -x ∈ X) (hconv : Convex ℝ X) :
    Balanced ℝ X := by
  rw [balanced_iff_smul_mem]
  intro a ha x hx
  rw [Real.norm_eq_abs, abs_le] at ha
  rcases le_or_gt 0 a with ha0 | ha0
  · have hpos : a • x = a • x + (1 - a) • (0 : E) := by rw [smul_zero, add_zero]
    rw [hpos]
    exact hconv hx h0 ha0 (by linarith [ha.2]) (by ring)
  · have hneg : a • x = (-a) • (-x) + (1 - (-a)) • (0 : E) := by
      rw [smul_zero, add_zero, smul_neg, neg_smul, neg_neg]
    rw [hneg]
    exact hconv (hsym x hx) h0 (by linarith) (by linarith [ha.1]) (by ring)

private lemma hasKolmogorovBound_scale_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X Y : Set E} (h0Y : (0 : E) ∈ Y) (hconvY : Convex ℝ Y) {k : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (h : HasKolmogorovBound X Y k r₁) :
    HasKolmogorovBound X Y k r₂ := by
  rcases h with ⟨L, hfin, hdim, hsub⟩
  exact ⟨L, hfin, hdim, hsub.trans (Set.add_subset_add_right
    (smul_subset_smul_of_convex_zero_mem h0Y hconvY hr₁ hr))⟩

private def finsuppIntCastHom (A : Type*) : (A →₀ ℤ) →+ (A →₀ ℝ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)

private def finsuppFloor {A : Type*} (g : A →₀ ℝ) : A →₀ ℤ :=
  g.mapRange Int.floor Int.floor_zero

@[simp]
private lemma finsuppFloor_zero {A : Type*} :
    finsuppFloor (0 : A →₀ ℝ) = 0 := by
  ext a; simp [finsuppFloor]

@[simp]
private lemma finsuppFloor_cast {A : Type*} (f : A →₀ ℤ) :
    finsuppFloor (finsuppIntCastHom A f) = f := by
  ext a; simp [finsuppFloor, finsuppIntCastHom]

private lemma finsuppFloor_add_mem {A : Type*} {g₁ g₂ : A →₀ ℝ}
    (hg₁ : g₁ ∈ (finsuppIntCastHom A).range) (hg₂ : g₂ ∈ (finsuppIntCastHom A).range) :
    finsuppFloor (g₁ + g₂) = finsuppFloor g₁ + finsuppFloor g₂ := by
  rcases hg₁ with ⟨f₁, rfl⟩
  rcases hg₂ with ⟨f₂, rfl⟩
  rw [← map_add, finsuppFloor_cast, finsuppFloor_cast, finsuppFloor_cast]

private lemma mul_div_le_mul_two_div {c : ℝ} (hc : 0 ≤ c) (N : ℕ) {k m : ℕ}
    (hk1 : 1 ≤ k) (hN_pos : 1 ≤ N) (hNk : N ≤ k) (hm : m = k / N) :
    (c / (2 * N)) / m ≤ c / k := by
  subst hm
  have hlt_nat : k < N * (k / N + 1) := by
    have hdiv := Nat.div_add_mod k N
    have hmod := Nat.mod_lt k hN_pos
    linarith
  have hm_pos : 1 ≤ k / N := Nat.div_pos hNk hN_pos
  have hk_le : (k : ℝ) ≤ 2 * (N : ℝ) * ((k / N : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : k ≤ 2 * N * (k / N))
  calc (c / (2 * N)) / ((k / N : ℕ) : ℝ)
      = c / (2 * N * ((k / N : ℕ) : ℝ)) := by simp [div_div]
    _ ≤ c / k := div_le_div_of_nonneg_left hc (Nat.cast_pos.mpr hk1) hk_le

private lemma exists_strict_nuclear_witness {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [hG : IsNuclearGroup G] (U : Set G) (hU : U ∈ 𝓝 (0 : G)) (c : ℝ) (hc : 0 < c) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E)
      (X Y : Set E) (H : AddSubgroup E) (φ : H →+ G) (V : Set G),
      V ∈ 𝓝 (0 : G) ∧ (0 : E) ∈ X ∧ (0 : E) ∈ Y ∧
      (∀ x ∈ X, -x ∈ X) ∧ (∀ y ∈ Y, -y ∈ Y) ∧
      Convex ℝ X ∧ Convex ℝ Y ∧
      V ⊆ φ '' (((↑) : H → E) ⁻¹' X) ∧
      φ '' (((↑) : H → E) ⁻¹' Y) ⊆ U ∧
      ∀ k : ℕ, 1 ≤ k → HasKolmogorovBound X Y k (c / k) := by
  obtain ⟨E, _, _, X, Y, H, φ, hX_conv, hX_bal, hY_conv, hY_bal, hkd, hX_nhds, hY_sub⟩ :=
    hG.exists_kolmogorov_witness U hU (c / 2) (half_pos hc)
  have h0X : (0 : E) ∈ X := by
    obtain ⟨x₀, hx₀, -⟩ := (Set.mem_image _ _ _).mp (mem_of_mem_nhds hX_nhds)
    exact hX_bal.zero_mem ⟨(x₀ : E), hx₀⟩
  have h0Y : (0 : E) ∈ Y := by
    obtain ⟨y₀, hy₀, _⟩ := Set.mem_smul_set.mp
      ((Submodule.kolmogorovDiamLe_one_iff.mp (hkd 1 le_rfl) 1 one_pos) h0X)
    exact hY_bal.zero_mem ⟨y₀, hy₀⟩
  refine ⟨E, inferInstance, inferInstance, X, Y, H, φ,
    φ '' {x : H | (x : E) ∈ X}, hX_nhds, h0X, h0Y,
    fun x hx ↦ by simpa using hX_bal.smul_mem (a := (-1 : ℝ)) (by norm_num) hx,
    fun y hy ↦ by simpa using hY_bal.smul_mem (a := (-1 : ℝ)) (by norm_num) hy,
    hX_conv, hY_conv, Subset.rfl, hY_sub, fun k hk1 ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  obtain ⟨L, hLfin, hLrk, hsub⟩ := hkd k hk1 ((c / 2) / (k : ℝ)) (div_pos (half_pos hc) hk_pos)
  refine ⟨L, hLfin, hLrk, hsub.trans ?_⟩
  have hsum : (c / 2) / (k : ℝ) + (c / 2) / (k : ℝ) = c / (k : ℝ) := by ring
  rw [hsum, add_comm]

private lemma isNuclearGroup_of_strict_nuclear_witness {G : Type u} [AddCommGroup G]
    [TopologicalSpace G]
    (h : ∀ U ∈ 𝓝 (0 : G), ∀ c : ℝ, 0 < c →
      ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E)
        (X Y : Set E) (H : AddSubgroup E) (φ : H →+ G) (V : Set G),
        V ∈ 𝓝 (0 : G) ∧ (0 : E) ∈ X ∧ (0 : E) ∈ Y ∧
        (∀ x ∈ X, -x ∈ X) ∧ (∀ y ∈ Y, -y ∈ Y) ∧
        Convex ℝ X ∧ Convex ℝ Y ∧
        V ⊆ φ '' (((↑) : H → E) ⁻¹' X) ∧
        φ '' (((↑) : H → E) ⁻¹' Y) ⊆ U ∧
        ∀ k : ℕ, 1 ≤ k → HasKolmogorovBound X Y k (c / k)) :
    IsNuclearGroup G := by
  refine ⟨fun U hU c hc ↦ ?_⟩
  obtain ⟨E, _, _, X, Y, H, φ, V, hV, h0X, h0Y, hsymX, hsymY, hconvX, hconvY,
    hVX, hYU, hk⟩ := h U hU c hc
  have hY_bal : Balanced ℝ Y := balanced_of_convex_zero_neg h0Y hsymY hconvY
  refine ⟨E, inferInstance, inferInstance, X, Y, H, φ,
    hconvX, balanced_of_convex_zero_neg h0X hsymX hconvX, hconvY, hY_bal,
    fun k hk1 ε hε ↦ ?_, Filter.mem_of_superset hV hVX, hYU⟩
  obtain ⟨L, hLfin, hLrk, hsub⟩ := hk k hk1
  have hck_nonneg : 0 ≤ c / (k : ℝ) := div_nonneg hc.le (Nat.cast_nonneg k)
  refine ⟨L, hLfin, hLrk, hsub.trans ?_⟩
  rw [add_comm (L : Set E)]
  exact Set.add_subset_add
    (smul_subset_smul_of_convex_zero_mem h0Y hconvY hck_nonneg (le_add_of_nonneg_right hε.le))
    Subset.rfl

end WitnessBridges

/-! ### Section 2: Permanence Under Open Subgroups and Products -/

namespace IsNuclearGroup

/-- If an open additive subgroup `S : OpenAddSubgroup G` is nuclear, then `G` is nuclear. -/
theorem of_openSubgroup {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    (S : OpenAddSubgroup G) [hS : IsNuclearGroup S] :
    IsNuclearGroup G := by
  refine isNuclearGroup_of_strict_nuclear_witness fun U hU c hc ↦ ?_
  have hUS : (Subtype.val : S → G) ⁻¹' U ∈ 𝓝 (0 : S) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨E, _, _, X, Y, H, φS, VS, hVS, h0X, h0Y, hsymX, hsymY, hconvX, hconvY,
    hVX, hYU, hk⟩ := exists_strict_nuclear_witness ((Subtype.val : S → G) ⁻¹' U) hUS c hc
  let φ : H →+ G := S.toAddSubgroup.subtype.comp φS
  let V : Set G := (Subtype.val : S → G) '' VS
  have hV : V ∈ 𝓝 (0 : G) := S.isOpen.isOpenMap_subtype_val.image_mem_nhds hVS
  refine ⟨E, inferInstance, inferInstance, X, Y, H, φ, V,
    hV, h0X, h0Y, hsymX, hsymY, hconvX, hconvY, ?_, ?_, hk⟩
  · rintro _ ⟨s, hsVS, rfl⟩
    rcases hVX hsVS with ⟨h, hhX, hφs⟩
    exact ⟨h, hhX, congrArg Subtype.val hφs⟩
  · rintro _ ⟨h, hhY, rfl⟩
    exact hYU ⟨h, hhY, rfl⟩

/-- **Banaszczyk Prop. 7.10**: arbitrary Tychonoff products of nuclear groups are nuclear. -/
theorem pi {ι : Type w} {G : ι → Type u}
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    [hG : ∀ i, IsNuclearGroup (G i)] :
    IsNuclearGroup (∀ i, G i) := by
  classical
  refine isNuclearGroup_of_strict_nuclear_witness fun U hU c hc ↦ ?_
  -- Step 1: Extract a finite cylinder inside `U` and strict witnesses on each active factor.
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨F, Ui, hUi, hFsub⟩
  let N : ℕ := max F.card 1
  have hN_pos : 1 ≤ N := le_max_right _ _
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let c' : ℝ := c / (2 * N)
  have hc' : 0 < c' := div_pos hc (by positivity)
  have hW : ∀ i : F, ∃ (Ei : Type u) (_ : AddCommGroup Ei) (_ : Module ℝ Ei)
      (Xi Yi : Set Ei) (Hi : AddSubgroup Ei) (φi : Hi →+ G i.1) (Vi : Set (G i.1)),
      Vi ∈ 𝓝 (0 : G i.1) ∧ (0 : Ei) ∈ Xi ∧ (0 : Ei) ∈ Yi ∧
      (∀ x ∈ Xi, -x ∈ Xi) ∧ (∀ y ∈ Yi, -y ∈ Yi) ∧
      Convex ℝ Xi ∧ Convex ℝ Yi ∧
      Vi ⊆ φi '' (((↑) : Hi → Ei) ⁻¹' Xi) ∧
      φi '' (((↑) : Hi → Ei) ⁻¹' Yi) ⊆ Ui i.1 ∧
      ∀ k : ℕ, 1 ≤ k → HasKolmogorovBound Xi Yi k (c' / k) :=
    fun i ↦ exists_strict_nuclear_witness (Ui i.1) (hUi i.1) c' hc'
  let Ei : F → Type u := fun i ↦ (hW i).choose
  let _ : ∀ i : F, AddCommGroup (Ei i) := fun i ↦ (hW i).choose_spec.choose
  let _ : ∀ i : F, Module ℝ (Ei i) := fun i ↦ (hW i).choose_spec.choose_spec.choose
  let Xi : ∀ i : F, Set (Ei i) := fun i ↦ (hW i).choose_spec.choose_spec.choose_spec.choose
  let Yi : ∀ i : F, Set (Ei i) := fun i ↦
    (hW i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let Hi : ∀ i : F, AddSubgroup (Ei i) := fun i ↦
    (hW i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let φi : ∀ i : F, Hi i →+ G i.1 := fun i ↦
    (hW i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let w7 := fun i : F ↦
    (hW i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let Vi : ∀ i : F, Set (G i.1) := fun i ↦ (w7 i).choose
  have hspec : ∀ i : F, Vi i ∈ 𝓝 (0 : G i.1) ∧ (0 : Ei i) ∈ Xi i ∧ (0 : Ei i) ∈ Yi i ∧
      (∀ x ∈ Xi i, -x ∈ Xi i) ∧ (∀ y ∈ Yi i, -y ∈ Yi i) ∧
      Convex ℝ (Xi i) ∧ Convex ℝ (Yi i) ∧
      Vi i ⊆ φi i '' (((↑) : Hi i → Ei i) ⁻¹' Xi i) ∧
      φi i '' (((↑) : Hi i → Ei i) ⁻¹' Yi i) ⊆ Ui i.1 ∧
      ∀ k : ℕ, 1 ≤ k → HasKolmogorovBound (Xi i) (Yi i) k (c' / k) := fun i ↦ (w7 i).choose_spec
  -- Step 2: Assemble the product witness `E = (∏_{i ∈ F} Ei) × (A →₀ ℝ)` with `A` off `F`.
  let A : AddSubgroup (∀ i, G i) :=
    { carrier := {x | ∀ i ∈ F, x i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      neg_mem' := fun hx i hi ↦ by simp [hx i hi] }
  let E : Type (max w u) := ((i : F) → Ei i) × (A →₀ ℝ)
  let castF := finsuppIntCastHom A
  let q₀ : (A →₀ ℤ) →+ A := Finsupp.liftAddHom (zmultiplesHom A)
  let H : AddSubgroup E := (AddSubgroup.pi Set.univ fun i ↦ Hi i).prod castF.range
  let φFun : H → ∀ i, G i := fun p i ↦
    if hi : i ∈ F then φi ⟨i, hi⟩ ⟨p.1.1 ⟨i, hi⟩, p.2.1 ⟨i, hi⟩ trivial⟩
    else (q₀ (finsuppFloor p.1.2)).1 i
  let φ : H →+ (∀ i, G i) :=
    { toFun := φFun
      map_zero' := by
        ext i; dsimp only [φFun]; split_ifs with hi
        · exact map_zero (φi ⟨i, hi⟩)
        · change (q₀ (finsuppFloor 0)).1 i = 0; rw [finsuppFloor_zero, map_zero]; rfl
      map_add' := fun p₁ p₂ ↦ by
        ext i; dsimp only [φFun]; rw [Pi.add_apply]; split_ifs with hi
        · have hp : (⟨(p₁ + p₂).1.1 ⟨i, hi⟩, (p₁ + p₂).2.1 ⟨i, hi⟩ trivial⟩ : Hi ⟨i, hi⟩) =
              ⟨p₁.1.1 ⟨i, hi⟩, p₁.2.1 ⟨i, hi⟩ trivial⟩ +
              ⟨p₂.1.1 ⟨i, hi⟩, p₂.2.1 ⟨i, hi⟩ trivial⟩ := rfl
          rw [hp, map_add]
        · change (q₀ (finsuppFloor (p₁.1.2 + p₂.1.2))).1 i =
            (q₀ (finsuppFloor p₁.1.2)).1 i + (q₀ (finsuppFloor p₂.1.2)).1 i
          rw [finsuppFloor_add_mem p₁.2.2 p₂.2.2, map_add]; rfl }
  let X : Set E := (Set.univ.pi Xi) ×ˢ Set.univ
  let Y : Set E := (Set.univ.pi Yi) ×ˢ Set.univ
  let V : Set (∀ i, G i) :=
    Set.pi (F : Set ι) fun i ↦ if hi : i ∈ F then Vi ⟨i, hi⟩ else Set.univ
  have hV : V ∈ 𝓝 (0 : ∀ i, G i) := by
    rw [nhds_pi, Filter.mem_pi']
    refine ⟨F, fun i ↦ if hi : i ∈ F then Vi ⟨i, hi⟩ else Set.univ, fun i ↦ ?_, Subset.rfl⟩
    dsimp only; split_ifs with hi; exacts [(hspec ⟨i, hi⟩).1, Filter.univ_mem]
  refine ⟨E, inferInstance, inferInstance, X, Y, H, φ, V, hV,
    ⟨fun i _ ↦ (hspec i).2.1, trivial⟩, ⟨fun i _ ↦ (hspec i).2.2.1, trivial⟩,
    fun _ ⟨hv, _⟩ ↦ ⟨fun i _ ↦ (hspec i).2.2.2.1 _ (hv i trivial), trivial⟩,
    fun _ ⟨hv, _⟩ ↦ ⟨fun i _ ↦ (hspec i).2.2.2.2.1 _ (hv i trivial), trivial⟩,
    (convex_pi fun i _ ↦ (hspec i).2.2.2.2.2.1).prod convex_univ,
    (convex_pi fun i _ ↦ (hspec i).2.2.2.2.2.2.1).prod convex_univ, ?_, ?_, ?_⟩
  · -- Step 3a: Verify `V ⊆ φ(H ∩ X)` by lifting coordinates on `F` and outside `F`.
    intro x hxV
    have hcho : ∀ i : F, ∃ h : Hi i, (h : Ei i) ∈ Xi i ∧ φi i h = x i.1 := fun i ↦
      (hspec i).2.2.2.2.2.2.2.1 (by simpa [V] using hxV i.1 i.2)
    let vH : ∀ i : F, Hi i := fun i ↦ (hcho i).choose
    let aFun : ∀ i, G i := fun i ↦ if i ∈ F then 0 else x i
    let a : A := ⟨aFun, fun i hi ↦ by simp [aFun, hi]⟩
    let f : A →₀ ℤ := Finsupp.single a (1 : ℤ)
    refine ⟨⟨(fun i ↦ (vH i : Ei i), castF f), ⟨fun i _ ↦ (vH i).2, ⟨f, rfl⟩⟩⟩,
      ⟨fun i _ ↦ (hcho i).choose_spec.1, trivial⟩, ?_⟩
    ext i
    change φFun ⟨(fun i ↦ (vH i : Ei i), castF f), _⟩ i = x i
    dsimp only [φFun]; split_ifs with hi
    · exact (hcho ⟨i, hi⟩).choose_spec.2
    · rw [finsuppFloor_cast]; have hq : q₀ f = a := by simp [q₀, f]
      rw [hq]; simp [a, aFun, hi]
  · -- Step 3b: Verify `φ(H ∩ Y) ⊆ U` via the cylinder containment on `F`.
    rintro _ ⟨⟨⟨v, g⟩, hv, _⟩, ⟨hy, _⟩, rfl⟩
    refine hFsub fun i hi ↦ ?_
    change φFun ⟨(v, g), _⟩ i ∈ Ui i
    dsimp only [φFun]; split_ifs with hi'
    · exact (hspec ⟨i, hi'⟩).2.2.2.2.2.2.2.2.1
        ⟨⟨v ⟨i, hi'⟩, hv ⟨i, hi'⟩ trivial⟩, hy ⟨i, hi'⟩ trivial, rfl⟩
    · exact absurd hi hi'
  · -- Step 4: Establish the `k`-th Kolmogorov diameter bound, splitting at `k ≤ N` vs `N < k`.
    intro k hk1
    have hck_pos : 0 < c / k := div_pos hc (Nat.cast_pos.mpr hk1)
    by_cases hkN : k ≤ N
    · have hle_ck : c' ≤ c / k := by
        calc c' = c / (2 * N) := rfl
          _ ≤ c / N := div_le_div_of_nonneg_left hc.le hN_real (by linarith)
          _ ≤ c / k := div_le_div_of_nonneg_left hc.le (Nat.cast_pos.mpr hk1)
            (Nat.cast_le.mpr hkN)
      have hsub_i : ∀ i : F, Xi i ⊆ (c / k) • Yi i := fun i ↦ by
        have hb1 := ((hspec i).2.2.2.2.2.2.2.2.2 1 le_rfl)
        rw [Nat.cast_one, div_one] at hb1
        exact ((hasKolmogorovBound_one_iff (Xi i) (Yi i) c').mp hb1).trans
          (smul_subset_smul_of_convex_zero_mem (hspec i).2.2.1
            (hspec i).2.2.2.2.2.2.1 hc'.le hle_ck)
      refine ⟨⊥, inferInstance, by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hk1,
        fun ⟨v, g⟩ ⟨hvX, _⟩ ↦ ?_⟩
      have hcho : ∀ i : F, ∃ y ∈ Yi i, (c / k) • y = v i := fun i ↦ hsub_i i (hvX i trivial)
      let y : (i : F) → Ei i := fun i ↦ (hcho i).choose
      refine ⟨(c / k) • (y, (c / k)⁻¹ • g),
        Set.smul_mem_smul_set ⟨fun i _ ↦ (hcho i).choose_spec.1, trivial⟩, 0, rfl, ?_⟩
      refine Prod.ext (funext fun i ↦ ?_) (Finsupp.ext fun a ↦ ?_)
      · change (c / k) • y i + 0 = v i; rw [add_zero]; exact (hcho i).choose_spec.2
      · change (c / k) • ((c / k)⁻¹ • g a) + 0 = g a
        rw [add_zero, smul_smul, mul_inv_cancel₀ hck_pos.ne', one_smul]
    · have hN_lt_k : N < k := lt_of_not_ge hkN
      let m : ℕ := k / N
      have hm_pos : 1 ≤ m := Nat.div_pos hN_lt_k.le hN_pos
      have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hle_ck : c' / m ≤ c / k := mul_div_le_mul_two_div hc.le N hk1 hN_pos hN_lt_k.le rfl
      have hLi : ∀ i : F, HasKolmogorovBound (Xi i) (Yi i) m (c / k) := fun i ↦
        hasKolmogorovBound_scale_mono (hspec i).2.2.1 (hspec i).2.2.2.2.2.2.1
          (div_pos hc' hm_real).le hle_ck ((hspec i).2.2.2.2.2.2.2.2.2 m hm_pos)
      let Li : ∀ i : F, Submodule ℝ (Ei i) := fun i ↦ (hLi i).choose
      let inl : ((i : F) → Ei i) →ₗ[ℝ] E := LinearMap.inl ℝ ((i : F) → Ei i) (A →₀ ℝ)
      let Lpi : Submodule ℝ ((i : F) → Ei i) := Submodule.pi Set.univ fun i ↦ Li i
      let L : Submodule ℝ E := Lpi.map inl
      let ePi : Lpi ≃ₗ[ℝ] (i : F) → Li i :=
        { toFun := fun ⟨v, hv⟩ i ↦ ⟨v i, hv i trivial⟩
          invFun := fun v ↦ ⟨fun i ↦ (v i).1, fun i _ ↦ (v i).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let eL : Lpi ≃ₗ[ℝ] L :=
        (LinearEquiv.ofInjective (inl.comp Lpi.subtype)
          (LinearMap.inl_injective.comp Subtype.val_injective)).trans
          (LinearEquiv.ofEq _ L (by ext p; simp [L, Lpi, LinearMap.mem_range]))
      have _ : ∀ i : F, Module.Finite ℝ (Li i) := fun i ↦ (hLi i).choose_spec.1
      have _ : Module.Finite ℝ ((i : F) → Li i) := inferInstance
      have _ : Module.Finite ℝ Lpi := ePi.symm.finiteDimensional
      refine ⟨L, eL.finiteDimensional, ?_, fun ⟨v, g⟩ ⟨hvX, _⟩ ↦ ?_⟩
      · rw [← eL.finrank_eq, ePi.finrank_eq, Module.finrank_pi_fintype]
        calc ∑ i : F, Module.finrank ℝ (Li i)
            ≤ ∑ _i : F, (m - 1) :=
              Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (hLi i).choose_spec.2.1
          _ = F.card * (m - 1) := by simp
          _ ≤ N * (m - 1) := Nat.mul_le_mul_right _ (le_max_left _ _)
          _ < N * m := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm_pos Nat.one_pos) hN_pos
          _ ≤ k := Nat.mul_div_le k N
      · have hcho : ∀ i : F, ∃ y ∈ Yi i, ∃ l ∈ Li i, (c / k) • y + l = v i := fun i ↦ by
          rcases (hLi i).choose_spec.2.2 (hvX i trivial) with ⟨_, ⟨y, hy, rfl⟩, l, hl, hxy⟩
          exact ⟨y, hy, l, hl, hxy⟩
        let y : (i : F) → Ei i := fun i ↦ (hcho i).choose
        let l : (i : F) → Ei i := fun i ↦ (hcho i).choose_spec.2.choose
        refine ⟨(c / k) • (y, (c / k)⁻¹ • g),
          Set.smul_mem_smul_set ⟨fun i _ ↦ (hcho i).choose_spec.1, trivial⟩,
          (l, 0), ⟨l, fun i _ ↦ (hcho i).choose_spec.2.choose_spec.1, rfl⟩, ?_⟩
        refine Prod.ext (funext fun i ↦ ?_) (Finsupp.ext fun a ↦ ?_)
        · exact (hcho i).choose_spec.2.choose_spec.2
        · change (c / k) • ((c / k)⁻¹ • g a) + 0 = g a
          rw [add_zero, smul_smul, mul_inv_cancel₀ hck_pos.ne', one_smul]

/-- Binary products of nuclear groups are nuclear. -/
theorem prod {G : Type u} {H : Type v}
    [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H]
    [hG : IsNuclearGroup G] [hH : IsNuclearGroup H] :
    IsNuclearGroup (G × H) := by
  refine isNuclearGroup_of_strict_nuclear_witness fun U hU c hc ↦ ?_
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  rcases hU with ⟨UG, hUG, UH, hUH, hsubU⟩
  let c' : ℝ := c / 4; have hc' : 0 < c' := by positivity
  obtain ⟨E₁, _, _, X₁, Y₁, H₁, φ₁, V₁, hV₁, h0X₁, h0Y₁, hsymX₁, hsymY₁,
    hconvX₁, hconvY₁, hVX₁, hYU₁, hk₁⟩ := exists_strict_nuclear_witness UG hUG c' hc'
  obtain ⟨E₂, _, _, X₂, Y₂, H₂, φ₂, V₂, hV₂, h0X₂, h0Y₂, hsymX₂, hsymY₂,
    hconvX₂, hconvY₂, hVX₂, hYU₂, hk₂⟩ := exists_strict_nuclear_witness UH hUH c' hc'
  let E : Type (max u v) := E₁ × E₂
  let H' : AddSubgroup E := H₁.prod H₂
  let φ : H' →+ G × H :=
    { toFun := fun p ↦ (φ₁ ⟨p.1.1, p.2.1⟩, φ₂ ⟨p.1.2, p.2.2⟩)
      map_zero' := Prod.ext (map_zero φ₁) (map_zero φ₂)
      map_add' := fun p q ↦ Prod.ext
        (map_add φ₁ ⟨p.1.1, p.2.1⟩ ⟨q.1.1, q.2.1⟩)
        (map_add φ₂ ⟨p.1.2, p.2.2⟩ ⟨q.1.2, q.2.2⟩) }
  refine ⟨E, inferInstance, inferInstance, X₁ ×ˢ X₂, Y₁ ×ˢ Y₂, H', φ, V₁ ×ˢ V₂,
    prod_mem_nhds hV₁ hV₂, ⟨h0X₁, h0X₂⟩, ⟨h0Y₁, h0Y₂⟩,
    fun _ hx ↦ ⟨hsymX₁ _ hx.1, hsymX₂ _ hx.2⟩,
    fun _ hy ↦ ⟨hsymY₁ _ hy.1, hsymY₂ _ hy.2⟩,
    hconvX₁.prod hconvX₂, hconvY₁.prod hconvY₂, ?_, ?_, ?_⟩
  · rintro ⟨g, h⟩ ⟨hg, hh⟩
    rcases hVX₁ hg with ⟨a₁, ha₁X, rfl⟩; rcases hVX₂ hh with ⟨a₂, ha₂X, rfl⟩
    exact ⟨⟨(a₁.1, a₂.1), ⟨a₁.2, a₂.2⟩⟩, ⟨ha₁X, ha₂X⟩, rfl⟩
  · rintro _ ⟨⟨⟨a₁, a₂⟩, ha₁, ha₂⟩, ⟨ha₁Y, ha₂Y⟩, rfl⟩
    exact hsubU ⟨hYU₁ ⟨⟨a₁, ha₁⟩, ha₁Y, rfl⟩, hYU₂ ⟨⟨a₂, ha₂⟩, ha₂Y, rfl⟩⟩
  · intro k hk1
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hle : c' ≤ c / 1 := by simp [c']; linarith
      have hk₁' := hk₁ 1 le_rfl; have hk₂' := hk₂ 1 le_rfl
      rw [Nat.cast_one, div_one] at hk₁' hk₂'
      have hs₁ := ((hasKolmogorovBound_one_iff X₁ Y₁ c').mp hk₁').trans
        (smul_subset_smul_of_convex_zero_mem h0Y₁ hconvY₁ hc'.le hle)
      have hs₂ := ((hasKolmogorovBound_one_iff X₂ Y₂ c').mp hk₂').trans
        (smul_subset_smul_of_convex_zero_mem h0Y₂ hconvY₂ hc'.le hle)
      rw [hasKolmogorovBound_one_iff]
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      rcases hs₁ hx₁ with ⟨y₁, hy₁, hy₁eq⟩; rcases hs₂ hx₂ with ⟨y₂, hy₂, hy₂eq⟩
      refine ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, ?_⟩
      dsimp only
      rw [Nat.cast_one]
      exact Prod.ext hy₁eq hy₂eq
    · let m : ℕ := k / 2; have hm_pos : 1 ≤ m := Nat.div_pos hk2 (by norm_num)
      have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hle_ck : c' / m ≤ c / k := by
        have h := mul_div_le_mul_two_div hc.le 2 hk1 (by norm_num) hk2 rfl
        norm_num at h
        exact h
      rcases hk₁ m hm_pos with ⟨L₁, hfin₁, hdim₁, hsub₁⟩
      rcases hk₂ m hm_pos with ⟨L₂, hfin₂, hdim₂, hsub₂⟩
      have hsub₁' := hsub₁.trans (Set.add_subset_add_right
        (smul_subset_smul_of_convex_zero_mem h0Y₁ hconvY₁ (div_pos hc' hm_real).le hle_ck))
      have hsub₂' := hsub₂.trans (Set.add_subset_add_right
        (smul_subset_smul_of_convex_zero_mem h0Y₂ hconvY₂ (div_pos hc' hm_real).le hle_ck))
      let L : Submodule ℝ E := L₁.prod L₂
      have _ : Module.Finite ℝ L₁ := hfin₁; have _ : Module.Finite ℝ L₂ := hfin₂
      let eProd : (L₁ × L₂) ≃ₗ[ℝ] L :=
        { toFun := fun ⟨x, y⟩ ↦ ⟨(x.1, y.1), x.2, y.2⟩
          invFun := fun ⟨⟨x, y⟩, hx, hy⟩ ↦ (⟨x, hx⟩, ⟨y, hy⟩)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      refine ⟨L, eProd.finiteDimensional, ?_, ?_⟩
      · rw [← eProd.finrank_eq, Module.finrank_prod]
        have : Module.finrank ℝ L₁ ≤ m - 1 := Nat.le_pred_of_lt hdim₁
        have : Module.finrank ℝ L₂ ≤ m - 1 := Nat.le_pred_of_lt hdim₂
        have : 2 * m ≤ k := Nat.mul_div_le k 2
        omega
      · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
        rcases hsub₁' hx₁ with ⟨_, ⟨y₁, hy₁, rfl⟩, l₁, hl₁, hxy₁⟩
        rcases hsub₂' hx₂ with ⟨_, ⟨y₂, hy₂, rfl⟩, l₂, hl₂, hxy₂⟩
        exact ⟨(c / k) • (y₁, y₂), Set.smul_mem_smul_set ⟨hy₁, hy₂⟩,
          (l₁, l₂), ⟨hl₁, hl₂⟩, Prod.ext hxy₁ hxy₂⟩

end IsNuclearGroup

/-- Instance version of `IsNuclearGroup.pi`. -/
instance instIsNuclearGroupPi {ι : Type w} {G : ι → Type u}
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsNuclearGroup (G i)] :
    IsNuclearGroup (∀ i, G i) :=
  IsNuclearGroup.pi

/-- Instance version of `IsNuclearGroup.prod`. -/
instance instIsNuclearGroupProd {G : Type u} {H : Type v}
    [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H]
    [IsNuclearGroup G] [IsNuclearGroup H] :
    IsNuclearGroup (G × H) :=
  IsNuclearGroup.prod

/-! ### Section 3: Precompact and Locally Compact Abelian Groups -/

namespace IsNuclearGroup

/-- Every precompact abelian topological group is nuclear. -/
theorem of_isPrecompact {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [hG : IsPrecompact G] :
    IsNuclearGroup G := by
  refine isNuclearGroup_of_strict_nuclear_witness fun U hU c hc ↦ ?_
  -- Step 1: Isolate a symmetric open neighborhood `W` and Hausdorff quotient `Q = G ⧸ closure {0}`.
  obtain ⟨W₀, hW₀, hW₀_add⟩ := exists_nhds_zero_half hU
  let W : Set G := interior W₀ ∩ -interior W₀
  have hW_open : IsOpen W := isOpen_interior.inter isOpen_interior.neg
  have h0W : (0 : G) ∈ W := ⟨mem_interior_iff_mem_nhds.mpr hW₀,
    by simpa using mem_interior_iff_mem_nhds.mpr hW₀⟩
  have hW_symm : ∀ w ∈ W, -w ∈ W := fun _ hw ↦ ⟨by simpa using hw.2, by simpa using hw.1⟩
  have hW_add : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ U := fun a ha b hb ↦
    hW₀_add a (interior_subset ha.1) b (interior_subset hb.1)
  let N : AddSubgroup G := (⊥ : AddSubgroup G).topologicalClosure
  have hN_sub : (N : Set G) ⊆ W := fun n hn ↦ by
    have hn_cl : n ∈ closure ({0} : Set G) := hn
    rw [mem_closure_iff_nhds] at hn_cl
    have hnhds : (fun x : G ↦ x - n) ⁻¹' W ∈ 𝓝 n :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa [sub_self] using hW_open.mem_nhds h0W)
    rcases hn_cl _ hnhds with ⟨z, hzW, hz0⟩
    change z - n ∈ W at hzW
    rw [Set.mem_singleton_iff.mp hz0, zero_sub] at hzW
    exact neg_neg n ▸ hW_symm _ hzW
  let Q := G ⧸ N
  let q : G →ₜ+ Q :=
    { toFun := QuotientAddGroup.mk' N
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      continuous_toFun := QuotientAddGroup.continuous_mk }
  have _ : T1Space Q :=
    QuotientAddGroup.t1Space_iff.mpr (⊥ : AddSubgroup G).isClosed_topologicalClosure
  have _ : T2Space Q := IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr isClosed_singleton
  have _ : IsPrecompact Q := hG.quotient N
  let UQ : Set Q := q '' W
  have hUQ_nhds : UQ ∈ 𝓝 (0 : Q) :=
    (QuotientAddGroup.isOpenMap_coe (N := N) W hW_open).mem_nhds ⟨0, h0W, rfl⟩
  have hqUQ_sub : q ⁻¹' UQ ⊆ U := by
    rintro g ⟨w, hwW, hqw⟩
    have hdiff : g - w ∈ N := QuotientAddGroup.eq_iff_sub_mem.mp hqw.symm
    rw [← add_sub_cancel w g]
    exact hW_add w hwW (g - w) (hN_sub hdiff)
  -- Step 2: Apply Comfort–Ross bidual embedding on `Q` to obtain `d` characters separating `U`.
  have hUQ_comap : UQ ∈ comap (evalAddCharacterHom Q) (𝓝 0) := by
    rw [← map_zero (evalAddCharacterHom Q),
      ← (isEmbedding_evalAddCharacterHom_of_isPrecompact Q).isInducing.nhds_eq_comap]
    exact hUQ_nhds
  rcases mem_comap.mp hUQ_comap with ⟨W₁, hW₁_nhds, hW₁_sub⟩
  have hind : IsInducing (fun Φ : PointwiseAddCharacterGroup (PointwiseAddCharacterGroup Q) ↦
      (Φ.1 : PointwiseAddCharacterGroup Q → UnitAddCircle)) :=
    PointwiseContinuousMap.isInducing_coeFn.comp IsInducing.subtypeVal
  rw [hind.nhds_eq_comap] at hW₁_nhds
  rcases mem_comap.mp hW₁_nhds with ⟨W₂, hW₂_nhds, hW₂_sub⟩
  rw [nhds_pi, Filter.mem_pi] at hW₂_nhds
  rcases hW₂_nhds with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
  let F : Finset (PointwiseAddCharacterGroup Q) := hI_fin.toFinset
  have hmem_ball : (⋂ ψ ∈ F, t ψ) ∈ 𝓝 (0 : UnitAddCircle) :=
    (Filter.biInter_finset_mem F).mpr fun ψ _ ↦ ht_nhds ψ
  rcases Metric.nhds_basis_closedBall.mem_iff.mp hmem_ball with ⟨δ₀, hδ₀_pos, hδ₀_sub⟩
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_sub : Metric.closedBall (0 : UnitAddCircle) δ ⊆ ⋂ ψ ∈ F, t ψ :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hδ₀_sub
  let d : ℕ := F.card
  let eF : Fin d ≃ F := F.equivFin.symm
  let χ : Fin d → (G →ₜ+ UnitAddCircle) := fun j ↦
    (PointwiseAddCharacterGroup.toContinuousAddMonoidHom (eF j).1).comp q
  have hχ_sub : ∀ g : G, (∀ j : Fin d, ‖χ j g‖ ≤ δ) → g ∈ U := fun g hg ↦ by
    apply hqUQ_sub; apply hW₁_sub; apply hW₂_sub; apply ht_sub
    intro ψ hψI
    have hψF : ψ ∈ F := hI_fin.mem_toFinset.mpr hψI
    let j : Fin d := eF.symm ⟨ψ, hψF⟩
    have hψ_eq : (eF j).1 = ψ := congrArg Subtype.val (eF.apply_symm_apply ⟨ψ, hψF⟩)
    change ψ.1 (q g) ∈ t ψ
    have hmem_cb : ψ.1 (q g) ∈ Metric.closedBall (0 : UnitAddCircle) δ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa [χ, hψ_eq] using hg j
    exact Set.mem_iInter₂.mp (hδ_sub hmem_cb) ψ hψF
  -- Step 3: Build `E = ULift (Fin d → ℝ) × (G →₀ ℝ)` with box sets `X`, `Y` and verify inclusions.
  let ε : ℝ := min (1 / 4) ((c / max d 1) * δ)
  have hε_pos : 0 < ε := lt_min (by norm_num) (mul_pos (div_pos hc (by positivity)) hδ_pos)
  let E : Type u := ULift.{u} (Fin d → ℝ) × (G →₀ ℝ)
  let castF := finsuppIntCastHom G
  let sumG : (G →₀ ℤ) →+ G := Finsupp.liftAddHom (zmultiplesHom G)
  let H : AddSubgroup E :=
    { carrier := {p : E | ∃ f : G →₀ ℤ, p.2 = castF f ∧
        ∀ j : Fin d, (p.1.down j : UnitAddCircle) = χ j (sumG f)}
      zero_mem' := ⟨0, by simp, fun _ ↦ by simp⟩
      add_mem' := by
        rintro ⟨v₁, _⟩ ⟨v₂, _⟩ ⟨f₁, rfl, h₁⟩ ⟨f₂, rfl, h₂⟩
        refine ⟨f₁ + f₂, by rw [map_add]; rfl, fun j ↦ ?_⟩
        change ((v₁.down j + v₂.down j : ℝ) : UnitAddCircle) = χ j (sumG (f₁ + f₂))
        rw [QuotientAddGroup.mk_add, map_add, map_add, h₁ j, h₂ j]
      neg_mem' := by
        rintro ⟨v, _⟩ ⟨f, rfl, h⟩
        refine ⟨-f, by rw [map_neg]; rfl, fun j ↦ ?_⟩
        change ((-v.down j : ℝ) : UnitAddCircle) = χ j (sumG (-f))
        rw [QuotientAddGroup.mk_neg, map_neg, map_neg, h j] }
  let φ : H →+ G :=
    { toFun := fun p ↦ sumG (finsuppFloor p.1.2)
      map_zero' := by change sumG (finsuppFloor 0) = 0; rw [finsuppFloor_zero, map_zero]
      map_add' := fun p₁ p₂ ↦ by
        change sumG (finsuppFloor (p₁.1.2 + p₂.1.2)) =
          sumG (finsuppFloor p₁.1.2) + sumG (finsuppFloor p₂.1.2)
        rw [finsuppFloor_add_mem ⟨p₁.2.choose, p₁.2.choose_spec.1.symm⟩
          ⟨p₂.2.choose, p₂.2.choose_spec.1.symm⟩, map_add] }
  let X : Set E := {p : E | ∀ j : Fin d, |p.1.down j| ≤ ε}
  let Y : Set E := {p : E | ∀ j : Fin d, |p.1.down j| ≤ δ}
  let V : Set G := {g : G | ∀ j : Fin d, ‖χ j g‖ ≤ ε}
  have hV : V ∈ 𝓝 (0 : G) := by
    have hV_eq : V = ⋂ j : Fin d, (χ j) ⁻¹' Metric.closedBall 0 ε := by
      ext g; simp [V, Metric.mem_closedBall, dist_zero_right]
    rw [hV_eq]
    exact Filter.iInter_mem.mpr fun j ↦ (χ j).continuous.continuousAt.preimage_mem_nhds
      (by simpa using Metric.closedBall_mem_nhds (0 : UnitAddCircle) hε_pos)
  have hconv_box : ∀ B : ℝ, Convex ℝ {p : E | ∀ j : Fin d, |p.1.down j| ≤ B} :=
    fun B x hx y hy a b ha hb hab j ↦ by
      change |a * x.1.down j + b * y.1.down j| ≤ B
      calc |a * x.1.down j + b * y.1.down j|
          ≤ |a * x.1.down j| + |b * y.1.down j| := abs_add_le _ _
        _ = a * |x.1.down j| + b * |y.1.down j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
          (mul_le_mul_of_nonneg_left (hy j) hb)
        _ = B := by rw [← add_mul, hab, one_mul]
  refine ⟨E, inferInstance, inferInstance, X, Y, H, φ, V, hV,
    fun j ↦ by simp [hε_pos.le], fun j ↦ by simp [hδ_pos.le],
    fun _ hx j ↦ by change |-(_)| ≤ ε; rw [abs_neg]; exact hx j,
    fun _ hy j ↦ by change |-(_)| ≤ δ; rw [abs_neg]; exact hy j,
    hconv_box ε, hconv_box δ, ?_, ?_, ?_⟩
  · intro g hgV
    let v : ULift.{u} (Fin d → ℝ) := ⟨fun j ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (χ j g)).1⟩
    let f : G →₀ ℤ := Finsupp.single g (1 : ℤ)
    have hcoe : ∀ j : Fin d, (v.down j : UnitAddCircle) = χ j g := fun j ↦ AddCircle.coe_equivIoc
    have hv_abs : ∀ j : Fin d, |v.down j| ≤ ε := fun j ↦ by
      have hmem := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (χ j g)).2
      have hle_half : |v.down j| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one, abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [← (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hle_half, hcoe j]
      exact hgV j
    have hpH : (v, castF f) ∈ H := ⟨f, rfl, fun j ↦ by
      have hsum : sumG f = g := by simp [sumG, f]
      rw [hsum, hcoe j]⟩
    refine ⟨⟨(v, castF f), hpH⟩, hv_abs, ?_⟩
    change sumG (finsuppFloor (castF f)) = g
    rw [finsuppFloor_cast]; simp [sumG, f]
  · rintro _ ⟨⟨⟨v, _⟩, f, hf, hχf⟩, hyY, rfl⟩
    apply hχ_sub
    intro j
    dsimp [φ]
    dsimp only at hf
    rw [hf, finsuppFloor_cast, ← hχf j]
    exact (by simpa [UnitAddCircle.norm_eq] using round_le (v.down j) 0 :
      ‖(v.down j : UnitAddCircle)‖ ≤ |v.down j|).trans (hyY j)
  · -- Step 4: Bound the `k`-th Kolmogorov diameter via `L = ⊥` (`k ≤ d`) or `L = ℝ^d` (`d < k`).
    intro k hk1
    have hck_pos : 0 < c / k := div_pos hc (Nat.cast_pos.mpr hk1)
    by_cases hkd : k ≤ d
    · have hmax : max d 1 = d := max_eq_left (hk1.trans hkd)
      have hε_le : ε ≤ (c / k) * δ := by
        calc ε ≤ (c / max d 1) * δ := min_le_right _ _
          _ = (c / d) * δ := by rw [hmax]
          _ ≤ (c / k) * δ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hc.le (Nat.cast_pos.mpr hk1) (Nat.cast_le.mpr hkd))
            hδ_pos.le
      refine ⟨⊥, inferInstance, by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hk1,
        fun ⟨v, g⟩ hvX ↦ ?_⟩
      refine ⟨(c / k) • ((c / k)⁻¹ • v, (c / k)⁻¹ • g), Set.smul_mem_smul_set fun j ↦ ?_,
        0, rfl, ?_⟩
      · change |(c / k)⁻¹ * v.down j| ≤ δ
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hck_pos.le)]
        calc (c / k)⁻¹ * |v.down j| ≤ (c / k)⁻¹ * ε :=
              mul_le_mul_of_nonneg_left (hvX j) (inv_nonneg.mpr hck_pos.le)
          _ ≤ (c / k)⁻¹ * ((c / k) * δ) :=
              mul_le_mul_of_nonneg_left hε_le (inv_nonneg.mpr hck_pos.le)
          _ = δ := inv_mul_cancel_left₀ hck_pos.ne' δ
      · change (c / k) • ((c / k)⁻¹ • v, (c / k)⁻¹ • g) + 0 = (v, g)
        rw [add_zero, Prod.smul_mk, smul_smul, smul_smul,
          mul_inv_cancel₀ hck_pos.ne', one_smul, one_smul]
    · have hdk : d < k := lt_of_not_ge hkd
      let inl : ULift.{u} (Fin d → ℝ) →ₗ[ℝ] E :=
        LinearMap.inl ℝ (ULift.{u} (Fin d → ℝ)) (G →₀ ℝ)
      let L : Submodule ℝ E := LinearMap.range inl
      let eL : (Fin d → ℝ) ≃ₗ[ℝ] L :=
        (ULift.moduleEquiv (R := ℝ) (M := Fin d → ℝ)).symm.trans
          (LinearEquiv.ofInjective inl LinearMap.inl_injective)
      have hL_dim : Module.finrank ℝ L = d := by
        rw [← eL.finrank_eq, Module.finrank_fin_fun]
      refine ⟨L, eL.finiteDimensional, hL_dim.symm ▸ hdk, fun ⟨v, g⟩ _ ↦ ?_⟩
      refine ⟨(c / k) • (0, (c / k)⁻¹ • g),
        Set.smul_mem_smul_set (fun j ↦ by simp [hδ_pos.le]), (v, 0), ⟨v, rfl⟩,
        Prod.ext
          (by change (c / k) • (0 : ULift.{u} (Fin d → ℝ)) + v = v; rw [smul_zero, zero_add])
          (by change (c / k) • ((c / k)⁻¹ • g) + 0 = g
              rw [add_zero, smul_smul, mul_inv_cancel₀ hck_pos.ne', one_smul])⟩

/-- **Banaszczyk Prop. 7.5**: every locally compact Hausdorff abelian topological group is
nuclear. -/
theorem of_locallyCompactSpace {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] :
    IsNuclearGroup G := by
  obtain ⟨n, H, K, _, hK_comp, ⟨e⟩⟩ := exists_vectorSplitting G
  have _ : CompactSpace K := hK_comp
  have _ : IsNuclearGroup ℝ := isNuclearGroup_real
  have _ : IsNuclearGroup (Fin n → ℝ) := IsNuclearGroup.pi
  have _ : IsNuclearGroup K := IsNuclearGroup.of_isPrecompact
  have _ : IsNuclearGroup H := IsNuclearGroup.of_openSubgroup K
  have _ : IsNuclearGroup ((Fin n → ℝ) × H) := IsNuclearGroup.prod
  exact IsNuclearGroup.of_continuousAddEquiv e

end IsNuclearGroup

/-! ### Section 4: Positive Nuclear Witnesses -/

/-- Positive witness: `UnitAddCircle = ℝ ⧸ ℤ` is nuclear. -/
theorem isNuclearGroup_unitAddCircle : IsNuclearGroup UnitAddCircle :=
  IsNuclearGroup.of_isPrecompact

/-- Instance version of `isNuclearGroup_unitAddCircle`. -/
instance instIsNuclearGroupUnitAddCircle : IsNuclearGroup UnitAddCircle :=
  isNuclearGroup_unitAddCircle

/-- Positive witness: the Fréchet product space `ℕ → ℝ` is nuclear. -/
theorem isNuclearGroup_pi_nat_real : IsNuclearGroup (ℕ → ℝ) := by
  have _ : IsNuclearGroup ℝ := isNuclearGroup_real
  exact IsNuclearGroup.pi

/-- Positive witness: the Cantor group `ℕ → ZMod 2` is nuclear. -/
theorem isNuclearGroup_pi_nat_zmod_two : IsNuclearGroup (ℕ → ZMod 2) := by
  have _ : IsNuclearGroup (ZMod 2) := IsNuclearGroup.of_discreteTopology
  exact IsNuclearGroup.pi

end
