/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import PaperLib.NumberTheory.Sieve.MalleAsymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Order.Northcott

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded-Height Counting, Peyre Equidistribution, and Manin–Peyre Conjectures

This module formalizes general Northcott bounded-height counting functions, negligible-complement
asymptotic equivalence, Peyre's adelic equidistribution criterion with respect to a finite measure
$\omega$ on a topological space $\Omega$, and the closed-subscheme and thin-set formulations of the
Manin–Peyre linear growth conjecture on smooth Fano varieties over number fields.

## Main declarations

* `PaperLib.Height.heightCount`, `PaperLib.Height.heightSubsetCount`,
  `PaperLib.Height.heightCount_mono`, `PaperLib.Height.heightCount_comp_equiv`,
  `PaperLib.Height.heightCount_eq_add_compl`,
  `PaperLib.Height.isEquivalent_heightCount_of_compl_isLittleO`.
* `PaperLib.Height.IsHeightEquidistributed`,
  `PaperLib.Height.IsHeightEquidistributed.smul_pos`,
  `PaperLib.Height.IsHeightEquidistributed.eventually_heightCount_pos`,
  `PaperLib.Height.IsHeightEquidistributed.tendsto_of_measure_zero`,
  `PaperLib.Height.IsHeightEquidistributed.eventually_ge_half_density`.
* `PaperLib.AlgebraicGeometry.projectiveSpaceMulHeight`,
  `PaperLib.AlgebraicGeometry.analytificationBaseChange`,
  `PaperLib.AlgebraicGeometry.analytificationBaseChange_hom`,
  `PaperLib.AlgebraicGeometry.analytificationBaseChange_fst`,
  `PaperLib.AlgebraicGeometry.Scheme.HasZariskiDensePoints`,
  `PaperLib.AlgebraicGeometry.Scheme.hasZariskiDensePoints_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.picardRankFree`,
  `PaperLib.AlgebraicGeometry.Scheme.picardRankFree_def`,
  `PaperLib.AlgebraicGeometry.Scheme.IsProperClosedPointSubset`,
  `PaperLib.AlgebraicGeometry.Scheme.isProperClosedPointSubset_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.isProperClosedPointSubset_empty`,
  `PaperLib.AlgebraicGeometry.Scheme.IsThinCoverPiece`,
  `PaperLib.AlgebraicGeometry.Scheme.isThinCoverPiece_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.IsThinCoverPiece.isThinPointSubset`,
  `PaperLib.AlgebraicGeometry.Scheme.IsThinPointSubset`,
  `PaperLib.AlgebraicGeometry.Scheme.isThinPointSubset_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.IsAnticanonicalHeight`,
  `PaperLib.AlgebraicGeometry.Scheme.isAnticanonicalHeight_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.IsAnticanonicalHeight.isProper`,
  `PaperLib.AlgebraicGeometry.Scheme.IsAnticanonicalHeight.northcott`,
  `PaperLib.AlgebraicGeometry.Scheme.IsAnticanonicalHeight.pos`.
* `PaperLib.AlgebraicGeometry.ManinClosedSubschemeConjecture`,
  `PaperLib.AlgebraicGeometry.maninClosedSubschemeConjecture_iff`,
  `PaperLib.AlgebraicGeometry.ManinThinSetConjecture`,
  `PaperLib.AlgebraicGeometry.maninThinSetConjecture_iff`,
  `PaperLib.AlgebraicGeometry.ManinClosedSubschemeConjecture.to_thinSet`.

## References

* J. Franke, Y. I. Manin, and Y. Tschinkel, *Rational points of bounded height on Fano varieties*,
  Invent. Math. 95 (1989), 421–435.
* E. Peyre, *Hauteurs et mesures de Tamagawa sur les variétés de Fano*, Duke Math. J. 79 (1995),
  101–218.
* E. Peyre, *Liberté et accumulation*, Doc. Math. 22 (2017), 1615–1659.
-/

public section

open Asymptotics CategoryTheory Filter MeasureTheory Topology
open scoped TensorProduct

namespace PaperLib

namespace Height

/-! ### 1. Bounded-Height Counting Functions and Negligible-Complement Asymptotics -/

section Counting

/-- Number of points $x \in \alpha$ of height $H(x) \le B$. -/
noncomputable def heightCount {α : Type*} (H : α → ℝ) (B : ℝ) : ℕ :=
  Set.ncard {x : α | H x ≤ B}

lemma heightCount_def {α : Type*} (H : α → ℝ) (B : ℝ) :
    heightCount H B = Set.ncard {x : α | H x ≤ B} := by
  rfl

/-- Number of points $x \in S$ of height $H(x) \le B$. -/
noncomputable def heightSubsetCount {α : Type*} (S : Set α) (H : α → ℝ) (B : ℝ) : ℕ :=
  Set.ncard {x : α | x ∈ S ∧ H x ≤ B}

lemma heightSubsetCount_def {α : Type*} (S : Set α) (H : α → ℝ) (B : ℝ) :
    heightSubsetCount S H B = Set.ncard {x : α | x ∈ S ∧ H x ≤ B} := by
  rfl

@[simp, grind =]
theorem heightSubsetCount_univ {α : Type*} (H : α → ℝ) (B : ℝ) :
    heightSubsetCount Set.univ H B = heightCount H B := by
  simp [heightSubsetCount, heightCount]

@[simp, grind =]
theorem heightSubsetCount_empty {α : Type*} (H : α → ℝ) (B : ℝ) :
    heightSubsetCount ∅ H B = 0 := by
  simp [heightSubsetCount]

/-- Monotonicity of `heightCount` with respect to the height bound $B$ for Northcott $H$. -/
theorem heightCount_mono {α : Type*} {H : α → ℝ} [Northcott H] {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    heightCount H B₁ ≤ heightCount H B₂ :=
  Set.ncard_le_ncard (fun _ hx ↦ le_trans hx hB) (Northcott.finite_le B₂)

/-- Restricting to any subset $S \subseteq \alpha$ does not increase the bounded-height count. -/
theorem heightSubsetCount_le_heightCount {α : Type*} {H : α → ℝ} [Northcott H]
    (S : Set α) (B : ℝ) :
    heightSubsetCount S H B ≤ heightCount H B :=
  Set.ncard_le_ncard (fun _ hx ↦ hx.2) (Northcott.finite_le B)

/-- Invariance of `heightCount` under precomposition with an equivalence
$e : \alpha \simeq \beta$. -/
theorem heightCount_comp_equiv {α β : Type*} (e : α ≃ β) (H : β → ℝ) (B : ℝ) :
    heightCount (H ∘ e) B = heightCount H B :=
  Set.ncard_congr (fun x _ ↦ e x) (fun _ hx ↦ hx) (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩)

/-- Exact partition identity $N(\alpha, H, B) = N(S, H, B) + N(S^c, H, B)$ for Northcott $H$. -/
theorem heightCount_eq_add_compl {α : Type*} {H : α → ℝ} [Northcott H]
    (S : Set α) (B : ℝ) :
    heightCount H B = heightSubsetCount S H B + heightSubsetCount Sᶜ H B := by
  have hfin₁ : {x : α | x ∈ S ∧ H x ≤ B}.Finite :=
    (Northcott.finite_le (h := H) B).subset fun _ hx ↦ hx.2
  have hfin₂ : {x : α | x ∈ Sᶜ ∧ H x ≤ B}.Finite :=
    (Northcott.finite_le (h := H) B).subset fun _ hx ↦ hx.2
  have hdisj : Disjoint {x : α | x ∈ S ∧ H x ≤ B} {x : α | x ∈ Sᶜ ∧ H x ≤ B} :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1 hx₁.1
  have hunion : {x : α | x ∈ S ∧ H x ≤ B} ∪ {x : α | x ∈ Sᶜ ∧ H x ≤ B} = {x : α | H x ≤ B} := by
    ext x
    by_cases hxS : x ∈ S <;> simp [hxS]
  rw [heightCount, ← hunion, Set.ncard_union_eq hdisj hfin₁ hfin₂,
    ← heightSubsetCount_def, ← heightSubsetCount_def]

/-- **Negligible-complement asymptotic transfer**: if $H$ is Northcott and the complement count
$N(S^c, H, B)$ is $o(N(S, H, B))$ as $B \to \infty$, then
$N(\alpha, H, B) \sim N(S, H, B)$. -/
theorem isEquivalent_heightCount_of_compl_isLittleO {α : Type*} {H : α → ℝ} [Northcott H]
    {S : Set α}
    (ho : (fun B : ℝ ↦ (heightSubsetCount Sᶜ H B : ℝ)) =o[atTop]
      (fun B : ℝ ↦ (heightSubsetCount S H B : ℝ))) :
    (fun B : ℝ ↦ (heightCount H B : ℝ)) ~[atTop]
      (fun B : ℝ ↦ (heightSubsetCount S H B : ℝ)) := by
  have hsum : (fun B : ℝ ↦ (heightCount H B : ℝ)) =
      fun B : ℝ ↦ (heightSubsetCount S H B : ℝ) + (heightSubsetCount Sᶜ H B : ℝ) :=
    funext fun B ↦ by exact_mod_cast heightCount_eq_add_compl S B
  rw [hsum]
  exact IsEquivalent.refl.add_isLittleO ho

end Counting

/-! ### 2. Peyre's Adelic Equidistribution Property -/

section Equidistribution

/-- **Peyre Equidistribution**: points of $\alpha$ with height $H : \alpha \to \mathbb{R}$ are
equidistributed along $\iota : \alpha \to \Omega$ with respect to a nonzero finite measure $\omega$
on $\Omega$ if for every open continuity set $W \subseteq \Omega$ ($\omega(\partial W) = 0$), the
proportion of points with $H(x) \le B$ landing in $W$ converges to $\omega(W) / \omega(\Omega)$. -/
def IsHeightEquidistributed {α Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (H : α → ℝ) (ι : α → Ω) (ω : Measure Ω) : Prop :=
  ω Set.univ ≠ 0 ∧ ω Set.univ ≠ ⊤ ∧
    ∀ W : Set Ω, IsOpen W → ω (frontier W) = 0 →
      Tendsto (fun B : ℝ ↦ (heightSubsetCount (ι ⁻¹' W) H B : ℝ) / (heightCount H B : ℝ))
        atTop (𝓝 (ω.real W / ω.real Set.univ))

lemma isHeightEquidistributed_def {α Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (H : α → ℝ) (ι : α → Ω) (ω : Measure Ω) :
    IsHeightEquidistributed H ι ω =
      (ω Set.univ ≠ 0 ∧ ω Set.univ ≠ ⊤ ∧
        ∀ W : Set Ω, IsOpen W → ω (frontier W) = 0 →
          Tendsto (fun B : ℝ ↦ (heightSubsetCount (ι ⁻¹' W) H B : ℝ) / (heightCount H B : ℝ))
            atTop (𝓝 (ω.real W / ω.real Set.univ))) := by
  rfl

namespace IsHeightEquidistributed

/-- Scaling $\omega$ by any positive real constant $c > 0$ preserves Peyre equidistribution. -/
theorem smul_pos {α Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {H : α → ℝ} {ι : α → Ω} {ω : Measure Ω} (h : IsHeightEquidistributed H ι ω)
    {c : ℝ} (hc : 0 < c) :
    IsHeightEquidistributed H ι (ENNReal.ofReal c • ω) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  refine ⟨?_, ?_, fun W hW hfr ↦ ?_⟩
  · simp [hc0, h.1]
  · simp [ENNReal.mul_eq_top, h.2.1]
  · have hfr' : ω (frontier W) = 0 := by
      have hm : ENNReal.ofReal c * ω (frontier W) = 0 := by simpa [smul_apply] using hfr
      exact (mul_eq_zero.mp hm).resolve_left hc0
    have hlim := h.2.2 W hW hfr'
    have hratio : (ENNReal.ofReal c • ω).real W / (ENNReal.ofReal c • ω).real Set.univ =
        ω.real W / ω.real Set.univ := by
      simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hc.le]
      exact mul_div_mul_left _ _ hc.ne'
    rw [hratio]
    exact hlim

/-- Any open continuity set $W \subseteq \Omega$ of measure $\omega(W) = 0$ has limiting
bounded-height density $0$. -/
theorem tendsto_of_measure_zero {α Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {H : α → ℝ} {ι : α → Ω} {ω : Measure Ω} (h : IsHeightEquidistributed H ι ω)
    {W : Set Ω} (hW : IsOpen W) (hfr : ω (frontier W) = 0) (hw0 : ω W = 0) :
    Tendsto (fun B : ℝ ↦ (heightSubsetCount (ι ⁻¹' W) H B : ℝ) / (heightCount H B : ℝ))
      atTop (𝓝 0) := by
  have hlim := h.2.2 W hW hfr
  simpa [measureReal_def, hw0] using hlim

/-- If $(\alpha, H, \iota, \omega)$ is equidistributed, then $N(\alpha, H, B) > 0$ eventually as
$B \to \infty$. -/
theorem eventually_heightCount_pos {α Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {H : α → ℝ} {ι : α → Ω} {ω : Measure Ω} (h : IsHeightEquidistributed H ι ω) :
    ∀ᶠ B in atTop, 0 < heightCount H B := by
  have huniv_pos : 0 < ω.real Set.univ := ENNReal.toReal_pos h.1 h.2.1
  have hlim := h.2.2 Set.univ isOpen_univ (by simp)
  simp only [Set.preimage_univ, heightSubsetCount_univ, div_self huniv_pos.ne'] at hlim
  filter_upwards [(tendsto_order.mp hlim).1 (1 / 2 : ℝ) (by norm_num)] with B hB
  by_contra h0
  have hzero : heightCount H B = 0 := Nat.eq_zero_of_not_pos h0
  simp only [hzero, Nat.cast_zero, div_zero] at hB
  linarith

/-- **Positive-proportion lower bound**: if $W \subseteq \Omega$ is an open continuity set of
strictly positive measure $\omega(W) > 0$, then eventually at least half of the limiting density
$\frac{1}{2} \frac{\omega(W)}{\omega(\Omega)}$ of bounded-height points fall in $\iota^{-1}(W)$. -/
theorem eventually_ge_half_density {α Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {H : α → ℝ} {ι : α → Ω} {ω : Measure Ω} (h : IsHeightEquidistributed H ι ω)
    {W : Set Ω} (hW : IsOpen W) (hfr : ω (frontier W) = 0) (hw_pos : 0 < ω.real W) :
    let δ := ω.real W / (2 * ω.real Set.univ)
    0 < δ ∧ ∀ᶠ B in atTop,
      δ * (heightCount H B : ℝ) ≤ (heightSubsetCount (ι ⁻¹' W) H B : ℝ) := by
  have huniv_pos : 0 < ω.real Set.univ :=
    ENNReal.toReal_pos h.1 h.2.1
  set L := ω.real W / ω.real Set.univ
  have hL_pos : 0 < L := div_pos hw_pos huniv_pos
  have half_pos : 0 < ω.real W / (2 * ω.real Set.univ) := by positivity
  have half_lt : ω.real W / (2 * ω.real Set.univ) < L := by
    have h1 : ω.real W / (2 * ω.real Set.univ) = L / 2 := by
      dsimp [L]
      ring
    linarith
  refine ⟨half_pos, ?_⟩
  have hlim := h.2.2 W hW hfr
  filter_upwards [(tendsto_order.mp hlim).1 _ half_lt, h.eventually_heightCount_pos] with
    B hB hc_pos
  have hc_pos' : (0 : ℝ) < (heightCount H B : ℝ) := Nat.cast_pos.mpr hc_pos
  exact (lt_div_iff₀ hc_pos').mp hB |>.le

end IsHeightEquidistributed

end Equidistribution

end Height

/-! ### 3. Manin–Peyre Conjectures on Smooth Fano Varieties over Number Fields -/

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

section ManinPeyre

/-- Standard field-relative Weil multiplicative height $H_F = H_{\mathrm{abs}}^{[F:\mathbb{Q}]}$
on $F$-points of $\mathbb{P}^n_F$, computed via chart coordinates
`projectiveSpaceChartEmbedding F n i`. -/
noncomputable def projectiveSpaceMulHeight (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (p : (projectiveSpace F n).Analytification F) : ℝ :=
  have hp : p ∈ ⋃ i : Fin (n + 1), Set.range (projectiveSpaceChartEmbedding F n i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding]
    exact Set.mem_univ p
  let i := (Set.mem_iUnion.mp hp).choose
  let w := (Set.mem_iUnion.mp hp).choose_spec.choose
  _root_.Height.mulHeight (Fin.insertNth (α := fun _ ↦ F) i 1 w)

/-- Evaluation of `projectiveSpaceMulHeight` on any affine chart `projectiveSpaceChartEmbedding`. -/
theorem projectiveSpaceMulHeight_chart (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (i : Fin (n + 1)) (w : Fin n → F) :
    projectiveSpaceMulHeight F n (projectiveSpaceChartEmbedding F n i w) =
      _root_.Height.mulHeight (Fin.insertNth (α := fun _ ↦ F) i 1 w) := by
  let p := projectiveSpaceChartEmbedding F n i w
  have hp : p ∈ ⋃ k : Fin (n + 1), Set.range (projectiveSpaceChartEmbedding F n k) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding]
    exact Set.mem_univ p
  let k := (Set.mem_iUnion.mp hp).choose
  let u := (Set.mem_iUnion.mp hp).choose_spec.choose
  have hku : projectiveSpaceChartEmbedding F n k u = p :=
    (Set.mem_iUnion.mp hp).choose_spec.choose_spec
  obtain ⟨c, hc0, hrel⟩ := (projectiveSpaceChartEmbedding_eq_iff (K := F)).mp hku
  change _root_.Height.mulHeight (Fin.insertNth (α := fun _ ↦ F) k 1 u) =
    _root_.Height.mulHeight (Fin.insertNth (α := fun _ ↦ F) i 1 w)
  rw [hrel, _root_.Height.mulHeight_smul_eq_mulHeight _ hc0]

/-- Normalization check: on $\mathbb{P}^1_F(F)$, `[2 : 1]` has field-relative height
$2^{[F : \mathbb{Q}]}$. -/
theorem projectiveSpaceMulHeight_chart_two (F : Type u) [Field F] [NumberField F] :
    projectiveSpaceMulHeight F 1 (projectiveSpaceChartEmbedding F 1 1 fun _ ↦ (2 : F)) =
      (2 : ℝ) ^ Module.finrank ℚ F := by
  rw [projectiveSpaceMulHeight_chart]
  have hne : (Fin.insertNth (α := fun _ ↦ F) (1 : Fin 2) (1 : F) fun _ ↦ (2 : F)) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp at h1
  rw [NumberField.mulHeight_eq hne]
  have hfin : (∏ᶠ v : NumberField.FinitePlace F,
      ⨆ i : Fin 2, v (Fin.insertNth (α := fun _ ↦ F) (1 : Fin 2) 1 (fun _ ↦ (2 : F)) i)) =
      1 := by
    refine finprod_eq_one_of_forall_eq_one fun v ↦ le_antisymm ?_
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by simp))
    refine ciSup_le fun i ↦ ?_
    fin_cases i
    · have hna : IsNonarchimedean v.1 :=
        _root_.Height.AdmissibleAbsValues.isNonarchimedean (K := F) v.1 v.2
      change v.1 (2 : F) ≤ 1
      simpa [show (2 : F) = 1 + 1 by norm_num] using (hna (1 : F) 1).trans (by simp)
    · simp
  rw [hfin, mul_one]
  have hinf : ∀ w : NumberField.InfinitePlace F,
      (⨆ i : Fin 2, w (Fin.insertNth (α := fun _ ↦ F) (1 : Fin 2) 1 (fun _ ↦ (2 : F)) i)) =
      2 := fun w ↦
    le_antisymm (ciSup_le fun i ↦ by
      fin_cases i
      · exact (by simpa using w.map_natCast 2 : w 2 = 2).le
      · simp)
      (le_ciSup_of_le (Finite.bddAbove_range _) 0 <| by
        change (2 : ℝ) ≤ w (2 : F)
        exact (w.map_natCast 2).symm.le)
  simp_rw [hinf, Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]

/-- Rational points $X(F)$ (`X.Analytification F`) are Zariski-dense in $X$ if their underlying
scheme points form a dense subset of $X$. -/
def Scheme.HasZariskiDensePoints (F : Type u) [Field F] (X : _root_.AlgebraicGeometry.Scheme.{u})
    [X.Over (Spec (.of F))] : Prop :=
  Dense (Set.range fun p : X.Analytification F ↦ p.toScheme)

/-- Characterization of Zariski-dense $F$-points `Scheme.HasZariskiDensePoints F X`. -/
theorem Scheme.hasZariskiDensePoints_iff (F : Type u) [Field F]
    (X : _root_.AlgebraicGeometry.Scheme.{u}) [X.Over (Spec (.of F))] :
    Scheme.HasZariskiDensePoints F X ↔
      Dense (Set.range fun p : X.Analytification F ↦ p.toScheme) :=
  Iff.rfl

/-- Rational Picard rank
$\mathrm{rk}(\mathrm{Pic}(X)) = \dim_{\mathbb{Q}}(\mathrm{Pic}(X) \otimes_{\mathbb{Z}}
\mathbb{Q})$. -/
noncomputable def Scheme.picardRankFree (X : _root_.AlgebraicGeometry.Scheme.{u}) : ℕ :=
  Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X))

/-- Definitional unfolding of `Scheme.picardRankFree X`. -/
theorem Scheme.picardRankFree_def (X : _root_.AlgebraicGeometry.Scheme.{u}) :
    Scheme.picardRankFree X = Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X)) := by
  rfl

/-- A subset $Z \subseteq X(F)$ is the $F$-point locus of a proper closed subscheme if there exists
a closed immersion $\iota : Y \hookrightarrow X$ with $\mathrm{im}(\iota) \neq X$ such that
$Z = \{p \in X(F) \mid p_{\mathrm{sch}} \in \mathrm{im}(\iota)\}$. -/
def Scheme.IsProperClosedPointSubset (F : Type u) [Field F]
    (X : _root_.AlgebraicGeometry.Scheme.{u}) [X.Over (Spec (.of F))]
    (Z : Set (X.Analytification F)) : Prop :=
  ∃ (Y : _root_.AlgebraicGeometry.Scheme.{u}) (ι : Y ⟶ X),
    IsClosedImmersion ι ∧ Set.range ι.base ≠ Set.univ ∧
      Z = { p : X.Analytification F | p.toScheme ∈ Set.range ι.base }

/-- Characterization of a proper closed subscheme locus `Scheme.IsProperClosedPointSubset F X Z`. -/
theorem Scheme.isProperClosedPointSubset_iff (F : Type u) [Field F]
    (X : _root_.AlgebraicGeometry.Scheme.{u}) [X.Over (Spec (.of F))]
    (Z : Set (X.Analytification F)) :
    Scheme.IsProperClosedPointSubset F X Z ↔
      ∃ (Y : _root_.AlgebraicGeometry.Scheme.{u}) (ι : Y ⟶ X),
        IsClosedImmersion ι ∧ Set.range ι.base ≠ Set.univ ∧
          Z = { p : X.Analytification F | p.toScheme ∈ Set.range ι.base } :=
  Iff.rfl

/-- For any nonempty $F$-scheme $X$, the empty subset of $X(F)$ is the $F$-point locus of the
initial closed subscheme $\varnothing \hookrightarrow X$. -/
theorem Scheme.isProperClosedPointSubset_empty (F : Type u) [Field F]
    (X : _root_.AlgebraicGeometry.Scheme.{u}) [X.Over (Spec (.of F))] [Nonempty X] :
    Scheme.IsProperClosedPointSubset F X ∅ :=
  ⟨⊥_ _root_.AlgebraicGeometry.Scheme.{u}, Limits.initial.to X, inferInstance,
    fun h ↦ by obtain ⟨y, _⟩ := h ▸ Set.mem_univ (Classical.arbitrary X); exact IsEmpty.false y,
    by ext p; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
       rintro ⟨y, _⟩; exact IsEmpty.false y⟩

/-- Elementary thin piece in $X(F)$: either the $F$-point locus of a proper closed subscheme, or
the image of $V(F) \to X(F)$ along a finite-type
(`LocallyOfFiniteType π ∧ QuasiCompact π`), dominant, generically quasi-finite $F$-morphism
$\pi : V \to X$ admitting no section over any nonempty open subscheme of $X$. -/
def Scheme.IsThinCoverPiece (F : Type u) [Field F] (X : _root_.AlgebraicGeometry.Scheme.{u})
    [X.Over (Spec (.of F))] (A : Set (X.Analytification F)) : Prop :=
  Scheme.IsProperClosedPointSubset F X A ∨
    ∃ (V : _root_.AlgebraicGeometry.Scheme.{u}) (_ : V.Over (Spec (.of F))) (π : V ⟶ X)
      (_ : _root_.AlgebraicGeometry.Scheme.Hom.IsOver π (Spec (.of F))),
      LocallyOfFiniteType π ∧ QuasiCompact π ∧ IsDominant π ∧
      (∃ U : X.Opens, Dense (U : Set X) ∧ LocallyQuasiFinite (π ∣_ U)) ∧
      (∀ U : X.Opens, U ≠ ⊥ →
        ¬ ∃ s : (U : _root_.AlgebraicGeometry.Scheme.{u}) ⟶ V, s ≫ π = U.ι) ∧
      A = Set.range (_root_.AlgebraicGeometry.Scheme.Hom.analytificationMap (K := F) π)

/-- Characterization of an elementary thin cover piece `Scheme.IsThinCoverPiece F X A`. -/
theorem Scheme.isThinCoverPiece_iff (F : Type u) [Field F]
    (X : _root_.AlgebraicGeometry.Scheme.{u}) [X.Over (Spec (.of F))]
    (A : Set (X.Analytification F)) :
    Scheme.IsThinCoverPiece F X A ↔
      Scheme.IsProperClosedPointSubset F X A ∨
        ∃ (V : _root_.AlgebraicGeometry.Scheme.{u}) (_ : V.Over (Spec (.of F))) (π : V ⟶ X)
          (_ : _root_.AlgebraicGeometry.Scheme.Hom.IsOver π (Spec (.of F))),
          LocallyOfFiniteType π ∧ QuasiCompact π ∧ IsDominant π ∧
          (∃ U : X.Opens, Dense (U : Set X) ∧ LocallyQuasiFinite (π ∣_ U)) ∧
          (∀ U : X.Opens, U ≠ ⊥ →
            ¬ ∃ s : (U : _root_.AlgebraicGeometry.Scheme.{u}) ⟶ V, s ≫ π = U.ι) ∧
          A = Set.range (_root_.AlgebraicGeometry.Scheme.Hom.analytificationMap (K := F) π) :=
  Iff.rfl

/-- A subset $Z \subseteq X(F)$ is *thin* (in the sense of Serre) if it is covered by finitely many
elementary thin pieces. -/
def Scheme.IsThinPointSubset (F : Type u) [Field F] (X : _root_.AlgebraicGeometry.Scheme.{u})
    [X.Over (Spec (.of F))] (Z : Set (X.Analytification F)) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Set (X.Analytification F)),
    (∀ i, Scheme.IsThinCoverPiece F X (P i)) ∧ Z ⊆ ⋃ i, P i

/-- Characterization of a Serre thin subset `Scheme.IsThinPointSubset F X Z`. -/
theorem Scheme.isThinPointSubset_iff (F : Type u) [Field F]
    (X : _root_.AlgebraicGeometry.Scheme.{u}) [X.Over (Spec (.of F))]
    (Z : Set (X.Analytification F)) :
    Scheme.IsThinPointSubset F X Z ↔
      ∃ (k : ℕ) (P : Fin k → Set (X.Analytification F)),
        (∀ i, Scheme.IsThinCoverPiece F X (P i)) ∧ Z ⊆ ⋃ i, P i :=
  Iff.rfl

/-- The empty subset of $X(F)$ is thin. -/
theorem Scheme.isThinPointSubset_empty (F : Type u) [Field F]
    (X : _root_.AlgebraicGeometry.Scheme.{u}) [X.Over (Spec (.of F))] :
    Scheme.IsThinPointSubset F X ∅ :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, Set.empty_subset _⟩

/-- Every elementary thin cover piece in $X(F)$ is thin in $X(F)$. -/
theorem Scheme.IsThinCoverPiece.isThinPointSubset {F : Type u} [Field F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    {A : Set (X.Analytification F)} (hA : Scheme.IsThinCoverPiece F X A) :
    Scheme.IsThinPointSubset F X A :=
  ⟨1, fun _ ↦ A, fun _ ↦ hA, fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩⟩

/-- Every $F$-point locus of a proper closed subscheme of $X$ is thin in $X(F)$. -/
theorem Scheme.IsProperClosedPointSubset.isThinPointSubset {F : Type u} [Field F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    {Z : Set (X.Analytification F)} (hZ : Scheme.IsProperClosedPointSubset F X Z) :
    Scheme.IsThinPointSubset F X Z :=
  Scheme.IsThinCoverPiece.isThinPointSubset (Or.inl hZ)

/-- Thin subsets of $X(F)$ are closed under binary union. -/
theorem Scheme.IsThinPointSubset.union {F : Type u} [Field F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    {Z₁ Z₂ : Set (X.Analytification F)}
    (h₁ : Scheme.IsThinPointSubset F X Z₁) (h₂ : Scheme.IsThinPointSubset F X Z₂) :
    Scheme.IsThinPointSubset F X (Z₁ ∪ Z₂) := by
  obtain ⟨k₁, P₁, hP₁, hsub₁⟩ := h₁
  obtain ⟨k₂, P₂, hP₂, hsub₂⟩ := h₂
  refine ⟨k₁ + k₂, Fin.addCases P₁ P₂, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · refine Fin.addCases
      (motive := fun i ↦ Scheme.IsThinCoverPiece F X (Fin.addCases P₁ P₂ i))
      (fun i₁ ↦ by simpa using hP₁ i₁) (fun i₂ ↦ by simpa using hP₂ i₂) i
  · rcases hx with hx₁ | hx₂
    · obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp (hsub₁ hx₁)
      exact Set.mem_iUnion.mpr ⟨Fin.castAdd k₂ i₁, by simpa using hi₁⟩
    · obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp (hsub₂ hx₂)
      exact Set.mem_iUnion.mpr ⟨Fin.natAdd k₁ i₂, by simpa using hi₂⟩

/-- Canonical inclusion $X(F) \to X_K(K)$ induced by a field extension $F \to K$. -/
noncomputable def analytificationBaseChange (F : Type u) [Field F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    (K : Type u) [Field K] [Algebra F K] (p : X.Analytification F) :
    (X.scalarExtend F K).Analytification K :=
  ⟨(Limits.pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ p.hom) (𝟙 _)
      (by simp [Category.assoc, p.over]) : Spec (.of K) ⟶ X.scalarExtend F K),
    by
      rw [_root_.AlgebraicGeometry.Scheme.scalarExtend_over]
      exact Limits.pullback.lift_snd _ _ _⟩

/-- Underlying scheme morphism $\mathrm{Spec}\,K \to X_K$ of `analytificationBaseChange F K p`. -/
theorem analytificationBaseChange_hom (F : Type u) [Field F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    (K : Type u) [Field K] [Algebra F K] (p : X.Analytification F) :
    (analytificationBaseChange F K p).hom =
      (Limits.pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ p.hom) (𝟙 _)
        (by simp [Category.assoc, p.over]) : Spec (.of K) ⟶ X.scalarExtend F K) := by
  rfl

/-- Compatibility of `analytificationBaseChange` with the canonical projection
`X.scalarExtendFst F K : X_K ⟶ X`. -/
theorem analytificationBaseChange_fst (F : Type u) [Field F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    (K : Type u) [Field K] [Algebra F K] (p : X.Analytification F) :
    (analytificationBaseChange F K p).hom ≫ X.scalarExtendFst F K =
      Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ p.hom := by
  rw [_root_.AlgebraicGeometry.Scheme.scalarExtendFst_def]
  exact Limits.pullback.lift_fst _ _ _

/-- A positive Northcott function $H : X(F) \to \mathbb{R}_{>0}$ is an *anticanonical Weil
height* (for a continuous adelic metric on $K_X^{-1}$) on a smooth proper $F$-scheme $X$ if for
some $m \ge 1$ and $F$-morphism $f : X \to \mathbb{P}^N_F$ with
$f^* \mathcal{O}_{\mathbb{P}^N}(1) \cong (K_X^{-1})^{\otimes m}$, $H^m$ equals
`projectiveSpaceMulHeight F N ∘ f(F)` up to positive continuous local metric scaling factors
$\psi_w : X(F_w) \to \mathbb{R}_{>0}$ ($w \mid \infty$) and
$\psi_v : X(F_v) \to \mathbb{R}_{>0}$ ($v \nmid \infty$, identically $1$ for cofinitely many
$v$). -/
def Scheme.IsAnticanonicalHeight (F : Type u) [Field F] [NumberField F]
    (X : _root_.AlgebraicGeometry.Scheme.{u}) [X.Over (Spec (.of F))]
    [Smooth (X ↘ Spec (.of F))] (H : X.Analytification F → ℝ) : Prop :=
  IsProper (X ↘ Spec (.of F)) ∧ Northcott H ∧ (∀ p, 0 < H p) ∧
    ∃ (m N : ℕ) (_ : 1 ≤ m) (f : X ⟶ projectiveSpace F N)
      (_ : _root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of F))),
      LineBundleClass.pullback f
        (LineBundleClass.mk (projectiveSpaceTwistingOne F N)) =
        (anticanonicalClass F X) ^ m ∧
      ∃ (ψ_inf : ∀ w : NumberField.InfinitePlace F,
          C((X.scalarExtend F w.val.Completion).Analytification w.val.Completion, ℝ))
        (ψ_fin : ∀ v : NumberField.FinitePlace F,
          C((X.scalarExtend F (v.maximalIdeal.adicCompletion F)).Analytification
            (v.maximalIdeal.adicCompletion F), ℝ)),
        (∀ w q, 0 < ψ_inf w q) ∧
        (∀ v q, 0 < ψ_fin v q) ∧
        (∀ᶠ v in Filter.cofinite, ψ_fin v = 1) ∧
        ∀ p : X.Analytification F,
          H p ^ m =
            projectiveSpaceMulHeight F N
              (_root_.AlgebraicGeometry.Scheme.Hom.analytificationMap (K := F) f p) *
              (∏ w : NumberField.InfinitePlace F,
                (ψ_inf w (analytificationBaseChange F w.val.Completion p)) ^ w.mult) *
              ∏ᶠ v : NumberField.FinitePlace F,
                ψ_fin v (analytificationBaseChange F (v.maximalIdeal.adicCompletion F) p)

/-- Characterization of an anticanonical Weil height `Scheme.IsAnticanonicalHeight F X H`. -/
theorem Scheme.isAnticanonicalHeight_iff (F : Type u) [Field F] [NumberField F]
    (X : _root_.AlgebraicGeometry.Scheme.{u}) [X.Over (Spec (.of F))]
    [Smooth (X ↘ Spec (.of F))] (H : X.Analytification F → ℝ) :
    Scheme.IsAnticanonicalHeight F X H ↔
      IsProper (X ↘ Spec (.of F)) ∧ Northcott H ∧ (∀ p, 0 < H p) ∧
        ∃ (m N : ℕ) (_ : 1 ≤ m) (f : X ⟶ projectiveSpace F N)
          (_ : _root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of F))),
          LineBundleClass.pullback f
            (LineBundleClass.mk (projectiveSpaceTwistingOne F N)) =
            (anticanonicalClass F X) ^ m ∧
          ∃ (ψ_inf : ∀ w : NumberField.InfinitePlace F,
              C((X.scalarExtend F w.val.Completion).Analytification w.val.Completion, ℝ))
            (ψ_fin : ∀ v : NumberField.FinitePlace F,
              C((X.scalarExtend F (v.maximalIdeal.adicCompletion F)).Analytification
                (v.maximalIdeal.adicCompletion F), ℝ)),
            (∀ w q, 0 < ψ_inf w q) ∧
            (∀ v q, 0 < ψ_fin v q) ∧
            (∀ᶠ v in Filter.cofinite, ψ_fin v = 1) ∧
            ∀ p : X.Analytification F,
              H p ^ m =
                projectiveSpaceMulHeight F N
                  (_root_.AlgebraicGeometry.Scheme.Hom.analytificationMap (K := F) f p) *
                  (∏ w : NumberField.InfinitePlace F,
                    (ψ_inf w (analytificationBaseChange F w.val.Completion p)) ^ w.mult) *
                  ∏ᶠ v : NumberField.FinitePlace F,
                    ψ_fin v (analytificationBaseChange F (v.maximalIdeal.adicCompletion F) p) :=
  Iff.rfl

/-- Any variety admitting an anticanonical Weil height is proper over $F$. -/
theorem Scheme.IsAnticanonicalHeight.isProper {F : Type u} [Field F] [NumberField F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    [Smooth (X ↘ Spec (.of F))] {H : X.Analytification F → ℝ}
    (h : Scheme.IsAnticanonicalHeight F X H) :
    IsProper (X ↘ Spec (.of F)) :=
  h.1

/-- Every anticanonical Weil height satisfies the Northcott finiteness property. -/
theorem Scheme.IsAnticanonicalHeight.northcott {F : Type u} [Field F] [NumberField F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    [Smooth (X ↘ Spec (.of F))] {H : X.Analytification F → ℝ}
    (h : Scheme.IsAnticanonicalHeight F X H) :
    Northcott H :=
  h.2.1

/-- Every anticanonical Weil height is strictly positive on $X(F)$. -/
theorem Scheme.IsAnticanonicalHeight.pos {F : Type u} [Field F] [NumberField F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    [Smooth (X ↘ Spec (.of F))] {H : X.Analytification F → ℝ}
    (h : Scheme.IsAnticanonicalHeight F X H) (p : X.Analytification F) :
    0 < H p :=
  h.2.2.1 p

/-- Any positive Northcott height $H$ whose $m$-th power is the exact projective pullback
`projectiveSpaceMulHeight F N ∘ f(F)` of an $F$-morphism $f : X \to \mathbb{P}^N_F$ with
$f^* \mathcal{O}(1) \cong (K_X^{-1})^{\otimes m}$ is an anticanonical Weil height. -/
theorem Scheme.IsAnticanonicalHeight.of_pullback {F : Type u} [Field F] [NumberField F]
    {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.Over (Spec (.of F))]
    [Smooth (X ↘ Spec (.of F))] [IsProper (X ↘ Spec (.of F))]
    {H : X.Analytification F → ℝ}
    (hN : Northcott H) (hpos : ∀ p, 0 < H p)
    {m N : ℕ} (hm : 1 ≤ m) (f : X ⟶ projectiveSpace F N)
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of F))]
    (hpic : LineBundleClass.pullback f
      (LineBundleClass.mk (projectiveSpaceTwistingOne F N)) =
      (anticanonicalClass F X) ^ m)
    (heq : ∀ p : X.Analytification F,
      H p ^ m = projectiveSpaceMulHeight F N
        (_root_.AlgebraicGeometry.Scheme.Hom.analytificationMap (K := F) f p)) :
    Scheme.IsAnticanonicalHeight F X H :=
  ⟨inferInstance, hN, hpos, m, N, hm, f, inferInstance, hpic,
    fun _ ↦ ContinuousMap.const _ 1, fun _ ↦ ContinuousMap.const _ 1,
    fun _ _ ↦ one_pos, fun _ _ ↦ one_pos, Filter.Eventually.of_forall fun _ ↦ rfl,
    fun p ↦ by simp [heq p]⟩

/-- **Closed-Subscheme Manin–Peyre Growth Conjecture** (Franke–Manin–Tschinkel 1989; Peyre 1995):
for every positive-dimensional smooth Fano variety $X$ over a number field $F$
(`0 < X.varietyDim F ↔ Nontrivial X`) with Zariski-dense $X(F)$ and every anticanonical Weil
height $H$ on $X(F)$, there exist a proper closed subscheme locus $Z \subsetneq X(F)$ and
$c > 0$ such that $N(X(F) \setminus Z, H, B) \sim c B (\log B)^{\mathrm{rk}(\mathrm{Pic}(X)) - 1}$.

Note: Batyrev and Tschinkel (1996) showed that in general $Z$ must be relaxed to a finite union
of thin cover pieces (`ManinThinSetConjecture`). -/
def ManinClosedSubschemeConjecture.{v} : Prop :=
  ∀ (F : Type v) [Field F] [NumberField F] (X : _root_.AlgebraicGeometry.Scheme.{v})
    [X.Over (Spec (.of F))] [IsIntegral X] [Nontrivial X] [Smooth (X ↘ Spec (.of F))],
    X.IsSmoothFanoOver F → Scheme.HasZariskiDensePoints F X →
    ∀ (H : X.Analytification F → ℝ), Scheme.IsAnticanonicalHeight F X H →
      ∃ (Z : Set (X.Analytification F)) (c : ℝ),
        Scheme.IsProperClosedPointSubset F X Z ∧ 0 < c ∧
        (fun B : ℝ ↦ (PaperLib.Height.heightSubsetCount Zᶜ H B : ℝ)) ~[atTop]
          (fun B : ℝ ↦ Real.malleModel c (Scheme.picardRankFree X : ℝ) B)

/-- Characterization of `ManinClosedSubschemeConjecture`. -/
theorem maninClosedSubschemeConjecture_iff.{v} :
    ManinClosedSubschemeConjecture.{v} ↔
      ∀ (F : Type v) [Field F] [NumberField F] (X : _root_.AlgebraicGeometry.Scheme.{v})
        [X.Over (Spec (.of F))] [IsIntegral X] [Nontrivial X] [Smooth (X ↘ Spec (.of F))],
        X.IsSmoothFanoOver F → Scheme.HasZariskiDensePoints F X →
        ∀ (H : X.Analytification F → ℝ), Scheme.IsAnticanonicalHeight F X H →
          ∃ (Z : Set (X.Analytification F)) (c : ℝ),
            Scheme.IsProperClosedPointSubset F X Z ∧ 0 < c ∧
            (fun B : ℝ ↦ (PaperLib.Height.heightSubsetCount Zᶜ H B : ℝ)) ~[atTop]
              (fun B : ℝ ↦ Real.malleModel c (Scheme.picardRankFree X : ℝ) B) :=
  Iff.rfl

/-- **Thin-Set Manin–Peyre Conjecture** (Peyre 1995, 2017): for every positive-dimensional smooth
Fano variety $X$ over a number field $F$ (`0 < X.varietyDim F ↔ Nontrivial X`) with Zariski-dense
$X(F)$ and every anticanonical Weil height $H$ on $X(F)$, there exist a finite union $Z$ of thin
cover pieces in $X(F)$ and $c > 0$ such that
$N(X(F) \setminus Z, H, B) \sim c B (\log B)^{\mathrm{rk}(\mathrm{Pic}(X)) - 1}$. -/
def ManinThinSetConjecture.{v} : Prop :=
  ∀ (F : Type v) [Field F] [NumberField F] (X : _root_.AlgebraicGeometry.Scheme.{v})
    [X.Over (Spec (.of F))] [IsIntegral X] [Nontrivial X] [Smooth (X ↘ Spec (.of F))],
    X.IsSmoothFanoOver F → Scheme.HasZariskiDensePoints F X →
    ∀ (H : X.Analytification F → ℝ), Scheme.IsAnticanonicalHeight F X H →
      ∃ (Z : Set (X.Analytification F)) (c : ℝ),
        (∃ (k : ℕ) (P : Fin k → Set (X.Analytification F)),
          (∀ i, Scheme.IsThinCoverPiece F X (P i)) ∧ Z = ⋃ i, P i) ∧
        0 < c ∧
        (fun B : ℝ ↦ (PaperLib.Height.heightSubsetCount Zᶜ H B : ℝ)) ~[atTop]
          (fun B : ℝ ↦ Real.malleModel c (Scheme.picardRankFree X : ℝ) B)

theorem maninThinSetConjecture_iff.{v} :
    ManinThinSetConjecture.{v} ↔
      ∀ (F : Type v) [Field F] [NumberField F] (X : _root_.AlgebraicGeometry.Scheme.{v})
        [X.Over (Spec (.of F))] [IsIntegral X] [Nontrivial X] [Smooth (X ↘ Spec (.of F))],
        X.IsSmoothFanoOver F → Scheme.HasZariskiDensePoints F X →
        ∀ (H : X.Analytification F → ℝ), Scheme.IsAnticanonicalHeight F X H →
          ∃ (Z : Set (X.Analytification F)) (c : ℝ),
            (∃ (k : ℕ) (P : Fin k → Set (X.Analytification F)),
              (∀ i, Scheme.IsThinCoverPiece F X (P i)) ∧ Z = ⋃ i, P i) ∧
            0 < c ∧
            (fun B : ℝ ↦ (PaperLib.Height.heightSubsetCount Zᶜ H B : ℝ)) ~[atTop]
              (fun B : ℝ ↦ Real.malleModel c (Scheme.picardRankFree X : ℝ) B) :=
  Iff.rfl

/-- Every proper closed subscheme locus is a single thin cover piece, so the closed-subscheme
Manin–Peyre formulation implies the thin-set Manin–Peyre conjecture. -/
theorem ManinClosedSubschemeConjecture.to_thinSet.{v}
    (h : ManinClosedSubschemeConjecture.{v}) :
    ManinThinSetConjecture.{v} := by
  intro F _ _ X _ _ _ _ hFano hDense H hH
  obtain ⟨Z, c, hZ, hc, hasymp⟩ := h F X hFano hDense H hH
  exact ⟨Z, c, ⟨1, fun _ ↦ Z, fun _ ↦ Or.inl hZ, (Set.iUnion_const Z).symm⟩, hc, hasymp⟩

end ManinPeyre

end AlgebraicGeometry

end PaperLib

section SharpnessChecks

open Asymptotics CategoryTheory Filter MeasureTheory Topology
open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry PaperLib.Height
open scoped TensorProduct

/-- Negative sharpness check for adelic heights: no positive continuous local metric scaling factor
$\psi \in C(\mathbb{P}^1(\mathbb{R}), \mathbb{R}_{>0})$ can convert the standard projective height
$n = H([n : 1])$ into an exact dyadic step function taking values solely in $2^{\mathbb{Z}}$. -/
example (ψ : C((projectiveSpace ℝ 1).Analytification ℝ, ℝ)) (hψ : ∀ q, 0 < ψ q) :
    ¬ ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ,
      (n : ℝ) * ψ (projectiveSpaceChartEmbedding ℝ 1 1 fun _ ↦ (n : ℝ)) = (2 : ℝ) ^ k := by
  intro hpow
  let f : ℕ → (projectiveSpace ℝ 1).Analytification ℝ :=
    fun n ↦ projectiveSpaceChartEmbedding ℝ 1 1 fun _ ↦ (n : ℝ)
  let x₀ := projectiveSpaceChartEmbedding ℝ 1 0 fun _ ↦ (0 : ℝ)
  have htend_ψ : Tendsto (fun n : ℕ ↦ ψ (f n)) atTop (𝓝 (ψ x₀)) := by
    refine ψ.continuous.continuousAt.tendsto.comp (((continuous_projectiveSpaceChartEmbedding ℝ 1
      0).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun _ ↦
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_def, f]; rw [projectiveSpaceChartEmbedding_eq_iff]
    refine ⟨((n : ℝ))⁻¹, inv_ne_zero hn0, funext fun i ↦ ?_⟩
    fin_cases i <;> first | exact (inv_mul_cancel₀ hn0).symm | simp
  have htend_ratio : Tendsto
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * ψ (f (n + 1))) / ((n : ℝ) * ψ (f n))) atTop (𝓝 1) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
      ((add_zero (1 : ℝ) ▸ tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop))).congr' <| by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          dsimp only [Function.comp_def]; push_cast; field_simp
    have hψ_ratio : Tendsto (fun n : ℕ ↦ ψ (f (n + 1)) / ψ (f n)) atTop (𝓝 1) := by
      rw [← div_self (hψ x₀).ne']
      exact ((htend_ψ.comp (tendsto_add_atTop_nat 1)).div htend_ψ (hψ x₀).ne').congr fun _ ↦ rfl
    rw [← one_mul (1 : ℝ)]; exact (hnat.mul hψ_ratio).congr fun n ↦ by push_cast; ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend_ratio).1 (3 / 4 : ℝ) (by norm_num)
    |>.and ((tendsto_order.mp htend_ratio).2 (3 / 2 : ℝ) (by norm_num)))
  have hconst : ∀ n : ℕ, max N 1 ≤ n →
      ((n + 1 : ℕ) : ℝ) * ψ (f (n + 1)) = (n : ℝ) * ψ (f n) := fun n hn ↦ by
    obtain ⟨k₁, hk₁⟩ := hpow n (le_trans (le_max_right N 1) hn)
    obtain ⟨k₂, hk₂⟩ := hpow (n + 1) (by omega)
    have hr := hN n (le_trans (le_max_left N 1) hn)
    rw [hk₁, hk₂, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at hr
    have hk21 : k₂ = k₁ := sub_eq_zero.mp <| by_contra fun h0 ↦ by
      rcases Int.lt_or_gt_of_ne h0 with _ | _
      · have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k₂ - k₁ ≤ -1)
        norm_num at this; linarith
      · have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (1 : ℤ) ≤ k₂ - k₁)
        norm_num at this; linarith
    rw [hk₁, hk₂, hk21]
  let M := max N 1
  have hM_eq : ∀ d : ℕ, ((M + d : ℕ) : ℝ) * ψ (f (M + d)) = (M : ℝ) * ψ (f M) := fun d ↦ by
    induction d with | zero => simp | succ d ih =>
      rw [show M + (d + 1) = (M + d) + 1 by omega]; exact (hconst (M + d) (by omega)).trans ih
  have hadd_M : Tendsto (fun d : ℕ ↦ M + d) atTop atTop :=
    (tendsto_add_atTop_nat M).congr fun d ↦ Nat.add_comm d M
  refine (hψ x₀).ne' (tendsto_nhds_unique (htend_ψ.comp hadd_M) <|
    Tendsto.congr' ?_ ((tendsto_const_nhds (x := (M : ℝ) * ψ (f M))).div_atTop
      (tendsto_natCast_atTop_atTop.comp hadd_M)))
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hMd : ((M + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp_def]; rw [← hM_eq d]; field_simp

/-- Negative sharpness check for thin covers: an infinite discrete family
$\coprod_{n \in \mathbb{N}} \mathrm{Spec}\,\mathbb{Q}$ is not quasi-compact and therefore cannot
yield a finite-type thin cover piece over a nonempty scheme. -/
example : ¬ CompactSpace (Σ _ : ℕ, Spec (.of ℚ)) := fun hcomp ↦ by
  obtain ⟨s, hs⟩ := hcomp.isCompact_univ.elim_finite_subcover
    (fun n : ℕ ↦ {p : Σ _ : ℕ, Spec (.of ℚ) | p.1 = n})
    (fun n ↦ isOpen_sigma_iff.mpr fun m ↦ by by_cases hm : m = n <;> simp [hm])
    fun p _ ↦ Set.mem_iUnion.mpr ⟨p.1, rfl⟩
  obtain ⟨n, hn, hEq⟩ := Set.mem_iUnion₂.mp
    (hs (Set.mem_univ (⟨s.sup id + 1, default⟩ : Σ _ : ℕ, Spec (.of ℚ))))
  have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn; change s.sup id + 1 = n at hEq; omega

/-! #### W1: Non-`Unit` `IsHeightEquidistributed` witness on `ℕ × Bool` -/

private noncomputable def boolSampleMeasure : Measure Bool :=
  Measure.dirac true + Measure.dirac false

private lemma boolSampleMeasure_apply (W : Set Bool) :
    boolSampleMeasure W = (W.ncard : ENNReal) := by
  by_cases ht : true ∈ W <;> by_cases hf : false ∈ W
  · rw [show W = Set.univ by ext b; cases b <;> simp [ht, hf]]; simp [boolSampleMeasure]; norm_num
  · rw [show W = {true} by ext b; cases b <;> simp [ht, hf]]; simp [boolSampleMeasure]
  · rw [show W = {false} by ext b; cases b <;> simp [ht, hf]]; simp [boolSampleMeasure]
  · rw [show W = ∅ by ext b; cases b <;> simp [ht, hf]]; simp [boolSampleMeasure]

private lemma heightSubsetCount_natBool (W : Set Bool) {B : ℝ} (hB : 0 ≤ B) :
    heightSubsetCount (Prod.snd ⁻¹' W) (fun p : ℕ × Bool ↦ (p.1 : ℝ)) B =
      (Nat.floor B + 1) * W.ncard := by
  have hset : {p : ℕ × Bool | p ∈ Prod.snd ⁻¹' W ∧ (p.1 : ℝ) ≤ B} =
      ((Finset.range (Nat.floor B + 1) : Finset ℕ) : Set ℕ) ×ˢ W := by
    ext ⟨n, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Finset.mem_coe,
      Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hB]; exact and_comm
  rw [heightSubsetCount_def, hset, Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range]

/-- **(W1)** Unconditional non-`Unit` witness for `IsHeightEquidistributed`,
`eventually_heightCount_pos`, and `eventually_ge_half_density` on `(ℕ × Bool, Prod.snd)` with
measure `dirac true + dirac false` at `W = {true}`. -/
example :
    let H : ℕ × Bool → ℝ := fun p ↦ (p.1 : ℝ)
    let ω : Measure Bool := boolSampleMeasure
    let W : Set Bool := {true}
    PaperLib.Height.IsHeightEquidistributed H Prod.snd ω ∧
      (∀ᶠ B in atTop, 0 < PaperLib.Height.heightCount H B) ∧
      (let δ := ω.real W / (2 * ω.real Set.univ)
       0 < δ ∧ ∀ᶠ B in atTop,
         δ * (PaperLib.Height.heightCount H B : ℝ) ≤
           (PaperLib.Height.heightSubsetCount (Prod.snd ⁻¹' W) H B : ℝ)) := by
  dsimp only
  have hEq : IsHeightEquidistributed (fun p : ℕ × Bool ↦ (p.1 : ℝ)) Prod.snd boolSampleMeasure := by
    refine ⟨by rw [boolSampleMeasure_apply]; simp, by rw [boolSampleMeasure_apply]; simp,
      fun W _ _ ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
    have hden := heightSubsetCount_natBool Set.univ hB
    rw [show Prod.snd ⁻¹' (Set.univ : Set Bool) = Set.univ from rfl, heightSubsetCount_univ,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at hden
    have hfl : ((Nat.floor B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [heightSubsetCount_natBool W hB, hden, measureReal_def, boolSampleMeasure_apply,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]; field_simp
  exact ⟨hEq, hEq.eventually_heightCount_pos, hEq.eventually_ge_half_density (isOpen_discrete _)
    (by rw [(isClopen_discrete ({true} : Set Bool)).frontier_eq, measure_empty])
    (by simp [measureReal_def, boolSampleMeasure_apply])⟩

/-! #### W2–W4: `ℙ¹_ℚ` infrastructure, `t ↦ t^2` thin cover, anticanonical height, joint check -/

private noncomputable def p1Iso : projectiveLine ℚ ≅ projectiveSpace ℚ 1 :=
  projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℚ (Fin 2))
private instance instIsOverP1IsoHom : Scheme.Hom.IsOver p1Iso.hom (Spec (.of ℚ)) :=
  inferInstanceAs (Scheme.Hom.IsOver
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℚ (Fin 2))).hom (Spec (.of ℚ)))
private instance instIsOverP1IsoInv : Scheme.Hom.IsOver p1Iso.inv (Spec (.of ℚ)) :=
  inferInstanceAs (Scheme.Hom.IsOver
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℚ (Fin 2))).inv (Spec (.of ℚ)))

private lemma p1_isIntegral : IsIntegral (projectiveSpace ℚ 1) :=
  have : Nonempty (projectiveSpace ℚ 1) := ⟨p1Iso.hom (Nonempty.some inferInstance)⟩
  isIntegral_of_isOpenImmersion p1Iso.inv
private lemma p1_nontrivial : Nontrivial (projectiveSpace ℚ 1) := by
  refine ⟨⟨(projectiveSpaceChartEmbedding ℚ 1 0 0).toScheme,
    (projectiveSpaceChartEmbedding ℚ 1 1 0).toScheme, fun h ↦ ?_⟩⟩
  obtain ⟨w, hw⟩ : projectiveSpaceChartEmbedding ℚ 1 1 0 ∈
      Set.range (projectiveSpaceChartEmbedding ℚ 1 0) := by
    rw [range_projectiveSpaceChartEmbedding]
    change (projectiveSpaceChartEmbedding ℚ 1 1 0).toScheme ∈ projectiveSpaceBasicOpen ℚ 1 0
    rw [← h]; exact (range_projectiveSpaceChartEmbedding (K := ℚ) 1 0).subset ⟨0, rfl⟩
  obtain ⟨c, _, hrel⟩ := (projectiveSpaceChartEmbedding_eq_iff (K := ℚ)).mp hw
  simpa using congrFun hrel 0
private lemma p1_smooth : Smooth (projectiveSpace ℚ 1 ↘ Spec (.of ℚ)) := by
  rw [← CategoryTheory.comp_over p1Iso.inv (Spec (.of ℚ))]; infer_instance
private lemma p1_isSmoothFanoOver : (projectiveSpace ℚ 1).IsSmoothFanoOver ℚ :=
  (Scheme.isSmoothFanoOver_congr p1Iso).mp inferInstance
private lemma p1_picardRankFree :
    PaperLib.AlgebraicGeometry.Scheme.picardRankFree (projectiveSpace ℚ 1) = 1 := by
  let eLin := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
    ((MulEquiv.toAdditive (LineBundleClass.pullbackMulEquiv p1Iso)).trans
      (projectiveLine.picardDegreeEquiv ℚ)).toIntLinearEquiv).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)
  rw [PaperLib.AlgebraicGeometry.Scheme.picardRankFree_def, eLin.finrank_eq, Module.finrank_self]

private noncomputable def p1O1 : InvertibleSheaf (projectiveSpace ℚ 1) :=
  projectiveSpaceTwistingOne ℚ 1
private noncomputable def p1Z (i : Fin 2) : Γ(p1O1.obj, ⊤) := projectiveSpaceCoordSection ℚ 1 i
private noncomputable def p1SqSections (i : Fin 2) : Γ((p1O1.npow 2).obj, ⊤) :=
  p1O1.npowSection 2 ⊤ (p1Z i)

private lemma p1SqSections_nonvanishingLocus (i : Fin 2) :
    (p1O1.npow 2).obj.nonvanishingLocus (p1SqSections i) = projectiveSpaceBasicOpen ℚ 1 i := by
  dsimp only [p1SqSections, p1O1, p1Z]
  rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos _ (by decide : 0 < 2),
    nonvanishingLocus_projectiveSpaceCoordSection]
private lemma p1SqSections_generating : (p1O1.npow 2).IsGeneratingSectionFamily p1SqSections := by
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff]
  simp_rw [p1SqSections_nonvanishingLocus]; exact iSup_projectiveSpaceBasicOpen ℚ 1
private noncomputable def p1SqHom : projectiveSpace ℚ 1 ⟶ projectiveSpace ℚ 1 :=
  (p1O1.npow 2).toProjectiveSpace ℚ p1SqSections p1SqSections_generating
private instance instIsOverP1SqHom : Scheme.Hom.IsOver p1SqHom (Spec (.of ℚ)) :=
  InvertibleSheaf.instIsOverToProjectiveSpace (p1O1.npow 2) p1SqSections p1SqSections_generating
private lemma p1SqHom_preimage_basicOpen (i : Fin 2) :
    p1SqHom ⁻¹ᵁ projectiveSpaceBasicOpen ℚ 1 i = projectiveSpaceBasicOpen ℚ 1 i := by
  dsimp only [p1SqHom]
  rw [InvertibleSheaf.toProjectiveSpace_preimage_basicOpen, p1SqSections_nonvanishingLocus]

private lemma npowSection_two_smul {X : Scheme.{0}} (L : InvertibleSheaf X) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) :
    L.npowSection 2 U (r • s) = (r ^ 2) • L.npowSection 2 U s := by
  have h1 : L.npowSection 1 U (r • s) = r • L.npowSection 1 U s := by
    rw [InvertibleSheaf.npowSection_succ, InvertibleSheaf.npowSection_succ,
      show L.npowSection 0 U (r • s) = L.npowSection 0 U s by
        rw [InvertibleSheaf.npowSection_zero, InvertibleSheaf.npowSection_zero],
      InvertibleSheaf.tmulSection_smul_right]; rfl
  nth_rw 1 [InvertibleSheaf.npowSection_succ]; nth_rw 2 [InvertibleSheaf.npowSection_succ]
  rw [h1, InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right, smul_smul,
    ← sq]; rfl

private abbrev QPoly := MvPolynomial (Fin 1) ℚ

private noncomputable def mvPolySqRingHom : QPoly →+* QPoly :=
  (MvPolynomial.aeval (fun j : Fin 1 ↦ MvPolynomial.X j ^ 2)).toRingHom
private instance instIsOverMvPolySqSpec :
    Scheme.Hom.IsOver (Spec.map (CommRingCat.ofHom mvPolySqRingHom)) (Spec (.of ℚ)) := ⟨by
  rw [specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; exact CommRingCat.hom_ext (RingHom.ext fun r ↦ by simp [mvPolySqRingHom])⟩
private noncomputable def mvPolyFinOneEquiv : QPoly ≃ₐ[ℚ] Polynomial ℚ :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ : Fin 1 ↦ Polynomial.X)
    (Polynomial.aeval (MvPolynomial.X 0)) (Polynomial.algHom_ext (by simp))
    (MvPolynomial.algHom_ext fun j ↦ by obtain rfl := Subsingleton.elim j 0; simp)

private lemma mvPolySqRingHom_injective : Function.Injective mvPolySqRingHom := by
  have hcomm : mvPolyFinOneEquiv.toRingHom.comp mvPolySqRingHom =
      (Polynomial.expand ℚ 2).toRingHom.comp mvPolyFinOneEquiv.toRingHom :=
    MvPolynomial.ringHom_ext
      (fun r ↦ by simp [mvPolySqRingHom, mvPolyFinOneEquiv, Polynomial.expand_C]) fun j ↦ by
        obtain rfl := Subsingleton.elim j 0
        simp [mvPolySqRingHom, mvPolyFinOneEquiv, Polynomial.expand_X]
  intro a b hab; apply mvPolyFinOneEquiv.injective
  apply Polynomial.expand_injective (R := ℚ) (by decide : 0 < 2)
  have h1 := congrArg mvPolyFinOneEquiv hab
  change (mvPolyFinOneEquiv.toRingHom.comp mvPolySqRingHom) a =
    (mvPolyFinOneEquiv.toRingHom.comp mvPolySqRingHom) b at h1; rwa [hcomm] at h1

private lemma mvPolySqRingHom_span_pair (p : QPoly) :
    ∃ a b : QPoly, mvPolySqRingHom a * 1 + mvPolySqRingHom b * MvPolynomial.X 0 = p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c, 0, by simp [mvPolySqRingHom]⟩
  | add p q hp hq =>
    obtain ⟨a₁, b₁, rfl⟩ := hp; obtain ⟨a₂, b₂, rfl⟩ := hq
    exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
  | mul_X p j hp =>
    obtain ⟨a, b, rfl⟩ := hp; obtain rfl := Subsingleton.elim j 0
    refine ⟨b * MvPolynomial.X 0, a, ?_⟩
    simp only [map_mul, mvPolySqRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X]; ring

private lemma mvPolySqRingHom_finite : mvPolySqRingHom.Finite := by
  refine @Module.Finite.of_fg_top _ _ _ _ mvPolySqRingHom.toAlgebra.toModule
    ⟨{1, MvPolynomial.X 0}, eq_top_iff.mpr fun p _ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := mvPolySqRingHom_span_pair p
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    (@Submodule.mem_span_pair _ _ _ _ mvPolySqRingHom.toAlgebra.toModule _ _ _).mpr ⟨a, b, hab⟩

private lemma mvPolySq_comap_eq_bot (I : Ideal QPoly)
    (hI : Ideal.comap mvPolySqRingHom I = ⊥) : I = ⊥ := by
  refine eq_bot_iff.mpr fun f hf ↦ ?_; obtain ⟨a, b, rfl⟩ := mvPolySqRingHom_span_pair f
  have hsq : mvPolySqRingHom (a ^ 2 - b ^ 2 * MvPolynomial.X 0) ∈ I := by
    rw [show mvPolySqRingHom (a ^ 2 - b ^ 2 * MvPolynomial.X 0) =
        (mvPolySqRingHom a - mvPolySqRingHom b * MvPolynomial.X 0) *
          (mvPolySqRingHom a * 1 + mvPolySqRingHom b * MvPolynomial.X 0) by
      simp only [map_sub, map_pow, map_mul, mvPolySqRingHom, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X]; ring]
    exact I.mul_mem_left _ hf
  have hpeq := congrArg mvPolyFinOneEquiv (show a ^ 2 - b ^ 2 * MvPolynomial.X 0 = 0 from by
    change _ ∈ (⊥ : Ideal _); rw [← hI]; exact hsq)
  rw [map_sub, map_pow, map_mul, map_pow, map_zero, sub_eq_zero, show mvPolyFinOneEquiv
    (MvPolynomial.X 0) = Polynomial.X by simp [mvPolyFinOneEquiv, MvPolynomial.aeval_X]] at hpeq
  have hb0 : mvPolyFinOneEquiv b = 0 := by_contra fun hb ↦ by
    have hdeg := congrArg Polynomial.natDegree hpeq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero 2 hb)
      Polynomial.X_ne_zero, Polynomial.natDegree_pow, Polynomial.natDegree_X] at hdeg; omega
  have ha0 : mvPolyFinOneEquiv a = 0 := by rw [hb0] at hpeq; simpa using hpeq
  simp [mvPolyFinOneEquiv.injective (by simpa using ha0),
    mvPolyFinOneEquiv.injective (by simpa using hb0)]

private lemma mvPolySq_appTop_X : (Spec.map (CommRingCat.ofHom mvPolySqRingHom)).appTop
      ((Scheme.ΓSpecIso (.of QPoly)).inv (MvPolynomial.X 0)) =
      ((Scheme.ΓSpecIso (.of QPoly)).inv (MvPolynomial.X 0)) ^ 2 := by
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom mvPolySqRingHom)) (MvPolynomial.X 0)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat; rw [← hnat]
  simp only [CommRingCat.hom_ofHom, mvPolySqRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, map_pow]

private lemma p1O1_toProjectiveSpace_eq_id :
    (projectiveSpaceTwistingOne ℚ 1).toProjectiveSpace ℚ (projectiveSpaceCoordSection ℚ 1)
        (isGeneratingSectionFamily_projectiveSpaceCoordSection ℚ 1) = 𝟙 (projectiveSpace ℚ 1) := by
  let UP := symUniversalPair ℚ (Fin 2 → ℚ); rw [InvertibleSheaf.toProjectiveSpace_def]
  have hlin : (Pi.basisFun ℚ (Fin 2)).constr ℚ (projectiveSpaceCoordSection ℚ 1) =
      (UP.pullback p1Iso.inv).linearMap :=
    (Pi.basisFun ℚ (Fin 2)).ext fun i ↦ by rw [Module.Basis.constr_basis, Pi.basisFun_apply]; rfl
  rw [InvertibleSheaf.toProjSym_eq_of_iso
    ((InvertibleSheaf.isGeneratingLinearMap_constr_iff ℚ _ _).mpr
      (isGeneratingSectionFamily_projectiveSpaceCoordSection ℚ 1))
    (UP.pullback p1Iso.inv).isGeneratingLinearMap (Iso.refl _)
    (fun m ↦ congrFun (congrArg DFunLike.coe hlin) m),
    InvertibleSheaf.toProjSym_pullback_symUniversalPair]
  exact p1Iso.inv_hom_id

private lemma p1SqHom_chartHom_eq (i : Fin 2) :
    let X := projectiveSpace ℚ 1; let Vᵢ := (p1O1.npow 2).obj.nonvanishingLocus (p1SqSections i)
    let Wᵢ := p1O1.obj.nonvanishingLocus (p1Z i)
    have hVW : Vᵢ ≤ Wᵢ := (p1SqSections_nonvanishingLocus i).le.trans
      (nonvanishingLocus_projectiveSpaceCoordSection ℚ 1 i).ge
    (p1O1.npow 2).projectiveSpaceChartHom ℚ p1SqSections i =
      (X.presheaf.map (homOfLE hVW).op).hom.comp
        ((p1O1.projectiveSpaceChartHom ℚ p1Z i).comp mvPolySqRingHom) := by
  intro X Vᵢ Wᵢ hVW; refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
  · simp only [InvertibleSheaf.projectiveSpaceChartHom_C, RingHom.comp_apply]
    rw [show mvPolySqRingHom (MvPolynomial.C r) = MvPolynomial.C r by
      simp [mvPolySqRingHom, MvPolynomial.algebraMap_eq], InvertibleSheaf.projectiveSpaceChartHom_C]
    exact ConcreteCategory.congr_hom
      ((X.baseRingToStructurePresheaf ℚ).naturality (homOfLE hVW).op) r
  · simp only [InvertibleSheaf.projectiveSpaceChartHom_X, RingHom.comp_apply]
    rw [show mvPolySqRingHom (MvPolynomial.X j) = MvPolynomial.X j ^ 2 by simp [mvPolySqRingHom],
      map_pow, InvertibleSheaf.projectiveSpaceChartHom_X, map_pow]; symm
    refine InvertibleSheaf.eq_sectionRatio_of_smul_eq (p1O1.npow 2)
      (p1SqSections i) (p1SqSections (i.succAbove j)) le_rfl ?_
    rw [p1O1.sectionRatio_res (p1Z i) (p1Z (i.succAbove j)) le_rfl (homOfLE hVW)]
    have hnp := congrArg (p1O1.npowSection 2 Vᵢ)
      (p1O1.sectionRatio_smul (p1Z i) (p1Z (i.succAbove j)) hVW)
    rwa [npowSection_two_smul, ← InvertibleSheaf.map_npowSection,
      ← InvertibleSheaf.map_npowSection] at hnp

private lemma p1SqHom_res_eq (i : Fin 2) :
    let Uᵢ := projectiveSpaceBasicOpen ℚ 1 i; let eᵢ := projectiveSpaceChartIsoSpec ℚ 1 i
    (p1SqHom ∣_ Uᵢ) ≫ eᵢ.hom = (projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen i).le ≫
      eᵢ.hom ≫ Spec.map (CommRingCat.ofHom mvPolySqRingHom) := by
  intro Uᵢ eᵢ; let X := projectiveSpace ℚ 1
  let Vᵢ := (p1O1.npow 2).obj.nonvanishingLocus (p1SqSections i)
  let Wᵢ := p1O1.obj.nonvanishingLocus (p1Z i)
  let gen := isGeneratingSectionFamily_projectiveSpaceCoordSection ℚ 1
  have hWU : Wᵢ ≤ Uᵢ := (nonvanishingLocus_projectiveSpaceCoordSection ℚ 1 i).le
  have hVW : Vᵢ ≤ Wᵢ := (p1SqSections_nonvanishingLocus i).le.trans
    (nonvanishingLocus_projectiveSpaceCoordSection ℚ 1 i).ge
  have hpre_le_V : p1SqHom ⁻¹ᵁ Uᵢ ≤ Vᵢ :=
    (p1SqHom_preimage_basicOpen i).le.trans (p1SqSections_nonvanishingLocus i).ge
  have hV_le_pre : Vᵢ ≤ p1SqHom ⁻¹ᵁ Uᵢ :=
    (p1SqSections_nonvanishingLocus i).le.trans (p1SqHom_preimage_basicOpen i).ge
  have hO1_res : (p1O1.toProjectiveSpace ℚ p1Z gen).resLE Uᵢ Wᵢ
      ((InvertibleSheaf.toProjectiveSpace_preimage_basicOpen p1O1 p1Z gen i).ge) =
      X.homOfLE hWU := by
    rw [← cancel_mono Uᵢ.ι, Scheme.Hom.resLE_comp_ι, show p1O1.toProjectiveSpace ℚ p1Z gen = 𝟙 X
      from p1O1_toProjectiveSpace_eq_id, Category.comp_id, X.homOfLE_ι]
  have hO1_chart := InvertibleSheaf.resLE_toProjectiveSpace_comp_chartIsoSpec
    (R := ℚ) p1O1 p1Z gen i
  rw [hO1_res] at hO1_chart; change X.homOfLE hWU ≫ eᵢ.hom = Wᵢ.toSpecΓ ≫ _ at hO1_chart
  have hV_nat : Vᵢ.toSpecΓ ≫ Spec.map (X.presheaf.map (homOfLE hVW).op) =
      X.homOfLE hVW ≫ Wᵢ.toSpecΓ := by
    have h := Scheme.Opens.toSpecΓ_SpecMap_appLE (𝟙 X) Wᵢ Vᵢ hVW
    have hres := Scheme.Hom.resLE_comp_ι (𝟙 X) (U := Wᵢ) (V := Vᵢ) hVW
    rwa [show Scheme.Hom.resLE (𝟙 X) Wᵢ Vᵢ hVW = X.homOfLE hVW by
      rw [← cancel_mono Wᵢ.ι, hres, Category.comp_id, X.homOfLE_ι]] at h
  have hsq_chart := InvertibleSheaf.resLE_toProjectiveSpace_comp_chartIsoSpec (R := ℚ)
    (p1O1.npow 2) p1SqSections p1SqSections_generating i
  change p1SqHom.resLE Uᵢ Vᵢ hV_le_pre ≫ eᵢ.hom = _ at hsq_chart
  rw [show (p1SqHom ∣_ Uᵢ) = X.homOfLE hpre_le_V ≫ p1SqHom.resLE Uᵢ Vᵢ hV_le_pre by
      rw [← cancel_mono Uᵢ.ι, morphismRestrict_ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc, X.homOfLE_ι],
    Category.assoc, hsq_chart, p1SqHom_chartHom_eq i, CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp, Spec.map_comp, ← Category.assoc,
    ← Category.assoc, Category.assoc (X.homOfLE hpre_le_V) Vᵢ.toSpecΓ, hV_nat, Category.assoc,
    Category.assoc (X.homOfLE hVW) Wᵢ.toSpecΓ, ← Category.assoc Wᵢ.toSpecΓ (Spec.map _) _,
    ← hO1_chart, Category.assoc, ← Category.assoc (X.homOfLE hVW), X.homOfLE_homOfLE,
    ← Category.assoc (X.homOfLE hpre_le_V), X.homOfLE_homOfLE]

private lemma p1SqHom_chart_conj (i : Fin 2) :
    let Uᵢ := projectiveSpaceBasicOpen ℚ 1 i; let eᵢ := projectiveSpaceChartIsoSpec ℚ 1 i
    (eᵢ.inv ≫ Uᵢ.ι) ≫ p1SqHom = Spec.map (CommRingCat.ofHom mvPolySqRingHom) ≫
      (eᵢ.inv ≫ Uᵢ.ι) := by
  intro Uᵢ eᵢ; have hpre : p1SqHom ⁻¹ᵁ Uᵢ = Uᵢ := p1SqHom_preimage_basicOpen i
  calc (eᵢ.inv ≫ Uᵢ.ι) ≫ p1SqHom
      = eᵢ.inv ≫ ((projectiveSpace ℚ 1).homOfLE hpre.ge ≫ (p1SqHom ⁻¹ᵁ Uᵢ).ι) ≫ p1SqHom := by
        dsimp only [Uᵢ]; rw [Category.assoc, Scheme.homOfLE_ι]
    _ = (eᵢ.inv ≫ (projectiveSpace ℚ 1).homOfLE hpre.ge ≫ (p1SqHom ∣_ Uᵢ) ≫ eᵢ.hom) ≫
          eᵢ.inv ≫ Uᵢ.ι := by simp only [Category.assoc, morphismRestrict_ι, Iso.hom_inv_id_assoc]
    _ = Spec.map (CommRingCat.ofHom mvPolySqRingHom) ≫ (eᵢ.inv ≫ Uᵢ.ι) := by
        rw [p1SqHom_res_eq i, ← Category.assoc ((projectiveSpace ℚ 1).homOfLE hpre.ge),
          Scheme.homOfLE_homOfLE, show (projectiveSpace ℚ 1).homOfLE (hpre.ge.trans hpre.le) = 𝟙 _
            by rw [← cancel_mono Uᵢ.ι, Scheme.homOfLE_ι, Category.id_comp], Category.id_comp]
        dsimp only [eᵢ]; rw [← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]

private lemma p1_genericPoint_mem_open (hI : IsIntegral (projectiveSpace ℚ 1))
    {U : (projectiveSpace ℚ 1).Opens} (hne : Nonempty U) :
    genericPoint (projectiveSpace ℚ 1) ∈ U := by_contra fun h ↦ by
  have hcl := (IsClosed.closure_subset_iff (isClosed_compl_iff.mpr U.isOpen)).mpr
    (Set.singleton_subset_iff.mpr h)
  rw [genericPoint_closure] at hcl; exact hne.elim fun u ↦ hcl (Set.mem_univ u.1) u.2

private lemma p1_dense_of_nonempty_open (hI : IsIntegral (projectiveSpace ℚ 1))
    {U : (projectiveSpace ℚ 1).Opens} (hne : Nonempty U) :
    Dense (U : Set (projectiveSpace ℚ 1)) := by
  refine dense_iff_inter_open.mpr fun V hV ⟨y, hy⟩ ↦ ?_
  have : Nonempty (⟨V, hV⟩ : (projectiveSpace ℚ 1).Opens) := ⟨⟨y, hy⟩⟩
  exact ⟨genericPoint (projectiveSpace ℚ 1),
    p1_genericPoint_mem_open hI (U := ⟨V, hV⟩) inferInstance, p1_genericPoint_mem_open hI hne⟩

private lemma p1_basicOpen1_nonempty : Nonempty (projectiveSpaceBasicOpen ℚ 1 1) :=
  ⟨⟨(projectiveSpaceChartEmbedding ℚ 1 1 0).toScheme,
    (range_projectiveSpaceChartEmbedding (K := ℚ) 1 1).subset ⟨0, rfl⟩⟩⟩

private lemma mvPolySqSpec_isDominant : IsDominant (Spec.map (CommRingCat.ofHom mvPolySqRingHom)) :=
  ⟨by rw [DenseRange, dense_iff_closure_eq]
      change closure (Set.range (PrimeSpectrum.comap mvPolySqRingHom)) = Set.univ
      rw [PrimeSpectrum.closure_range_comap,
        (RingHom.injective_iff_ker_eq_bot mvPolySqRingHom).mp mvPolySqRingHom_injective,
        Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero]⟩

private lemma p1SqHom_res_U1_conj :
    let U₁ := projectiveSpaceBasicOpen ℚ 1 1; let e₁ := projectiveSpaceChartIsoSpec ℚ 1 1
    (p1SqHom ∣_ U₁) = ((projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).le ≫
      e₁.hom) ≫ Spec.map (CommRingCat.ofHom mvPolySqRingHom) ≫ e₁.inv := by
  intro U₁ e₁; rw [← cancel_mono e₁.hom, Category.assoc, Category.assoc, Category.assoc,
    e₁.inv_hom_id, Category.comp_id, p1SqHom_res_eq 1]

private lemma p1SqHom_isDominant : IsDominant p1SqHom := by
  let U₁ := projectiveSpaceBasicOpen ℚ 1 1; let e₁ := projectiveSpaceChartIsoSpec ℚ 1 1
  have hdense_U₁ : DenseRange U₁.ι :=
    (p1_dense_of_nonempty_open p1_isIntegral p1_basicOpen1_nonempty).denseRange_val
  have : IsIso ((projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).le) :=
    ⟨⟨(projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).ge, by simp, by simp⟩⟩
  have hdense_res : DenseRange (p1SqHom ∣_ U₁) := by
    rw [p1SqHom_res_U1_conj]
    refine (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e₁.symm)).surjective.denseRange.comp
      (mvPolySqSpec_isDominant.denseRange.comp (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
        (asIso ((projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).le ≫
          e₁.hom)))).surjective.denseRange (Spec.map _).continuous) e₁.inv.continuous
  have : IsDominant ((p1SqHom ⁻¹ᵁ U₁).ι ≫ p1SqHom) :=
    morphismRestrict_ι p1SqHom U₁ ▸ ⟨hdense_U₁.comp hdense_res U₁.ι.continuous⟩
  exact IsDominant.of_comp (p1SqHom ⁻¹ᵁ U₁).ι p1SqHom

private lemma isIso_appTop {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] : IsIso (Scheme.Hom.appTop f) :=
  ⟨⟨Scheme.Hom.appTop (inv f),
    by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop],
    by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩

private lemma p1SqHom_locallyQuasiFinite_U1 :
    LocallyQuasiFinite (p1SqHom ∣_ projectiveSpaceBasicOpen ℚ 1 1) := by
  let U₁ := projectiveSpaceBasicOpen ℚ 1 1; let e₁ := projectiveSpaceChartIsoSpec ℚ 1 1
  have : IsAffine (U₁ : Scheme.{0}) := IsAffine.of_isIso e₁.hom
  have : IsIso ((projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).le) :=
    ⟨⟨(projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).ge, by simp, by simp⟩⟩
  have : IsAffine ((p1SqHom ⁻¹ᵁ U₁ : (projectiveSpace ℚ 1).Opens) : Scheme.{0}) :=
    IsAffine.of_isIso ((projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).le)
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyQuasiFinite)]
  refine RingHom.QuasiFinite.of_finite ?_
  rw [p1SqHom_res_U1_conj, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    CommRingCat.hom_comp, CommRingCat.hom_comp]
  have := isIso_appTop ((projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).le ≫ e₁.hom)
  have := isIso_appTop e₁.inv
  have hfin_iso : ∀ {A B : CommRingCat.{0}} (f : A ⟶ B) [IsIso f], f.hom.Finite :=
    fun f ↦ RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso f).2
  have hSpec : ((Spec.map (CommRingCat.ofHom mvPolySqRingHom)).appTop).hom.Finite := by
    rw [show (Spec.map (CommRingCat.ofHom mvPolySqRingHom)).appTop =
        (Scheme.ΓSpecIso (.of QPoly)).hom ≫ CommRingCat.ofHom mvPolySqRingHom ≫
          (Scheme.ΓSpecIso (.of QPoly)).inv by
        rw [Scheme.ΓSpecIso_inv_naturality, ← Category.assoc, Iso.hom_inv_id, Category.id_comp],
      CommRingCat.hom_comp, CommRingCat.hom_comp]
    exact (hfin_iso (Scheme.ΓSpecIso (.of QPoly)).inv).comp
      (mvPolySqRingHom_finite.comp (hfin_iso (Scheme.ΓSpecIso (.of QPoly)).hom))
  exact (hfin_iso ((projectiveSpace ℚ 1).homOfLE
    (p1SqHom_preimage_basicOpen 1).le ≫ e₁.hom).appTop).comp (hSpec.comp (hfin_iso e₁.inv.appTop))

private lemma p1SqHom_no_section (U : (projectiveSpace ℚ 1).Opens) (hU : U ≠ ⊥)
    (s : (U : Scheme.{0}) ⟶ projectiveSpace ℚ 1) (hs : s ≫ p1SqHom = U.ι) : False := by
  have : IsIntegral (projectiveSpace ℚ 1) := p1_isIntegral
  have hneU : Nonempty U := by_contra fun hem ↦ hU (eq_bot_iff.mpr fun x hx ↦ (hem ⟨⟨x, hx⟩⟩).elim)
  have : IsIntegral (U : Scheme.{0}) := isIntegral_of_isOpenImmersion U.ι
  let U₁ := projectiveSpaceBasicOpen ℚ 1 1; let e₁ := projectiveSpaceChartIsoSpec ℚ 1 1
  let η : projectiveSpace ℚ 1 := genericPoint _
  have hηU : η ∈ U := p1_genericPoint_mem_open p1_isIntegral hneU
  have hηU₁ : η ∈ U₁ := p1_genericPoint_mem_open p1_isIntegral p1_basicOpen1_nonempty
  let y : projectiveSpace ℚ 1 := s ⟨η, hηU⟩
  have hπy : p1SqHom y = η := by change (s ≫ p1SqHom) ⟨η, hηU⟩ = η; rw [hs]; rfl
  have hyU₁ : y ∈ U₁ := by
    dsimp only [U₁]; rw [← p1SqHom_preimage_basicOpen 1]
    change p1SqHom y ∈ projectiveSpaceBasicOpen ℚ 1 1; rwa [hπy]
  have hy_gen : y = η := by
    let q : PrimeSpectrum QPoly := e₁.hom ⟨y, hyU₁⟩
    let q₀ : PrimeSpectrum QPoly := e₁.hom ⟨η, hηU₁⟩
    have hq₀_bot : q₀.asIdeal = ⊥ := eq_bot_iff.mpr fun f hf ↦ by_contra fun hf0 ↦ by
      let B_f := PrimeSpectrum.basicOpen f; let qBot : Spec (.of QPoly) := (⊥ : PrimeSpectrum _)
      obtain ⟨w, hw, hw_eq⟩ := p1_genericPoint_mem_open p1_isIntegral
        (U := ⟨U₁.ι '' (e₁.hom ⁻¹' (B_f : Set (PrimeSpectrum QPoly))),
          U₁.isOpenEmbedding.isOpenMap _ (B_f.isOpen.preimage e₁.hom.continuous)⟩)
        ⟨⟨U₁.ι (e₁.inv qBot), e₁.inv qBot,
          ⟨by change (e₁.hom (e₁.inv qBot) : PrimeSpectrum _) ∈ (B_f : Set (PrimeSpectrum QPoly))
              rw [← Scheme.Hom.comp_apply, e₁.inv_hom_id]; exact hf0, rfl⟩⟩⟩
      have hweq : w = ⟨η, hηU₁⟩ := Subtype.ext hw_eq
      exact (PrimeSpectrum.mem_basicOpen f q₀).mp (by
        change (e₁.hom ⟨η, hηU₁⟩ : PrimeSpectrum QPoly) ∈ (B_f : Set (PrimeSpectrum QPoly))
        rw [← hweq]; exact hw) hf
    have hcomap : PrimeSpectrum.comap mvPolySqRingHom q = q₀ := by
      have hy_pre : y ∈ p1SqHom ⁻¹ᵁ U₁ := by dsimp only [U₁]; rwa [p1SqHom_preimage_basicOpen 1]
      have hchart := congrArg (fun f : (p1SqHom ⁻¹ᵁ U₁ : Scheme.{0}) ⟶ Spec (.of QPoly) ↦
        f ⟨y, hy_pre⟩) (p1SqHom_res_eq 1)
      change e₁.hom ((p1SqHom ∣_ U₁) ⟨y, hy_pre⟩) = (Spec.map (CommRingCat.ofHom mvPolySqRingHom))
        (e₁.hom (((projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).le)
          ⟨y, hy_pre⟩)) at hchart
      rw [show (p1SqHom ∣_ U₁) ⟨y, hy_pre⟩ = ⟨η, hηU₁⟩ from Subtype.ext <| (congrArg
          (fun f : (p1SqHom ⁻¹ᵁ U₁ : Scheme.{0}) ⟶ projectiveSpace ℚ 1 ↦ f ⟨y, hy_pre⟩)
          (morphismRestrict_ι p1SqHom _)).trans hπy,
        show ((projectiveSpace ℚ 1).homOfLE (p1SqHom_preimage_basicOpen 1).le) ⟨y, hy_pre⟩ =
          ⟨y, hyU₁⟩ from Subtype.ext <| congrArg
          (fun f : (p1SqHom ⁻¹ᵁ U₁ : Scheme.{0}) ⟶ projectiveSpace ℚ 1 ↦ f ⟨y, hy_pre⟩)
          ((projectiveSpace ℚ 1).homOfLE_ι _)] at hchart; exact hchart.symm
    have hunder : Ideal.comap mvPolySqRingHom q.asIdeal = ⊥ := by
      rw [← PrimeSpectrum.comap_asIdeal, hcomap, hq₀_bot]
    exact congrArg Subtype.val ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e₁)).injective
      (PrimeSpectrum.ext ((mvPolySq_comap_eq_bot q.asIdeal hunder).trans hq₀_bot.symm)))
  have : IsDominant s := ⟨by
    rw [DenseRange, dense_iff_closure_eq]; refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    have hcl := closure_mono ((Set.singleton_subset_iff (a := η) (s := Set.range s)).mpr
      ⟨⟨η, hηU⟩, hy_gen⟩)
    rw [genericPoint_closure] at hcl; exact hcl (Set.mem_univ z)⟩
  have : s.IsOver (Spec (.of ℚ)) := ⟨by
    change s ≫ (projectiveSpace ℚ 1 ↘ Spec (.of ℚ)) = U.ι ≫ (projectiveSpace ℚ 1 ↘ Spec (.of ℚ))
    rw [← hs, Category.assoc, CategoryTheory.comp_over p1SqHom _]⟩
  let jSpec : Spec (.of QPoly) ⟶ projectiveSpace ℚ 1 := e₁.inv ≫ U₁.ι
  have : jSpec.IsOver (Spec (.of ℚ)) :=
    ⟨by rw [Category.assoc, CategoryTheory.comp_over, CategoryTheory.comp_over]⟩
  have : IsDominant p1SqHom := p1SqHom_isDominant
  have : IsDominant U.ι := ⟨(p1_dense_of_nonempty_open p1_isIntegral hneU).denseRange_val⟩
  have : IsDominant (Spec.map (CommRingCat.ofHom mvPolySqRingHom)) := mvPolySqSpec_isDominant
  let fSq := Spec.map (CommRingCat.ofHom mvPolySqRingHom)
  let eJ := jSpec.functionFieldAlgEquivOfIsOpenImmersion ℚ
  let eU := U.ι.functionFieldAlgEquivOfIsOpenImmersion ℚ
  let T₀ : Γ(Spec (.of QPoly), ⊤) := (Scheme.ΓSpecIso (.of QPoly)).inv (MvPolynomial.X 0)
  let T := (Spec (.of QPoly)).germToFunctionField ⊤ T₀
  have hT_sq : fSq.functionFieldAlgHom ℚ T = T ^ 2 := by
    have hg := ConcreteCategory.congr_hom (Scheme.Hom.germToFunctionField_functionFieldMap fSq ⊤) T₀
    have happ_le : fSq.app ⊤ T₀ = (Spec (.of QPoly)).presheaf.map
        (eqToHom fSq.preimage_top).op (fSq.appTop T₀) := by
      have h1 := ConcreteCategory.congr_hom (Scheme.Hom.appLE_map fSq ((le_top : (⊤ : (Spec (.of
        QPoly)).Opens) ≤ ⊤).trans_eq fSq.preimage_top.symm) (eqToHom fSq.preimage_top).op) T₀
      rw [← Scheme.Hom.app_eq_appLE] at h1; exact h1.symm
    have hres := TopCat.Presheaf.germ_res_apply (Spec (.of QPoly)).presheaf
      (eqToHom fSq.preimage_top) (genericPoint (Spec (.of QPoly)))
      (by rw [fSq.preimage_top]; trivial) (fSq.appTop T₀)
    change fSq.functionFieldMap T = ((Spec (.of QPoly)).germToFunctionField _) (fSq.app ⊤ T₀) at hg
    change ((Spec (.of QPoly)).germToFunctionField _) _ =
      (Spec (.of QPoly)).germToFunctionField ⊤ (fSq.appTop T₀) at hres
    rw [Scheme.Hom.functionFieldAlgHom_apply, hg, happ_le, hres, mvPolySq_appTop_X, map_pow]
  let g := eJ (eU.symm (s.functionFieldAlgHom ℚ (eJ.symm T)))
  have hcongr_ff : ∀ {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [X.Over (Spec (.of ℚ))]
      [Y.Over (Spec (.of ℚ))] {f g : X ⟶ Y} [f.IsOver (Spec (.of ℚ))] [g.IsOver (Spec (.of ℚ))]
      [IsDominant f] [IsDominant g] (h : f = g),
      f.functionFieldAlgHom ℚ = g.functionFieldAlgHom ℚ :=
    fun {_ _ _ _ _ _ _ _ _ _ _ _} h ↦ by subst h; rfl
  have hg_sq : g ^ 2 = T := by
    have hcs := AlgHom.congr_fun (show (s.functionFieldAlgHom ℚ).comp
        (p1SqHom.functionFieldAlgHom ℚ) = U.ι.functionFieldAlgHom ℚ by
      rw [← Scheme.Hom.functionFieldAlgHom_comp, hcongr_ff hs]) (eJ.symm T)
    have hcj := AlgHom.congr_fun (show (jSpec.functionFieldAlgHom ℚ).comp
        (p1SqHom.functionFieldAlgHom ℚ) = (fSq.functionFieldAlgHom ℚ).comp
        (jSpec.functionFieldAlgHom ℚ) by
      rw [← Scheme.Hom.functionFieldAlgHom_comp, ← Scheme.Hom.functionFieldAlgHom_comp,
        hcongr_ff (p1SqHom_chart_conj 1)]) (eJ.symm T)
    rw [AlgHom.comp_apply] at hcs hcj
    have hj_app : jSpec.functionFieldAlgHom ℚ (p1SqHom.functionFieldAlgHom ℚ (eJ.symm T)) =
        fSq.functionFieldAlgHom ℚ T :=
      hcj.trans (by change fSq.functionFieldAlgHom ℚ (eJ (eJ.symm T)) = _; rw [eJ.apply_symm_apply])
    rw [show g ^ 2 = eJ (eU.symm (s.functionFieldAlgHom ℚ (eJ.symm (T ^ 2)))) by
      simp only [g, map_pow], ← hT_sq, ← hj_app]
    change eJ (eU.symm (s.functionFieldAlgHom ℚ
      (eJ.symm (eJ (p1SqHom.functionFieldAlgHom ℚ (eJ.symm T)))))) = T
    rw [eJ.symm_apply_apply, hcs]; exact (congrArg eJ (eU.symm_apply_apply _)).trans
      (eJ.apply_symm_apply T)
  let htop_aff := isAffineOpen_top (Spec (.of QPoly)); let ηA : Spec (.of QPoly) := genericPoint _
  let R := Γ(Spec (.of QPoly), ⊤); let K := (Spec (.of QPoly)).functionField
  let alg : Algebra R K := ((Spec (.of QPoly)).germToFunctionField ⊤).hom.toAlgebra
  have hloc := htop_aff.isLocalization_stalk ⟨ηA, trivial⟩
  have hprime_bot : (htop_aff.primeIdealOf ⟨ηA, trivial⟩).asIdeal = ⊥ := eq_bot_iff.mpr <| by
    have hmem : (⊥ : PrimeSpectrum R) ∈ closure ({genericPoint (Spec R)} : Set (Spec R)) :=
      genericPoint_closure (α := Spec R) ▸ Set.mem_univ _
    rw [← (htop_aff.primeIdealOf_genericPoint : (htop_aff.primeIdealOf ⟨ηA, trivial⟩ : Spec R) =
      genericPoint (Spec R))] at hmem
    change (⊥ : PrimeSpectrum R) ∈ closure {htop_aff.primeIdealOf ⟨ηA, trivial⟩} at hmem
    rw [PrimeSpectrum.closure_singleton] at hmem; exact hmem
  obtain ⟨⟨p, q, hq⟩, hpq⟩ := @IsLocalization.surj R _
    (htop_aff.primeIdealOf ⟨ηA, trivial⟩).asIdeal.primeCompl K _ alg hloc g
  have hq0 : q ≠ 0 := fun h0 ↦ hq (by rw [h0, hprime_bot]; trivial)
  have halg_eq : (Spec (.of QPoly)).germToFunctionField ⊤ (p ^ 2) =
      (Spec (.of QPoly)).germToFunctionField ⊤ (T₀ * q ^ 2) := by
    have h1 : (Spec (.of QPoly)).germToFunctionField ⊤ p =
        g * (Spec (.of QPoly)).germToFunctionField ⊤ q := by
      change @algebraMap R K _ _ alg p = g * @algebraMap R K _ _ alg q; rw [← hpq, mul_comm]
    rw [map_pow, h1, mul_pow, hg_sq, map_mul, map_pow]
  have hinj_loc : Function.Injective ((Spec (.of QPoly)).germToFunctionField ⊤) :=
    @IsLocalization.injective R _ (htop_aff.primeIdealOf ⟨ηA, trivial⟩).asIdeal.primeCompl K _
      alg hloc fun x hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        hx (by rw [h0, hprime_bot]; trivial)
  let ePoly : R ≃+* Polynomial ℚ :=
    ((Scheme.ΓSpecIso (.of QPoly)).commRingCatIsoToRingEquiv).trans mvPolyFinOneEquiv.toRingEquiv
  have hpoly_eq := congrArg ePoly (hinj_loc halg_eq)
  have hePoly_T₀ : ePoly T₀ = Polynomial.X := by
    have h0 : (Scheme.ΓSpecIso (.of QPoly)).commRingCatIsoToRingEquiv T₀ = MvPolynomial.X 0 := by
      change ((Scheme.ΓSpecIso (.of QPoly)).inv ≫ (Scheme.ΓSpecIso (.of QPoly)).hom) _ = _
      rw [Iso.inv_hom_id, CommRingCat.id_apply]
    dsimp only [ePoly]; rw [RingEquiv.trans_apply, h0]; exact MvPolynomial.aeval_X _ 0
  rw [map_pow, map_mul, map_pow, hePoly_T₀] at hpoly_eq
  have hdeg := congrArg Polynomial.natDegree hpoly_eq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2
    fun h0 ↦ hq0 (ePoly.injective (by simpa using h0))), Polynomial.natDegree_X,
    Polynomial.natDegree_pow] at hdeg; omega

/-- **(W2)** Unconditional type-II `Scheme.IsThinCoverPiece` witness on `ℙ¹_ℚ` given by
the squaring morphism `[Z₀ : Z₁] ↦ [Z₀² : Z₁²]`. -/
example : PaperLib.AlgebraicGeometry.Scheme.IsThinCoverPiece ℚ (projectiveSpace ℚ 1)
    (Set.range (p1SqHom.analytificationMap (K := ℚ))) := by
  have : IsProper (p1SqHom ≫ (projectiveSpace ℚ 1 ↘ Spec (.of ℚ))) := by
    rw [CategoryTheory.comp_over]; infer_instance
  have hprop : IsProper p1SqHom := IsProper.of_comp p1SqHom (projectiveSpace ℚ 1 ↘ Spec (.of ℚ))
  refine Or.inr ⟨projectiveSpace ℚ 1, inferInstance, p1SqHom, inferInstance,
    hprop.toLocallyOfFiniteType, inferInstance, p1SqHom_isDominant,
    ⟨projectiveSpaceBasicOpen ℚ 1 1, p1_dense_of_nonempty_open p1_isIntegral p1_basicOpen1_nonempty,
      p1SqHom_locallyQuasiFinite_U1⟩, fun U hU ⟨s, hs⟩ ↦ p1SqHom_no_section U hU s hs, rfl⟩

private noncomputable abbrev p1MH := PaperLib.AlgebraicGeometry.projectiveSpaceMulHeight ℚ 1

private lemma projectiveSpaceMulHeight_p1_chart (i : Fin 2) (w : Fin 1 → ℚ) :
    p1MH (projectiveSpaceChartEmbedding ℚ 1 i w) = _root_.Height.mulHeight₁ (w 0) := by
  dsimp only [p1MH]; rw [PaperLib.AlgebraicGeometry.projectiveSpaceMulHeight_chart,
    _root_.Height.mulHeight₁_eq_mulHeight]
  fin_cases i
  · change _root_.Height.mulHeight (Fin.insertNth (α := fun _ ↦ ℚ) (0 : Fin 2) 1 w) = _
    rw [show Fin.insertNth (α := fun _ ↦ ℚ) (0 : Fin 2) 1 w = (![w 0, 1] ∘ Equiv.swap 0 1) by
      ext k; fin_cases k <;> rfl, _root_.Height.mulHeight_comp_equiv]
  · change _root_.Height.mulHeight (Fin.insertNth (α := fun _ ↦ ℚ) (1 : Fin 2) 1 w) = _
    rw [show Fin.insertNth (α := fun _ ↦ ℚ) (1 : Fin 2) 1 w = ![w 0, 1] by
      ext k; fin_cases k <;> rfl]

private lemma northcott_projectiveSpaceMulHeight_p1 : Northcott p1MH := ⟨fun B ↦ by
  have hfin_w : {w : Fin 1 → ℚ | _root_.Height.mulHeight₁ (w 0) ≤ B}.Finite :=
    (Northcott.finite_le (h := _root_.Height.mulHeight₁) B).preimage (Set.injOn_of_injective
      (f := fun w : Fin 1 → ℚ ↦ w 0) fun _ _ h ↦ funext fun k ↦ Subsingleton.elim k 0 ▸ h)
  rw [show {p : (projectiveSpace ℚ 1).Analytification ℚ | p1MH p ≤ B} =
      ⋃ i : Fin 2, projectiveSpaceChartEmbedding ℚ 1 i ''
        {w | _root_.Height.mulHeight₁ (w 0) ≤ B} by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    refine ⟨fun hp ↦ ?_, fun ⟨i, w, hw, hwe⟩ ↦ hwe ▸ (projectiveSpaceMulHeight_p1_chart i w ▸ hw)⟩
    obtain ⟨i, w, rfl⟩ := Set.mem_iUnion.mp ((iUnion_range_projectiveSpaceChartEmbedding ℚ 1 ▸
      Set.mem_univ p : p ∈ ⋃ i : Fin 2, Set.range (projectiveSpaceChartEmbedding ℚ 1 i)))
    exact ⟨i, w, by rwa [projectiveSpaceMulHeight_p1_chart] at hp, rfl⟩]
  exact Set.finite_iUnion fun i ↦ hfin_w.image _⟩

private lemma p1SqHom_fiber_finite (q : (projectiveSpace ℚ 1).Analytification ℚ) :
    ({p : (projectiveSpace ℚ 1).Analytification ℚ |
      p1SqHom.analytificationMap (K := ℚ) p = q}).Finite := by
  let S : Fin 2 → Set ((projectiveSpace ℚ 1).Analytification ℚ) := fun i ↦
    {p | p.toScheme ∈ projectiveSpaceBasicOpen ℚ 1 i ∧ p1SqHom.analytificationMap (K := ℚ) p = q}
  refine (Set.finite_iUnion fun i : Fin 2 ↦ (?_ : (S i).Finite)).subset fun p hp ↦
    Set.mem_iUnion.mpr <| by
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ((iSup_projectiveSpaceBasicOpen ℚ 1 ▸
        trivial : p.toScheme ∈ ⨆ i : Fin 2, projectiveSpaceBasicOpen ℚ 1 i))
      exact ⟨i, hi, hp⟩
  let Uᵢ := projectiveSpaceBasicOpen ℚ 1 i; let eᵢ := projectiveSpaceChartIsoSpec ℚ 1 i
  let φ : (Spec (.of QPoly)).Analytification ℚ → (projectiveSpace ℚ 1).Analytification ℚ :=
    fun α ↦ Uᵢ.ι.analytificationMap (eᵢ.inv.analytificationMap α)
  have hφ_inj : Function.Injective φ := (Uᵢ.ι.analytificationMap_injective (K := ℚ)).comp
    (eᵢ.inv.analytificationMap_injective (K := ℚ))
  have hφ_conj : ∀ α, p1SqHom.analytificationMap (K := ℚ) (φ α) =
      φ ((Spec.map (CommRingCat.ofHom mvPolySqRingHom)).analytificationMap (K := ℚ) α) := by
    intro α; ext1; change (α.hom ≫ (eᵢ.inv ≫ Uᵢ.ι)) ≫ p1SqHom =
      α.hom ≫ Spec.map (CommRingCat.ofHom mvPolySqRingHom) ≫ (eᵢ.inv ≫ Uᵢ.ι)
    rw [Category.assoc, p1SqHom_chart_conj i, ← Category.assoc]
  have hmem : ∀ p : (projectiveSpace ℚ 1).Analytification ℚ, p.toScheme ∈ Uᵢ → ∃ α, p = φ α := by
    intro p hpU
    obtain ⟨p', rfl⟩ := (Scheme.Hom.range_analytificationMap_of_isOpenImmersion
      (K := ℚ) Uᵢ.ι).ge (by rwa [Uᵢ.opensRange_ι])
    exact ⟨eᵢ.hom.analytificationMap (K := ℚ) p', by
      ext1; change p'.hom ≫ Uᵢ.ι = (p'.hom ≫ eᵢ.hom) ≫ eᵢ.inv ≫ Uᵢ.ι
      simp only [Category.assoc, Iso.hom_inv_id_assoc]⟩
  by_cases hq : q ∈ Set.range φ
  · obtain ⟨β, rfl⟩ := hq; let b : ℚ := Spec.analytificationEquivAlgHom β (MvPolynomial.X 0)
    have hT : ({a : ℚ | a ^ 2 = b}).Finite := by
      by_cases hne : ({a : ℚ | a ^ 2 = b}).Nonempty
      · obtain ⟨a₀, ha₀⟩ := hne; exact (Set.Finite.insert a₀ (Set.finite_singleton (-a₀))).subset
          fun a ha ↦ by simpa using sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans ha₀.symm)
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.finite_empty
    refine (hT.image fun a : ℚ ↦
      φ (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval fun _ ↦ a))).subset ?_
    rintro p ⟨hpU, hpq⟩; obtain ⟨α, rfl⟩ := hmem p hpU; rw [hφ_conj] at hpq
    refine ⟨Spec.analytificationEquivAlgHom α (MvPolynomial.X 0), ?_, congrArg φ
      (Spec.analytificationEquivAlgHom.injective ?_)⟩
    · have h1 := congrArg (fun x ↦ Spec.analytificationEquivAlgHom x (MvPolynomial.X 0))
        (hφ_inj hpq)
      dsimp only [b] at h1 ⊢; rw [Spec.analytificationEquivAlgHom_apply,
        Scheme.Hom.evalTop_analytificationMap, mvPolySq_appTop_X, map_pow,
        ← Spec.analytificationEquivAlgHom_apply] at h1; exact h1
    · rw [Equiv.apply_symm_apply]; ext j; obtain rfl := Subsingleton.elim j 0; simp
  · refine Set.finite_empty.subset fun p ⟨hpU, hpq⟩ ↦ ?_
    obtain ⟨α, rfl⟩ := hmem p hpU; exact hq ⟨_, (hφ_conj α).symm.trans hpq⟩

private lemma p1SqHeight_isAnticanonicalHeight :
    let _ : Smooth (projectiveSpace ℚ 1 ↘ Spec (.of ℚ)) := p1_smooth
    PaperLib.AlgebraicGeometry.Scheme.IsAnticanonicalHeight ℚ (projectiveSpace ℚ 1)
      (fun p ↦ p1MH (p1SqHom.analytificationMap (K := ℚ) p)) := by
  let _ : Smooth (projectiveSpace ℚ 1 ↘ Spec (.of ℚ)) := p1_smooth
  let H : (projectiveSpace ℚ 1).Analytification ℚ → ℝ := fun p ↦
    p1MH (p1SqHom.analytificationMap (K := ℚ) p)
  have hN : Northcott H := ⟨fun B ↦ by
    rw [show {p | H p ≤ B} = ⋃ q ∈ {q | p1MH q ≤ B},
        {p | p1SqHom.analytificationMap (K := ℚ) p = q} by ext p; simp [H]]
    exact (northcott_projectiveSpaceMulHeight_p1.finite_le B).biUnion fun q _ ↦
      p1SqHom_fiber_finite q⟩
  have hpos : ∀ p, 0 < H p := fun p ↦ by
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.mp ((iUnion_range_projectiveSpaceChartEmbedding ℚ 1 ▸
      Set.mem_univ _ : p1SqHom.analytificationMap (K := ℚ) p ∈
        ⋃ i : Fin 2, Set.range (projectiveSpaceChartEmbedding ℚ 1 i)))
    refine lt_of_lt_of_le zero_lt_one ?_
    change 1 ≤ p1MH _; dsimp only [p1MH]
    rw [← hw, PaperLib.AlgebraicGeometry.projectiveSpaceMulHeight_chart]
    exact _root_.Height.one_le_mulHeight _
  have hpic : LineBundleClass.pullback p1SqHom (LineBundleClass.mk
      (projectiveSpaceTwistingOne ℚ 1)) = (anticanonicalClass ℚ (projectiveSpace ℚ 1)) ^ 1 := by
    have hpb := (p1O1.npow 2).pullbackTwistingIsoOfToProjectiveSpace ℚ
      p1SqSections p1SqSections_generating
    dsimp only [p1SqHom]; rw [LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso hpb⟩,
      InvertibleSheaf.mk_npow, pow_one,
      show LineBundleClass.mk p1O1 = LineBundleClass.pullback p1Iso.inv (LineBundleClass.mk
        ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
          inferInstance⟩) by rw [LineBundleClass.pullback_mk]; rfl,
      ← LineBundleClass.pullbackHom_apply p1Iso.inv, ← map_pow, LineBundleClass.pullbackHom_apply,
      ← anticanonicalClass_projectiveLine_eq_sq ℚ]
    exact pullback_anticanonicalClass_of_isOpenImmersion ℚ p1Iso.inv
  exact PaperLib.AlgebraicGeometry.Scheme.IsAnticanonicalHeight.of_pullback hN hpos (m := 1)
    (N := 1) le_rfl p1SqHom hpic (fun p ↦ pow_one (H p))

/-- **(W3)** Unconditional `Scheme.IsAnticanonicalHeight` witness on `projectiveSpace ℚ 1`
via pullback along `[Z₀ : Z₁] ↦ [Z₀² : Z₁²]`. -/
example :
    let _ : Smooth (projectiveSpace ℚ 1 ↘ Spec (.of ℚ)) := p1_smooth
    PaperLib.AlgebraicGeometry.Scheme.IsAnticanonicalHeight ℚ (projectiveSpace ℚ 1)
      (fun p ↦ PaperLib.AlgebraicGeometry.projectiveSpaceMulHeight ℚ 1
        (p1SqHom.analytificationMap (K := ℚ) p)) := p1SqHeight_isAnticanonicalHeight

private lemma p1_hasZariskiDensePoints :
    PaperLib.AlgebraicGeometry.Scheme.HasZariskiDensePoints ℚ (projectiveSpace ℚ 1) := by
  rw [PaperLib.AlgebraicGeometry.Scheme.hasZariskiDensePoints_iff, dense_iff_inter_open]
  intro U hUopen ⟨x, hxU⟩
  obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp ((iSup_projectiveSpaceBasicOpen ℚ 1 ▸
    trivial : x ∈ (⨆ i : Fin 2, projectiveSpaceBasicOpen ℚ 1 i : (projectiveSpace ℚ 1).Opens)))
  let Uᵢ := projectiveSpaceBasicOpen ℚ 1 i; let eᵢ := projectiveSpaceChartIsoSpec ℚ 1 i
  let W : (Spec (.of QPoly)).Opens := (eᵢ.inv ≫ Uᵢ.ι) ⁻¹ᵁ ⟨U, hUopen⟩
  have hWne : (W : Set (Spec (.of QPoly))).Nonempty := by
    let x' : (Uᵢ : Scheme.{0}) := ⟨x, hxi⟩
    refine ⟨eᵢ.hom x', ?_⟩; change Uᵢ.ι (eᵢ.inv (eᵢ.hom x')) ∈ U
    rw [← Scheme.Hom.comp_apply eᵢ.hom eᵢ.inv, eᵢ.hom_inv_id]; exact hxU
  obtain ⟨_, ⟨f, rfl⟩, hfb_ne, hfb_le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (PrimeSpectrum.isBasis_basic_opens (R := QPoly)) hWne.some_mem
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, PrimeSpectrum.basicOpen_zero] at hfb_ne; exact hfb_ne
  let pf : Polynomial ℚ := mvPolyFinOneEquiv f
  have hpf0 : pf ≠ 0 := fun h0 ↦ hf0 (mvPolyFinOneEquiv.injective (by simpa [pf] using h0))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset pf.roots.toFinset
  have ha_eval : MvPolynomial.aeval (fun _ : Fin 1 ↦ a) f ≠ 0 := by
    have hcomm : (MvPolynomial.aeval (fun _ : Fin 1 ↦ a)).toRingHom =
        (Polynomial.evalRingHom a).comp mvPolyFinOneEquiv.toRingHom :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp [mvPolyFinOneEquiv]) fun j ↦ by
        obtain rfl := Subsingleton.elim j 0; simp [mvPolyFinOneEquiv]
    rw [show MvPolynomial.aeval (fun _ : Fin 1 ↦ a) f = pf.eval a from RingHom.congr_fun hcomm f]
    exact fun h0 ↦ ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpf0).mpr h0))
  let q_a := Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval fun _ : Fin 1 ↦ a)
  let p := Uᵢ.ι.analytificationMap (K := ℚ) (eᵢ.inv.analytificationMap (K := ℚ) q_a)
  have hp_eq : p.toScheme = (eᵢ.inv ≫ Uᵢ.ι) q_a.toScheme := by
    change (Uᵢ.ι.analytificationMap (eᵢ.inv.analytificationMap q_a)).toScheme = _
    simp only [Scheme.Analytification.toScheme_analytificationMap, Scheme.Hom.comp_apply]
  refine ⟨p.toScheme, hp_eq ▸ hfb_le ?_, ⟨p, rfl⟩⟩
  rw [Scheme.Analytification.toScheme_def, Spec.analytificationEquivAlgHom_symm_hom]
  change PrimeSpectrum.comap (MvPolynomial.aeval fun _ : Fin 1 ↦ a).toRingHom
      (IsLocalRing.closedPoint ℚ) ∈ PrimeSpectrum.basicOpen f
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    show (IsLocalRing.closedPoint ℚ).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot]
  exact ha_eval

/-- **(W4)** Joint non-vacuity witness showing that `(ℚ, projectiveSpace ℚ 1, H)` satisfies all
hypotheses of `ManinClosedSubschemeConjecture` and `ManinThinSetConjecture`, together with
`1 ≤ Scheme.picardRankFree (projectiveSpace ℚ 1)`. -/
example :
    ∃ (_ : IsIntegral (projectiveSpace ℚ 1)) (_ : Nontrivial (projectiveSpace ℚ 1))
      (_ : Smooth (projectiveSpace ℚ 1 ↘ Spec (.of ℚ)))
      (_ : IsProper (projectiveSpace ℚ 1 ↘ Spec (.of ℚ)))
      (H : (projectiveSpace ℚ 1).Analytification ℚ → ℝ),
      (projectiveSpace ℚ 1).IsSmoothFanoOver ℚ ∧
      PaperLib.AlgebraicGeometry.Scheme.HasZariskiDensePoints ℚ (projectiveSpace ℚ 1) ∧
      PaperLib.AlgebraicGeometry.Scheme.IsAnticanonicalHeight ℚ (projectiveSpace ℚ 1) H ∧
      1 ≤ PaperLib.AlgebraicGeometry.Scheme.picardRankFree (projectiveSpace ℚ 1) :=
  ⟨p1_isIntegral, p1_nontrivial, p1_smooth, inferInstance,
    fun p ↦ PaperLib.AlgebraicGeometry.projectiveSpaceMulHeight ℚ 1
      (p1SqHom.analytificationMap (K := ℚ) p),
    p1_isSmoothFanoOver, p1_hasZariskiDensePoints, p1SqHeight_isAnticanonicalHeight,
    by rw [p1_picardRankFree]⟩

/-- Negative sharpness check: non-proper `𝔸¹_ℚ` cannot carry an anticanonical Weil height. -/
example (H : (Spec (.of (MvPolynomial (Fin 1) ℚ))).Analytification ℚ → ℝ) :
    ¬ PaperLib.AlgebraicGeometry.Scheme.IsAnticanonicalHeight ℚ
      (Spec (.of (MvPolynomial (Fin 1) ℚ))) H :=
  fun h ↦ not_isProper_mvPolynomial_of_one_le ℚ le_rfl h.isProper

end SharpnessChecks
