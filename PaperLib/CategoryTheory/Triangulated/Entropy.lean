module

public import PaperLib.CategoryTheory.Monad.Endofunctor.Iterate
public import PaperLib.CategoryTheory.Triangulated.Complexity
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Categorical Entropy of Triangulated Endofunctors

Dimitrov–Haiden–Katzarkov–Kontsevich (DHKK) categorical entropy $h_t(F)$ on `Pretriangulated` /
`IsTriangulated` categories: Ext-complexity lower bounds and transfer across split generators,
non-virtually-zero endofunctors, Fekete subadditive convergence, the Ext-distance asymptotic
formula, generator independence, convexity in $t \in \mathbb{R}$, nonnegativity at $t = 0$, and
linear upper growth bounds.

## Main declarations

- `HasExtComplexityLowerBound`, `hasExtComplexityLowerBound_def`, `hasExtComplexityLowerBound_iff`,
  `HasExtComplexityLowerBound.of_isSplitGenerator`, `extDistance_triangle_left_le`,
  `extDistance_le_biprod_left_arg`, `extDistance_le_complexity_neg_mul`,
  `extDistance_pos_of_lowerBound`, `complexity_toReal_pos_of_lowerBound`.
- `IsNotVirtuallyZero`, `isNotVirtuallyZero_def`, `isNotVirtuallyZero_iff`,
  `not_isZero_iter_of_isSplitGenerator`.
- `categoricalEntropy`, `categoricalEntropy_def`, `categoricalEntropy_zero_obj`,
  `tendsto_categoricalEntropy`, `tendsto_log_extDistance_div_categoricalEntropy`,
  `categoricalEntropy_eq_of_isSplitGenerator`, `convexOn_categoricalEntropy`,
  `categoricalEntropy_zero_nonneg`, `exists_linear_upper_bound_categoricalEntropy`.
- Concrete `[Nontrivial]` witness `categoricalEntropy_shiftFunctor_boundedDerivedRat` on
  `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open PaperLib.CategoryTheory (shiftFunctorIterIso)
open PaperLib.CategoryTheory.Functor (iter iterOneIso iterAddIso)
open scoped ZeroObject

universe u_k v u

section ExtComplexityBounds

variable (k : Type u_k) [Field k]
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear k D]

/-- `G` satisfies the *Ext-complexity lower bound* over `k` if for every `t : ℝ`, there exists
`C > 0` such that `C * δ_t(G, E) ≤ ε_t(G, E)` for every `E : D`. -/
def HasExtComplexityLowerBound (G : D) : Prop :=
  ∀ t : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ E : D,
    ENNReal.ofReal C * complexity G E t ≤ ENNReal.ofReal (extDistance k G E t)

/-- Unfolding identity for `HasExtComplexityLowerBound`. -/
theorem hasExtComplexityLowerBound_def (G : D) : HasExtComplexityLowerBound k G = ∀ t : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ E : D,
      ENNReal.ofReal C * complexity G E t ≤ ENNReal.ofReal (extDistance k G E t) := rfl

/-- Characterization of `HasExtComplexityLowerBound`. -/
@[grind =]
theorem hasExtComplexityLowerBound_iff (G : D) : HasExtComplexityLowerBound k G ↔ ∀ t : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ E : D,
      ENNReal.ofReal C * complexity G E t ≤ ENNReal.ofReal (extDistance k G E t) := Iff.rfl

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
private lemma extDistance_eq_sum_of_subset' {E₁ W : D} {s : Finset ℤ}
    (hs : extSupport E₁ W ⊆ s) (t : ℝ) : extDistance k E₁ W t =
    ∑ n ∈ s, (Module.finrank k (E₁ ⟶ W⟦-n⟧) : ℝ) * Real.exp ((n : ℝ) * t) :=
  tsum_eq_sum fun n hn ↦ by
    have : Subsingleton (E₁ ⟶ W⟦-n⟧) := not_not.mp fun h ↦ hn (hs h)
    simp [Module.finrank_zero_of_subsingleton]

/-- Triangle subadditivity of `extDistance` in the first argument for a distinguished triangle
$X \to Y \to Z \to X[1]$. -/
theorem extDistance_triangle_left_le [IsGradHomFinite k D] {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z}
    {w : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk u v w ∈ distTriang D) (E₂ : D) (t : ℝ) :
    extDistance k Y E₂ t ≤ extDistance k X E₂ t + extDistance k Z E₂ t := by
  have hS := ((finite_extSupport k X E₂).union (finite_extSupport k Y E₂)).union
    (finite_extSupport k Z E₂)
  rw [extDistance_eq_sum_of_subset' k (fun n h ↦ hS.mem_toFinset.mpr (Or.inl (Or.inr h))) t,
    extDistance_eq_sum_of_subset' k (fun n h ↦ hS.mem_toFinset.mpr (Or.inl (Or.inl h))) t,
    extDistance_eq_sum_of_subset' k (fun n h ↦ hS.mem_toFinset.mpr (Or.inr h)) t,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have _ := IsGradHomFinite.finiteDimensional_hom_shift (k := k) X E₂ (-n)
  have _ := IsGradHomFinite.finiteDimensional_hom_shift (k := k) Y E₂ (-n)
  have _ := IsGradHomFinite.finiteDimensional_hom_shift (k := k) Z E₂ (-n)
  let f₁ : (Z ⟶ E₂⟦-n⟧) →ₗ[k] (Y ⟶ E₂⟦-n⟧) := Linear.leftComp k (E₂⟦-n⟧) v
  let f₂ : (Y ⟶ E₂⟦-n⟧) →ₗ[k] (X ⟶ E₂⟦-n⟧) := Linear.leftComp k (E₂⟦-n⟧) u
  have hk : Module.finrank k (LinearMap.ker f₂) ≤ Module.finrank k (LinearMap.range f₁) :=
    Submodule.finrank_mono fun g hg ↦ let ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ hT g hg; ⟨h, hh.symm⟩
  have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker f₂)
  have hrn1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker f₁)
  rw [f₂.quotKerEquivRange.finrank_eq] at hrn; rw [f₁.quotKerEquivRange.finrank_eq] at hrn1
  have hr2 := Submodule.finrank_le (LinearMap.range f₂)
  have hdim : Module.finrank k (Y ⟶ E₂⟦-n⟧) ≤
      Module.finrank k (X ⟶ E₂⟦-n⟧) + Module.finrank k (Z ⟶ E₂⟦-n⟧) := by omega
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) (Real.exp_pos _).le

/-- Direct-summand monotonicity in the first argument:
$\varepsilon_t(X, E_2) \le \varepsilon_t(X \oplus Y, E_2)$. -/
theorem extDistance_le_biprod_left_arg [IsGradHomFinite k D] (X Y E₂ : D) (t : ℝ) :
    extDistance k X E₂ t ≤ extDistance k (X ⊞ Y) E₂ t := by
  have hS := (finite_extSupport k X E₂).union (finite_extSupport k (X ⊞ Y) E₂)
  rw [extDistance_eq_sum_of_subset' k (fun n h ↦ hS.mem_toFinset.mpr (Or.inl h)) t,
    extDistance_eq_sum_of_subset' k (fun n h ↦ hS.mem_toFinset.mpr (Or.inr h)) t]
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_)
    (Real.exp_pos _).le
  have _ := IsGradHomFinite.finiteDimensional_hom_shift (k := k) X E₂ (-n)
  have _ := IsGradHomFinite.finiteDimensional_hom_shift (k := k) (X ⊞ Y) E₂ (-n)
  exact LinearMap.finrank_le_finrank_of_injective
    (f := Linear.leftComp k (E₂⟦-n⟧) (biprod.fst : X ⊞ Y ⟶ X)) fun g₁ g₂ hg ↦ by
      simpa using congrArg ((biprod.inl : X ⟶ X ⊞ Y) ≫ ·) hg

/-- Left complexity bound on Ext-distance:
$\varepsilon_t(E_2, E_3) \le \delta_{-t}(E_1, E_2) \cdot \varepsilon_t(E_1, E_3)$. -/
theorem extDistance_le_complexity_neg_mul [IsGradHomFinite k D]
    [∀ n : ℤ, (shiftFunctor D n).Linear k] {E₁ E₂ E₃ : D} {t : ℝ}
    (h12 : complexity E₁ E₂ (-t) < ⊤) : ENNReal.ofReal (extDistance k E₂ E₃ t) ≤
      complexity E₁ E₂ (-t) * ENNReal.ofReal (extDistance k E₁ E₃ t) := by
  by_cases h2 : IsZero E₂
  · have hz (n : ℤ) : Subsingleton (E₂ ⟶ E₃⟦-n⟧) := ⟨fun f g ↦ h2.eq_of_src f g⟩
    simp [extDistance_def, Module.finrank_zero_of_subsingleton]
  · obtain ⟨T0⟩ := (complexity_lt_top_iff E₁ E₂ (-t)).mp h12
    have : Nonempty (ExtensionTower E₁ E₂) := ⟨T0⟩
    rw [complexity_of_not_isZero E₁ h2, ENNReal.iInf_mul (fun h ↦ (ENNReal.ofReal_ne_top h).elim)]
    refine le_iInf fun T ↦ ?_
    have htower : ∀ (j : ℕ) (hj : j ≤ T.shifts.length),
        ENNReal.ofReal (extDistance k (T.obj ⟨j, Nat.lt_succ_of_le hj⟩) E₃ t) ≤
          ((T.shifts.take j).map fun n : ℤ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * (-t)))).sum *
            ENNReal.ofReal (extDistance k E₁ E₃ t) := fun j ↦ by
      induction j with
      | zero =>
        intro _; have hz (n : ℤ) : Subsingleton (T.obj 0 ⟶ E₃⟦-n⟧) :=
          ⟨fun f g ↦ T.isZero_zero.eq_of_src f g⟩
        have h0 : extDistance k (T.obj 0) E₃ t = 0 := by
          simp [extDistance_def, Module.finrank_zero_of_subsingleton]
        change ENNReal.ofReal (extDistance k (T.obj 0) E₃ t) ≤ _; simp [h0]
      | succ j ih =>
        intro hj
        refine ((ENNReal.ofReal_le_ofReal (extDistance_triangle_left_le k
          (T.distTriang_step ⟨j, hj⟩) E₃ t)).trans_eq
            (ENNReal.ofReal_add (extDistance_nonneg k _ _ _) (extDistance_nonneg k _ _ _))).trans ?_
        rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, add_mul]
        refine add_le_add (ih (Nat.le_of_succ_le hj)) (le_of_eq ?_)
        have hidx : T.shifts[(⟨j, hj⟩ : Fin T.shifts.length)] = T.shifts[j] := rfl
        rw [hidx, extDistance_shift_left (k := k) E₁ E₃ T.shifts[j] t,
          ENNReal.ofReal_mul (Real.exp_pos _).le, mul_neg, neg_mul]
    obtain ⟨F, ⟨e⟩⟩ := T.exists_summand
    have hlast := htower T.shifts.length le_rfl
    rw [List.take_length, ← ExtensionTower.weight_def] at hlast
    exact (ENNReal.ofReal_le_ofReal ((extDistance_congr k e (Iso.refl E₃) t).symm ▸
      extDistance_le_biprod_left_arg k E₂ F E₃ t)).trans hlast

/-- Transfer of `HasExtComplexityLowerBound` between any two split generators. -/
theorem HasExtComplexityLowerBound.of_isSplitGenerator [IsTriangulated D] [IsGradHomFinite k D]
    [∀ n : ℤ, (shiftFunctor D n).Linear k] {G₁ G₂ : D} (hG₁ : IsSplitGenerator G₁)
    (hG₂ : IsSplitGenerator G₂) (hbound : HasExtComplexityLowerBound k G₁) :
    HasExtComplexityLowerBound k G₂ := fun t ↦ by
  obtain ⟨C₁, hC₁, hle₁⟩ := hbound t
  have hd21 := (isSplitGenerator_iff_forall_complexity_lt_top G₂ t).mp hG₂ G₁
  have hd21n := (isSplitGenerator_iff_forall_complexity_lt_top G₂ (-t)).mp hG₂ G₁
  set A : ℝ := (complexity G₂ G₁ t).toReal + 1; set B : ℝ := (complexity G₂ G₁ (-t)).toReal + 1
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hleA : complexity G₂ G₁ t ≤ ENNReal.ofReal A :=
    (ENNReal.ofReal_toReal hd21.ne).symm ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hleB : complexity G₂ G₁ (-t) ≤ ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal hd21n.ne).symm ▸ ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨C₁ / (A * B), by positivity, fun E ↦ ?_⟩
  have hcomp := (complexity_comp_le hd21
    ((isSplitGenerator_iff_forall_complexity_lt_top G₁ t).mp hG₁ E)).trans (mul_le_mul_left hleA _)
  have hext := (extDistance_le_complexity_neg_mul k (E₃ := E) hd21n).trans (mul_le_mul_left hleB _)
  have hCeq : ENNReal.ofReal (C₁ / (A * B)) * (ENNReal.ofReal A * ENNReal.ofReal B) =
      ENNReal.ofReal C₁ := by
    rw [← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ C₁ (mul_pos hA hB).ne']
  calc ENNReal.ofReal (C₁ / (A * B)) * complexity G₂ E t
      ≤ ENNReal.ofReal (C₁ / (A * B)) * (ENNReal.ofReal A * complexity G₁ E t) :=
        mul_le_mul_right hcomp _
    _ = ENNReal.ofReal B⁻¹ * (ENNReal.ofReal C₁ * complexity G₁ E t) := by
        rw [← hCeq]; symm
        calc ENNReal.ofReal B⁻¹ *
              (ENNReal.ofReal (C₁ / (A * B)) * (ENNReal.ofReal A * ENNReal.ofReal B) *
                complexity G₁ E t)
            = (ENNReal.ofReal B⁻¹ * ENNReal.ofReal B) *
                (ENNReal.ofReal (C₁ / (A * B)) * (ENNReal.ofReal A * complexity G₁ E t)) := by ring
          _ = ENNReal.ofReal (C₁ / (A * B)) * (ENNReal.ofReal A * complexity G₁ E t) := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne',
                ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal B⁻¹ * (ENNReal.ofReal B * ENNReal.ofReal (extDistance k G₂ E t)) :=
        mul_le_mul_right ((hle₁ E).trans hext) _
    _ = ENNReal.ofReal (extDistance k G₂ E t) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne',
          ENNReal.ofReal_one, one_mul]

/-- From `HasExtComplexityLowerBound`, nonzero objects have strictly positive `extDistance` and
nonempty `extSupport`. -/
lemma extDistance_pos_of_lowerBound [IsGradHomFinite k D] {G E : D}
    (hbound : HasExtComplexityLowerBound k G) (hE : ¬ IsZero E) :
    (extSupport G E).Nonempty ∧ ∀ t : ℝ, 0 < extDistance k G E t := by
  obtain ⟨C, hC, hle⟩ := hbound 0
  have h1 : ENNReal.ofReal C ≤ ENNReal.ofReal (extDistance k G E 0) :=
    (le_trans (by simp) (mul_le_mul_right (one_le_complexity_zero_param G hE)
      (ENNReal.ofReal C))).trans (hle E)
  have hne : (extSupport G E).Nonempty := (extDistance_pos_iff G E 0).mp <|
    hC.trans_le ((ENNReal.ofReal_le_ofReal_iff (extDistance_nonneg k G E 0)).mp h1)
  exact ⟨hne, fun t ↦ (extDistance_pos_iff G E t).mpr hne⟩

/-- Under `HasExtComplexityLowerBound k G`, for any split generator `G` and nonzero `E`,
`0 < (complexity G E t).toReal` and `complexity G E t < ⊤`. -/
lemma complexity_toReal_pos_of_lowerBound [IsGradHomFinite k D] {G E : D}
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hE : ¬ IsZero E) (t : ℝ) :
    0 < (complexity G E t).toReal ∧ complexity G E t < ⊤ := by
  have hlt := (isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG E
  have hpos_ext := (extDistance_pos_of_lowerBound k hbound hE).2 t
  have hcomp_ext := extDistance_comp_le_mul_complexity (k := k) (E₁ := G) (E₂ := G) (E₃ := E) hlt
  have hpos_comp : 0 < complexity G E t := by
    by_contra h0; rw [le_antisymm (not_lt.mp h0) bot_le, mul_zero] at hcomp_ext
    linarith [ENNReal.ofReal_eq_zero.mp (le_antisymm hcomp_ext bot_le)]
  exact ⟨ENNReal.toReal_pos hpos_comp.ne' hlt.ne, hlt⟩

end ExtComplexityBounds

section EntropyCore

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- An endofunctor `F : D ⥤ D` is *not virtually zero* if no iterate vanishes on all objects. -/
def IsNotVirtuallyZero (F : D ⥤ D) : Prop := ∀ n : ℕ, ∃ X : D, ¬ IsZero ((iter F n).obj X)

omit [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Unfolding identity for `IsNotVirtuallyZero`. -/
theorem isNotVirtuallyZero_def (F : D ⥤ D) :
    IsNotVirtuallyZero F = ∀ n : ℕ, ∃ X : D, ¬ IsZero ((iter F n).obj X) := rfl

omit [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Characterization of `IsNotVirtuallyZero`. -/
@[grind =]
theorem isNotVirtuallyZero_iff (F : D ⥤ D) :
    IsNotVirtuallyZero F ↔ ∀ n : ℕ, ∃ X : D, ¬ IsZero ((iter F n).obj X) := Iff.rfl

private instance instCommShiftIter (F : D ⥤ D) [F.CommShift ℤ] : ∀ n : ℕ, (iter F n).CommShift ℤ
  | 0 => inferInstanceAs ((𝟭 D).CommShift ℤ)
  | n + 1 => let _ := instCommShiftIter F n; inferInstanceAs ((iter F n ⋙ F).CommShift ℤ)

private instance instIsTriangulatedIter (F : D ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    ∀ n : ℕ, (iter F n).IsTriangulated
  | 0 => inferInstanceAs ((𝟭 D).IsTriangulated)
  | n + 1 => let _ := instIsTriangulatedIter F n; inferInstanceAs ((iter F n ⋙ F).IsTriangulated)

/-- Non-vanishing of iterates on a split generator when `IsNotVirtuallyZero F`. -/
theorem not_isZero_iter_of_isSplitGenerator {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hF : IsNotVirtuallyZero F) (n : ℕ) :
    ¬ IsZero ((iter F n).obj G) := fun hz ↦ by
  obtain ⟨X, hX⟩ := hF n; obtain ⟨T⟩ := hG X
  exact not_isZero_of_extensionTower (T.map (iter F n)) hX hz

/-- DHKK categorical entropy $h_t(F) = \lim_{n \to \infty} (\log \delta_t(G, F^n G)) / n$. -/
noncomputable def categoricalEntropy (G : D) (F : D ⥤ D) (t : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ Real.log (complexity G ((iter F n).obj G) t).toReal / n)

/-- Unfolding identity for `categoricalEntropy`. -/
theorem categoricalEntropy_def (G : D) (F : D ⥤ D) (t : ℝ) : categoricalEntropy G F t =
    Filter.limUnder Filter.atTop
      (fun n : ℕ ↦ Real.log (complexity G ((iter F n).obj G) t).toReal / n) := rfl

/-- A zero object gives `categoricalEntropy G F t = 0`. -/
@[simp]
theorem categoricalEntropy_zero_obj {G : D} (hG : IsZero G) (F : D ⥤ D) [F.Additive] (t : ℝ) :
    categoricalEntropy G F t = 0 := by
  have hz : ∀ n : ℕ, IsZero ((iter F n).obj G) := fun n ↦ by
    induction n with | zero => exact hG | succ _ ih => exact F.map_isZero ih
  exact (tendsto_const_nhds.congr fun n ↦ by simp [complexity_of_isZero G (hz n)]).limUnder_eq

end EntropyCore

section EntropyConvergence

variable {k : Type u_k} [Field k]
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [Linear k D] [IsGradHomFinite k D]

private lemma complexity_iter_submul {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (t : ℝ) (m n : ℕ) : complexity G ((iter F (m + n)).obj G) t ≤
      complexity G ((iter F m).obj G) t * complexity G ((iter F n).obj G) t := by
  have h1 := (isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG ((iter F n).obj G)
  have h2 := complexity_map_le (iter F n) G ((iter F m).obj G) t
  have h2lt := h2.trans_lt ((isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG _)
  rw [complexity_congr (Iso.refl G) ((iterAddIso F m n).app G) t]
  exact (complexity_comp_le h1 h2lt).trans (by rw [mul_comm]; exact mul_le_mul_left h2 _)

private lemma complexity_iter_pow_le {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (t : ℝ) (n : ℕ) :
    complexity G ((iter F n).obj G) t ≤ complexity G (F.obj G) t ^ n := by
  induction n with
  | zero => simpa using complexity_self_le_one G t
  | succ n ih =>
    have h := complexity_iter_submul (F := F) hG t n 1
    rw [complexity_congr (Iso.refl G) ((iterOneIso F).app G) t] at h
    exact h.trans (by rw [pow_succ]; exact mul_le_mul_left ih _)

private lemma log_complexity_subadditive {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (t : ℝ) : Subadditive (fun n : ℕ ↦
      if n = 0 then 0 else Real.log (complexity G ((iter F n).obj G) t).toReal) := fun m n ↦ by
  by_cases hm : m = 0; · subst hm; simp
  by_cases hn : n = 0; · subst hn; simp
  have hmn : m + n ≠ 0 := by omega
  simp only [hm, hn, hmn, ↓reduceIte]
  obtain ⟨hpm, hltm⟩ := complexity_toReal_pos_of_lowerBound k hG hbound
    (not_isZero_iter_of_isSplitGenerator hG hF m) t
  obtain ⟨hpn, hltn⟩ := complexity_toReal_pos_of_lowerBound k hG hbound
    (not_isZero_iter_of_isSplitGenerator hG hF n) t
  obtain ⟨hpmn, _⟩ := complexity_toReal_pos_of_lowerBound k hG hbound
    (not_isZero_iter_of_isSplitGenerator hG hF (m + n)) t
  have hreal : (complexity G ((iter F (m + n)).obj G) t).toReal ≤
      (complexity G ((iter F m).obj G) t).toReal * (complexity G ((iter F n).obj G) t).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hltm.ne hltn.ne)
      (complexity_iter_submul (F := F) hG t m n)
  exact (Real.log_le_log hpmn hreal).trans_eq (Real.log_mul hpm.ne' hpn.ne')

private lemma log_complexity_bddBelow {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (t : ℝ) : BddBelow (Set.range fun n : ℕ ↦
      (if n = 0 then 0 else Real.log (complexity G ((iter F n).obj G) t).toReal) / n) := by
  obtain ⟨C0, hC0, hle0⟩ := hbound 0
  obtain ⟨h1p, _⟩ := complexity_toReal_pos_of_lowerBound k hG hbound
    (not_isZero_iter_of_isSplitGenerator hG hF 1) (-t)
  have hF1 := (isSplitGenerator_iff_forall_complexity_lt_top G (-t)).mp hG (F.obj G)
  have hF1pos : 0 < (complexity G (F.obj G) (-t)).toReal := by
    rwa [← complexity_congr (Iso.refl G) ((iterOneIso F).app G) (-t)]
  have hGnz : ¬ IsZero G := not_isZero_iter_of_isSplitGenerator hG hF 0
  have heG := (extDistance_pos_of_lowerBound k hbound hGnz).2
  set K : ℝ := 2 * Real.log C0 - Real.log (extDistance k G G t) - Real.log (extDistance k G G (-t))
  refine ⟨min 0 (min K 0 - Real.log (complexity G (F.obj G) (-t)).toReal), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0; · subst hn; simp
  simp only [hn, ↓reduceIte]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnz := not_isZero_iter_of_isSplitGenerator hG hF n
  obtain ⟨hne, hepos⟩ := extDistance_pos_of_lowerBound k hbound hnz
  have hconv := (convexOn_log_extDistance (k := k) hne).2 (Set.mem_univ t) (Set.mem_univ (-t))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (-t) = 0 := by simp
  rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
  have h0_le : C0 ≤ extDistance k G ((iter F n).obj G) 0 :=
    (ENNReal.ofReal_le_ofReal_iff (extDistance_nonneg k _ _ _)).mp <|
      (le_trans (by simp) (mul_le_mul_right (one_le_complexity_zero_param G hnz)
        (ENNReal.ofReal C0))).trans (hle0 _)
  obtain ⟨hpn, hltn⟩ := complexity_toReal_pos_of_lowerBound k hG hbound hnz t
  have hext_t : extDistance k G ((iter F n).obj G) t ≤
      extDistance k G G t * (complexity G ((iter F n).obj G) t).toReal := by
    have h := extDistance_comp_le_mul_complexity (k := k) (E₁ := G) (E₂ := G)
      (E₃ := (iter F n).obj G) hltn
    rw [← ENNReal.ofReal_toReal hltn.ne, ← ENNReal.ofReal_mul (extDistance_nonneg k _ _ _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (extDistance_nonneg k _ _ _)
      ENNReal.toReal_nonneg)).mp h
  have hext_nt : extDistance k G ((iter F n).obj G) (-t) ≤
      extDistance k G G (-t) * (complexity G (F.obj G) (-t)).toReal ^ n := by
    have hlt_nt := (isSplitGenerator_iff_forall_complexity_lt_top G (-t)).mp hG ((iter F n).obj G)
    have h2 := (extDistance_comp_le_mul_complexity (k := k) (E₁ := G) (E₂ := G)
      (E₃ := (iter F n).obj G) hlt_nt).trans (mul_le_mul_right (complexity_iter_pow_le hG (-t) n) _)
    rw [← ENNReal.ofReal_toReal hF1.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (extDistance_nonneg k _ _ _)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (extDistance_nonneg k _ _ _)
      (pow_nonneg ENNReal.toReal_nonneg _))).mp h2
  have hl0 := Real.log_le_log hC0 h0_le
  have hlt_r := (Real.log_le_log (hepos t) hext_t).trans_eq (Real.log_mul (heG t).ne' hpn.ne')
  have hlnt_r : Real.log (extDistance k G ((iter F n).obj G) (-t)) ≤
      Real.log (extDistance k G G (-t)) + n * Real.log (complexity G (F.obj G) (-t)).toReal :=
    (Real.log_le_log (hepos (-t)) hext_nt).trans_eq (by
      rw [Real.log_mul (heG (-t)).ne' (pow_pos hF1pos n).ne', Real.log_pow])
  have hdiv : K / n - Real.log (complexity G (F.obj G) (-t)).toReal ≤
      Real.log (complexity G ((iter F n).obj G) t).toReal / n := by
    rw [le_div_iff₀ hnpos, sub_mul, div_mul_cancel₀ _ hnpos.ne']; dsimp only [K]; linarith
  have hKn : min K 0 ≤ K / n := by
    by_cases hK : 0 ≤ K
    · exact (min_le_right K 0).trans (div_nonneg hK hnpos.le)
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact (min_le_left K 0).trans (by rw [le_div_iff₀ hnpos]; nlinarith)
  exact (min_le_right _ _).trans ((sub_le_sub_right hKn _).trans hdiv)

/-- **Fekete convergence of categorical entropy**:
`log (δ_t(G, F^n G)) / n → categoricalEntropy G F t` as `n → ∞`. -/
theorem tendsto_categoricalEntropy {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (t : ℝ) : Tendsto (fun n : ℕ ↦ Real.log (complexity G ((iter F n).obj G) t).toReal / n)
      atTop (𝓝 (categoricalEntropy G F t)) := by
  have htend := (log_complexity_subadditive (k := k) hG hbound hF t).tendsto_lim
    (log_complexity_bddBelow (k := k) hG hbound hF t)
  have htend' : Tendsto (fun n : ℕ ↦ Real.log (complexity G ((iter F n).obj G) t).toReal / n)
      atTop (𝓝 _) := htend.congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  rw [categoricalEntropy_def, htend'.limUnder_eq]; exact htend'

/-- **Ext-distance formula for categorical entropy**:
$\lim_{n \to \infty} (\log \varepsilon_t(G_1, F^n G_2)) / n = h_t(F)$. -/
theorem tendsto_log_extDistance_div_categoricalEntropy [∀ n : ℤ, (shiftFunctor D n).Linear k]
    {G₁ G₂ : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hG₁ : IsSplitGenerator G₁)
    (hG₂ : IsSplitGenerator G₂) (hbound : HasExtComplexityLowerBound k G₁)
    (hF : IsNotVirtuallyZero F) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (extDistance k G₁ ((iter F n).obj G₂) t) / n)
      atTop (𝓝 (categoricalEntropy G₁ F t)) := by
  have hten := tendsto_categoricalEntropy (k := k) hG₁ hbound hF t
  obtain ⟨C₁, hC₁, hle₁⟩ := hbound t
  have h12 := (isSplitGenerator_iff_forall_complexity_lt_top G₁ t).mp hG₁ G₂
  have h21 := (isSplitGenerator_iff_forall_complexity_lt_top G₂ t).mp hG₂ G₁
  have hG1nz : ¬ IsZero G₁ := not_isZero_iter_of_isSplitGenerator hG₁ hF 0
  have hG2nz : ¬ IsZero G₂ := not_isZero_iter_of_isSplitGenerator hG₂ hF 0
  obtain ⟨h12p, _⟩ := complexity_toReal_pos_of_lowerBound k hG₁ hbound hG2nz t
  obtain ⟨h21p, _⟩ := complexity_toReal_pos_of_lowerBound k hG₂
    (hbound.of_isSplitGenerator k hG₁ hG₂) hG1nz t
  have heG1 : 0 < extDistance k G₁ G₁ t := (extDistance_pos_of_lowerBound k hbound hG1nz).2 t
  set cLo : ℝ := Real.log C₁ - Real.log (complexity G₂ G₁ t).toReal
  set cHi : ℝ := Real.log (extDistance k G₁ G₁ t) + Real.log (complexity G₁ G₂ t).toReal
  have htLo := hten.add ((tendsto_const_nhds (x := cLo)).div_atTop tendsto_natCast_atTop_atTop)
  have htHi := hten.add ((tendsto_const_nhds (x := cHi)).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at htLo htHi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htLo htHi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hp1, hlt1⟩ := complexity_toReal_pos_of_lowerBound k hG₁ hbound
      (not_isZero_iter_of_isSplitGenerator hG₁ hF n) t
    have hnz2 := not_isZero_iter_of_isSplitGenerator hG₂ hF n
    obtain ⟨_, hlt2⟩ := complexity_toReal_pos_of_lowerBound k hG₁ hbound hnz2 t
    have he2pos := (extDistance_pos_of_lowerBound k hbound hnz2).2 t
    have hmap := complexity_map_le (iter F n) G₂ G₁ t
    have hcomp := (complexity_comp_le hlt2 (hmap.trans_lt h21)).trans (mul_le_mul_right hmap _)
    have hmul : ENNReal.ofReal C₁ * complexity G₁ ((iter F n).obj G₁) t ≤
        ENNReal.ofReal (extDistance k G₁ ((iter F n).obj G₂) t) * complexity G₂ G₁ t :=
      ((mul_le_mul_right hcomp _).trans_eq (mul_assoc _ _ _).symm).trans
        (mul_le_mul_left (hle₁ _) _)
    have hreal : C₁ * (complexity G₁ ((iter F n).obj G₁) t).toReal ≤
        extDistance k G₁ ((iter F n).obj G₂) t * (complexity G₂ G₁ t).toReal := by
      rw [← ENNReal.ofReal_toReal hlt1.ne, ← ENNReal.ofReal_toReal h21.ne,
        ← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_mul (extDistance_nonneg k _ _ _)] at hmul
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (extDistance_nonneg k _ _ _)
        ENNReal.toReal_nonneg)).mp hmul
    have hlog := Real.log_le_log (mul_pos hC₁ hp1) hreal
    rw [Real.log_mul hC₁.ne' hp1.ne', Real.log_mul he2pos.ne' h21p.ne'] at hlog
    rw [← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]; dsimp only [cLo]; linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hp1, hlt1⟩ := complexity_toReal_pos_of_lowerBound k hG₁ hbound
      (not_isZero_iter_of_isSplitGenerator hG₁ hF n) t
    have hnz2 := not_isZero_iter_of_isSplitGenerator hG₂ hF n
    obtain ⟨_, hlt2⟩ := complexity_toReal_pos_of_lowerBound k hG₁ hbound hnz2 t
    have he2pos := (extDistance_pos_of_lowerBound k hbound hnz2).2 t
    have hmap := complexity_map_le (iter F n) G₁ G₂ t
    have hcomp := (complexity_comp_le hlt1 (hmap.trans_lt h12)).trans (mul_le_mul_right hmap _)
    have hext := (extDistance_comp_le_mul_complexity (k := k) (E₁ := G₁) (E₂ := G₁)
      (E₃ := (iter F n).obj G₂) hlt2).trans (mul_le_mul_right hcomp _)
    have hreal : extDistance k G₁ ((iter F n).obj G₂) t ≤ extDistance k G₁ G₁ t *
        ((complexity G₁ ((iter F n).obj G₁) t).toReal * (complexity G₁ G₂ t).toReal) := by
      rw [← ENNReal.ofReal_toReal hlt1.ne, ← ENNReal.ofReal_toReal h12.ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (extDistance_nonneg k _ _ _)] at hext
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (extDistance_nonneg k _ _ _)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).mp hext
    have hlog := Real.log_le_log he2pos hreal
    rw [Real.log_mul heG1.ne' (mul_pos hp1 h12p).ne', Real.log_mul hp1.ne' h12p.ne'] at hlog
    rw [← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]; dsimp only [cHi]; linarith

/-- **Generator independence of categorical entropy**:
`categoricalEntropy G₁ F t = categoricalEntropy G₂ F t`. -/
theorem categoricalEntropy_eq_of_isSplitGenerator [∀ n : ℤ, (shiftFunctor D n).Linear k]
    {G₁ G₂ : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hG₁ : IsSplitGenerator G₁)
    (hG₂ : IsSplitGenerator G₂) (hbound : HasExtComplexityLowerBound k G₁)
    (hF : IsNotVirtuallyZero F) (t : ℝ) :
    categoricalEntropy G₁ F t = categoricalEntropy G₂ F t := by
  have hbound₂ := hbound.of_isSplitGenerator k hG₁ hG₂
  have hstep : ∀ {A B : D}, IsSplitGenerator A → IsSplitGenerator B →
      HasExtComplexityLowerBound k A → HasExtComplexityLowerBound k B →
      categoricalEntropy A F t ≤ categoricalEntropy B F t := fun {A B} hA hB hbA hbB ↦ by
    have hA' := tendsto_log_extDistance_div_categoricalEntropy (k := k) hA hB hbA hF t
    have hB' := tendsto_log_extDistance_div_categoricalEntropy (k := k) hB hB hbB hF t
    have hBAn := (isSplitGenerator_iff_forall_complexity_lt_top B (-t)).mp hB A
    have hAnz : ¬ IsZero A := not_isZero_iter_of_isSplitGenerator hA hF 0
    obtain ⟨hpBA, _⟩ := complexity_toReal_pos_of_lowerBound k hB hbB hAnz (-t)
    have hB_up := hB'.add ((tendsto_const_nhds
      (x := Real.log (complexity B A (-t)).toReal)).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hB_up
    refine le_of_tendsto_of_tendsto hA' hB_up ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnzB := not_isZero_iter_of_isSplitGenerator hB hF n
    have heA := (extDistance_pos_of_lowerBound k hbA hnzB).2 t
    have heB := (extDistance_pos_of_lowerBound k hbB hnzB).2 t
    have hle := extDistance_le_complexity_neg_mul k (E₃ := (iter F n).obj B) hBAn
    rw [← ENNReal.ofReal_toReal hBAn.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg ENNReal.toReal_nonneg (extDistance_nonneg k _ _ _))).mp hle
    have hlog := (Real.log_le_log heA hreal).trans_eq (Real.log_mul hpBA.ne' heB.ne')
    rw [← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]; linarith
  exact le_antisymm (hstep hG₁ hG₂ hbound hbound₂) (hstep hG₂ hG₁ hbound₂ hbound)

/-- **Convexity of categorical entropy**: `t ↦ categoricalEntropy G F t` is convex on `Set.univ`. -/
theorem convexOn_categoricalEntropy [∀ n : ℤ, (shiftFunctor D n).Linear k]
    {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F) :
    ConvexOn ℝ Set.univ (categoricalEntropy G F) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hx := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF x
  have hy := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF y
  have hxy :=
    tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF (a * x + b * y)
  refine le_of_tendsto_of_tendsto hxy ((hx.const_mul a).add (hy.const_mul b)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne := (extDistance_pos_of_lowerBound k hbound
    (not_isZero_iter_of_isSplitGenerator hG hF n)).1
  have hcv := (convexOn_log_extDistance (k := k) hne).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hcv
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]
  exact hcv

/-- **Nonnegativity at `t = 0`**: $0 \le h_0(F)$. -/
theorem categoricalEntropy_zero_nonneg {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) : 0 ≤ categoricalEntropy G F 0 := by
  refine ge_of_tendsto (tendsto_categoricalEntropy (k := k) hG hbound hF 0) ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  have h1 := one_le_complexity_zero_param G (not_isZero_iter_of_isSplitGenerator hG hF n)
  have hlt := (isSplitGenerator_iff_forall_complexity_lt_top G 0).mp hG ((iter F n).obj G)
  exact div_nonneg (Real.log_nonneg (by simpa using ENNReal.toReal_mono hlt.ne h1))
    (Nat.cast_nonneg n)

/-- **Linear upper growth bound on categorical entropy**: there exist `A B : ℝ` such that
$h_t(F) \le A + B |t|$ for all $t \in \mathbb{R}$. -/
theorem exists_linear_upper_bound_categoricalEntropy {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) :
    ∃ A B : ℝ, ∀ t : ℝ, categoricalEntropy G F t ≤ A + B * |t| := by
  obtain ⟨T⟩ := hG (F.obj G)
  have hne : T.shifts ≠ [] := T.shifts_ne_nil_of_not_isZero fun h ↦
    not_isZero_iter_of_isSplitGenerator hG hF 1 (h.of_iso ((iterOneIso F).app G))
  let M : ℝ := (T.shifts.map fun n : ℤ ↦ |(n : ℝ)|).foldr max 0
  have hM_ge : ∀ n ∈ T.shifts, |(n : ℝ)| ≤ M := by
    have hfold : ∀ (l : List ℤ) (n : ℤ),
        n ∈ l → |(n : ℝ)| ≤ (l.map fun m : ℤ ↦ |(m : ℝ)|).foldr max 0 := fun l ↦ by
      induction l with
      | nil => intro _ h; cases h
      | cons a as ih =>
        intro n hn; rcases List.mem_cons.mp hn with rfl | hmem
        · exact le_max_left _ _
        · exact (ih n hmem).trans (le_max_right _ _)
    exact hfold T.shifts
  have hlen_pos : (0 : ℝ) < T.shifts.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  refine ⟨Real.log T.shifts.length, M, fun t ↦ ?_⟩
  have hF1lt := (isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG (F.obj G)
  have hF1pos : 0 < (complexity G (F.obj G) t).toReal := by
    have := (complexity_toReal_pos_of_lowerBound k hG hbound
      (not_isZero_iter_of_isSplitGenerator hG hF 1) t).1
    rwa [complexity_congr (Iso.refl G) ((iterOneIso F).app G) t] at this
  have hle_log1 : categoricalEntropy G F t ≤ Real.log (complexity G (F.obj G) t).toReal := by
    refine le_of_tendsto (tendsto_categoricalEntropy (k := k) hG hbound hF t) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hp, _⟩ := complexity_toReal_pos_of_lowerBound k hG hbound
      (not_isZero_iter_of_isSplitGenerator hG hF n) t
    have hpow : (complexity G ((iter F n).obj G) t).toReal ≤
        (complexity G (F.obj G) t).toReal ^ n := by
      rw [← ENNReal.toReal_pow]
      exact ENNReal.toReal_mono (ENNReal.pow_ne_top hF1lt.ne) (complexity_iter_pow_le hG t n)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact (Real.log_le_log hp hpow).trans_eq (by rw [Real.log_pow, mul_comm])
  have hw : ∀ l : List ℤ, (∀ n ∈ l, |(n : ℝ)| ≤ M) →
      (l.map fun n : ℤ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * t))).sum ≤
        (l.length : ℝ≥0∞) * ENNReal.ofReal (Real.exp (M * |t|)) := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro ha; rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm ((as.length : ℝ≥0∞) * _)]
      refine add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        (ih fun n hn ↦ ha n (List.mem_cons_of_mem a hn))
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (ha a List.mem_cons_self) (abs_nonneg t)))
  have hwt : (complexity G (F.obj G) t).toReal ≤ T.shifts.length * Real.exp (M * |t|) := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top) ((complexity_le_weight T t).trans (hw T.shifts hM_ge))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle
  exact hle_log1.trans ((Real.log_le_log hF1pos hwt).trans_eq
    (by rw [Real.log_mul hlen_pos.ne' (Real.exp_pos _).ne', Real.log_exp]))

end EntropyConvergence

/-! ### Concrete `[Nontrivial]` witness for `shiftFunctor _ m` on `D^b(FGModuleCat ℚ)` -/

section BoundedDerivedRatEntropyWitness

attribute [local instance] HasDerivedCategory.standard

/-- Categorical entropy of `shiftFunctor _ m` on `D^b(FGModuleCat ℚ)` is $h_t([m]) = m t$. -/
theorem categoricalEntropy_shiftFunctor_boundedDerivedRat (m : ℤ) (t : ℝ) :
    categoricalEntropy boundedDerivedRatLine
      (shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) m) t = (m : ℝ) * t :=
  (tendsto_const_nhds.congr' <| eventually_gt_atTop 0 |>.mono fun n hn ↦ by
    rw [complexity_congr (Iso.refl _)
        ((shiftFunctorIterIso (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) m n).app _) t,
      complexity_shift_right, complexity_boundedDerivedRatLine_self, mul_one,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    push_cast; rw [mul_assoc, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']).limUnder_eq

end BoundedDerivedRatEntropyWitness

end CategoryTheory.Triangulated
