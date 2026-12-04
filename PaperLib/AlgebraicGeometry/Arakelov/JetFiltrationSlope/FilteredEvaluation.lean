module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Multi-Order Jet Filtrations and Bost's Fundamental Filtered Evaluation Slope Inequality

This module develops abstract decreasing multi-order jet filtrations
(`Arakelov.JetFiltrationSlope.DecreasingJetFiltration`) on finite-dimensional vector spaces over a
division ring `K`, induced subspace restrictions and Grassmannian graded-rank bounds, filtrations
cut out by families of linear jet evaluation maps, telescoping Arakelov degree identities, Bost's
fundamental filtered evaluation slope inequalities, Bost's contrapositive vanishing-section and
semistable-kernel criteria, and concrete sharpness and non-vacuity witnesses over `ℚ²` and `ℚ³`.

## Main declarations

* `Arakelov.JetFiltrationSlope.DecreasingJetFiltration`, `gradedRank`, `IsExhausting`,
  `sum_gradedRank_eq_sub`, `IsExhausting.sum_gradedRank_eq_finrank`, `restrict`, `infGradedRank`,
  `infGradedRank_le_gradedRank`, `ofJetMaps`, `ofJetMaps_gradedRank_le_finrank`.
* `Arakelov.JetFiltrationSlope.deg_sub_deg_inf_step_eq_sum`,
  `forall_quotientArakelovSlope_le_iff_maximalArakelovSlope_le`, `deg_sub_deg_inf_le_sum_jet_bound`,
  `deg_le_sum_graded_jet_bound`, `slope_le_weighted_jet_bound`,
  `quotientArakelovSlope_step_top_le_jet_bound`,
  `maximalArakelovSlope_top_le_maximalDestabilizing_jet_bound`,
  `exists_graded_weights_maximalArakelovSlope_top_le`.
* `Arakelov.JetFiltrationSlope.jet_kernel_ne_bot_of_deg_gt`,
  `exists_nonzero_jet_section_of_deg_gt`, `jet_kernel_ne_bot_of_uniform_bound_lt_slope`,
  `le_step_of_isSlopeSemistable_of_uniform_bound_lt_slope`.
* `Arakelov.JetFiltrationSlope.nonexhausting_counterexample_rat_fin_two`,
  `exhausting_sharp_equality_rat_fin_two`, `strict_infGradedRank_lt_rat_fin_three`,
  `vanishing_section_and_exhausting_rat_fin_three`.

## References

* Jean-Benoît Bost (2001), *Algebraic leaves of algebraic foliations over number fields*,
  Publications Mathématiques de l'IHÉS **93**, 161–221, §4.1.3.
* Jean-Benoît Bost (1996), *Intrinsic heights of stable varieties and abelian varieties*,
  Duke Mathematical Journal **82**, 21–70.
* Huayi Chen (2010), *Maximal slope of tensor product of Hermitian vector bundles*,
  Journal of Algebraic Geometry **19**, 575–603.
* Enrico Bombieri and Walter Gubler (2006), *Heights in Diophantine Geometry*,
  Cambridge University Press.
-/

@[expose] public section

namespace Arakelov.JetFiltrationSlope

/-! ### 1. Decreasing Multi-Order Jet Filtrations and Graded Ranks -/

/-- A *decreasing jet filtration* of horizon `T` on a `K`-module `V` is an antitone chain of
submodules `step : ℕ → Submodule K V` starting at the full ambient space `step 0 = ⊤`. -/
structure DecreasingJetFiltration (K V : Type*) [DivisionRing K] [AddCommGroup V]
    [Module K V] (T : ℕ) where
  /-- The `i`-th vanishing submodule `E_i` in the decreasing filtration. -/
  step : ℕ → Submodule K V
  /-- Zero-order vanishing imposes no condition (`E_0 = ⊤`). -/
  step_zero : step 0 = ⊤
  /-- Higher jet order imposes stronger vanishing (`i ≤ j → E_j ≤ E_i`). -/
  antitone : Antitone step

namespace DecreasingJetFiltration

/-- The trivial decreasing jet filtration with `step 0 = ⊤` and `step (n + 1) = ⊥`. -/
def trivial (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] (T : ℕ) :
    DecreasingJetFiltration K V T where
  step | 0 => ⊤ | _ + 1 => ⊥
  step_zero := rfl
  antitone
    | 0, _, _ => le_top
    | _ + 1, 0, hij => by omega
    | _ + 1, _ + 1, _ => le_rfl

@[simp]
theorem trivial_step_succ (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    (T n : ℕ) : (trivial K V T).step (n + 1) = ⊥ := rfl

/-- Canonical `Inhabited` instance via the trivial decreasing jet filtration. -/
instance instInhabited (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] (T : ℕ) :
    Inhabited (DecreasingJetFiltration K V T) := ⟨trivial K V T⟩

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {T : ℕ}

/-- Two decreasing jet filtrations of the same horizon coincide iff all steps coincide. -/
@[ext]
theorem ext {F₁ F₂ : DecreasingJetFiltration K V T} (h : ∀ i : ℕ, F₁.step i = F₂.step i) :
    F₁ = F₂ := by
  cases F₁
  cases F₂
  congr
  exact funext h

@[simp]
theorem step_zero_eq_top (F : DecreasingJetFiltration K V T) : F.step 0 = ⊤ := F.step_zero

/-- Consecutive steps of a decreasing jet filtration satisfy `F.step (i + 1) ≤ F.step i`. -/
theorem step_succ_le (F : DecreasingJetFiltration K V T) (i : ℕ) :
    F.step (i + 1) ≤ F.step i := F.antitone (Nat.le_succ i)

/-- The `0`-th step of any decreasing jet filtration has dimension `finrank K V`. -/
@[simp]
theorem finrank_step_zero (F : DecreasingJetFiltration K V T) :
    Module.finrank K (F.step 0) = Module.finrank K V := by rw [F.step_zero, finrank_top]

/-- Re-indexing a decreasing jet filtration to a new evaluation horizon `T'`. -/
def rehorizon (F : DecreasingJetFiltration K V T) (T' : ℕ) : DecreasingJetFiltration K V T' :=
  ⟨F.step, F.step_zero, F.antitone⟩

@[simp]
theorem rehorizon_step (F : DecreasingJetFiltration K V T) (T' i : ℕ) :
    (F.rehorizon T').step i = F.step i := rfl

/-- One-step decreasing jet filtration `⊤ ≥ E ≥ E ≥ ⋯` of horizon `1` associated to `E`. -/
def oneStep (E : Submodule K V) : DecreasingJetFiltration K V 1 where
  step | 0 => ⊤ | _ + 1 => E
  step_zero := rfl
  antitone
    | 0, _, _ => le_top
    | _ + 1, 0, hij => by omega
    | _ + 1, _ + 1, _ => le_rfl

@[simp]
theorem oneStep_step_succ (E : Submodule K V) (n : ℕ) : (oneStep E).step (n + 1) = E := rfl

/-- Two-step exhausting decreasing jet filtration `⊤ ≥ E ≥ ⊥` of horizon `2` associated to `E`. -/
def twoStep (E : Submodule K V) : DecreasingJetFiltration K V 2 where
  step | 0 => ⊤ | 1 => E | _ + 2 => ⊥
  step_zero := rfl
  antitone
    | 0, _, _ => le_top
    | _ + 1, 0, hij => by omega
    | 1, 1, _ => le_rfl
    | 1, _ + 2, _ => bot_le
    | _ + 2, 1, hij => by omega
    | _ + 2, _ + 2, _ => le_rfl

@[simp]
theorem twoStep_step_one (E : Submodule K V) : (twoStep E).step 1 = E := rfl

@[simp]
theorem twoStep_step_add_two (E : Submodule K V) (n : ℕ) : (twoStep E).step (n + 2) = ⊥ := rfl

/-- The *`i`-th graded rank* `finrank K (F.step i) - finrank K (F.step (i + 1))` of `F`. -/
noncomputable def gradedRank (F : DecreasingJetFiltration K V T) (i : ℕ) : ℕ :=
  Module.finrank K (F.step i) - Module.finrank K (F.step (i + 1))

/-- Definitional unfolding of `DecreasingJetFiltration.gradedRank`. -/
theorem gradedRank_def (F : DecreasingJetFiltration K V T) (i : ℕ) :
    F.gradedRank i = Module.finrank K (F.step i) - Module.finrank K (F.step (i + 1)) := rfl

@[simp]
theorem rehorizon_gradedRank (F : DecreasingJetFiltration K V T) (T' i : ℕ) :
    (F.rehorizon T').gradedRank i = F.gradedRank i := rfl

/-- A decreasing jet filtration of horizon `T` is *exhausting* if `F.step T = ⊥`. -/
def IsExhausting (F : DecreasingJetFiltration K V T) : Prop := F.step T = ⊥

@[simp]
theorem isExhausting_iff (F : DecreasingJetFiltration K V T) :
    F.IsExhausting ↔ F.step T = ⊥ := Iff.rfl

/-- If `F` is exhausting at horizon `T`, every step of index `i ≥ T` vanishes. -/
theorem IsExhausting.step_eq_bot_of_ge {F : DecreasingJetFiltration K V T}
    (hF : F.IsExhausting) {i : ℕ} (hi : T ≤ i) : F.step i = ⊥ :=
  eq_bot_iff.mpr ((F.antitone hi).trans hF.le)

/-- If `F` is exhausting at horizon `T`, all graded ranks of index `i ≥ T` vanish. -/
theorem IsExhausting.gradedRank_eq_zero_of_ge {F : DecreasingJetFiltration K V T}
    (hF : F.IsExhausting) {i : ℕ} (hi : T ≤ i) : F.gradedRank i = 0 := by
  rw [gradedRank_def, hF.step_eq_bot_of_ge hi, hF.step_eq_bot_of_ge (hi.trans (Nat.le_succ i)),
    Nat.sub_self]

/-- Every two-step filtration `twoStep E` is exhausting at horizon `2`. -/
theorem isExhausting_twoStep (E : Submodule K V) : (twoStep E).IsExhausting := rfl

section FiniteDimensional

variable [FiniteDimensional K V]

private lemma finrank_map_mkQ_add_finrank_aux {E W : Submodule K V} (hEW : E ≤ W) :
    Module.finrank K (W.map E.mkQ) + Module.finrank K E = Module.finrank K W := by
  let f : W →ₗ[K] V ⧸ E := E.mkQ.comp W.subtype
  have hker_map : (LinearMap.ker f).map W.subtype = E := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hyE, hyx⟩ ↦ hyx ▸ hyE, fun hxE ↦ ⟨⟨x, hEW hxE⟩, hxE, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rwa [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), hker_map] at hrn

/-- Consecutive step dimensions satisfy `finrank K (F.step (i + 1)) ≤ finrank K (F.step i)`. -/
theorem finrank_step_succ_le (F : DecreasingJetFiltration K V T) (i : ℕ) :
    Module.finrank K (F.step (i + 1)) ≤ Module.finrank K (F.step i) :=
  Submodule.finrank_mono (F.step_succ_le i)

/-- Every step dimension is bounded above by `finrank K V`. -/
theorem finrank_step_le_finrank (F : DecreasingJetFiltration K V T) (i : ℕ) :
    Module.finrank K (F.step i) ≤ Module.finrank K V := by
  rw [← F.finrank_step_zero]
  exact Submodule.finrank_mono (F.antitone (Nat.zero_le i))

/-- Additive decomposition `F.gradedRank i + finrank (F.step (i + 1)) = finrank (F.step i)`. -/
theorem gradedRank_add_finrank_step_succ (F : DecreasingJetFiltration K V T) (i : ℕ) :
    F.gradedRank i + Module.finrank K (F.step (i + 1)) = Module.finrank K (F.step i) :=
  Nat.sub_add_cancel (F.finrank_step_succ_le i)

/-- Identification of `F.gradedRank i` with the dimension of `(F.step i).map (F.step (i + 1)).mkQ`
inside `V ⧸ F.step (i + 1)`. -/
theorem gradedRank_eq_finrank_map_mkQ (F : DecreasingJetFiltration K V T) (i : ℕ) :
    F.gradedRank i = Module.finrank K ((F.step i).map (F.step (i + 1)).mkQ) := by
  have hadd := finrank_map_mkQ_add_finrank_aux (F.step_succ_le i)
  have hgr := F.gradedRank_add_finrank_step_succ i
  omega

/-- The `i`-th graded rank vanishes iff `F.step (i + 1) = F.step i`. -/
theorem gradedRank_eq_zero_iff (F : DecreasingJetFiltration K V T) (i : ℕ) :
    F.gradedRank i = 0 ↔ F.step (i + 1) = F.step i := by
  rw [gradedRank_def, Nat.sub_eq_zero_iff_le]
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  exact eq_of_le_of_not_lt (F.step_succ_le i) fun hlt ↦
    (Submodule.finrank_lt_finrank_of_lt hlt).not_ge hle

/-- The `i`-th graded rank is strictly positive iff `F.step (i + 1) < F.step i`. -/
theorem gradedRank_pos_iff (F : DecreasingJetFiltration K V T) (i : ℕ) :
    0 < F.gradedRank i ↔ F.step (i + 1) < F.step i := by
  rw [Nat.pos_iff_ne_zero, ne_eq, gradedRank_eq_zero_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (F.step_succ_le i) hne, fun hlt ↦ hlt.ne⟩

/-- Telescoping sum of graded ranks up to any cutoff `n : ℕ`. -/
theorem sum_gradedRank_range (F : DecreasingJetFiltration K V T) (n : ℕ) :
    ∑ i ∈ Finset.range n, F.gradedRank i =
      Module.finrank K V - Module.finrank K (F.step n) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, F.finrank_step_zero, Nat.sub_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, gradedRank_def]
    have h₁ := F.finrank_step_succ_le m
    have h₂ := F.finrank_step_le_finrank m
    omega

/-- **Telescoping dimension identity**: the sum of the graded ranks up to `T` equals
`finrank K V - finrank K (F.step T)`. -/
theorem sum_gradedRank_eq_sub (F : DecreasingJetFiltration K V T) :
    ∑ i ∈ Finset.range T, F.gradedRank i =
      Module.finrank K V - Module.finrank K (F.step T) := F.sum_gradedRank_range T

/-- **Exhausting telescoping dimension identity**: when `F` is exhausting (`F.step T = ⊥`), the
graded ranks up to `T` sum to `finrank K V`. -/
theorem IsExhausting.sum_gradedRank_eq_finrank {F : DecreasingJetFiltration K V T}
    (hF : F.IsExhausting) :
    ∑ i ∈ Finset.range T, F.gradedRank i = Module.finrank K V := by
  rw [F.sum_gradedRank_eq_sub, hF, finrank_bot, Nat.sub_zero]

end FiniteDimensional

/-! ### 2. Induced Subspace Restrictions and Modular Grassmannian Graded-Rank Bounds -/

/-- The *induced subspace restriction* of `F` to `W : Submodule K V`, defined on `W` by
`(F.step i).comap W.subtype`. -/
def restrict (F : DecreasingJetFiltration K V T) (W : Submodule K V) :
    DecreasingJetFiltration K W T where
  step i := (F.step i).comap W.subtype
  step_zero := by rw [F.step_zero, Submodule.comap_top]
  antitone _ _ hij := Submodule.comap_mono (F.antitone hij)

@[simp]
theorem restrict_step (F : DecreasingJetFiltration K V T) (W : Submodule K V) (i : ℕ) :
    (F.restrict W).step i = (F.step i).comap W.subtype := rfl

/-- Membership in `(F.restrict W).step i` reduces to ambient membership in `F.step i`. -/
theorem mem_restrict_step_iff (F : DecreasingJetFiltration K V T) (W : Submodule K V)
    (i : ℕ) (x : W) : x ∈ (F.restrict W).step i ↔ (x : V) ∈ F.step i := Iff.rfl

/-- Pushing forward the `i`-th step of `F.restrict W` into `V` recovers `W ⊓ F.step i`. -/
theorem map_subtype_restrict_step (F : DecreasingJetFiltration K V T) (W : Submodule K V)
    (i : ℕ) : ((F.restrict W).step i).map W.subtype = W ⊓ F.step i := by
  ext v
  simp only [restrict_step, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_inf]
  exact ⟨fun ⟨y, hyF, hyv⟩ ↦ ⟨hyv ▸ y.2, hyv ▸ hyF⟩, fun ⟨hvW, hvF⟩ ↦ ⟨⟨v, hvW⟩, hvF, rfl⟩⟩

/-- Dimension equality between `(F.restrict W).step i` in `W` and `W ⊓ F.step i` in `V`. -/
theorem finrank_restrict_step (F : DecreasingJetFiltration K V T) (W : Submodule K V) (i : ℕ) :
    Module.finrank K ((F.restrict W).step i) =
      Module.finrank K (W ⊓ F.step i : Submodule K V) := by
  rw [← F.map_subtype_restrict_step W i, Submodule.finrank_map_subtype_eq]

/-- The *intersected `i`-th graded rank* `finrank (W ⊓ F.step i) - finrank (W ⊓ F.step (i + 1))`. -/
noncomputable def infGradedRank (F : DecreasingJetFiltration K V T) (W : Submodule K V)
    (i : ℕ) : ℕ :=
  Module.finrank K (W ⊓ F.step i : Submodule K V) -
    Module.finrank K (W ⊓ F.step (i + 1) : Submodule K V)

/-- Definitional unfolding of `DecreasingJetFiltration.infGradedRank`. -/
theorem infGradedRank_def (F : DecreasingJetFiltration K V T) (W : Submodule K V) (i : ℕ) :
    F.infGradedRank W i = Module.finrank K (W ⊓ F.step i : Submodule K V) -
      Module.finrank K (W ⊓ F.step (i + 1) : Submodule K V) := rfl

/-- The graded rank of `F.restrict W` equals `F.infGradedRank W i`. -/
@[simp]
theorem restrict_gradedRank (F : DecreasingJetFiltration K V T) (W : Submodule K V) (i : ℕ) :
    (F.restrict W).gradedRank i = F.infGradedRank W i := by
  rw [gradedRank_def, infGradedRank_def, F.finrank_restrict_step, F.finrank_restrict_step]

@[simp]
theorem infGradedRank_top (F : DecreasingJetFiltration K V T) (i : ℕ) :
    F.infGradedRank ⊤ i = F.gradedRank i := by
  rw [infGradedRank_def, top_inf_eq, top_inf_eq, gradedRank_def]

@[simp]
theorem infGradedRank_bot (F : DecreasingJetFiltration K V T) (i : ℕ) :
    F.infGradedRank ⊥ i = 0 := by rw [infGradedRank_def, bot_inf_eq, bot_inf_eq, Nat.sub_self]

/-- Characterization of exhaustion of `F.restrict W` via `W ⊓ F.step T = ⊥`. -/
theorem restrict_isExhausting_iff (F : DecreasingJetFiltration K V T) (W : Submodule K V) :
    (F.restrict W).IsExhausting ↔ W ⊓ F.step T = ⊥ := by
  rw [isExhausting_iff, ← F.map_subtype_restrict_step W T]
  refine ⟨fun h ↦ by rw [h, Submodule.map_bot], fun h ↦ ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hx0 : (x : V) ∈ (⊥ : Submodule K V) := h ▸ Submodule.mem_map_of_mem hx
  rw [Submodule.mem_bot] at hx0 ⊢
  exact Subtype.ext hx0

section RestrictFiniteDimensional

variable [FiniteDimensional K V]

/-- Real-cast difference formula for `F.infGradedRank W i`. -/
theorem infGradedRank_cast_eq_sub (F : DecreasingJetFiltration K V T) (W : Submodule K V)
    (i : ℕ) :
    (F.infGradedRank W i : ℝ) =
      (Module.finrank K (W ⊓ F.step i : Submodule K V) : ℝ) -
        (Module.finrank K (W ⊓ F.step (i + 1) : Submodule K V) : ℝ) := by
  rw [infGradedRank_def,
    Nat.cast_sub (Submodule.finrank_mono (inf_le_inf_left W (F.step_succ_le i)))]

/-- **Modular Grassmannian dimension identity** along a decreasing jet filtration:
`finrank ((W ⊓ E_i) ⊔ E_{i+1}) + finrank (W ⊓ E_{i+1}) = finrank (W ⊓ E_i) + finrank E_{i+1}`. -/
theorem finrank_sup_step_succ_add_inf_eq (F : DecreasingJetFiltration K V T)
    (W : Submodule K V) (i : ℕ) :
    Module.finrank K ((W ⊓ F.step i) ⊔ F.step (i + 1) : Submodule K V) +
        Module.finrank K (W ⊓ F.step (i + 1) : Submodule K V) =
      Module.finrank K (W ⊓ F.step i : Submodule K V) + Module.finrank K (F.step (i + 1)) := by
  have hinf : (W ⊓ F.step i) ⊓ F.step (i + 1) = W ⊓ F.step (i + 1) := by
    rw [inf_assoc, inf_eq_right.mpr (F.step_succ_le i)]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ F.step i) (F.step (i + 1))
  rwa [hinf] at hgrass

/-- Representation of `F.infGradedRank W i` via `(W ⊓ F.step i) ⊔ F.step (i + 1)`. -/
theorem infGradedRank_eq_finrank_sup_sub (F : DecreasingJetFiltration K V T)
    (W : Submodule K V) (i : ℕ) :
    F.infGradedRank W i =
      Module.finrank K ((W ⊓ F.step i) ⊔ F.step (i + 1) : Submodule K V) -
        Module.finrank K (F.step (i + 1)) := by
  have hgrass := F.finrank_sup_step_succ_add_inf_eq W i
  have hle := Submodule.finrank_mono (inf_le_inf_left W (F.step_succ_le i))
  rw [infGradedRank_def]
  omega

/-- **Grassmannian graded-rank inequality**: `F.infGradedRank W i ≤ F.gradedRank i`. -/
theorem infGradedRank_le_gradedRank (F : DecreasingJetFiltration K V T) (W : Submodule K V)
    (i : ℕ) : F.infGradedRank W i ≤ F.gradedRank i := by
  rw [F.infGradedRank_eq_finrank_sup_sub W i, gradedRank_def]
  exact Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le inf_le_right (F.step_succ_le i))) _

/-- Equivalent Grassmannian graded-rank bound stated directly for `(F.restrict W).gradedRank i`. -/
theorem restrict_gradedRank_le_gradedRank (F : DecreasingJetFiltration K V T)
    (W : Submodule K V) (i : ℕ) :
    (F.restrict W).gradedRank i ≤ F.gradedRank i := by
  rw [F.restrict_gradedRank W i]
  exact F.infGradedRank_le_gradedRank W i

/-- Telescoping sum of intersected graded ranks up to the horizon `T`. -/
theorem sum_infGradedRank_eq_sub (F : DecreasingJetFiltration K V T) (W : Submodule K V) :
    ∑ i ∈ Finset.range T, F.infGradedRank W i =
      Module.finrank K W - Module.finrank K (W ⊓ F.step T : Submodule K V) := by
  have hr := (F.restrict W).sum_gradedRank_range T
  simp_rw [F.restrict_gradedRank W] at hr
  rwa [F.finrank_restrict_step W T] at hr

/-- When `W ⊓ F.step T = ⊥`, the intersected graded ranks of `W` up to `T` sum to `finrank K W`. -/
theorem sum_infGradedRank_eq_finrank_of_inf_eq_bot (F : DecreasingJetFiltration K V T)
    {W : Submodule K V} (hWT : W ⊓ F.step T = ⊥) :
    ∑ i ∈ Finset.range T, F.infGradedRank W i = Module.finrank K W := by
  rw [F.sum_infGradedRank_eq_sub W, hWT, finrank_bot, Nat.sub_zero]

/-- When `F` is exhausting, the intersected graded ranks of every submodule `W` sum to
`finrank K W`. -/
theorem IsExhausting.sum_infGradedRank_eq_finrank {F : DecreasingJetFiltration K V T}
    (hF : F.IsExhausting) (W : Submodule K V) :
    ∑ i ∈ Finset.range T, F.infGradedRank W i = Module.finrank K W :=
  F.sum_infGradedRank_eq_finrank_of_inf_eq_bot (by rw [hF, inf_bot_eq])

end RestrictFiniteDimensional

/-! ### 3. Filtrations Cut Out by Multi-Order Linear Jet Evaluation Maps -/

/-- Decreasing jet filtration of horizon `T` cut out by linear jet evaluation maps
`ev : ∀ j : ℕ, V →ₗ[K] J j`, with `step i = ⨅ j ∈ Finset.range i, ker (ev j)`. -/
def ofJetMaps {J : ℕ → Type*} [∀ j, AddCommGroup (J j)] [∀ j, Module K (J j)]
    (ev : ∀ j : ℕ, V →ₗ[K] J j) (T : ℕ) : DecreasingJetFiltration K V T where
  step i := ⨅ j ∈ Finset.range i, LinearMap.ker (ev j)
  step_zero := by simp
  antitone _ _ hij := biInf_mono (Finset.range_mono hij)

@[simp]
theorem mem_ofJetMaps_step_iff {J : ℕ → Type*} [∀ j, AddCommGroup (J j)]
    [∀ j, Module K (J j)] (ev : ∀ j : ℕ, V →ₗ[K] J j) (T i : ℕ) (v : V) :
    v ∈ (ofJetMaps ev T).step i ↔ ∀ j < i, ev j v = 0 := by
  simp [ofJetMaps]

/-- Recursive kernel step formula `(ofJetMaps ev T).step (i + 1) = step i ⊓ ker (ev i)`. -/
theorem ofJetMaps_step_succ {J : ℕ → Type*} [∀ j, AddCommGroup (J j)] [∀ j, Module K (J j)]
    (ev : ∀ j : ℕ, V →ₗ[K] J j) (T i : ℕ) :
    (ofJetMaps ev T).step (i + 1) = (ofJetMaps ev T).step i ⊓ LinearMap.ker (ev i) := by
  ext v
  simp only [mem_ofJetMaps_step_iff, Submodule.mem_inf, LinearMap.mem_ker, Nat.lt_succ_iff]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j hj.le, h i le_rfl⟩, fun ⟨hlt, hi⟩ j hj ↦ ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hlt'
  · exact hi
  · exact hlt j hlt'

/-- Exhaustion criterion for `ofJetMaps ev T`. -/
theorem ofJetMaps_isExhausting_iff {J : ℕ → Type*} [∀ j, AddCommGroup (J j)]
    [∀ j, Module K (J j)] (ev : ∀ j : ℕ, V →ₗ[K] J j) (T : ℕ) :
    (ofJetMaps ev T).IsExhausting ↔ (∀ v : V, (∀ j < T, ev j v = 0) → v = 0) := by
  rw [isExhausting_iff, eq_bot_iff]
  refine ⟨fun h v hv ↦ (Submodule.mem_bot K).mp (h ((mem_ofJetMaps_step_iff ev T T v).mpr hv)),
    fun h v hv ↦ ?_⟩
  rw [Submodule.mem_bot]
  exact h v ((mem_ofJetMaps_step_iff ev T T v).mp hv)

/-- **Rank-nullity bound for linear jet evaluation filtrations**: the `i`-th graded rank of
`ofJetMaps ev T` is at most `finrank K (J i)`. -/
theorem ofJetMaps_gradedRank_le_finrank [FiniteDimensional K V] {J : ℕ → Type*}
    [∀ j, AddCommGroup (J j)] [∀ j, Module K (J j)] (ev : ∀ j : ℕ, V →ₗ[K] J j) (T i : ℕ)
    [FiniteDimensional K (J i)] :
    (ofJetMaps ev T).gradedRank i ≤ Module.finrank K (J i) := by
  let φ : (ofJetMaps ev T).step i →ₗ[K] J i := (ev i).comp ((ofJetMaps ev T).step i).subtype
  have hker : (LinearMap.ker φ).map ((ofJetMaps ev T).step i).subtype =
      (ofJetMaps ev T).step (i + 1) := by
    rw [ofJetMaps_step_succ]
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, φ, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨y, hy, hyv⟩ ↦ ⟨hyv ▸ y.2, hyv ▸ hy⟩, fun ⟨hvE, hvK⟩ ↦ ⟨⟨v, hvE⟩, hvK, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [← Submodule.finrank_map_subtype_eq ((ofJetMaps ev T).step i) (LinearMap.ker φ), hker] at hrn
  have hrange : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K (J i) :=
    Submodule.finrank_le (LinearMap.range φ)
  rw [gradedRank_def]
  omega

end DivisionRing

end DecreasingJetFiltration

/-! ### 4. Telescoping Arakelov Degree and Bost's Fundamental Filtered Slope Inequality -/

section FilteredSlopeInequality

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {T : ℕ}

private lemma sum_range_sub_antitone (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (g i - g (i + 1)) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma map_mkQ_ne_bot_iff_lt_fe {E W : Submodule K V} (hEW : E ≤ W) :
    W.map E.mkQ ≠ ⊥ ↔ E < W := by
  rw [ne_eq, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
  exact ⟨fun h ↦ lt_of_le_of_ne hEW fun hEq ↦ h hEq.symm.le, fun hlt hle ↦ hlt.not_ge hle⟩

/-- Exact telescoping identity for any functional `d : Submodule K V → ℝ` along `W ⊓ F.step i`. -/
theorem deg_inf_step_zero_sub_deg_inf_step (d : Submodule K V → ℝ)
    (F : DecreasingJetFiltration K V T) (W : Submodule K V) :
    d (W ⊓ F.step 0) - d (W ⊓ F.step T) =
      ∑ i ∈ Finset.range T, (d (W ⊓ F.step i) - d (W ⊓ F.step (i + 1))) :=
  (sum_range_sub_antitone (fun i ↦ d (W ⊓ F.step i)) T).symm

/-- **Telescoping Arakelov degree identity** for a submodule `W` along `F`. -/
theorem deg_sub_deg_inf_step_eq_sum (d : Submodule K V → ℝ) (F : DecreasingJetFiltration K V T)
    (W : Submodule K V) :
    d W - d (W ⊓ F.step T) = ∑ i ∈ Finset.range T, (d (W ⊓ F.step i) - d (W ⊓ F.step (i + 1))) := by
  have h := deg_inf_step_zero_sub_deg_inf_step d F W
  rwa [F.step_zero, inf_top_eq] at h

/-- Ambient telescoping degree identity `d ⊤ - d (F.step T) = ∑ i < T, (d E_i - d E_{i+1})`. -/
theorem deg_top_sub_deg_step_eq_sum (d : Submodule K V → ℝ) (F : DecreasingJetFiltration K V T) :
    d ⊤ - d (F.step T) = ∑ i ∈ Finset.range T, (d (F.step i) - d (F.step (i + 1))) :=
  F.step_zero ▸ (sum_range_sub_antitone (fun i ↦ d (F.step i)) T).symm

/-- When `W ⊓ F.step T = ⊥`, `d W` equals the telescoping sum of step degree increments. -/
theorem deg_eq_sum_deg_inf_step_sub {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) {W : Submodule K V} (hWT : W ⊓ F.step T = ⊥) :
    d W = ∑ i ∈ Finset.range T, (d (W ⊓ F.step i) - d (W ⊓ F.step (i + 1))) := by
  have h := deg_sub_deg_inf_step_eq_sum d F W
  rwa [hWT, Submodule.IsArakelovDegree.map_bot (d := d), sub_zero] at h

/-- When `F` is exhausting, `d ⊤` equals the telescoping sum of ambient step degree differences. -/
theorem DecreasingJetFiltration.IsExhausting.deg_top_eq_sum {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting) :
    d ⊤ = ∑ i ∈ Finset.range T, (d (F.step i) - d (F.step (i + 1))) := by
  have h := deg_top_sub_deg_step_eq_sum d F
  rwa [hF, Submodule.IsArakelovDegree.map_bot (d := d), sub_zero] at h

section FiniteDimensional

variable [FiniteDimensional K V]

private lemma finrank_pos_of_ne_bot_fe {U : Submodule K V} (hU : U ≠ ⊥) :
    0 < (Module.finrank K U : ℝ) := by exact_mod_cast Submodule.one_le_finrank_iff.mpr hU

private lemma finrank_sub_pos_of_lt_fe {U W : Submodule K V} (hUW : U < W) :
    0 < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) :=
  sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hUW)

private lemma finrank_mul_arakelovSlope_eq_fe (d : Submodule K V → ℝ) {U : Submodule K V}
    (hU : U ≠ ⊥) : (Module.finrank K U : ℝ) * Submodule.arakelovSlope d U = d U :=
  Submodule.arakelovSlope_def d U ▸ mul_div_cancel₀ (d U) (finrank_pos_of_ne_bot_fe hU).ne'

private lemma finrank_sub_mul_quotientArakelovSlope_eq_fe (d : Submodule K V → ℝ)
    {U W : Submodule K V} (hUW : U < W) :
    ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) *
      Submodule.quotientArakelovSlope d U W = d W - d U :=
  Submodule.quotientArakelovSlope_def d U W ▸
    mul_div_cancel₀ (d W - d U) (finrank_sub_pos_of_lt_fe hUW).ne'

/-- **Quotient maximal-slope bridge**: for `F.step (i + 1) < F.step i`, bounding
`Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ β` on `F.step (i + 1) < U ≤ F.step i` is
equivalent to bounding `maximalArakelovSlope` of `(F.step i).map (F.step (i + 1)).mkQ` under
`Submodule.quotientArakelovDegree d (F.step (i + 1))` by `β`. -/
theorem forall_quotientArakelovSlope_le_iff_maximalArakelovSlope_le
    {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) {i : ℕ} (hlt : F.step (i + 1) < F.step i) (β : ℝ) :
    (∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
        Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ β) ↔
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d (F.step (i + 1)))
        ((F.step i).map (F.step (i + 1)).mkQ) ≤ β := by
  set E := F.step (i + 1)
  set G := (F.step i).map E.mkQ
  have hG_ne : G ≠ ⊥ := (map_mkQ_ne_bot_iff_lt_fe hlt.le).mpr hlt
  refine ⟨fun h ↦ ?_, fun h U hEU hU_le ↦ ?_⟩
  · rw [Submodule.maximalArakelovSlope_def]
    refine csSup_le ⟨_, ⟨G, ⟨hG_ne, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨Q, ⟨hQ_ne, hQG⟩, rfl⟩
    set U := Q.comap E.mkQ
    have hQ_eq : U.map E.mkQ = Q :=
      Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
    have hEU : E < U :=
      (map_mkQ_ne_bot_iff_lt_fe (Submodule.le_comap_mkQ E Q)).mp (hQ_eq.symm ▸ hQ_ne)
    have hU_le : U ≤ F.step i := by
      simpa only [U, G, Submodule.comap_map_mkQ, sup_eq_right.mpr hlt.le] using
        Submodule.comap_mono (f := E.mkQ) hQG
    rw [← hQ_eq, Submodule.arakelovSlope_quotientArakelovDegree_map d hEU]
    exact h U hEU hU_le
  · have hQ_ne : U.map E.mkQ ≠ ⊥ := (map_mkQ_ne_bot_iff_lt_fe hEU.le).mpr hEU
    have hle_max := Submodule.arakelovSlope_le_maximalArakelovSlope
      (d := Submodule.quotientArakelovDegree d E) hQ_ne (Submodule.map_mono hU_le)
    rw [Submodule.arakelovSlope_quotientArakelovDegree_map d hEU] at hle_max
    exact hle_max.trans h

/-- **Single-step supermodular jet increment bound**: if every intermediate submodule
`F.step (i + 1) < U ≤ F.step i` has relative quotient slope at most `β`, supermodularity bounds
`d (W ⊓ F.step i) - d (W ⊓ F.step (i + 1))` by `(F.infGradedRank W i : ℝ) * β`. -/
theorem deg_inf_step_sub_le_of_quotientSlope_le {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (W : Submodule K V)
    (i : ℕ) (β : ℝ) (hstep : ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ β) :
    d (W ⊓ F.step i) - d (W ⊓ F.step (i + 1)) ≤ (F.infGradedRank W i : ℝ) * β := by
  set E₀ := F.step (i + 1)
  set E₁ := F.step i
  have hle : E₀ ≤ E₁ := F.step_succ_le i
  have hinf_eq : (W ⊓ E₁) ⊓ E₀ = W ⊓ E₀ := by rw [inf_assoc, inf_eq_right.mpr hle]
  set S : Submodule K V := (W ⊓ E₁) ⊔ E₀
  have hsm : d (W ⊓ E₁) + d E₀ ≤ d (W ⊓ E₀) + d S := by
    simpa only [hinf_eq, S] using Submodule.IsArakelovDegree.supermodular (d := d) (W ⊓ E₁) E₀
  have hrk : (Module.finrank K S : ℝ) - (Module.finrank K E₀ : ℝ) = (F.infGradedRank W i : ℝ) := by
    rw [F.infGradedRank_eq_finrank_sup_sub W i]
    exact (Nat.cast_sub (Submodule.finrank_mono le_sup_right)).symm
  rcases eq_or_lt_of_le (le_sup_right : E₀ ≤ S) with hEq | hlt
  · have hS : S = E₀ := hEq.symm
    have hgr_zero : (F.infGradedRank W i : ℝ) = 0 := by rw [← hrk, hS, sub_self]
    rw [hS] at hsm
    rw [hgr_zero, zero_mul]
    linarith
  · have hmul := mul_le_mul_of_nonneg_left (hstep S hlt (sup_le inf_le_right hle))
      (finrank_sub_pos_of_lt_fe hlt).le
    rw [finrank_sub_mul_quotientArakelovSlope_eq_fe d hlt, hrk] at hmul
    linarith

/-- **Bost's General Non-Exhausting Filtered Degree Bound** for an arbitrary submodule `W ≤ V`. -/
theorem deg_sub_deg_inf_le_sum_jet_bound {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) (W : Submodule K V) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    d W - d (W ⊓ F.step T) ≤ ∑ i ∈ Finset.range T,
      ((Module.finrank K (W ⊓ F.step i : Submodule K V) : ℝ) -
        (Module.finrank K (W ⊓ F.step (i + 1) : Submodule K V) : ℝ)) * (μ_max i + h i) := by
  rw [deg_sub_deg_inf_step_eq_sum d F W]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← F.infGradedRank_cast_eq_sub W i]
  exact deg_inf_step_sub_le_of_quotientSlope_le F W i _ (hjet i (Finset.mem_range.mp hi))

/-- General non-exhausting filtered degree bound written directly via `F.infGradedRank W i`. -/
theorem deg_sub_deg_inf_le_sum_infGradedRank {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) (W : Submodule K V) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    d W - d (W ⊓ F.step T) ≤
      ∑ i ∈ Finset.range T, (F.infGradedRank W i : ℝ) * (μ_max i + h i) :=
  (deg_sub_deg_inf_le_sum_jet_bound F W μ_max h hjet).trans_eq <|
    Finset.sum_congr rfl fun i _ ↦ by rw [F.infGradedRank_cast_eq_sub W i]

/-- Subspace filtered degree bound when `W ⊓ F.step T = ⊥`. -/
theorem deg_le_sum_infGradedRank_of_inf_eq_bot {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) {W : Submodule K V}
    (hWT : W ⊓ F.step T = ⊥) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    d W ≤ ∑ i ∈ Finset.range T, (F.infGradedRank W i : ℝ) * (μ_max i + h i) := by
  have hbound := deg_sub_deg_inf_le_sum_infGradedRank F W μ_max h hjet
  rwa [hWT, Submodule.IsArakelovDegree.map_bot (d := d), sub_zero] at hbound

/-- Non-exhausting ambient degree difference bound
`d ⊤ - d (F.step T) ≤ ∑ i < T, r_i * (μ_max i + h i)`. -/
theorem deg_top_sub_deg_step_le_sum_graded_jet_bound {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    d ⊤ - d (F.step T) ≤ ∑ i ∈ Finset.range T, (F.gradedRank i : ℝ) * (μ_max i + h i) := by
  simpa only [top_inf_eq, F.infGradedRank_top] using
    deg_sub_deg_inf_le_sum_infGradedRank F ⊤ μ_max h hjet

/-- **Bost's Exhausting Ambient Degree Inequality**: if `F` is exhausting (`F.step T = ⊥`), then
`d ⊤ ≤ ∑ i ∈ Finset.range T, (F.gradedRank i : ℝ) * (μ_max i + h i)`. -/
theorem deg_le_sum_graded_jet_bound {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    d ⊤ ≤ ∑ i ∈ Finset.range T, (F.gradedRank i : ℝ) * (μ_max i + h i) := by
  have hbound := deg_top_sub_deg_step_le_sum_graded_jet_bound F μ_max h hjet
  rwa [hF, Submodule.IsArakelovDegree.map_bot (d := d), sub_zero] at hbound

/-- **Bost's Exhausting Ambient Slope Inequality**: on a nontrivial finite-dimensional space `V`,
if `F` is exhausting (`F.step T = ⊥`), `arakelovSlope d ⊤` is bounded by the dimension-weighted
average of `μ_max i + h i` across the graded jet pieces. -/
theorem slope_le_weighted_jet_bound [Nontrivial V] {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting)
    (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    Submodule.arakelovSlope d ⊤ ≤
      (1 / (Module.finrank K V : ℝ)) *
        ∑ i ∈ Finset.range T, (F.gradedRank i : ℝ) * (μ_max i + h i) := by
  have hr_pos : 0 < (Module.finrank K V : ℝ) := finrank_top (R := K) (M := V) ▸
    finrank_pos_of_ne_bot_fe top_ne_bot
  rw [Submodule.arakelovSlope_def, finrank_top, div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left (deg_le_sum_graded_jet_bound hF μ_max h hjet)
    (inv_nonneg.mpr hr_pos.le)

/-- Subspace slope bound for any nonzero submodule `W` satisfying `W ⊓ F.step T = ⊥`. -/
theorem slope_subspace_le_weighted_jet_bound {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) {W : Submodule K V} (hW : W ≠ ⊥)
    (hWT : W ⊓ F.step T = ⊥) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    Submodule.arakelovSlope d W ≤
      (1 / (Module.finrank K W : ℝ)) *
        ∑ i ∈ Finset.range T, (F.infGradedRank W i : ℝ) * (μ_max i + h i) := by
  rw [Submodule.arakelovSlope_def, div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left (deg_le_sum_infGradedRank_of_inf_eq_bot F hWT μ_max h hjet)
    (inv_nonneg.mpr (finrank_pos_of_ne_bot_fe hW).le)

/-- **Non-exhausting quotient slope bound** on a submodule `W` whenever `W ⊓ F.step T < W`. -/
theorem quotientArakelovSlope_inf_step_le_jet_bound {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) {W : Submodule K V}
    (hlt : W ⊓ F.step T < W) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    Submodule.quotientArakelovSlope d (W ⊓ F.step T) W ≤
      (∑ i ∈ Finset.range T, (F.infGradedRank W i : ℝ) * (μ_max i + h i)) /
        ((Module.finrank K W : ℝ) - (Module.finrank K (W ⊓ F.step T : Submodule K V) : ℝ)) := by
  rw [Submodule.quotientArakelovSlope_def]
  exact div_le_div_of_nonneg_right (deg_sub_deg_inf_le_sum_infGradedRank F W μ_max h hjet)
    (finrank_sub_pos_of_lt_fe hlt).le

/-- **Non-exhausting ambient quotient slope bound**: when `F.step T < ⊤`,
`Submodule.quotientArakelovSlope d (F.step T) ⊤` is bounded by the graded jet sum divided by
`finrank K V - finrank K (F.step T)`. -/
theorem quotientArakelovSlope_step_top_le_jet_bound {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T)
    (hlt : F.step T < ⊤) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    Submodule.quotientArakelovSlope d (F.step T) ⊤ ≤
      (∑ i ∈ Finset.range T, (F.gradedRank i : ℝ) * (μ_max i + h i)) /
        ((Module.finrank K V : ℝ) - (Module.finrank K (F.step T) : ℝ)) := by
  rw [Submodule.quotientArakelovSlope_def, finrank_top]
  exact div_le_div_of_nonneg_right (deg_top_sub_deg_step_le_sum_graded_jet_bound F μ_max h hjet)
    (finrank_top (R := K) (M := V) ▸ finrank_sub_pos_of_lt_fe hlt).le

/-- **Maximal-slope bound via the maximal destabilizing subspace**: when `V` is nontrivial and `F`
is exhausting (`F.step T = ⊥`), `Submodule.maximalArakelovSlope d ⊤` is bounded by the weighted
average of `μ_max i + h i` along `W_des = Submodule.maximalDestabilizing d top_ne_bot`. -/
theorem maximalArakelovSlope_top_le_maximalDestabilizing_jet_bound [Nontrivial V]
    {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    let W_des := Submodule.maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥)
    Submodule.maximalArakelovSlope d ⊤ ≤
      (1 / (Module.finrank K W_des : ℝ)) *
        ∑ i ∈ Finset.range T, (F.infGradedRank W_des i : ℝ) * (μ_max i + h i) := by
  dsimp only
  set W_des := Submodule.maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥)
  have hWT : W_des ⊓ F.step T = ⊥ := by rw [hF, inf_bot_eq]
  rw [← Submodule.arakelovSlope_maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥)]
  exact slope_subspace_le_weighted_jet_bound F
    (Submodule.maximalDestabilizing_ne_bot d top_ne_bot) hWT μ_max h hjet

/-- **Existential constrained-weight maximal-slope bound**: when `V` is nontrivial and `F` is
exhausting, there exist `1 ≤ r ≤ finrank K V` and integer weights `w_i ≤ F.gradedRank i` summing to
`r` such that `maximalArakelovSlope d ⊤ ≤ (1 / r) * ∑ i < T, w_i * (μ_max i + h i)`. -/
theorem exists_graded_weights_maximalArakelovSlope_top_le [Nontrivial V]
    {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i) :
    ∃ (r : ℕ) (w : ℕ → ℕ), 1 ≤ r ∧ r ≤ Module.finrank K V ∧ (∀ i, w i ≤ F.gradedRank i) ∧
      (∑ i ∈ Finset.range T, w i = r) ∧ Submodule.maximalArakelovSlope d ⊤ ≤
        (1 / (r : ℝ)) * ∑ i ∈ Finset.range T, (w i : ℝ) * (μ_max i + h i) := by
  set W_des := Submodule.maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥)
  exact ⟨Module.finrank K W_des, F.infGradedRank W_des,
    Submodule.one_le_finrank_iff.mpr (Submodule.maximalDestabilizing_ne_bot d top_ne_bot),
    Submodule.finrank_le W_des, fun i ↦ F.infGradedRank_le_gradedRank W_des i,
    hF.sum_infGradedRank_eq_finrank W_des,
    maximalArakelovSlope_top_le_maximalDestabilizing_jet_bound hF μ_max h hjet⟩

/-- Uniform maximal-slope bound: if `F` is exhausting on a nontrivial space `V` and every step
satisfies `μ_max i + h i ≤ B`, then `Submodule.maximalArakelovSlope d ⊤ ≤ B`. -/
theorem maximalArakelovSlope_top_le_of_uniform_jet_bound [Nontrivial V]
    {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting) (μ_max h : ℕ → ℝ) (B : ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i)
    (hunif : ∀ i < T, μ_max i + h i ≤ B) : Submodule.maximalArakelovSlope d ⊤ ≤ B := by
  obtain ⟨r, w, hr_pos, -, -, hw_sum, hmax⟩ :=
    exists_graded_weights_maximalArakelovSlope_top_le hF μ_max h hjet
  have hr_real : 0 < (r : ℝ) := by exact_mod_cast hr_pos
  have hsum_le : ∑ i ∈ Finset.range T, (w i : ℝ) * (μ_max i + h i) ≤ (r : ℝ) * B := by
    refine (Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hunif i (Finset.mem_range.mp hi)) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast hw_sum
  rw [one_div] at hmax
  refine hmax.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hr_real.le)
  rwa [inv_mul_cancel_left₀ hr_real.ne'] at hmul

/-! ### 5. Bost's Contrapositive Vanishing-Section and Jet-Kernel Criteria -/

/-- **Bost's Vanishing-Section / Non-Trivial Kernel Criterion**: if the weighted graded jet bound
over `W` up to order `T` is strictly smaller than `d W`, then `W ⊓ F.step T ≠ ⊥`. -/
theorem jet_kernel_ne_bot_of_deg_gt {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) {W : Submodule K V} (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i)
    (hgt : ∑ i ∈ Finset.range T, (F.infGradedRank W i : ℝ) * (μ_max i + h i) < d W) :
    W ⊓ F.step T ≠ ⊥ := fun hbot ↦
  hgt.not_ge (deg_le_sum_infGradedRank_of_inf_eq_bot F hbot μ_max h hjet)

/-- **Existence of a nonzero high-order vanishing section** in `W ⊓ F.step T`. -/
theorem exists_nonzero_jet_section_of_deg_gt {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) {W : Submodule K V} (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i)
    (hgt : ∑ i ∈ Finset.range T, (F.infGradedRank W i : ℝ) * (μ_max i + h i) < d W) :
    ∃ s : V, s ≠ 0 ∧ s ∈ W ∧ s ∈ F.step T :=
  Submodule.exists_mem_ne_zero_of_ne_bot (jet_kernel_ne_bot_of_deg_gt F μ_max h hjet hgt) |>
    fun ⟨s, hs, hne⟩ ↦ ⟨s, hne, hs.1, hs.2⟩

/-- Ambient non-trivial jet-kernel criterion when the graded jet sum is `< d ⊤`. -/
theorem step_ne_bot_of_deg_top_gt {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i)
    (hgt : ∑ i ∈ Finset.range T, (F.gradedRank i : ℝ) * (μ_max i + h i) < d ⊤) :
    F.step T ≠ ⊥ := fun hbot ↦
  hgt.not_ge (deg_le_sum_graded_jet_bound hbot μ_max h hjet)

/-- Ambient vanishing-section existence criterion when the graded jet sum is `< d ⊤`. -/
theorem exists_nonzero_ambient_jet_section_of_deg_top_gt {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (μ_max h : ℕ → ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i)
    (hgt : ∑ i ∈ Finset.range T, (F.gradedRank i : ℝ) * (μ_max i + h i) < d ⊤) :
    ∃ s : V, s ≠ 0 ∧ s ∈ F.step T :=
  Submodule.exists_mem_ne_zero_of_ne_bot (step_ne_bot_of_deg_top_gt F μ_max h hjet hgt) |>
    fun ⟨s, hs, hne⟩ ↦ ⟨s, hne, hs⟩

/-- **Uniform-slope vanishing-section criterion** (requiring no sign hypothesis on `B`): if `W ≠ ⊥`,
every step `i < T` has graded slope bound `≤ B`, and `B < Submodule.arakelovSlope d W`, then
`W ⊓ F.step T ≠ ⊥`. -/
theorem jet_kernel_ne_bot_of_uniform_bound_lt_slope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) {W : Submodule K V}
    (hW : W ≠ ⊥) (μ_max h : ℕ → ℝ) (B : ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i)
    (hunif : ∀ i < T, μ_max i + h i ≤ B) (hlt : B < Submodule.arakelovSlope d W) :
    W ⊓ F.step T ≠ ⊥ := by
  intro hbot
  have hdeg_le := deg_le_sum_infGradedRank_of_inf_eq_bot F hbot μ_max h hjet
  have hsum_le : ∑ i ∈ Finset.range T, (F.infGradedRank W i : ℝ) * (μ_max i + h i) ≤
      (Module.finrank K W : ℝ) * B := by
    refine (Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hunif i (Finset.mem_range.mp hi)) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast F.sum_infGradedRank_eq_finrank_of_inf_eq_bot hbot
  have hstrict : (Module.finrank K W : ℝ) * B < d W := by
    rw [← finrank_mul_arakelovSlope_eq_fe d hW]
    exact mul_lt_mul_of_pos_left hlt (finrank_pos_of_ne_bot_fe hW)
  exact hstrict.not_ge (hdeg_le.trans hsum_le)

/-- Existence of a nonzero section `s ∈ W` vanishing to jet order `≥ T` whenever a uniform step
bound `B` satisfies `B < Submodule.arakelovSlope d W`. -/
theorem exists_nonzero_jet_section_of_uniform_bound_lt_slope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) {W : Submodule K V}
    (hW : W ≠ ⊥) (μ_max h : ℕ → ℝ) (B : ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i)
    (hunif : ∀ i < T, μ_max i + h i ≤ B) (hlt : B < Submodule.arakelovSlope d W) :
    ∃ s : V, s ≠ 0 ∧ s ∈ W ∧ s ∈ F.step T :=
  Submodule.exists_mem_ne_zero_of_ne_bot
    (jet_kernel_ne_bot_of_uniform_bound_lt_slope F hW μ_max h B hjet hunif hlt) |>
    fun ⟨s, hs, hne⟩ ↦ ⟨s, hne, hs.1, hs.2⟩

/-- **Full jet vanishing for high-slope semistable subbundles**: if `W` is slope-semistable, every
step `i < T` has graded slope bound `≤ B`, and `B < Submodule.arakelovSlope d W`, then `W` lies
entirely inside `F.step T`. -/
theorem le_step_of_isSlopeSemistable_of_uniform_bound_lt_slope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) {W : Submodule K V}
    (hW_ss : Submodule.IsSlopeSemistable d W) (μ_max h : ℕ → ℝ) (B : ℝ)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤ μ_max i + h i)
    (hunif : ∀ i < T, μ_max i + h i ≤ B)
    (hlt : B < Submodule.arakelovSlope d W) :
    W ≤ F.step T := by
  have hW_ne : W ≠ ⊥ := (Submodule.isSlopeSemistable_iff.mp hW_ss).1
  have hker_ne := jet_kernel_ne_bot_of_uniform_bound_lt_slope F hW_ne μ_max h B hjet hunif hlt
  by_contra hnot_le
  have hlt_inf : W ⊓ F.step T < W :=
    lt_of_le_of_ne inf_le_left fun hEq ↦ hnot_le (hEq ▸ inf_le_right)
  have hsee := (Submodule.isSlopeSemistable_iff_le_quotientArakelovSlope.mp hW_ss).2
    (W ⊓ F.step T) hker_ne hlt_inf
  have hq_le : Submodule.quotientArakelovSlope d (W ⊓ F.step T) W ≤ B := by
    refine (quotientArakelovSlope_inf_step_le_jet_bound F hlt_inf μ_max h hjet).trans ?_
    rw [div_le_iff₀ (finrank_sub_pos_of_lt_fe hlt_inf)]
    refine (Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hunif i (Finset.mem_range.mp hi)) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← Finset.sum_mul, mul_comm B]
    congr 1
    have hle_rk : Module.finrank K (W ⊓ F.step T : Submodule K V) ≤ Module.finrank K W :=
      Submodule.finrank_mono inf_le_left
    rw [← Nat.cast_sub hle_rk, ← F.sum_infGradedRank_eq_sub W, Nat.cast_sum]
  exact hlt.not_ge (hsee.trans hq_le)

end FiniteDimensional

end FilteredSlopeInequality

/-! ### 6. Concrete Non-Vacuity Witnesses and Sharpness Counterexamples over `ℚ²` and `ℚ³` -/

section ConcreteCounterexamples

private lemma adelicTwistDegree_refl_span_single {n : ℕ} (k : Fin (n + 1)) :
    Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin (n + 1) → ℚ))
      (ℚ ∙ Pi.single k (1 : ℚ)) = 0 := by
  let ψ : Fin (n + 1) ≃ Option (Fin n) := (Equiv.swap k 0).trans (finSuccEquiv n)
  have hsingle : Pi.single k (1 : ℚ) =
      (fun o : Option (Fin n) ↦ o.elim (1 : ℚ) (0 : Fin n → ℚ)) ∘ ψ := by
    ext i
    simp only [Function.comp_apply, ψ, Equiv.trans_apply]
    by_cases hi : i = k
    · subst hi
      simp [finSuccEquiv]
    · have hswap_ne : Equiv.swap k 0 i ≠ 0 := fun h0 ↦
        hi ((Equiv.swap k 0).injective (h0.trans (Equiv.swap_apply_left k 0).symm))
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hswap_ne
      rw [← hj, finSuccEquiv_succ, Option.elim_some, Pi.single_eq_of_ne hi, Pi.zero_apply]
  have hmul : TauCeti.arakelovMulHeight
      (fun o : Option (Fin n) ↦ o.elim (1 : ℚ) (0 : Fin n → ℚ)) = 1 := by
    rw [← TauCeti.arakelovMulHeightAff_def, TauCeti.arakelovMulHeightAff_zero]
  rw [Submodule.adelicTwistDegree_def,
    show (ℚ ∙ Pi.single k (1 : ℚ)).map (LinearEquiv.refl ℚ (Fin (n + 1) → ℚ)).toLinearMap =
      (ℚ ∙ Pi.single k (1 : ℚ)) from Submodule.map_id _,
    Submodule.relativeSubspaceArakelovLogHeight_span_singleton, hsingle,
    TauCeti.arakelovLogHeight_comp_equiv, TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    hmul, Real.log_one, neg_zero]

private lemma finrank_span_pi_single {n : ℕ} (k : Fin (n + 1)) :
    Module.finrank ℚ (ℚ ∙ Pi.single k (1 : ℚ) : Submodule ℚ (Fin (n + 1) → ℚ)) = 1 :=
  finrank_span_singleton fun h ↦ by simpa using congrFun h k

private lemma span_pi_single_ne_bot {n : ℕ} (k : Fin (n + 1)) :
    (ℚ ∙ Pi.single k (1 : ℚ) : Submodule ℚ (Fin (n + 1) → ℚ)) ≠ ⊥ := by
  rw [← Submodule.one_le_finrank_iff, finrank_span_pi_single]

private lemma eq_top_of_lt_of_finrank_pred {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {E U : Submodule K V} (hEU : E < U)
    (hE : Module.finrank K E + 1 = Module.finrank K V) : U = ⊤ := by
  have hlt := Submodule.finrank_lt_finrank_of_lt hEU
  have hle := Submodule.finrank_le U
  refine eq_of_le_of_not_lt le_top fun hlt_top ↦ (Submodule.finrank_lt_finrank_of_lt hlt_top).ne ?_
  rw [finrank_top]
  omega

private lemma boostDegree_rat_fin_two_eq :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ Pi.single 0 (1 : ℚ)
    let d₂ := Submodule.subspaceBoostDegree
      (Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
    d₂ ⊥ = 0 ∧ d₂ L₀ = 1 ∧ d₂ ⊤ = 1 := by
  refine ⟨Submodule.subspaceBoostDegree_bot _ 1, ?_, ?_⟩
  · rw [Submodule.subspaceBoostDegree_def, inf_idem, adelicTwistDegree_refl_span_single 0,
      finrank_span_pi_single 0]
    norm_num
  · rw [Submodule.subspaceBoostDegree_def, top_inf_eq, Submodule.adelicTwistDegree_top,
      finrank_span_pi_single 0]
    norm_num

/-- **Necessity of the exhausting hypothesis over `ℚ²`**: for `L₀ = ℚ ∙ ![1, 0]` in `ℚ²`, the
boosted Arakelov degree `d₂ = subspaceBoostDegree (adelicTwistDegree (.refl)) L₀ 1`, and the
non-exhausting 1-step filtration `F₁ = oneStep L₀`, every `F₁.step 1 < U ≤ F₁.step 0` has quotient
slope `0`, so the weighted graded jet sum up to `T = 1` vanishes, yet `d₂ ⊤ = 1 > 0` and
`arakelovSlope d₂ ⊤ = 1 / 2 > 0`. -/
theorem nonexhausting_counterexample_rat_fin_two :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ Pi.single 0 (1 : ℚ)
    let d₂ := Submodule.subspaceBoostDegree
      (Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
    let F₁ : DecreasingJetFiltration ℚ (Fin 2 → ℚ) 1 := DecreasingJetFiltration.oneStep L₀
    Submodule.IsArakelovDegree d₂ ∧ ¬ F₁.IsExhausting ∧
      (∀ i < 1, ∀ U : Submodule ℚ (Fin 2 → ℚ), F₁.step (i + 1) < U → U ≤ F₁.step i →
        Submodule.quotientArakelovSlope d₂ (F₁.step (i + 1)) U ≤ 0) ∧
      ∑ i ∈ Finset.range 1, (F₁.gradedRank i : ℝ) * 0 = 0 ∧
      d₂ ⊤ = 1 ∧ Submodule.arakelovSlope d₂ ⊤ = 1 / 2 := by
  dsimp only
  let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ Pi.single 0 (1 : ℚ)
  let d₂ := Submodule.subspaceBoostDegree
    (Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
  have hd₂_L₀ : d₂ L₀ = 1 := boostDegree_rat_fin_two_eq.2.1
  have hd₂_top : d₂ ⊤ = 1 := boostDegree_rat_fin_two_eq.2.2
  refine ⟨Submodule.isArakelovDegree_subspaceBoostDegree L₀ zero_le_one, ?_, ?_, by simp,
    hd₂_top, ?_⟩
  · rw [DecreasingJetFiltration.isExhausting_iff]
    exact span_pi_single_ne_bot 0
  · intro i hi U hlt _
    have hi0 : i = 0 := by omega
    subst hi0
    have hU_top : U = ⊤ := eq_top_of_lt_of_finrank_pred (show L₀ < U from hlt)
      (by rw [finrank_span_pi_single 0, Module.finrank_fin_fun ℚ])
    change Submodule.quotientArakelovSlope d₂ L₀ U ≤ 0
    rw [hU_top, Submodule.quotientArakelovSlope_def, hd₂_top, hd₂_L₀, sub_self, zero_div]
  · change Submodule.arakelovSlope d₂ ⊤ = 1 / 2
    rw [Submodule.arakelovSlope_def, hd₂_top, finrank_top, Module.finrank_fin_fun ℚ]
    norm_num

/-- **Sharp attainment and maximal-slope separation over `ℚ²`**: on `ℚ²` with boosted degree `d₂`
and the 2-step exhausting filtration `F₂ = twoStep L₀`, Bost's exhausting ambient degree and slope
bounds hold with exact equality (`1 = 1` and `1 / 2 = 1 / 2`), whereas
`maximalArakelovSlope d₂ ⊤ = 1` strictly exceeds the unweighted ambient average `1 / 2` and matches
the `maximalDestabilizing` weighted bound on `L₀`. -/
theorem exhausting_sharp_equality_rat_fin_two :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ Pi.single 0 (1 : ℚ)
    let d₂ := Submodule.subspaceBoostDegree
      (Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
    let F₂ : DecreasingJetFiltration ℚ (Fin 2 → ℚ) 2 := DecreasingJetFiltration.twoStep L₀
    let β : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
    F₂.IsExhausting ∧
      (∀ i < 2, ∀ U : Submodule ℚ (Fin 2 → ℚ), F₂.step (i + 1) < U → U ≤ F₂.step i →
        Submodule.quotientArakelovSlope d₂ (F₂.step (i + 1)) U ≤ β i) ∧
      d₂ ⊤ = ∑ i ∈ Finset.range 2, (F₂.gradedRank i : ℝ) * β i ∧
      Submodule.arakelovSlope d₂ ⊤ =
        (1 / (Module.finrank ℚ (Fin 2 → ℚ) : ℝ)) *
          ∑ i ∈ Finset.range 2, (F₂.gradedRank i : ℝ) * β i ∧
      Submodule.maximalArakelovSlope d₂ ⊤ = 1 ∧
      (1 / (Module.finrank ℚ L₀ : ℝ)) *
          ∑ i ∈ Finset.range 2, (F₂.infGradedRank L₀ i : ℝ) * β i = 1 := by
  dsimp only
  let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ Pi.single 0 (1 : ℚ)
  let d₂ := Submodule.subspaceBoostDegree
    (Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
  let F₂ : DecreasingJetFiltration ℚ (Fin 2 → ℚ) 2 := DecreasingJetFiltration.twoStep L₀
  let β : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
  let localInst : Submodule.IsArakelovDegree d₂ :=
    Submodule.isArakelovDegree_subspaceBoostDegree L₀ zero_le_one
  have hfin_top : Module.finrank ℚ (Fin 2 → ℚ) = 2 := Module.finrank_fin_fun ℚ
  have hfin_L₀ : Module.finrank ℚ L₀ = 1 := finrank_span_pi_single 0
  have hd₂_bot : d₂ ⊥ = 0 := boostDegree_rat_fin_two_eq.1
  have hd₂_L₀ : d₂ L₀ = 1 := boostDegree_rat_fin_two_eq.2.1
  have hd₂_top : d₂ ⊤ = 1 := boostDegree_rat_fin_two_eq.2.2
  have hgr0 : F₂.gradedRank 0 = 1 := by
    rw [DecreasingJetFiltration.gradedRank_def, F₂.finrank_step_zero,
      show F₂.step 1 = L₀ from rfl, hfin_top, hfin_L₀]
  have hgr1 : F₂.gradedRank 1 = 1 := by
    rw [DecreasingJetFiltration.gradedRank_def, show F₂.step 1 = L₀ from rfl,
      show F₂.step 2 = ⊥ from rfl, hfin_L₀, finrank_bot]
  have hjet : ∀ i < 2, ∀ U : Submodule ℚ (Fin 2 → ℚ), F₂.step (i + 1) < U → U ≤ F₂.step i →
      Submodule.quotientArakelovSlope d₂ (F₂.step (i + 1)) U ≤ β i := by
    intro i hi U hlt hle
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hU_top : U = ⊤ := eq_top_of_lt_of_finrank_pred (show L₀ < U from hlt)
        (by rw [hfin_L₀, hfin_top])
      change Submodule.quotientArakelovSlope d₂ L₀ U ≤ β 0
      rw [hU_top, Submodule.quotientArakelovSlope_def, hd₂_top, hd₂_L₀, sub_self, zero_div]
      norm_num [β]
    · have hU_eq : U = L₀ := eq_of_le_of_not_lt (show U ≤ L₀ from hle) fun hlt_u ↦ by
        have h1 := Submodule.one_le_finrank_iff.mpr (show (⊥ : Submodule ℚ _) < U from hlt).ne'
        have h2 := Submodule.finrank_lt_finrank_of_lt hlt_u
        omega
      change Submodule.quotientArakelovSlope d₂ ⊥ U ≤ β 1
      rw [hU_eq, Submodule.quotientArakelovSlope_def, hd₂_L₀, hd₂_bot, hfin_L₀, finrank_bot]
      norm_num [β]
  have hmax : Submodule.maximalArakelovSlope d₂ ⊤ = 1 := by
    refine le_antisymm ?_ ?_
    · refine maximalArakelovSlope_top_le_of_uniform_jet_bound (d := d₂)
        (DecreasingJetFiltration.isExhausting_twoStep L₀) β (fun _ ↦ 0) 1
        (fun i hi U hlt hle ↦ by
          rw [add_zero]
          exact hjet i hi U hlt hle) fun i _ ↦ ?_
      by_cases hi0 : i = 0
      · simp [β, hi0]
      · simp [β, hi0]
    · have hsl_L₀ : Submodule.arakelovSlope d₂ L₀ = 1 := by
        rw [Submodule.arakelovSlope_def, hd₂_L₀, hfin_L₀]
        norm_num
      exact hsl_L₀ ▸ Submodule.arakelovSlope_le_maximalArakelovSlope (d := d₂)
        (span_pi_single_ne_bot 0) (le_top : L₀ ≤ ⊤)
  have hinf0 : F₂.infGradedRank L₀ 0 = 0 := by
    rw [DecreasingJetFiltration.infGradedRank_def, F₂.step_zero, inf_top_eq,
      show F₂.step 1 = L₀ from rfl, inf_idem, Nat.sub_self]
  have hinf1 : F₂.infGradedRank L₀ 1 = 1 := by
    rw [DecreasingJetFiltration.infGradedRank_def, show F₂.step 1 = L₀ from rfl, inf_idem,
      show F₂.step 2 = ⊥ from rfl, inf_bot_eq, hfin_L₀, finrank_bot]
  refine ⟨DecreasingJetFiltration.isExhausting_twoStep L₀, hjet, ?_, ?_, hmax, ?_⟩
  · change d₂ ⊤ = _
    rw [Finset.sum_range_succ, Finset.sum_range_one, hgr0, hgr1, hd₂_top]
    norm_num [β]
  · change Submodule.arakelovSlope d₂ ⊤ = _
    rw [Submodule.arakelovSlope_def, hd₂_top, finrank_top, hfin_top, Finset.sum_range_succ,
      Finset.sum_range_one, hgr0, hgr1]
    norm_num [β]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, hinf0, hinf1, hfin_L₀]
    norm_num [β]

/-- Standard 2-step coordinate-line filtration `(ℚ² ≥ ℚ e₀ ≥ ⊥)` on `ℚ²` (`Fin 2 → ℚ`). -/
def coordLineFiltration2 : DecreasingJetFiltration ℚ (Fin 2 → ℚ) 2 :=
  DecreasingJetFiltration.twoStep (ℚ ∙ Pi.single 0 (1 : ℚ))

/-- `coordLineFiltration2` is exhausting at horizon `T = 2`. -/
theorem coordLineFiltration2_isExhausting : coordLineFiltration2.IsExhausting :=
  DecreasingJetFiltration.isExhausting_twoStep _

/-- Standard 3-step coordinate evaluation filtration on `ℚ³` (`Fin 3 → ℚ`) generated by the
coordinate projections `v ↦ v 0`, `v ↦ v 1`, `v ↦ v 2`. -/
def coordJetFiltration3 : DecreasingJetFiltration ℚ (Fin 3 → ℚ) 3 :=
  DecreasingJetFiltration.ofJetMaps
    (fun j : ℕ ↦ if h : j < 3 then
      (LinearMap.proj (⟨j, h⟩ : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) else 0) 3

/-- `coordJetFiltration3` is exhausting at horizon `T = 3`. -/
theorem coordJetFiltration3_isExhausting :
    coordJetFiltration3.IsExhausting := by
  rw [coordJetFiltration3, DecreasingJetFiltration.ofJetMaps_isExhausting_iff]
  intro v hv
  ext k
  simpa [k.2] using hv k.1 k.2

private lemma coordJetFiltration3_step_two_eq :
    coordJetFiltration3.step 2 = ℚ ∙ Pi.single 2 (1 : ℚ) := by
  ext v
  simp only [coordJetFiltration3, DecreasingJetFiltration.mem_ofJetMaps_step_iff,
    Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v 2, ?_⟩, fun ⟨c, hc⟩ j hj ↦ ?_⟩
  · ext k
    fin_cases k
    · simpa using (hv 0 (by omega)).symm
    · simpa using (hv 1 (by omega)).symm
    · simp
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [← hc]
    · simp [← hc]

private lemma coordJetFiltration3_step_one_eq :
    coordJetFiltration3.step 1 =
      (ℚ ∙ Pi.single 1 (1 : ℚ)) ⊔ (ℚ ∙ Pi.single 2 (1 : ℚ)) := by
  ext v
  simp only [coordJetFiltration3, DecreasingJetFiltration.mem_ofJetMaps_step_iff,
    Submodule.mem_sup, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v 1 • Pi.single 1 1, ⟨v 1, rfl⟩, v 2 • Pi.single 2 1, ⟨v 2, rfl⟩, ?_⟩,
    fun ⟨y, ⟨c₁, hc₁⟩, z, ⟨c₂, hc₂⟩, hyz⟩ j hj ↦ ?_⟩
  · ext k
    fin_cases k
    · simpa using (hv 0 (by omega)).symm
    · simp
    · simp
  · obtain rfl : j = 0 := by omega
    simp [← hyz, ← hc₁, ← hc₂]

private lemma span_single1_inf_single2_eq_bot :
    (ℚ ∙ Pi.single 1 (1 : ℚ) : Submodule ℚ (Fin 3 → ℚ)) ⊓ (ℚ ∙ Pi.single 2 (1 : ℚ)) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hv1, hv2⟩
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hv1
  obtain ⟨c₂, hc⟩ := Submodule.mem_span_singleton.mp hv2
  have hc1 : c₁ = 0 := by simpa using (congrFun hc 1).symm
  simp [hc1]

private lemma finrank_coordJetFiltration3_steps :
    Module.finrank ℚ (coordJetFiltration3.step 0) = 3 ∧
      Module.finrank ℚ (coordJetFiltration3.step 1) = 2 ∧
      Module.finrank ℚ (coordJetFiltration3.step 2) = 1 ∧
      Module.finrank ℚ (coordJetFiltration3.step 3) = 0 := by
  refine ⟨by rw [coordJetFiltration3.finrank_step_zero, Module.finrank_fin_fun], ?_,
    by rw [coordJetFiltration3_step_two_eq, finrank_span_pi_single 2],
    by rw [coordJetFiltration3_isExhausting, finrank_bot]⟩
  rw [coordJetFiltration3_step_one_eq]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (ℚ ∙ Pi.single 1 (1 : ℚ) : Submodule ℚ (Fin 3 → ℚ)) (ℚ ∙ Pi.single 2 (1 : ℚ))
  rwa [span_single1_inf_single2_eq_bot, finrank_bot, add_zero, finrank_span_pi_single 1,
    finrank_span_pi_single 2] at hgrass

/-- **Strict Grassmannian graded-rank drop over `ℚ³`**: for the diagonal plane `P` (`v 0 = v 1`),
`coordJetFiltration3` has ambient graded ranks `(1, 1, 1)`, whereas `P` satisfies
`infGradedRank P 1 = 0 < 1 = gradedRank 1`. -/
theorem strict_infGradedRank_lt_rat_fin_three :
    let P : Submodule ℚ (Fin 3 → ℚ) :=
      LinearMap.ker ((LinearMap.proj (0 : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) -
        LinearMap.proj (1 : Fin 3))
    coordJetFiltration3.IsExhausting ∧
      coordJetFiltration3.gradedRank 0 = 1 ∧
      coordJetFiltration3.gradedRank 1 = 1 ∧
      coordJetFiltration3.gradedRank 2 = 1 ∧
      coordJetFiltration3.infGradedRank P 1 = 0 ∧
      coordJetFiltration3.infGradedRank P 1 <
        coordJetFiltration3.gradedRank 1 := by
  dsimp only
  set P : Submodule ℚ (Fin 3 → ℚ) :=
    LinearMap.ker ((LinearMap.proj (0 : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) - LinearMap.proj (1 : Fin 3))
  obtain ⟨hr0, hr1, hr2, hr3⟩ := finrank_coordJetFiltration3_steps
  have hinf_eq : P ⊓ coordJetFiltration3.step 1 =
      P ⊓ coordJetFiltration3.step 2 := by
    ext v
    simp only [P, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.proj_apply, sub_eq_zero, coordJetFiltration3,
      DecreasingJetFiltration.mem_ofJetMaps_step_iff]
    refine ⟨fun ⟨hv01, hv1⟩ ↦ ⟨hv01, fun j hj ↦ ?_⟩,
      fun ⟨hv01, hv2⟩ ↦ ⟨hv01, fun j hj ↦ hv2 j (by omega)⟩⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hv1 0 (by omega)
    · have h0 : v 0 = 0 := by simpa using hv1 0 (by omega)
      simpa [hv01.symm] using h0
  have hinf1 : coordJetFiltration3.infGradedRank P 1 = 0 := by
    rw [DecreasingJetFiltration.infGradedRank_def, hinf_eq, Nat.sub_self]
  have hgr1 : coordJetFiltration3.gradedRank 1 = 1 := by
    rw [DecreasingJetFiltration.gradedRank_def, hr1, hr2]
  exact ⟨coordJetFiltration3_isExhausting,
    by rw [DecreasingJetFiltration.gradedRank_def, hr0, hr1], hgr1,
    by rw [DecreasingJetFiltration.gradedRank_def, hr2, hr3], hinf1, by omega⟩

/-- **Three-step doubly-boosted filtration and vanishing-section witness over `ℚ³`**: boosting
`adelicTwistDegree (.refl)` along `E₁ = step 1` (weight `1`) and `E₂ = step 2` (weight `2`) yields
distinct graded slopes `(0, 1, 3)` with exact exhausting attainment `d₃ ⊤ = 4` and
`arakelovSlope d₃ ⊤ = 4 / 3`, while at the `T = 2` truncation the weighted jet sum on `E₁` is
`1 < 4 = d₃ E₁`, firing `jet_kernel_ne_bot_of_deg_gt` to witness `E₁ ⊓ step 2 ≠ ⊥`. -/
theorem vanishing_section_and_exhausting_rat_fin_three :
    let F₃ := coordJetFiltration3
    let E₁ := F₃.step 1
    let E₂ := F₃.step 2
    let d₀ := Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 3 → ℚ))
    let d₃ := Submodule.subspaceBoostDegree (Submodule.subspaceBoostDegree d₀ E₁ 1) E₂ 2
    let β : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 3
    Submodule.IsArakelovDegree d₃ ∧
      (∀ i < 3, ∀ U : Submodule ℚ (Fin 3 → ℚ), F₃.step (i + 1) < U → U ≤ F₃.step i →
        Submodule.quotientArakelovSlope d₃ (F₃.step (i + 1)) U ≤ β i) ∧
      d₃ ⊤ = ∑ i ∈ Finset.range 3, (F₃.gradedRank i : ℝ) * β i ∧
      Submodule.arakelovSlope d₃ ⊤ = 4 / 3 ∧
      ∑ i ∈ Finset.range 2, ((F₃.rehorizon 2).infGradedRank E₁ i : ℝ) * β i < d₃ E₁ ∧
      E₁ ⊓ (F₃.rehorizon 2).step 2 ≠ ⊥ := by
  dsimp only
  let d₀ := Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 3 → ℚ))
  let d₁ := Submodule.subspaceBoostDegree d₀ (coordJetFiltration3.step 1) 1
  let d₃ := Submodule.subspaceBoostDegree d₁ (coordJetFiltration3.step 2) 2
  let F₃ := coordJetFiltration3
  let E₁ := F₃.step 1
  let E₂ := F₃.step 2
  let β : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 3
  let inst₁ : Submodule.IsArakelovDegree d₁ :=
    Submodule.isArakelovDegree_subspaceBoostDegree E₁ zero_le_one
  let inst₃ : Submodule.IsArakelovDegree d₃ :=
    Submodule.isArakelovDegree_subspaceBoostDegree (d := d₁) E₂ (by norm_num)
  obtain ⟨hr0, hr1, hr2, hr3⟩ := finrank_coordJetFiltration3_steps
  have hd₀_E₂ : d₀ E₂ = 0 := by
    dsimp only [d₀, E₂, F₃]
    rw [coordJetFiltration3_step_two_eq]
    exact adelicTwistDegree_refl_span_single 2
  have hd₀_E₁ : d₀ E₁ = 0 := by
    refine le_antisymm (Submodule.adelicTwistDegree_nonpos _ E₁) ?_
    have hsm := Submodule.IsArakelovDegree.supermodular (d := d₀)
      (ℚ ∙ Pi.single 1 (1 : ℚ)) (ℚ ∙ Pi.single 2 (1 : ℚ))
    dsimp only [d₀] at hsm ⊢
    rw [adelicTwistDegree_refl_span_single 1, adelicTwistDegree_refl_span_single 2,
      span_single1_inf_single2_eq_bot, Submodule.adelicTwistDegree_bot,
      ← coordJetFiltration3_step_one_eq] at hsm
    linarith
  have hE₂_le_E₁ : E₂ ≤ E₁ := F₃.step_succ_le 1
  have hd₃_bot : d₃ ⊥ = 0 := Submodule.subspaceBoostDegree_bot (d := d₁) E₂ 2
  have hd₃_E₂ : d₃ E₂ = 3 := by
    dsimp only [d₃, d₁]
    rw [Submodule.subspaceBoostDegree_def, Submodule.subspaceBoostDegree_def, hd₀_E₂,
      inf_eq_left.mpr hE₂_le_E₁, inf_idem, hr2]
    norm_num
  have hd₃_E₁ : d₃ E₁ = 4 := by
    dsimp only [d₃, d₁]
    rw [Submodule.subspaceBoostDegree_def, Submodule.subspaceBoostDegree_def, hd₀_E₁, inf_idem,
      inf_eq_right.mpr hE₂_le_E₁, hr1, hr2]
    norm_num
  have hd₃_top : d₃ ⊤ = 4 := by
    dsimp only [d₃, d₁, d₀]
    rw [Submodule.subspaceBoostDegree_def, Submodule.subspaceBoostDegree_def,
      Submodule.adelicTwistDegree_top, top_inf_eq, top_inf_eq, hr1, hr2]
    norm_num
  have hjet : ∀ i < 3, ∀ U : Submodule ℚ (Fin 3 → ℚ), F₃.step (i + 1) < U → U ≤ F₃.step i →
      Submodule.quotientArakelovSlope d₃ (F₃.step (i + 1)) U ≤ β i := by
    intro i hi U hlt hle
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have hU_top : U = ⊤ := eq_top_of_lt_of_finrank_pred hlt
        (by rw [hr1, Module.finrank_fin_fun ℚ])
      change Submodule.quotientArakelovSlope d₃ E₁ U ≤ β 0
      rw [hU_top, Submodule.quotientArakelovSlope_def, hd₃_top, hd₃_E₁, sub_self, zero_div]
      norm_num [β]
    · have hU_eq : U = E₁ := eq_of_le_of_not_lt (show U ≤ E₁ from hle) fun hlt_u ↦ by
        have h1 := Submodule.finrank_lt_finrank_of_lt (show E₂ < U from hlt)
        have h2 := Submodule.finrank_lt_finrank_of_lt hlt_u
        have hr1' : Module.finrank ℚ E₁ = 2 := hr1
        have hr2' : Module.finrank ℚ E₂ = 1 := hr2
        omega
      change Submodule.quotientArakelovSlope d₃ E₂ U ≤ β 1
      rw [hU_eq, Submodule.quotientArakelovSlope_def, hd₃_E₁, hd₃_E₂, hr1, hr2]
      norm_num [β]
    · have hbot3 : F₃.step 3 = ⊥ := coordJetFiltration3_isExhausting
      have hU_eq : U = E₂ := eq_of_le_of_not_lt (show U ≤ E₂ from hle) fun hlt_u ↦ by
        have h1 := Submodule.one_le_finrank_iff.mpr (hbot3 ▸ hlt).ne'
        have h2 := Submodule.finrank_lt_finrank_of_lt hlt_u
        have hr2' : Module.finrank ℚ E₂ = 1 := hr2
        omega
      change Submodule.quotientArakelovSlope d₃ (F₃.step 3) U ≤ β 2
      rw [hbot3, hU_eq, Submodule.quotientArakelovSlope_def, hd₃_E₂, hd₃_bot, hr2, finrank_bot]
      norm_num [β]
  have hsum2_lt : ∑ i ∈ Finset.range 2, ((F₃.rehorizon 2).infGradedRank E₁ i : ℝ) * β i <
      d₃ E₁ := by
    have hinf0 : (F₃.rehorizon 2).infGradedRank E₁ 0 = 0 := by
      rw [DecreasingJetFiltration.infGradedRank_def, DecreasingJetFiltration.rehorizon_step,
        DecreasingJetFiltration.rehorizon_step, F₃.step_zero, inf_top_eq, inf_idem, Nat.sub_self]
    have hinf1 : (F₃.rehorizon 2).infGradedRank E₁ 1 = 1 := by
      rw [DecreasingJetFiltration.infGradedRank_def, DecreasingJetFiltration.rehorizon_step,
        DecreasingJetFiltration.rehorizon_step, inf_idem, inf_eq_right.mpr hE₂_le_E₁, hr1, hr2]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hinf0, hinf1, hd₃_E₁]
    norm_num [β]
  refine ⟨inst₃, hjet, ?_, ?_, hsum2_lt,
    jet_kernel_ne_bot_of_deg_gt (d := d₃) (F₃.rehorizon 2) β (fun _ ↦ 0)
      (fun i hi U hlt hle ↦ by
        rw [add_zero]
        exact hjet i (by omega) U hlt hle)
      (by simpa only [add_zero] using hsum2_lt)⟩
  · change d₃ ⊤ = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      DecreasingJetFiltration.gradedRank_def, DecreasingJetFiltration.gradedRank_def,
      DecreasingJetFiltration.gradedRank_def, hr0, hr1, hr2, hr3, hd₃_top]
    norm_num [β]
  · change Submodule.arakelovSlope d₃ ⊤ = 4 / 3
    rw [Submodule.arakelovSlope_def, hd₃_top, finrank_top, Module.finrank_fin_fun ℚ]
    norm_num

end ConcreteCounterexamples

end Arakelov.JetFiltrationSlope
