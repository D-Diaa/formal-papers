module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Arakelov Degree Functionals, Slopes, Semistability, and Maximal Destabilizing Subspaces

This module develops supermodular Arakelov degree functionals (`Submodule.IsArakelovDegree`),
Arakelov slopes and relative quotient slopes, slope semistability and stability, quotient and
subspace-boosted degree functionals, the see-saw laws and quotient stability criteria, attainment
of the maximal Arakelov slope, and existence and uniqueness of the maximal destabilizing subspace
`Submodule.maximalDestabilizing`.

## Main declarations

* `Submodule.IsArakelovDegree`, `Submodule.isArakelovDegree_iff`, `Submodule.arakelovSlope`,
  `Submodule.quotientArakelovSlope`, `Submodule.maximalArakelovSlope`,
  `Submodule.IsSlopeSemistable`, `Submodule.IsSlopeStable`.
* `Submodule.quotientArakelovDegree`, `Submodule.instIsArakelovDegreeQuotient`,
  `Submodule.subspaceBoostDegree`, `Submodule.isArakelovDegree_subspaceBoostDegree`.
* `Submodule.finrank_mul_arakelovSlope_eq_add`,
  `Submodule.isSlopeSemistable_iff_le_quotientArakelovSlope`,
  `Submodule.isSlopeStable_iff_lt_quotientArakelovSlope`,
  `Submodule.exists_arakelovSlope_eq_maximalArakelovSlope`,
  `Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq`.
* `Submodule.existsUnique_maximalDestabilizing`, `Submodule.maximalDestabilizing`,
  `Submodule.maximalDestabilizing_spec`, `Submodule.maximalDestabilizing_eq`,
  `Submodule.isSlopeSemistable_maximalDestabilizing`,
  `Submodule.quotientArakelovSlope_maximalDestabilizing_lt`.
-/

public section

namespace Submodule

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-! ### Supermodular Arakelov Degree Functionals, Slopes, and Semistability -/

/-- A function `d : Submodule K V → ℝ` is an *Arakelov degree functional* if `d ⊥ = 0`, `d` is
supermodular (`d U + d W ≤ d (U ⊓ W) + d (U ⊔ W)`), and every upper level set `{U | c ≤ d U}` is
finite. -/
class IsArakelovDegree (d : Submodule K V → ℝ) : Prop where
  /-- Zero normalization: the zero subspace has Arakelov degree `0`. -/
  map_bot : d ⊥ = 0
  /-- Grassmannian supermodularity on the modular lattice of subspaces. -/
  supermodular : ∀ U W : Submodule K V, d U + d W ≤ d (U ⊓ W) + d (U ⊔ W)
  /-- Upper-finiteness: for every `c : ℝ`, only finitely many subspaces satisfy `c ≤ d U`. -/
  finite_ge : ∀ c : ℝ, {U : Submodule K V | c ≤ d U}.Finite

/-- Explicit conjunction characterization of `Submodule.IsArakelovDegree`. -/
theorem isArakelovDegree_iff {d : Submodule K V → ℝ} :
    IsArakelovDegree d ↔
      d ⊥ = 0 ∧ (∀ U W : Submodule K V, d U + d W ≤ d (U ⊓ W) + d (U ⊔ W)) ∧
        ∀ c : ℝ, {U : Submodule K V | c ≤ d U}.Finite :=
  ⟨fun h ↦ ⟨h.map_bot, h.supermodular, h.finite_ge⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- The *Arakelov slope* `d U / finrank K U` of a submodule `U : Submodule K V`. -/
noncomputable def arakelovSlope (d : Submodule K V → ℝ) (U : Submodule K V) : ℝ :=
  d U / (Module.finrank K U : ℝ)

/-- Definitional unfolding of `Submodule.arakelovSlope`. -/
theorem arakelovSlope_def (d : Submodule K V → ℝ) (U : Submodule K V) :
    arakelovSlope d U = d U / (Module.finrank K U : ℝ) := by rfl

/-- The Arakelov slope of the zero subspace `⊥` is `0`. -/
@[simp, grind =]
theorem arakelovSlope_bot (d : Submodule K V → ℝ) : arakelovSlope d ⊥ = 0 := by simp [arakelovSlope]

/-- The *relative quotient Arakelov slope* `(d W - d U) / (finrank K W - finrank K U)` for nested
submodules `U < W`. -/
noncomputable def quotientArakelovSlope (d : Submodule K V → ℝ) (U W : Submodule K V) : ℝ :=
  (d W - d U) / ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ))

/-- Definitional unfolding of `Submodule.quotientArakelovSlope`. -/
theorem quotientArakelovSlope_def (d : Submodule K V → ℝ) (U W : Submodule K V) :
    quotientArakelovSlope d U W =
      (d W - d U) / ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) := by rfl

/-- For an Arakelov degree functional `d`, the relative quotient slope of `W` over `⊥` equals
`arakelovSlope d W`. -/
@[simp, grind =]
theorem quotientArakelovSlope_bot_left {d : Submodule K V → ℝ} [IsArakelovDegree d]
    (W : Submodule K V) : quotientArakelovSlope d ⊥ W = arakelovSlope d W := by
  simp [quotientArakelovSlope, arakelovSlope, IsArakelovDegree.map_bot (d := d)]

/-- The *maximal Arakelov slope* of a nonzero submodule `W`, defined as the supremum of
`arakelovSlope d U` over all nonzero submodules `U ≤ W`. -/
noncomputable def maximalArakelovSlope (d : Submodule K V → ℝ) (W : Submodule K V) : ℝ :=
  sSup (arakelovSlope d '' {U : Submodule K V | U ≠ ⊥ ∧ U ≤ W})

/-- Definitional unfolding of `Submodule.maximalArakelovSlope`. -/
theorem maximalArakelovSlope_def (d : Submodule K V → ℝ) (W : Submodule K V) :
    maximalArakelovSlope d W = sSup (arakelovSlope d '' {U | U ≠ ⊥ ∧ U ≤ W}) := by rfl

/-- A submodule `W` is *slope-semistable* with respect to `d` if `W ≠ ⊥` and
`arakelovSlope d U ≤ arakelovSlope d W` for every nonzero submodule `U ≤ W`. -/
def IsSlopeSemistable (d : Submodule K V → ℝ) (W : Submodule K V) : Prop :=
  W ≠ ⊥ ∧ ∀ U : Submodule K V, U ≠ ⊥ → U ≤ W → arakelovSlope d U ≤ arakelovSlope d W

/-- Definitional unfolding of `Submodule.IsSlopeSemistable`. -/
theorem isSlopeSemistable_def (d : Submodule K V → ℝ) (W : Submodule K V) :
    IsSlopeSemistable d W =
      (W ≠ ⊥ ∧ ∀ U : Submodule K V, U ≠ ⊥ → U ≤ W → arakelovSlope d U ≤ arakelovSlope d W) := by rfl

/-- Explicit characterization of `Submodule.IsSlopeSemistable`. -/
@[simp, grind =]
theorem isSlopeSemistable_iff {d : Submodule K V → ℝ} {W : Submodule K V} :
    IsSlopeSemistable d W ↔
      W ≠ ⊥ ∧ ∀ U : Submodule K V, U ≠ ⊥ → U ≤ W → arakelovSlope d U ≤ arakelovSlope d W := Iff.rfl

/-- A submodule `W` is *slope-stable* with respect to `d` if `W ≠ ⊥` and
`arakelovSlope d U < arakelovSlope d W` for every nonzero proper submodule `U < W`. -/
def IsSlopeStable (d : Submodule K V → ℝ) (W : Submodule K V) : Prop :=
  W ≠ ⊥ ∧ ∀ U : Submodule K V, U ≠ ⊥ → U < W → arakelovSlope d U < arakelovSlope d W

/-- Definitional unfolding of `Submodule.IsSlopeStable`. -/
theorem isSlopeStable_def (d : Submodule K V → ℝ) (W : Submodule K V) :
    IsSlopeStable d W =
      (W ≠ ⊥ ∧ ∀ U : Submodule K V, U ≠ ⊥ → U < W → arakelovSlope d U < arakelovSlope d W) := by rfl

/-- Explicit characterization of `Submodule.IsSlopeStable`. -/
@[simp, grind =]
theorem isSlopeStable_iff {d : Submodule K V → ℝ} {W : Submodule K V} :
    IsSlopeStable d W ↔
      W ≠ ⊥ ∧ ∀ U : Submodule K V, U ≠ ⊥ → U < W → arakelovSlope d U < arakelovSlope d W := Iff.rfl

/-- Every slope-stable submodule is slope-semistable. -/
theorem IsSlopeStable.isSlopeSemistable {d : Submodule K V → ℝ} {W : Submodule K V}
    (h : IsSlopeStable d W) : IsSlopeSemistable d W :=
  ⟨h.1, fun U hU hUW ↦
    (eq_or_lt_of_le hUW).elim (fun hEq ↦ hEq ▸ le_rfl) fun hlt ↦ (h.2 U hU hlt).le⟩

/-- The *induced quotient Arakelov degree functional* on `V ⧸ E`, defined by
`Q ↦ d (Q.comap E.mkQ) - d E`. -/
def quotientArakelovDegree (d : Submodule K V → ℝ) (E : Submodule K V)
    (Q : Submodule K (V ⧸ E)) : ℝ :=
  d (Q.comap E.mkQ) - d E

/-- Definitional unfolding of `Submodule.quotientArakelovDegree`. -/
theorem quotientArakelovDegree_def (d : Submodule K V → ℝ) (E : Submodule K V)
    (Q : Submodule K (V ⧸ E)) : quotientArakelovDegree d E Q = d (Q.comap E.mkQ) - d E := by rfl

/-- The induced quotient Arakelov degree functional vanishes on `⊥`. -/
@[simp, grind =]
theorem quotientArakelovDegree_bot (d : Submodule K V → ℝ) (E : Submodule K V) :
    quotientArakelovDegree d E ⊥ = 0 := by simp [quotientArakelovDegree]

/-- On the image `W.map E.mkQ` of a submodule `W ≥ E`, the induced quotient Arakelov degree equals
`d W - d E`. -/
@[simp, grind =]
theorem quotientArakelovDegree_map_mkQ (d : Submodule K V → ℝ) {E W : Submodule K V}
    (hEW : E ≤ W) : quotientArakelovDegree d E (W.map E.mkQ) = d W - d E := by
  simp [quotientArakelovDegree, Submodule.comap_map_mkQ, sup_eq_right.mpr hEW]

/-- For any Arakelov degree functional `d` on `V` and submodule `E ≤ V`, the induced quotient
functional `quotientArakelovDegree d E` is an Arakelov degree functional on `V ⧸ E`. -/
instance instIsArakelovDegreeQuotient {d : Submodule K V → ℝ} [IsArakelovDegree d]
    (E : Submodule K V) : IsArakelovDegree (quotientArakelovDegree d E) where
  map_bot := quotientArakelovDegree_bot d E
  supermodular Q₁ Q₂ := by
    have h1 := Submodule.map_comap_eq_self (f := E.mkQ) (q := Q₁) (by simp [Submodule.range_mkQ])
    have h2 := Submodule.map_comap_eq_self (f := E.mkQ) (q := Q₂) (by simp [Submodule.range_mkQ])
    have hsup : (Q₁ ⊔ Q₂).comap E.mkQ = Q₁.comap E.mkQ ⊔ Q₂.comap E.mkQ := by
      nth_rw 1 [← h1, ← h2]
      rw [← Submodule.map_sup, Submodule.comap_map_mkQ]
      exact sup_eq_right.mpr ((Submodule.le_comap_mkQ E Q₁).trans le_sup_left)
    have hsm := IsArakelovDegree.supermodular (d := d) (Q₁.comap E.mkQ) (Q₂.comap E.mkQ)
    simp only [quotientArakelovDegree, hsup, Submodule.comap_inf]; linarith
  finite_ge c := by
    have hinj : Function.Injective (fun Q : Submodule K (V ⧸ E) ↦ Q.comap E.mkQ) :=
      (Submodule.comapMkQOrderEmbedding E).injective
    refine ((IsArakelovDegree.finite_ge (d := d) (c + d E)).preimage
      hinj.injOn).subset fun Q hQ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, quotientArakelovDegree] at hQ ⊢; linarith

/-- Given `d : Submodule K V → ℝ`, a fixed submodule `L`, and a real weight `t`, the
*subspace-boosted degree functional* `U ↦ d U + t * finrank K (U ⊓ L)`. -/
noncomputable def subspaceBoostDegree (d : Submodule K V → ℝ) (L : Submodule K V) (t : ℝ)
    (U : Submodule K V) : ℝ :=
  d U + t * (Module.finrank K (U ⊓ L : Submodule K V) : ℝ)

/-- Definitional unfolding of `Submodule.subspaceBoostDegree`. -/
theorem subspaceBoostDegree_def (d : Submodule K V → ℝ) (L : Submodule K V) (t : ℝ)
    (U : Submodule K V) :
    subspaceBoostDegree d L t U = d U + t * (Module.finrank K (U ⊓ L : Submodule K V) : ℝ) := by rfl

/-- For an Arakelov degree functional `d`, the subspace-boosted degree functional vanishes on
`⊥`. -/
@[simp, grind =]
theorem subspaceBoostDegree_bot {d : Submodule K V → ℝ} [IsArakelovDegree d]
    (L : Submodule K V) (t : ℝ) : subspaceBoostDegree d L t ⊥ = 0 := by
  simp [subspaceBoostDegree, IsArakelovDegree.map_bot (d := d)]

/-! ### See-Saw Identity, Quotient Criterion, and Attainment -/

section FiniteDimensional

variable [FiniteDimensional K V]

private lemma finrank_pos_of_ne_bot {U : Submodule K V} (hU : U ≠ ⊥) :
    0 < (Module.finrank K U : ℝ) := by exact_mod_cast Submodule.one_le_finrank_iff.mpr hU

private lemma finrank_sub_pos_of_lt {U W : Submodule K V} (hUW : U < W) :
    0 < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) :=
  sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hUW)

private lemma finrank_mul_arakelovSlope_eq (d : Submodule K V → ℝ) {U : Submodule K V}
    (hU : U ≠ ⊥) : (Module.finrank K U : ℝ) * arakelovSlope d U = d U :=
  mul_div_cancel₀ (d U) (finrank_pos_of_ne_bot hU).ne'

private lemma finrank_sub_mul_quotientArakelovSlope_eq (d : Submodule K V → ℝ)
    {U W : Submodule K V} (hUW : U < W) :
    ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) * quotientArakelovSlope d U W =
      d W - d U :=
  mul_div_cancel₀ (d W - d U) (finrank_sub_pos_of_lt hUW).ne'

/-- **See-saw law**: for `U ≠ ⊥` and `U < W`, the rank-weighted slope of `W` equals the sum of the
rank-weighted slope of `U` and the rank-weighted quotient slope of `W / U`. -/
theorem finrank_mul_arakelovSlope_eq_add {d : Submodule K V → ℝ} {U W : Submodule K V}
    (hU : U ≠ ⊥) (hUW : U < W) :
    (Module.finrank K W : ℝ) * arakelovSlope d W =
      (Module.finrank K U : ℝ) * arakelovSlope d U +
        ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) * quotientArakelovSlope d U W := by
  rw [finrank_mul_arakelovSlope_eq d ((bot_lt_iff_ne_bot.mpr hU).trans hUW).ne',
    finrank_mul_arakelovSlope_eq d hU, finrank_sub_mul_quotientArakelovSlope_eq d hUW]; ring

private lemma finrank_mul_arakelovSlope_sub_eq {d : Submodule K V → ℝ} {U W : Submodule K V}
    (hU : U ≠ ⊥) (hUW : U < W) :
    (Module.finrank K U : ℝ) * (arakelovSlope d W - arakelovSlope d U) =
      ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) *
        (quotientArakelovSlope d U W - arakelovSlope d W) := by
  have hsee := finrank_mul_arakelovSlope_eq_add (d := d) hU hUW; linarith

private lemma finrank_mul_arakelovSlope_sub_eq_quotient {d : Submodule K V → ℝ}
    {U W : Submodule K V} (hU : U ≠ ⊥) (hUW : U < W) :
    (Module.finrank K W : ℝ) * (arakelovSlope d W - arakelovSlope d U) =
      ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) *
        (quotientArakelovSlope d U W - arakelovSlope d U) := by
  have hsee := finrank_mul_arakelovSlope_eq_add (d := d) hU hUW; linarith

/-- Non-strict see-saw slope equivalence: for `U ≠ ⊥` and `U < W`,
`arakelovSlope d U ≤ arakelovSlope d W ↔ arakelovSlope d W ≤ quotientArakelovSlope d U W`. -/
theorem arakelovSlope_le_iff_le_quotientArakelovSlope {d : Submodule K V → ℝ}
    {U W : Submodule K V} (hU : U ≠ ⊥) (hUW : U < W) :
    arakelovSlope d U ≤ arakelovSlope d W ↔ arakelovSlope d W ≤ quotientArakelovSlope d U W := by
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (finrank_pos_of_ne_bot hU),
    finrank_mul_arakelovSlope_sub_eq hU hUW,
    mul_nonneg_iff_of_pos_left (finrank_sub_pos_of_lt hUW), sub_nonneg]

/-- Non-strict see-saw equivalence between subobject and quotient slopes for `U ≠ ⊥` and `U < W`. -/
theorem arakelovSlope_le_quotientArakelovSlope_iff {d : Submodule K V → ℝ}
    {U W : Submodule K V} (hU : U ≠ ⊥) (hUW : U < W) :
    arakelovSlope d U ≤ quotientArakelovSlope d U W ↔ arakelovSlope d U ≤ arakelovSlope d W := by
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (finrank_sub_pos_of_lt hUW),
    ← finrank_mul_arakelovSlope_sub_eq_quotient hU hUW,
    mul_nonneg_iff_of_pos_left (finrank_pos_of_ne_bot ((bot_lt_iff_ne_bot.mpr hU).trans hUW).ne'),
    sub_nonneg]

/-- Strict see-saw slope equivalence: for `U ≠ ⊥` and `U < W`,
`arakelovSlope d U < arakelovSlope d W ↔ arakelovSlope d W < quotientArakelovSlope d U W`. -/
theorem arakelovSlope_lt_iff_lt_quotientArakelovSlope {d : Submodule K V → ℝ}
    {U W : Submodule K V} (hU : U ≠ ⊥) (hUW : U < W) :
    arakelovSlope d U < arakelovSlope d W ↔ arakelovSlope d W < quotientArakelovSlope d U W := by
  rw [← sub_pos, ← mul_pos_iff_of_pos_left (finrank_pos_of_ne_bot hU),
    finrank_mul_arakelovSlope_sub_eq hU hUW,
    mul_pos_iff_of_pos_left (finrank_sub_pos_of_lt hUW), sub_pos]

/-- Strict see-saw slope equivalence between subobject and quotient slopes: for `U ≠ ⊥` and `U < W`,
`arakelovSlope d U < quotientArakelovSlope d U W ↔ arakelovSlope d U < arakelovSlope d W`. -/
theorem arakelovSlope_lt_quotientArakelovSlope_iff {d : Submodule K V → ℝ}
    {U W : Submodule K V} (hU : U ≠ ⊥) (hUW : U < W) :
    arakelovSlope d U < quotientArakelovSlope d U W ↔ arakelovSlope d U < arakelovSlope d W := by
  rw [← sub_pos, ← mul_pos_iff_of_pos_left (finrank_sub_pos_of_lt hUW),
    ← finrank_mul_arakelovSlope_sub_eq_quotient hU hUW,
    mul_pos_iff_of_pos_left (finrank_pos_of_ne_bot ((bot_lt_iff_ne_bot.mpr hU).trans hUW).ne'),
    sub_pos]

/-- Quotient slope criterion for slope-semistability: `W` is slope-semistable if and only if
`W ≠ ⊥` and `arakelovSlope d W ≤ quotientArakelovSlope d U W` for every `⊥ < U < W`. -/
theorem isSlopeSemistable_iff_le_quotientArakelovSlope {d : Submodule K V → ℝ}
    {W : Submodule K V} :
    IsSlopeSemistable d W ↔
      W ≠ ⊥ ∧ ∀ U : Submodule K V, U ≠ ⊥ → U < W →
        arakelovSlope d W ≤ quotientArakelovSlope d U W := by
  refine ⟨fun ⟨hW, hss⟩ ↦ ⟨hW, fun U hU hUW ↦
    (arakelovSlope_le_iff_le_quotientArakelovSlope hU hUW).mp (hss U hU hUW.le)⟩,
    fun ⟨hW, hq⟩ ↦ ⟨hW, fun U hU hUW ↦ ?_⟩⟩
  exact (eq_or_lt_of_le hUW).elim (fun hEq ↦ hEq ▸ le_rfl) fun hlt ↦
    (arakelovSlope_le_iff_le_quotientArakelovSlope hU hlt).mpr (hq U hU hlt)

/-- Quotient slope criterion for slope-stability: `W` is slope-stable if and only if `W ≠ ⊥` and
`arakelovSlope d W < quotientArakelovSlope d U W` for every `⊥ < U < W`. -/
theorem isSlopeStable_iff_lt_quotientArakelovSlope {d : Submodule K V → ℝ}
    {W : Submodule K V} :
    IsSlopeStable d W ↔
      W ≠ ⊥ ∧ ∀ U : Submodule K V, U ≠ ⊥ → U < W →
        arakelovSlope d W < quotientArakelovSlope d U W :=
  and_congr_right' <| forall_congr' fun U ↦ imp_congr_right fun hU ↦ imp_congr_right fun hUW ↦
    arakelovSlope_lt_iff_lt_quotientArakelovSlope (U := U) hU hUW

/-- Every one-dimensional submodule (`finrank K L = 1`) is slope-stable. -/
theorem isSlopeStable_of_finrank_eq_one {d : Submodule K V → ℝ} {L : Submodule K V}
    (hL : Module.finrank K L = 1) : IsSlopeStable d L := by
  refine ⟨Submodule.one_le_finrank_iff.mp (by omega), fun U hU hUL ↦ ?_⟩
  have := Submodule.one_le_finrank_iff.mpr hU
  have := Submodule.finrank_lt_finrank_of_lt hUL
  omega

/-- Every one-dimensional submodule (`finrank K L = 1`) is slope-semistable. -/
theorem isSlopeSemistable_of_finrank_eq_one {d : Submodule K V → ℝ} {L : Submodule K V}
    (hL : Module.finrank K L = 1) : IsSlopeSemistable d L :=
  (isSlopeStable_of_finrank_eq_one hL).isSlopeSemistable

private lemma exists_max_arakelovSlope_aux {d : Submodule K V → ℝ} [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) :
    ∃ U₀ : Submodule K V, U₀ ≠ ⊥ ∧ U₀ ≤ W ∧
      ∀ U : Submodule K V, U ≠ ⊥ → U ≤ W → arakelovSlope d U ≤ arakelovSlope d U₀ := by
  classical
  let μ₀ := arakelovSlope d W
  let B : ℝ := min 0 ((Module.finrank K W : ℝ) * μ₀)
  have hB_le (U : Submodule K V) (hUW : U ≤ W) : B ≤ (Module.finrank K U : ℝ) * μ₀ := by
    have hr_le : (Module.finrank K U : ℝ) ≤ (Module.finrank K W : ℝ) := by
      exact_mod_cast Submodule.finrank_mono hUW
    exact (le_total 0 μ₀).elim
      (fun hμ ↦ (min_le_left _ _).trans (mul_nonneg (Nat.cast_nonneg _) hμ))
      (fun hμ ↦ (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hr_le hμ))
  have hfin : {U : Submodule K V | U ≠ ⊥ ∧ U ≤ W ∧ B ≤ d U}.Finite :=
    (IsArakelovDegree.finite_ge (d := d) B).subset fun U hU ↦ hU.2.2
  have hW_mem : W ∈ hfin.toFinset := hfin.mem_toFinset.mpr
    ⟨hW, le_rfl, (min_le_right _ _).trans_eq (finrank_mul_arakelovSlope_eq d hW)⟩
  obtain ⟨U₀, hU₀_mem, hU₀_max⟩ := hfin.toFinset.exists_max_image (arakelovSlope d) ⟨W, hW_mem⟩
  obtain ⟨hU₀_ne, hU₀_le, _⟩ := hfin.mem_toFinset.mp hU₀_mem
  refine ⟨U₀, hU₀_ne, hU₀_le, fun U hU hUW ↦ ?_⟩
  by_cases hBU : B ≤ d U
  · exact hU₀_max U (hfin.mem_toFinset.mpr ⟨hU, hUW, hBU⟩)
  · have hd_lt : (Module.finrank K U : ℝ) * arakelovSlope d U < (Module.finrank K U : ℝ) * μ₀ := by
      rw [finrank_mul_arakelovSlope_eq d hU]; exact (lt_of_not_ge hBU).trans_le (hB_le U hUW)
    exact (lt_of_mul_lt_mul_left hd_lt (Nat.cast_nonneg _)).le.trans (hU₀_max W hW_mem)

/-- For any Arakelov degree functional `d` and `W ≠ ⊥`, the set of slopes of nonzero submodules of
`W` is bounded above. -/
theorem bddAbove_image_arakelovSlope {d : Submodule K V → ℝ} [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) :
    BddAbove (arakelovSlope d '' {U : Submodule K V | U ≠ ⊥ ∧ U ≤ W}) := by
  obtain ⟨U₀, _, _, hmax⟩ := exists_max_arakelovSlope_aux (d := d) hW
  exact ⟨arakelovSlope d U₀, by rintro _ ⟨U, ⟨hU, hUW⟩, rfl⟩; exact hmax U hU hUW⟩

/-- **Attainment of maximal Arakelov slope**: for any Arakelov degree functional `d` and `W ≠ ⊥`,
there exists a nonzero submodule `U ≤ W` attaining `maximalArakelovSlope d W`. -/
theorem exists_arakelovSlope_eq_maximalArakelovSlope {d : Submodule K V → ℝ} [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) :
    ∃ U : Submodule K V, U ≠ ⊥ ∧ U ≤ W ∧ arakelovSlope d U = maximalArakelovSlope d W := by
  obtain ⟨U₀, hU₀_ne, hU₀_le, hmax⟩ := exists_max_arakelovSlope_aux (d := d) hW
  refine ⟨U₀, hU₀_ne, hU₀_le, le_antisymm
    (le_csSup (bddAbove_image_arakelovSlope hW) ⟨U₀, ⟨hU₀_ne, hU₀_le⟩, rfl⟩)
    (csSup_le ⟨arakelovSlope d U₀, ⟨U₀, ⟨hU₀_ne, hU₀_le⟩, rfl⟩⟩ ?_)⟩
  rintro _ ⟨U, ⟨hU, hUW⟩, rfl⟩; exact hmax U hU hUW

/-- Every nonzero submodule `U ≤ W` has slope at most `maximalArakelovSlope d W`. -/
theorem arakelovSlope_le_maximalArakelovSlope {d : Submodule K V → ℝ} [IsArakelovDegree d]
    {U W : Submodule K V} (hU : U ≠ ⊥) (hUW : U ≤ W) :
    arakelovSlope d U ≤ maximalArakelovSlope d W :=
  le_csSup (bddAbove_image_arakelovSlope ((bot_lt_iff_ne_bot.mpr hU).trans_le hUW).ne')
    ⟨U, ⟨hU, hUW⟩, rfl⟩

/-- A nonzero submodule `W` is slope-semistable iff its maximal slope equals its slope. -/
theorem isSlopeSemistable_iff_maximalArakelovSlope_eq {d : Submodule K V → ℝ} [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) :
    IsSlopeSemistable d W ↔ maximalArakelovSlope d W = arakelovSlope d W :=
  ⟨fun ⟨_, hss⟩ ↦ le_antisymm (csSup_le ⟨_, ⟨W, ⟨hW, le_rfl⟩, rfl⟩⟩
      (by rintro _ ⟨U, ⟨hU, hUW⟩, rfl⟩; exact hss U hU hUW))
    (arakelovSlope_le_maximalArakelovSlope hW le_rfl),
   fun heq ↦ ⟨hW, fun U hU hUW ↦ heq ▸ arakelovSlope_le_maximalArakelovSlope hU hUW⟩⟩

private lemma finrank_map_mkQ_add_finrank {E W : Submodule K V} (hEW : E ≤ W) :
    Module.finrank K (W.map E.mkQ) + Module.finrank K E = Module.finrank K W := by
  let f : W →ₗ[K] V ⧸ E := E.mkQ.comp W.subtype
  have hker_map : (LinearMap.ker f).map W.subtype = E := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hyE, hyx⟩ ↦ hyx ▸ hyE, fun hxE ↦ ⟨⟨x, hEW hxE⟩, hxE, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rwa [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), hker_map] at hrn

private lemma finrank_map_mkQ_cast {E W : Submodule K V} (hEW : E ≤ W) :
    (Module.finrank K (W.map E.mkQ) : ℝ) = (Module.finrank K W : ℝ) - (Module.finrank K E : ℝ) :=
  eq_sub_of_add_eq (by exact_mod_cast finrank_map_mkQ_add_finrank hEW)

/-- The Arakelov slope of `W.map E.mkQ` under `quotientArakelovDegree d E` equals the relative
quotient slope `quotientArakelovSlope d E W` whenever `E < W`. -/
theorem arakelovSlope_quotientArakelovDegree_map (d : Submodule K V → ℝ) {E W : Submodule K V}
    (hEW : E < W) :
    arakelovSlope (quotientArakelovDegree d E) (W.map E.mkQ) = quotientArakelovSlope d E W := by
  rw [arakelovSlope_def, quotientArakelovDegree_map_mkQ d hEW.le, finrank_map_mkQ_cast hEW.le,
    quotientArakelovSlope_def]

/-- For an Arakelov degree functional `d`, submodule `L`, and weight `t ≥ 0`, the boosted
functional `subspaceBoostDegree d L t` is an Arakelov degree functional. -/
theorem isArakelovDegree_subspaceBoostDegree {d : Submodule K V → ℝ} [IsArakelovDegree d]
    (L : Submodule K V) {t : ℝ} (ht : 0 ≤ t) :
    IsArakelovDegree (subspaceBoostDegree d L t) where
  map_bot := subspaceBoostDegree_bot L t
  supermodular U W := by
    have hinf_eq : (U ⊓ L) ⊓ (W ⊓ L) = (U ⊓ W) ⊓ L := by ac_rfl
    have hrk_nat : Module.finrank K (U ⊓ L : Submodule K V) +
        Module.finrank K (W ⊓ L : Submodule K V) ≤
        Module.finrank K ((U ⊓ W) ⊓ L : Submodule K V) +
          Module.finrank K ((U ⊔ W) ⊓ L : Submodule K V) := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ L) (W ⊓ L)
      have hmono := Submodule.finrank_mono
        (sup_le (inf_le_inf_right L le_sup_left) (inf_le_inf_right L le_sup_right) :
          (U ⊓ L) ⊔ (W ⊓ L) ≤ (U ⊔ W) ⊓ L)
      rw [hinf_eq] at hgrass; omega
    have hrk : (Module.finrank K (U ⊓ L : Submodule K V) : ℝ) +
        (Module.finrank K (W ⊓ L : Submodule K V) : ℝ) ≤
        (Module.finrank K ((U ⊓ W) ⊓ L : Submodule K V) : ℝ) +
          (Module.finrank K ((U ⊔ W) ⊓ L : Submodule K V) : ℝ) := by exact_mod_cast hrk_nat
    have hmul := mul_le_mul_of_nonneg_left hrk ht
    have hsm := IsArakelovDegree.supermodular (d := d) U W
    simp only [subspaceBoostDegree]; linarith
  finite_ge c := by
    refine (IsArakelovDegree.finite_ge (d := d)
      (c - t * (Module.finrank K L : ℝ))).subset fun U hU ↦ ?_
    have hrk : (Module.finrank K (U ⊓ L : Submodule K V) : ℝ) ≤ (Module.finrank K L : ℝ) := by
      exact_mod_cast Submodule.finrank_mono (inf_le_right : U ⊓ L ≤ L)
    have hmul := mul_le_mul_of_nonneg_left hrk ht
    simp only [Set.mem_ofPred_eq, subspaceBoostDegree] at hU ⊢; linarith

/-! ### Existence and Uniqueness of the Maximal Destabilizing Subspace -/

private lemma deg_le_finrank_mul_maximalArakelovSlope (d : Submodule K V → ℝ) [IsArakelovDegree d]
    {U W : Submodule K V} (hUW : U ≤ W) :
    d U ≤ (Module.finrank K U : ℝ) * maximalArakelovSlope d W := by
  rcases eq_or_ne U ⊥ with rfl | hU
  · simp [IsArakelovDegree.map_bot (d := d)]
  · rw [← finrank_mul_arakelovSlope_eq d hU]
    exact mul_le_mul_of_nonneg_left (arakelovSlope_le_maximalArakelovSlope hU hUW)
      (Nat.cast_nonneg _)

private lemma arakelovSlope_sup_eq_maximalArakelovSlope {d : Submodule K V → ℝ} [IsArakelovDegree d]
    {U₁ U₂ W : Submodule K V} (hU₁ : U₁ ≠ ⊥) (hU₁W : U₁ ≤ W)
    (h₁ : arakelovSlope d U₁ = maximalArakelovSlope d W)
    (hU₂ : U₂ ≠ ⊥) (hU₂W : U₂ ≤ W) (h₂ : arakelovSlope d U₂ = maximalArakelovSlope d W) :
    arakelovSlope d (U₁ ⊔ U₂) = maximalArakelovSlope d W := by
  set μ := maximalArakelovSlope d W
  have hsup_ne : U₁ ⊔ U₂ ≠ ⊥ := ((bot_lt_iff_ne_bot.mpr hU₁).trans_le le_sup_left).ne'
  refine le_antisymm (arakelovSlope_le_maximalArakelovSlope hsup_ne (sup_le hU₁W hU₂W)) ?_
  have hd₁ : d U₁ = (Module.finrank K U₁ : ℝ) * μ := h₁ ▸ (finrank_mul_arakelovSlope_eq d hU₁).symm
  have hd₂ : d U₂ = (Module.finrank K U₂ : ℝ) * μ := h₂ ▸ (finrank_mul_arakelovSlope_eq d hU₂).symm
  have hd_inf := deg_le_finrank_mul_maximalArakelovSlope d (inf_le_left.trans hU₁W : U₁ ⊓ U₂ ≤ W)
  have hrk : ((Module.finrank K (U₁ ⊔ U₂ : Submodule K V) : ℝ) +
      (Module.finrank K (U₁ ⊓ U₂ : Submodule K V) : ℝ)) * μ =
      ((Module.finrank K U₁ : ℝ) + (Module.finrank K U₂ : ℝ)) * μ := by
    congr 1; exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  have hsm := IsArakelovDegree.supermodular (d := d) U₁ U₂
  have hd_sup : (Module.finrank K (U₁ ⊔ U₂ : Submodule K V) : ℝ) * μ ≤ d (U₁ ⊔ U₂) := by linarith
  rw [← finrank_mul_arakelovSlope_eq d hsup_ne] at hd_sup
  exact le_of_mul_le_mul_left hd_sup (finrank_pos_of_ne_bot hsup_ne)

/-- **Existence and uniqueness of the maximal destabilizing subspace**: for every nonzero
submodule `W`, there exists a unique submodule `W_des` with `W_des ≠ ⊥`, `W_des ≤ W`,
`arakelovSlope d W_des = maximalArakelovSlope d W`, and containing every nonzero `U ≤ W` of slope
`maximalArakelovSlope d W`. -/
theorem existsUnique_maximalDestabilizing (d : Submodule K V → ℝ) [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) :
    ∃! W_des : Submodule K V,
      W_des ≠ ⊥ ∧ W_des ≤ W ∧ arakelovSlope d W_des = maximalArakelovSlope d W ∧
        ∀ U : Submodule K V, U ≠ ⊥ → U ≤ W →
          arakelovSlope d U = maximalArakelovSlope d W → U ≤ W_des := by
  classical
  obtain ⟨U₀, hU₀_ne, hU₀_le, hU₀_eq⟩ := exists_arakelovSlope_eq_maximalArakelovSlope (d := d) hW
  let R : Finset ℕ := (Finset.Icc 1 (Module.finrank K W)).filter fun r ↦
    ∃ U : Submodule K V, U ≠ ⊥ ∧ U ≤ W ∧
      arakelovSlope d U = maximalArakelovSlope d W ∧ Module.finrank K U = r
  have hR_mem : Module.finrank K U₀ ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Submodule.one_le_finrank_iff.mpr hU₀_ne, Submodule.finrank_mono hU₀_le⟩,
      U₀, hU₀_ne, hU₀_le, hU₀_eq, rfl⟩
  obtain ⟨_, W_des, hW_ne, hW_le, hW_eq, hW_rk⟩ :=
    Finset.mem_filter.mp (R.max'_mem ⟨Module.finrank K U₀, hR_mem⟩)
  have hW_max : ∀ U : Submodule K V, U ≠ ⊥ → U ≤ W →
      arakelovSlope d U = maximalArakelovSlope d W → U ≤ W_des := fun U hU hUW hU_eq ↦ by
    have hsup_ne : U ⊔ W_des ≠ ⊥ := ((bot_lt_iff_ne_bot.mpr hW_ne).trans_le le_sup_right).ne'
    have hsup_le : U ⊔ W_des ≤ W := sup_le hUW hW_le
    have hsup_eq := arakelovSlope_sup_eq_maximalArakelovSlope hU hUW hU_eq hW_ne hW_le hW_eq
    have hrk_le : Module.finrank K (U ⊔ W_des : Submodule K V) ≤ Module.finrank K W_des :=
      hW_rk ▸ R.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Submodule.one_le_finrank_iff.mpr hsup_ne, Submodule.finrank_mono hsup_le⟩,
        U ⊔ W_des, hsup_ne, hsup_le, hsup_eq, rfl⟩)
    exact le_sup_left.trans (eq_of_le_of_not_lt le_sup_right fun hlt ↦
      (Submodule.finrank_lt_finrank_of_lt hlt).not_ge hrk_le).symm.le
  exact ⟨W_des, ⟨hW_ne, hW_le, hW_eq, hW_max⟩, fun W' ⟨hW'_ne, hW'_le, hW'_eq, hW'_max⟩ ↦
    le_antisymm (hW_max W' hW'_ne hW'_le hW'_eq) (hW'_max W_des hW_ne hW_le hW_eq)⟩

/-- The *maximal destabilizing subspace* of a nonzero submodule `W` with respect to an Arakelov
degree functional `d`. -/
noncomputable def maximalDestabilizing (d : Submodule K V → ℝ) [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) : Submodule K V :=
  (existsUnique_maximalDestabilizing d hW).choose

/-- Defining specification of `Submodule.maximalDestabilizing`. -/
theorem maximalDestabilizing_spec (d : Submodule K V → ℝ) [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) :
    maximalDestabilizing d hW ≠ ⊥ ∧ maximalDestabilizing d hW ≤ W ∧
      arakelovSlope d (maximalDestabilizing d hW) = maximalArakelovSlope d W ∧
      ∀ U : Submodule K V, U ≠ ⊥ → U ≤ W →
        arakelovSlope d U = maximalArakelovSlope d W → U ≤ maximalDestabilizing d hW :=
  (existsUnique_maximalDestabilizing d hW).choose_spec.1

/-- The maximal destabilizing subspace of a nonzero submodule `W` is nonzero. -/
theorem maximalDestabilizing_ne_bot (d : Submodule K V → ℝ) [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) : maximalDestabilizing d hW ≠ ⊥ :=
  (maximalDestabilizing_spec d hW).1

/-- The maximal destabilizing subspace of `W` is contained in `W`. -/
theorem maximalDestabilizing_le (d : Submodule K V → ℝ) [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) : maximalDestabilizing d hW ≤ W :=
  (maximalDestabilizing_spec d hW).2.1

/-- The maximal destabilizing subspace of `W` attains `maximalArakelovSlope d W`. -/
@[simp, grind =]
theorem arakelovSlope_maximalDestabilizing (d : Submodule K V → ℝ) [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) :
    arakelovSlope d (maximalDestabilizing d hW) = maximalArakelovSlope d W :=
  (maximalDestabilizing_spec d hW).2.2.1

/-- Every nonzero submodule `U ≤ W` attaining `maximalArakelovSlope d W` is contained in
`maximalDestabilizing d hW`. -/
theorem le_maximalDestabilizing_of_arakelovSlope_eq {d : Submodule K V → ℝ} [IsArakelovDegree d]
    {W U : Submodule K V} (hW : W ≠ ⊥) (hU : U ≠ ⊥) (hUW : U ≤ W)
    (hslope : arakelovSlope d U = maximalArakelovSlope d W) : U ≤ maximalDestabilizing d hW :=
  (maximalDestabilizing_spec d hW).2.2.2 U hU hUW hslope

/-- Uniqueness characterization of `Submodule.maximalDestabilizing`. -/
theorem maximalDestabilizing_eq {d : Submodule K V → ℝ} [IsArakelovDegree d]
    {W W' : Submodule K V} (hW : W ≠ ⊥) (hW'_ne : W' ≠ ⊥) (hW'_le : W' ≤ W)
    (hW'_slope : arakelovSlope d W' = maximalArakelovSlope d W)
    (hW'_max : ∀ U : Submodule K V, U ≠ ⊥ → U ≤ W →
      arakelovSlope d U = maximalArakelovSlope d W → U ≤ W') :
    maximalDestabilizing d hW = W' :=
  ((existsUnique_maximalDestabilizing d hW).choose_spec.2 W'
    ⟨hW'_ne, hW'_le, hW'_slope, hW'_max⟩).symm

/-- The maximal destabilizing subspace `maximalDestabilizing d hW` is slope-semistable. -/
theorem isSlopeSemistable_maximalDestabilizing (d : Submodule K V → ℝ) [IsArakelovDegree d]
    {W : Submodule K V} (hW : W ≠ ⊥) : IsSlopeSemistable d (maximalDestabilizing d hW) :=
  ⟨maximalDestabilizing_ne_bot d hW, fun U hU hU_le ↦
    (arakelovSlope_maximalDestabilizing d hW).symm ▸
      arakelovSlope_le_maximalArakelovSlope (U := U) hU
        (hU_le.trans (maximalDestabilizing_le d hW))⟩

/-- Every submodule `F` strictly larger than `maximalDestabilizing d hW` inside `W` has quotient
slope strictly smaller than the slope of `maximalDestabilizing d hW`. -/
theorem quotientArakelovSlope_maximalDestabilizing_lt {d : Submodule K V → ℝ} [IsArakelovDegree d]
    {W F : Submodule K V} (hW : W ≠ ⊥)
    (hWF : maximalDestabilizing d hW < F) (hFW : F ≤ W) :
    quotientArakelovSlope d (maximalDestabilizing d hW) F <
      arakelovSlope d (maximalDestabilizing d hW) := by
  have hF_ne : F ≠ ⊥ := ((bot_lt_iff_ne_bot.mpr (maximalDestabilizing_ne_bot d hW)).trans hWF).ne'
  have hF_lt : arakelovSlope d F < arakelovSlope d (maximalDestabilizing d hW) := by
    rw [arakelovSlope_maximalDestabilizing d hW]
    exact lt_of_le_of_ne (arakelovSlope_le_maximalArakelovSlope hF_ne hFW) fun heq ↦
      hWF.not_ge (le_maximalDestabilizing_of_arakelovSlope_eq hW hF_ne hFW heq)
  exact lt_of_not_ge fun hge ↦ hF_lt.not_ge
    ((arakelovSlope_le_quotientArakelovSlope_iff (maximalDestabilizing_ne_bot d hW) hWF).mp hge)

end FiniteDimensional

end DivisionRing

end Submodule
