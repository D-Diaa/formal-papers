module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.LimitingMixed
public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.NodalCurve
public import PaperLib.Geometry.Hodge.RealSplitting.Operator
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import TauCeti.Geometry.Hodge.WeightOne.Standard
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Opposite Filtrations, Filtration Convolutions, and Unipotent Period Orbits

This module develops opposite filtrations, filtration convolutions, mixed Tate mixed Hodge
structures, Pearlstein–Fernandez opposite filtrations (`conjWeightFiltration` and
`pearlsteinOppositeFiltration`), unique unipotent period representations via `IsNilpotent.log`,
Deligne-bigrading `Q_ℂ`-orthogonality, and the nilpotent-orbit-invariant convolution formula on
polarized limiting mixed Hodge structures.

## Main declarations

* `TauCeti.Hodge.IsOppositeFiltration`, `TauCeti.Hodge.oppositePiece`,
  `TauCeti.Hodge.IsOppositeDecreasingFiltration`, `TauCeti.Hodge.filtrationConv`:
  opposite decreasing/increasing filtrations, induced grading slices `F^p ⊓ U_p`, and filtration
  convolution `(A * B)_q = ⨆ r, A_r ⊓ B_{q - r}`.
* `TauCeti.Hodge.MixedHodgeStructure.IsMixedTate`,
  `TauCeti.Hodge.MixedHodgeStructure.conjWeightFiltration`,
  `TauCeti.Hodge.MixedHodgeStructure.isOppositeFiltration_F_conjWeightFiltration`:
  mixed Tate mixed Hodge structures and the unconditional conjugate-weight opposite filtration
  `Ū_q = ⨆ k, conjF^{k - q} ⊓ W_k`.
* `TauCeti.Hodge.MixedHodgeStructure.pearlsteinOppositeFiltration`,
  `TauCeti.Hodge.MixedHodgeStructure.pearlsteinMinusSubspace`,
  `TauCeti.Hodge.MixedHodgeStructure.conjDualFiltration`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.deligneSplitting_orthogonal_of_ne`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.pearlsteinOppositeFiltration_eq_filtrationConv`:
  Pearlstein–Fernandez opposite filtration `U'_p = ⨆_{a ≤ p, q} I^{a,q}`, unique unipotent period
  representation, Deligne-splitting `Q_ℂ`-orthogonality, and the nilpotent-orbit-invariant
  convolution identity `U' = conjDualFiltration Q w * WC`.
-/

public section

open scoped ComplexOrder DirectSum Nat TensorProduct

namespace TauCeti.Hodge

/-! ### 1. Opposite filtrations and filtration convolution -/

section OppositeFiltration

variable {R M : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- The `p`-th grading slice `F p ⊓ U p` cut out by a decreasing filtration `F` and an increasing
filtration `U`. -/
def oppositePiece (F U : ℤ → Submodule R M) (p : ℤ) : Submodule R M :=
  F p ⊓ U p

/-- Definitional formula for `oppositePiece`. -/
theorem oppositePiece_def (F U : ℤ → Submodule R M) (p : ℤ) :
    oppositePiece F U p = F p ⊓ U p := by rw [oppositePiece]

/-- Membership in `oppositePiece F U p` holds iff the vector lies in both `F p` and `U p`. -/
@[simp, grind =]
theorem mem_oppositePiece_iff (F U : ℤ → Submodule R M) (p : ℤ) (x : M) :
    x ∈ oppositePiece F U p ↔ x ∈ F p ∧ x ∈ U p := by
  rw [oppositePiece_def, Submodule.mem_inf]

/-- Convolution `(A * B)_q = ⨆ r : ℤ, A r ⊓ B (q - r)` of two `ℤ`-indexed submodule families. -/
def filtrationConv (A B : ℤ → Submodule R M) (q : ℤ) : Submodule R M :=
  ⨆ r : ℤ, A r ⊓ B (q - r)

/-- Definitional formula for `filtrationConv`. -/
theorem filtrationConv_def (A B : ℤ → Submodule R M) (q : ℤ) :
    filtrationConv A B q = ⨆ r : ℤ, A r ⊓ B (q - r) := by rw [filtrationConv]

/-- Filtration convolution is commutative: `filtrationConv A B = filtrationConv B A`. -/
theorem filtrationConv_comm (A B : ℤ → Submodule R M) :
    filtrationConv A B = filtrationConv B A := by
  funext q
  rw [filtrationConv_def, filtrationConv_def]
  refine le_antisymm (iSup_le fun r ↦ ?_) (iSup_le fun r ↦ ?_)
  · refine le_iSup_of_le (q - r) ?_
    rw [inf_comm, sub_sub_cancel]
  · refine le_iSup_of_le (q - r) ?_
    rw [inf_comm, sub_sub_cancel]

/-- Monotonicity of `B` makes `filtrationConv A B` monotone. -/
theorem filtrationConv_mono_right (A : ℤ → Submodule R M) {B : ℤ → Submodule R M}
    (hB : Monotone B) : Monotone (filtrationConv A B) := fun _ _ _ ↦ by
  rw [filtrationConv_def, filtrationConv_def]
  exact iSup_mono fun _ ↦ inf_le_inf_left _ (hB (by omega))

/-- Monotonicity of `A` makes `filtrationConv A B` monotone. -/
theorem filtrationConv_mono_left {A : ℤ → Submodule R M} (hA : Monotone A)
    (B : ℤ → Submodule R M) : Monotone (filtrationConv A B) := by
  rw [filtrationConv_comm]
  exact filtrationConv_mono_right B hA

/-- Convolution of two monotone submodule filtrations is monotone. -/
theorem filtrationConv_monotone {A B : ℤ → Submodule R M}
    (hA : Monotone A) (hB : Monotone B) : Monotone (filtrationConv A B) :=
  fun _ _ _ ↦ by
    rw [filtrationConv_def, filtrationConv_def]
    exact iSup_mono fun _ ↦ inf_le_inf (hA le_rfl) (hB (by omega))

end Semiring

section Ring

variable [Ring R] [AddCommGroup M] [Module R M]

/-- A decreasing filtration `F` and an increasing filtration `U` on `M` are **opposite** if `F` is
antitone, `U` is monotone, and `M = F p ⊕ U (p - 1)` (`IsCompl (F p) (U (p - 1))`) for every
`p : ℤ`. -/
def IsOppositeFiltration (F U : ℤ → Submodule R M) : Prop :=
  Antitone F ∧ Monotone U ∧ ∀ p : ℤ, IsCompl (F p) (U (p - 1))

/-- Characterization of `IsOppositeFiltration F U`. -/
@[simp, grind =]
theorem isOppositeFiltration_iff {F U : ℤ → Submodule R M} :
    IsOppositeFiltration F U ↔ Antitone F ∧ Monotone U ∧ ∀ p : ℤ, IsCompl (F p) (U (p - 1)) := by
  rw [IsOppositeFiltration]

namespace IsOppositeFiltration

variable {F U : ℤ → Submodule R M}

/-- The first filtration of an opposite pair is antitone. -/
theorem antitone_left (h : IsOppositeFiltration F U) : Antitone F := h.1

/-- The second filtration of an opposite pair is monotone. -/
theorem monotone_right (h : IsOppositeFiltration F U) : Monotone U := h.2.1

/-- At every degree `p`, `F p` and `U (p - 1)` are complementary submodules. -/
theorem isCompl (h : IsOppositeFiltration F U) (p : ℤ) : IsCompl (F p) (U (p - 1)) := h.2.2 p

/-- When `F a = ⊤`, the opposite step `U (a - 1)` vanishes. -/
theorem U_pred_eq_bot_of_F_eq_top (h : IsOppositeFiltration F U) {a : ℤ} (ha : F a = ⊤) :
    U (a - 1) = ⊥ := by
  have hc := h.isCompl a
  rw [ha] at hc
  exact disjoint_top.mp hc.disjoint.symm

/-- When `F b = ⊥`, the opposite step `U (b - 1)` is `⊤`. -/
theorem U_pred_eq_top_of_F_eq_bot (h : IsOppositeFiltration F U) {b : ℤ} (hb : F b = ⊥) :
    U (b - 1) = ⊤ := by
  have hc := h.isCompl b
  rw [hb, isCompl_iff, codisjoint_iff, bot_sup_eq] at hc
  exact hc.2

/-- Inside `F p`, the next step `F (p + 1)` and `oppositePiece F U p` span `F p`. -/
theorem F_succ_sup_oppositePiece (h : IsOppositeFiltration F U) (p : ℤ) :
    F (p + 1) ⊔ oppositePiece F U p = F p := by
  have hc : F (p + 1) ⊔ U p = ⊤ := by
    simpa only [add_sub_cancel_right] using (h.isCompl (p + 1)).sup_eq_top
  calc
    F (p + 1) ⊔ oppositePiece F U p = F (p + 1) ⊔ U p ⊓ F p := by
      rw [oppositePiece_def, inf_comm]
    _ = (F (p + 1) ⊔ U p) ⊓ F p := (sup_inf_assoc_of_le (U p) (h.antitone_left (by omega))).symm
    _ = F p := by rw [hc, top_inf_eq]

/-- `F (p + 1)` and `oppositePiece F U p` are disjoint. -/
theorem disjoint_F_succ_oppositePiece (h : IsOppositeFiltration F U) (p : ℤ) :
    Disjoint (F (p + 1)) (oppositePiece F U p) := by
  have hd : Disjoint (F (p + 1)) (U p) := by
    simpa only [add_sub_cancel_right] using (h.isCompl (p + 1)).disjoint
  rw [oppositePiece_def]
  exact hd.mono_right inf_le_right

/-- Inside `F p`, `F (p + 1)` and `oppositePiece F U p` are complementary submodules. -/
theorem isCompl_submoduleOf_F_oppositePiece (h : IsOppositeFiltration F U) (p : ℤ) :
    IsCompl ((F (p + 1)).submoduleOf (F p)) ((oppositePiece F U p).submoduleOf (F p)) := by
  have h1 : F (p + 1) ≤ F p := h.antitone_left (by omega)
  have h2 : oppositePiece F U p ≤ F p := by rw [oppositePiece_def]; exact inf_le_left
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
  · apply Submodule.map_injective_of_injective (F p).injective_subtype
    rw [Submodule.map_inf _ (F p).injective_subtype, Submodule.map_bot, Submodule.submoduleOf,
      Submodule.submoduleOf, Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_of_le_right h1, inf_of_le_right h2]
    exact (h.disjoint_F_succ_oppositePiece p).eq_bot
  · apply Submodule.map_injective_of_injective (F p).injective_subtype
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype, Submodule.submoduleOf,
      Submodule.submoduleOf, Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_of_le_right h1, inf_of_le_right h2]
    exact h.F_succ_sup_oppositePiece p

/-- Inside `U p`, `U (p - 1)` and `oppositePiece F U p` span `U p`. -/
theorem U_pred_sup_oppositePiece (h : IsOppositeFiltration F U) (p : ℤ) :
    U (p - 1) ⊔ oppositePiece F U p = U p := by
  have hc : U (p - 1) ⊔ F p = ⊤ := by rw [sup_comm]; exact (h.isCompl p).sup_eq_top
  calc
    U (p - 1) ⊔ oppositePiece F U p = U (p - 1) ⊔ F p ⊓ U p := by rw [oppositePiece_def]
    _ = (U (p - 1) ⊔ F p) ⊓ U p := (sup_inf_assoc_of_le (F p) (h.monotone_right (by omega))).symm
    _ = U p := by rw [hc, top_inf_eq]

/-- `U (p - 1)` and `oppositePiece F U p` are disjoint. -/
theorem disjoint_U_pred_oppositePiece (h : IsOppositeFiltration F U) (p : ℤ) :
    Disjoint (U (p - 1)) (oppositePiece F U p) := by
  rw [oppositePiece_def]
  exact (h.isCompl p).symm.disjoint.mono_right inf_le_left

/-- Inside `U p`, `U (p - 1)` and `oppositePiece F U p` are complementary submodules. -/
theorem isCompl_submoduleOf_U_oppositePiece (h : IsOppositeFiltration F U) (p : ℤ) :
    IsCompl ((U (p - 1)).submoduleOf (U p)) ((oppositePiece F U p).submoduleOf (U p)) := by
  have h1 : U (p - 1) ≤ U p := h.monotone_right (by omega)
  have h2 : oppositePiece F U p ≤ U p := by rw [oppositePiece_def]; exact inf_le_right
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
  · apply Submodule.map_injective_of_injective (U p).injective_subtype
    rw [Submodule.map_inf _ (U p).injective_subtype, Submodule.map_bot, Submodule.submoduleOf,
      Submodule.submoduleOf, Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_of_le_right h1, inf_of_le_right h2]
    exact (h.disjoint_U_pred_oppositePiece p).eq_bot
  · apply Submodule.map_injective_of_injective (U p).injective_subtype
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype, Submodule.submoduleOf,
      Submodule.submoduleOf, Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_of_le_right h1, inf_of_le_right h2]
    exact h.U_pred_sup_oppositePiece p

/-- `oppositePiece F U p` is complementary in `M` to `U (p - 1) ⊔ F (p + 1)`. -/
theorem isCompl_oppositePiece_U_sup_F (h : IsOppositeFiltration F U) (p : ℤ) :
    IsCompl (oppositePiece F U p) (U (p - 1) ⊔ F (p + 1)) := by
  have hd : Disjoint (oppositePiece F U p) (F (p + 1)) :=
    (h.disjoint_F_succ_oppositePiece p).symm
  have hc : IsCompl (oppositePiece F U p ⊔ F (p + 1)) (U (p - 1)) := by
    rw [sup_comm, h.F_succ_sup_oppositePiece p]
    exact h.isCompl p
  simpa only [sup_comm] using hd.isCompl_sup_right_of_isCompl_sup_left hc

/-- The grading slices `oppositePiece F U` of an opposite filtration pair are independent. -/
theorem iSupIndep_oppositePiece (h : IsOppositeFiltration F U) :
    iSupIndep (oppositePiece F U) := by
  intro p
  refine (h.isCompl_oppositePiece_U_sup_F p).disjoint.mono_right (iSup₂_le fun q hqp ↦ ?_)
  rw [oppositePiece_def]
  rcases lt_or_gt_of_ne hqp with hlt | hgt
  · exact (inf_le_right.trans (h.monotone_right (by omega))).trans le_sup_left
  · exact (inf_le_left.trans (h.antitone_left (by omega))).trans le_sup_right

/-- When `F` is separated (`∃ b, F b = ⊥`), `F p = ⨆ q ≥ p, oppositePiece F U q`. -/
theorem F_eq_iSup_oppositePiece (h : IsOppositeFiltration F U) (hb : ∃ b, F b = ⊥) (p : ℤ) :
    F p = ⨆ (q : ℤ) (_ : p ≤ q), oppositePiece F U q := by
  refine le_antisymm ?_ (iSup₂_le fun q hpq ↦ ?_)
  · obtain ⟨b, hb₀⟩ := hb
    have hc : F (max p b) = ⊥ := le_bot_iff.1 ((h.antitone_left (le_max_right p b)).trans_eq hb₀)
    refine Int.leInductionDown (m := max p b)
      (motive := fun q _ ↦ F q ≤ ⨆ (r : ℤ) (_ : q ≤ r), oppositePiece F U r)
      (by rw [hc]; exact bot_le) (fun q _ ih ↦ ?_) p (le_max_left p b)
    rw [← h.F_succ_sup_oppositePiece (q - 1), sub_add_cancel]
    exact sup_le (ih.trans (iSup₂_mono' fun r hqr ↦ ⟨r, by omega, le_rfl⟩))
      (le_iSup₂_of_le (q - 1) le_rfl le_rfl)
  · rw [oppositePiece_def]
    exact inf_le_left.trans (h.antitone_left hpq)

/-- When `F` is exhaustive (`∃ a, F a = ⊤`), `U p = ⨆ q ≤ p, oppositePiece F U q`. -/
theorem U_eq_iSup_oppositePiece (h : IsOppositeFiltration F U) (ha : ∃ a, F a = ⊤) (p : ℤ) :
    U p = ⨆ (q : ℤ) (_ : q ≤ p), oppositePiece F U q := by
  refine le_antisymm ?_ (iSup₂_le fun q hqp ↦ ?_)
  · obtain ⟨a, ha₀⟩ := ha
    have hc : U (min p (a - 1)) = ⊥ := le_bot_iff.1
      ((h.monotone_right (min_le_right p (a - 1))).trans_eq (h.U_pred_eq_bot_of_F_eq_top ha₀))
    refine Int.leInduction (m := min p (a - 1))
      (motive := fun q _ ↦ U q ≤ ⨆ (r : ℤ) (_ : r ≤ q), oppositePiece F U r)
      (by rw [hc]; exact bot_le) (fun q _ ih ↦ ?_) p (min_le_left p (a - 1))
    rw [← h.U_pred_sup_oppositePiece (q + 1), add_sub_cancel_right]
    exact sup_le (ih.trans (iSup₂_mono' fun r hrq ↦ ⟨r, by omega, le_rfl⟩))
      (le_iSup₂_of_le (q + 1) le_rfl le_rfl)
  · rw [oppositePiece_def]
    exact inf_le_right.trans (h.monotone_right hqp)

/-- When `F` is bounded (`(∃ a, F a = ⊤) ∧ (∃ b, F b = ⊥)`), `oppositePiece F U` forms an internal
direct sum decomposition of `M`. -/
theorem isInternal_oppositePiece (h : IsOppositeFiltration F U)
    (hF : (∃ a, F a = ⊤) ∧ (∃ b, F b = ⊥)) :
    DirectSum.IsInternal (oppositePiece F U) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.iSupIndep_oppositePiece ?_
  obtain ⟨⟨a, ha⟩, hb⟩ := hF
  refine top_unique ?_
  rw [← ha, h.F_eq_iSup_oppositePiece hb a]
  exact iSup₂_le fun q _ ↦ le_iSup (oppositePiece F U) q

end IsOppositeFiltration

/-- Two decreasing filtrations `F` and `G` are **`k`-opposite** (`k : ℤ`) if `F` is opposite to the
increasing filtration `q ↦ G (k - q)`. -/
def IsOppositeDecreasingFiltration (F G : ℤ → Submodule R M) (k : ℤ) : Prop :=
  IsOppositeFiltration F (fun q ↦ G (k - q))

/-- Definitional unfolding of `IsOppositeDecreasingFiltration`. -/
theorem isOppositeDecreasingFiltration_def (F G : ℤ → Submodule R M) (k : ℤ) :
    IsOppositeDecreasingFiltration F G k = IsOppositeFiltration F (fun q ↦ G (k - q)) := by
  rw [IsOppositeDecreasingFiltration]

/-- Characterization of `IsOppositeDecreasingFiltration F G k` in terms of `Antitone F`,
`Antitone G`, and `IsCompl (F p) (G (k + 1 - p))`. -/
@[simp, grind =]
theorem isOppositeDecreasingFiltration_iff {F G : ℤ → Submodule R M} {k : ℤ} :
    IsOppositeDecreasingFiltration F G k ↔
      Antitone F ∧ Antitone G ∧ ∀ p : ℤ, IsCompl (F p) (G (k + 1 - p)) := by
  rw [isOppositeDecreasingFiltration_def, isOppositeFiltration_iff]
  refine and_congr_right' (and_congr ?_ (forall_congr' fun p ↦ ?_))
  · refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ h (by omega)⟩
    have := h (show k - b ≤ k - a by omega)
    simpa only [sub_sub_cancel] using this
  · rw [show k - (p - 1) = k + 1 - p by omega]

end Ring

/-- The Hodge filtration `hs.F` and conjugate filtration `hs.conjF` of a pure weight-`k` Hodge
structure are `k`-opposite decreasing filtrations. -/
theorem HodgeStructureOn.isOppositeDecreasingFiltration {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ω : Conjugation W} {k : ℤ} (hs : HodgeStructureOn W ω k) :
    IsOppositeDecreasingFiltration hs.F hs.conjF k :=
  isOppositeDecreasingFiltration_iff.2 ⟨hs.F_antitone, hs.conjF_antitone, hs.isCompl_F_conjF⟩

end OppositeFiltration

/-! ### 2. Mixed Tate MHS and unpolarized conjugate-weight opposite filtration -/

section MixedTateAndConjWeight

universe u v w
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

namespace MixedHodgeStructure

/-- A mixed Hodge structure `mhs` is **mixed Tate** (or **Hodge–Tate**) if its Deligne bigrading
`I^{p,q}` vanishes off the diagonal `p = q`. -/
def IsMixedTate (mhs : MixedHodgeStructure hℚ hℂ) : Prop :=
  ∀ p q : ℤ, p ≠ q → mhs.deligneSplitting p q = ⊥

/-- Unfolded characterization of `MixedHodgeStructure.IsMixedTate`. -/
@[simp, grind =]
theorem isMixedTate_iff {mhs : MixedHodgeStructure hℚ hℂ} :
    mhs.IsMixedTate ↔ ∀ p q : ℤ, p ≠ q → mhs.deligneSplitting p q = ⊥ := by rw [IsMixedTate]

/-- A Deligne bigrading piece `I^{p,q}` vanishes iff the corresponding pure Hodge component
`H^{p,q}` of `Gr^W_{p+q}` vanishes. -/
theorem deligneSplitting_eq_bot_iff_piece_eq_bot (mhs : MixedHodgeStructure hℚ hℂ) (p q : ℤ) :
    mhs.deligneSplitting p q = ⊥ ↔
      (mhs.complexGradedHodgeStructure (p + q)).piece p = ⊥ := by
  rw [← mhs.map_deligneSplitting_eq_piece p q]
  refine ⟨fun h ↦ ?_, fun h ↦ (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_⟩
  · rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨y, hyW⟩, hy, rfl⟩
    rw [h, Submodule.submoduleOf] at hy
    have hy0 : y = 0 := (Submodule.mem_bot ℂ).1 hy
    subst hy0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact zero_mem _
  · have hxW : x ∈ mhs.WC (p + q) := mhs.deligneSplitting_le_WC p q hx
    have hmk : (((mhs.WC (p + q - 1)).submoduleOf (mhs.WC (p + q))).mkQ ⟨x, hxW⟩) ∈
        (((mhs.deligneSplitting p q).submoduleOf (mhs.WC (p + q))).map
          ((mhs.WC (p + q - 1)).submoduleOf (mhs.WC (p + q))).mkQ) :=
      ⟨⟨x, hxW⟩, hx, rfl⟩
    rw [h, Submodule.mem_bot, Submodule.mkQ_apply] at hmk
    have hxW1 : x ∈ mhs.WC (p + q - 1) :=
      (weightGradedComplex_mk_eq_zero_iff mhs.WC (p + q) ⟨x, hxW⟩).1 hmk
    exact (Submodule.mem_bot ℂ).1 ((mhs.deligneSplitting_disjoint_WC p q).le_bot ⟨hx, hxW1⟩)

/-- **Graded characterization of mixed Tate structures**: `mhs` is mixed Tate iff all odd
weight-graded pieces vanish and each even weight-graded piece `Gr^W_{2p}` is concentrated in Hodge
bidegree `(p, p)`. -/
theorem isMixedTate_iff_graded (mhs : MixedHodgeStructure hℚ hℂ) :
    mhs.IsMixedTate ↔
      (∀ k : ℤ, Odd k → Subsingleton (weightGradedComplex mhs.WC k)) ∧
        (∀ p q : ℤ, p ≠ q → (mhs.complexGradedHodgeStructure (2 * p)).piece q = ⊥) := by
  rw [isMixedTate_iff]
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, fun p q hpq ↦ ?_⟩, fun ⟨hodd, heven⟩ p q hpq ↦ ?_⟩
  · have htop : (⊤ : Submodule ℂ (weightGradedComplex mhs.WC k)) = ⊥ := by
      rw [← (mhs.complexGradedHodgeStructure k).iSup_piece_eq_top, iSup_eq_bot]
      intro r
      have hr : r + (k - r) = k := by omega
      have hne : r ≠ k - r := by rintro heq; obtain ⟨m, rfl⟩ := hk; omega
      rw [← hr, ← mhs.deligneSplitting_eq_bot_iff_piece_eq_bot r (k - r)]
      exact h r (k - r) hne
    refine ⟨fun u v ↦ ?_⟩
    have hu : u ∈ (⊤ : Submodule ℂ (weightGradedComplex mhs.WC k)) := Submodule.mem_top
    have hv : v ∈ (⊤ : Submodule ℂ (weightGradedComplex mhs.WC k)) := Submodule.mem_top
    rw [htop, Submodule.mem_bot] at hu hv
    rw [hu, hv]
  · have hsum : q + (2 * p - q) = 2 * p := by omega
    rw [← hsum, ← mhs.deligneSplitting_eq_bot_iff_piece_eq_bot q (2 * p - q)]
    exact h q (2 * p - q) (by omega)
  · rw [mhs.deligneSplitting_eq_bot_iff_piece_eq_bot p q]
    rcases Int.even_or_odd (p + q) with ⟨r, hr⟩ | ho
    · have h2r : p + q = 2 * r := by omega
      rw [h2r]
      exact heven r p (by omega)
    · have := hodd (p + q) ho
      exact Subsingleton.elim _ _

/-- For a mixed Tate structure, the diagonal Deligne piece `I^{p,p}` equals `W_{2p} ⊓ F^p`. -/
theorem deligneSplitting_diag_eq_WC_inf_F_of_isMixedTate {mhs : MixedHodgeStructure hℚ hℂ}
    (h : mhs.IsMixedTate) (p : ℤ) :
    mhs.deligneSplitting p p = mhs.WC (2 * p) ⊓ mhs.F p := by
  rw [inf_comm, mhs.F_inf_WC_eq_iSup_deligneSplitting p (2 * p)]
  refine le_antisymm (le_iSup₂_of_le (p, p) ⟨le_rfl, by omega⟩ le_rfl) (iSup₂_le fun rs hrs ↦ ?_)
  by_cases heq : rs.1 = rs.2
  · have hp1 : rs.1 = p := by omega
    have hp2 : rs.2 = p := by omega
    rw [hp1, hp2]
  · rw [h rs.1 rs.2 heq]
    exact bot_le

/-- For a mixed Tate structure, the subspaces `W_{2p} ⊓ F^p` (`p : ℤ`) form an internal direct sum
of `Vℂ`. -/
theorem isInternal_WC_inf_F_of_isMixedTate {mhs : MixedHodgeStructure hℚ hℂ}
    (h : mhs.IsMixedTate) :
    DirectSum.IsInternal (fun p : ℤ ↦ mhs.WC (2 * p) ⊓ mhs.F p) := by
  classical
  have hfun : (fun p : ℤ ↦ mhs.WC (2 * p) ⊓ mhs.F p) = fun p ↦ mhs.deligneSplitting p p :=
    funext fun p ↦ (mhs.deligneSplitting_diag_eq_WC_inf_F_of_isMixedTate h p).symm
  rw [hfun]
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro p
    have hind := mhs.iSupIndep_deligneSplittingFamily (p, p)
    rw [deligneSplittingFamily_apply] at hind
    refine hind.mono_right (iSup₂_le fun q hqp ↦ ?_)
    exact le_iSup₂_of_le (q, q) (fun h' ↦ hqp (Prod.mk.inj h').1)
      (by rw [deligneSplittingFamily_apply])
  · refine top_unique ?_
    rw [← mhs.iSup_deligneSplittingFamily_eq_top]
    refine iSup_le fun rs ↦ ?_
    by_cases heq : rs.1 = rs.2
    · rw [deligneSplittingFamily_apply, ← heq]
      exact le_iSup (fun p : ℤ ↦ mhs.deligneSplitting p p) rs.1
    · rw [deligneSplittingFamily_apply, h rs.1 rs.2 heq]
      exact bot_le

/-- For a mixed Tate structure, `F` and the re-indexed weight filtration `p ↦ W_{2p}` are opposite
filtrations (`Vℂ = F^p ⊕ W_{2p - 2}`). -/
theorem isOppositeFiltration_F_WC_two_mul_of_isMixedTate {mhs : MixedHodgeStructure hℚ hℂ}
    (h : mhs.IsMixedTate) :
    IsOppositeFiltration mhs.F (fun p ↦ mhs.WC (2 * p)) := by
  refine ⟨mhs.F_antitone, fun a b hab ↦ mhs.WC_monotone (by omega), fun p ↦ ?_⟩
  have hdisj : mhs.F p ⊓ mhs.WC (2 * (p - 1)) = ⊥ := by
    rw [mhs.F_inf_WC_eq_iSup_deligneSplitting p (2 * (p - 1)), iSup_eq_bot]
    rintro rs; rw [iSup_eq_bot]; rintro ⟨h1, h2⟩
    exact h rs.1 rs.2 (by omega)
  refine ⟨disjoint_iff.2 hdisj, codisjoint_iff.2 (top_unique ?_)⟩
  rw [← mhs.iSup_deligneSplittingFamily_eq_top]
  refine iSup_le fun rs ↦ ?_
  by_cases heq : rs.1 = rs.2
  · rw [deligneSplittingFamily_apply, ← heq]
    rcases le_or_gt p rs.1 with hp | hp
    · exact ((mhs.deligneSplitting_le_F rs.1 rs.1).trans (mhs.F_antitone hp)).trans le_sup_left
    · exact ((mhs.deligneSplitting_le_WC rs.1 rs.1).trans
        (mhs.WC_monotone (by omega))).trans le_sup_right
  · rw [deligneSplittingFamily_apply, h rs.1 rs.2 heq]
    exact bot_le

/-- **Pearlstein–Fernandez conjugate-weight opposite filtration**:
`Ū_q = ⨆ k : ℤ, conjF (k - q) ⊓ WC k`. -/
noncomputable def conjWeightFiltration (mhs : MixedHodgeStructure hℚ hℂ) (q : ℤ) :
    Submodule ℂ Vℂ :=
  ⨆ k : ℤ, mhs.conjF (k - q) ⊓ mhs.WC k

/-- Definitional formula for `MixedHodgeStructure.conjWeightFiltration`. -/
theorem conjWeightFiltration_def (mhs : MixedHodgeStructure hℚ hℂ) (q : ℤ) :
    mhs.conjWeightFiltration q = ⨆ k : ℤ, mhs.conjF (k - q) ⊓ mhs.WC k := by
  rw [conjWeightFiltration]

/-- `conjWeightFiltration` is the filtration convolution of `WC` with `r ↦ conjF (-r)`. -/
theorem conjWeightFiltration_eq_filtrationConv (mhs : MixedHodgeStructure hℚ hℂ) :
    mhs.conjWeightFiltration = filtrationConv mhs.WC (fun r ↦ mhs.conjF (-r)) := by
  funext q
  rw [conjWeightFiltration_def, filtrationConv_def]
  refine iSup_congr fun k ↦ ?_
  rw [inf_comm, neg_sub]

/-- `conjWeightFiltration` is monotone. -/
theorem conjWeightFiltration_monotone (mhs : MixedHodgeStructure hℚ hℂ) :
    Monotone mhs.conjWeightFiltration := by
  rw [conjWeightFiltration_eq_filtrationConv]
  exact filtrationConv_monotone mhs.WC_monotone fun a b hab ↦ mhs.conjF_antitone (by omega)

private noncomputable def conjWeightTrunc (mhs : MixedHodgeStructure hℚ hℂ) (p m : ℤ) :
    Submodule ℂ Vℂ :=
  ⨆ (k : ℤ) (_ : k ≤ m), mhs.conjF (k + 1 - p) ⊓ mhs.WC k

private lemma conjWeightTrunc_le_WC (mhs : MixedHodgeStructure hℚ hℂ) (p m : ℤ) :
    mhs.conjWeightTrunc p m ≤ mhs.WC m :=
  iSup₂_le fun _ hkm ↦ inf_le_right.trans (mhs.WC_monotone hkm)

private lemma conjWeightTrunc_succ (mhs : MixedHodgeStructure hℚ hℂ) (p m : ℤ) :
    mhs.conjWeightTrunc p (m + 1) =
      mhs.conjWeightTrunc p m ⊔ (mhs.conjF (m + 2 - p) ⊓ mhs.WC (m + 1)) := by
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_)
    (sup_le (iSup₂_mono' fun k hk ↦ ⟨k, by omega, le_rfl⟩)
      (le_iSup₂_of_le (m + 1) le_rfl (le_of_eq (by congr 2; omega))))
  rcases lt_or_eq_of_le hk with hlt | rfl
  · exact le_sup_of_le_left (le_iSup₂_of_le k (by omega) le_rfl)
  · exact le_sup_of_le_right (le_of_eq (by congr 2; omega))

private lemma mem_WC_sub_one_of_opposed_graded (mhs : MixedHodgeStructure hℚ hℂ) (m p : ℤ)
    {x : Vℂ} (hxW : x ∈ mhs.WC m) (hxF : x ∈ mhs.F p)
    (hxC : x ∈ mhs.conjF (m + 1 - p) ⊔ mhs.WC (m - 1)) : x ∈ mhs.WC (m - 1) := by
  obtain ⟨c, hc, w, hw, hcw⟩ := Submodule.mem_sup.1 hxC
  have hcW : c ∈ mhs.WC m := by
    have hcx : c = x - w := by rw [← hcw]; abel
    rw [hcx]; exact sub_mem hxW (mhs.WC_monotone (by omega) hw)
  have hmk : (Submodule.Quotient.mk (⟨x, hxW⟩ : mhs.WC m) : weightGradedComplex mhs.WC m) =
      Submodule.Quotient.mk ⟨c, hcW⟩ := by
    refine (weightGradedComplex_mk_eq_mk_iff mhs.WC m _ _).2 ?_
    have hxw : x - c = w := by rw [← hcw]; abel
    rwa [hxw]
  have h1 := mhs.mk_mem_complexGradedHodgeStructure_F m p ⟨x, hxW⟩ hxF
  have h2 := mhs.mk_mem_complexGradedHodgeStructure_conjF m (m + 1 - p) ⟨c, hcW⟩ hc
  rw [← hmk] at h2
  have hzero := ((mhs.complexGradedHodgeStructure m).isCompl_F_conjF p).disjoint.le_bot ⟨h1, h2⟩
  rw [Submodule.mem_bot] at hzero
  exact (weightGradedComplex_mk_eq_zero_iff mhs.WC m ⟨x, hxW⟩).1 hzero

private lemma WC_le_F_sup_conjF_sup_WC_sub_one (mhs : MixedHodgeStructure hℚ hℂ) (m p : ℤ) :
    mhs.WC m ≤ (mhs.F p ⊓ mhs.WC m) ⊔ (mhs.conjF (m + 1 - p) ⊓ mhs.WC m) ⊔ mhs.WC (m - 1) := by
  intro x hx
  have htop : (Submodule.Quotient.mk (⟨x, hx⟩ : mhs.WC m) : weightGradedComplex mhs.WC m) ∈
      (mhs.complexGradedHodgeStructure m).F p ⊔
        (mhs.complexGradedHodgeStructure m).conjF (m + 1 - p) := by
    rw [((mhs.complexGradedHodgeStructure m).isCompl_F_conjF p).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 htop
  rw [complexGradedHodgeStructure_F, mem_complexGradedF_iff] at hu
  obtain ⟨a, haF, rfl⟩ := hu
  rw [complexGradedHodgeStructure_conjF, mem_complexGradedF_iff] at hv
  obtain ⟨b, hbC, rfl⟩ := hv
  rw [← Submodule.Quotient.mk_add] at huv
  have hdiff : ((a : Vℂ) + (b : Vℂ)) - x ∈ mhs.WC (m - 1) :=
    (weightGradedComplex_mk_eq_mk_iff mhs.WC m (a + b) ⟨x, hx⟩).1 huv
  have hxsplit : x = (a : Vℂ) + (b : Vℂ) + (x - ((a : Vℂ) + (b : Vℂ))) := by abel
  rw [hxsplit]
  refine add_mem (Submodule.mem_sup_left (add_mem ?_ ?_)) (Submodule.mem_sup_right ?_)
  · exact Submodule.mem_sup_left ⟨haF, a.2⟩
  · exact Submodule.mem_sup_right ⟨by rwa [conjF_def], b.2⟩
  · simpa only [neg_sub] using neg_mem hdiff

/-- **Unconditional conjugate-weight opposite filtration theorem (Pearlstein–Fernandez)**: for
every mixed Hodge structure `mhs` (polarized or not), `mhs.F` and `mhs.conjWeightFiltration` are
opposite filtrations on `Vℂ`. -/
theorem isOppositeFiltration_F_conjWeightFiltration (mhs : MixedHodgeStructure hℚ hℂ) :
    IsOppositeFiltration mhs.F mhs.conjWeightFiltration := by
  refine ⟨mhs.F_antitone, mhs.conjWeightFiltration_monotone, fun p ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := mhs.WC_bot
  obtain ⟨k₁, hk₁⟩ := mhs.WC_top
  set M := max k₀ k₁
  have hMtop : mhs.WC M = ⊤ := top_unique (hk₁ ▸ mhs.WC_monotone (le_max_right k₀ k₁))
  have key : ∀ m : ℤ, k₀ ≤ m →
      Disjoint (mhs.F p) (mhs.conjWeightTrunc p m) ∧
        (mhs.F p ⊓ mhs.WC m) ⊔ mhs.conjWeightTrunc p m = mhs.WC m := by
    refine Int.leInduction ?_ ?_
    · have hbot : mhs.conjWeightTrunc p k₀ = ⊥ :=
        le_bot_iff.1 ((mhs.conjWeightTrunc_le_WC p k₀).trans_eq hk₀)
      rw [hbot, hk₀, inf_bot_eq, bot_sup_eq]
      exact ⟨disjoint_bot_right, rfl⟩
    · intro m _ ⟨ih_disj, ih_sup⟩
      rw [mhs.conjWeightTrunc_succ p m]
      refine ⟨disjoint_iff_inf_le.2 ?_, le_antisymm ?_ ?_⟩
      · rintro x ⟨hxF, hxU⟩
        obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hxU
        have huW : u ∈ mhs.WC m := mhs.conjWeightTrunc_le_WC p m hu
        have hxW1 : u + c ∈ mhs.WC (m + 1) :=
          add_mem (mhs.WC_monotone (by omega) huW) hc.2
        have hxWm : u + c ∈ mhs.WC m := by
          have hstep : m + 1 - 1 = m := by omega
          have hidx : m + 1 + 1 - p = m + 2 - p := by omega
          rw [← hstep]
          exact mhs.mem_WC_sub_one_of_opposed_graded (m + 1) p hxW1 hxF (by
            rw [hstep, hidx, add_comm u c]
            exact Submodule.add_mem_sup hc.1 huW)
        have hcWm : c ∈ mhs.WC m := by
          rw [show c = (u + c) - u by abel]; exact sub_mem hxWm huW
        have hcU : c ∈ mhs.conjWeightTrunc p m :=
          Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem (le_rfl : m ≤ m)
            ⟨mhs.conjF_antitone (show m + 1 - p ≤ m + 2 - p by omega) hc.1, hcWm⟩)
        exact ih_disj.le_bot ⟨hxF, add_mem hu hcU⟩
      · exact sup_le inf_le_right
          (sup_le ((mhs.conjWeightTrunc_le_WC p m).trans (mhs.WC_monotone (by omega)))
            inf_le_right)
      · refine (mhs.WC_le_F_sup_conjF_sup_WC_sub_one (m + 1) p).trans ?_
        rw [show m + 1 - 1 = m by omega, show m + 1 + 1 - p = m + 2 - p by omega, ← ih_sup]
        refine sup_le (sup_le le_sup_left (le_sup_right.trans le_sup_right))
          (sup_le ?_ (le_sup_left.trans le_sup_right))
        exact (inf_le_inf_left _ (mhs.WC_monotone (by omega))).trans le_sup_left
  obtain ⟨hdisj, hsup⟩ := key M (le_max_left k₀ k₁)
  have htrunc_eq : mhs.conjWeightFiltration (p - 1) = mhs.conjWeightTrunc p M := by
    rw [conjWeightFiltration_def]
    refine le_antisymm (iSup_le fun k ↦ ?_)
      (iSup₂_le fun k _ ↦ le_iSup_of_le k (le_of_eq (by congr 2; omega)))
    have hidx : k - (p - 1) = k + 1 - p := by omega
    rw [hidx]
    rcases le_or_gt k M with hk | hk
    · exact le_iSup₂_of_le k hk le_rfl
    · have hkW : mhs.WC k = mhs.WC M :=
        (top_unique (hMtop ▸ mhs.WC_monotone hk.le)).trans hMtop.symm
      rw [hkW]
      refine le_trans ?_ (le_iSup₂_of_le M (le_rfl : M ≤ M) le_rfl)
      exact inf_le_inf_right _ (mhs.conjF_antitone (show M + 1 - p ≤ k + 1 - p by omega))
  rw [htrunc_eq]
  rw [hMtop, inf_top_eq] at hsup
  exact ⟨hdisj, codisjoint_iff.2 hsup⟩

end MixedHodgeStructure

/-! #### Positive and negative mixed Tate witnesses -/

/-- The degenerating nodal elliptic curve limiting mixed Hodge structure `nodalCurveMHS τ` is
mixed Tate for every parameter `τ : ℂ`. -/
theorem isMixedTate_nodalCurveMHS (τ : ℂ) : (nodalCurveMHS τ).IsMixedTate := by
  intro p q hpq
  exact deligneSplitting_nodalCurveMHS_eq_bot τ
    (fun h ↦ hpq ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm))
    (fun h ↦ hpq ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm))

/-- Positive `ℝ`-split mixed Tate witness: `(nodalCurvePolarizedLimitingMHS 0).mhs` is mixed
Tate. -/
theorem isMixedTate_nodalCurvePolarizedLimitingMHS_zero :
    (nodalCurvePolarizedLimitingMHS 0).mhs.IsMixedTate := by
  rw [nodalCurvePolarizedLimitingMHS_mhs]
  exact isMixedTate_nodalCurveMHS 0

/-- Positive non-`ℝ`-split mixed Tate witness: `(nodalCurvePolarizedLimitingMHS Complex.I).mhs` is
mixed Tate while `conj(I_i^{1,1}) ≠ I_i^{1,1}`. -/
theorem isMixedTate_nodalCurvePolarizedLimitingMHS_I :
    (nodalCurvePolarizedLimitingMHS Complex.I).mhs.IsMixedTate := by
  rw [nodalCurvePolarizedLimitingMHS_mhs]
  exact isMixedTate_nodalCurveMHS Complex.I

/-- Negative mixed Tate witness: the standard pure weight-one Hodge structure on `ℤ^{l ⊕ l}` for
any nonempty finite index type `l` is not mixed Tate (`I^{1,0} = H^{1,0} ≠ 0`). -/
theorem not_isMixedTate_standardWeightOne (l : Type*) [Fintype l] [DecidableEq l] [Nonempty l] :
    ¬ (MixedHodgeStructure.ofPure (StandardWeightOne.isBaseChange_latticeToRational l)
        (StandardWeightOne.isBaseChange_latticeToComplex l)
        (StandardWeightOne.hodgeStructure l)).IsMixedTate := by
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty l›
  have h10 := h 1 0 (by decide)
  rw [MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq _ _ _ (by omega),
    StandardWeightOne.hodgeStructure_piece_one] at h10
  let v : StandardWeightOne.ComplexSpace l :=
    Sum.elim (Pi.single i₀ (1 : ℂ)) (Pi.single i₀ (-Complex.I))
  have hv_mem : v ∈ Module.End.eigenspace (Matrix.toLin' (Matrix.J l ℂ)) Complex.I := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.J,
      Matrix.fromBlocks_mulVec]
    ext j
    rcases j with j | j
    · by_cases hj : j = i₀ <;> simp [v, hj]
    · by_cases hj : j = i₀ <;> simp [v, hj]
  rw [h10, Submodule.mem_bot] at hv_mem
  have h1 : (1 : ℂ) = 0 := by simpa [v] using congrFun hv_mem (Sum.inl i₀)
  exact one_ne_zero h1

end MixedTateAndConjWeight

/-! ### 3. Pearlstein–Fernandez opposite filtration `U'` and convolution theorem -/

section PearlsteinOpposite

/-- Rational algebra structure on complex endomorphisms via `algebraMap ℚ ℂ`. -/
noncomputable local instance instAlgebraRatEndComplex {W : Type*} [AddCommGroup W] [Module ℂ W] :
    Algebra ℚ (Module.End ℂ W) :=
  Algebra.compHom (Module.End ℂ W) (algebraMap ℚ ℂ)

universe u v t
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type t}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

namespace MixedHodgeStructure

/-! #### Finite support box for Deligne's bigrading -/

/-- Finite rectangular box in `ℤ × ℤ` containing all nonzero Deligne bigrading components of
`mhs`. -/
noncomputable def deligneSupportBox (mhs : MixedHodgeStructure hℚ hℂ) : Finset (ℤ × ℤ) :=
  let b := mhs.F_bot.choose
  let k₀ := mhs.WC_bot.choose
  Finset.Icc (k₀ - b) b ×ˢ Finset.Icc (k₀ - b) b

/-- Every Deligne component outside `mhs.deligneSupportBox` vanishes. -/
theorem deligneSplitting_eq_bot_of_notMem_box (mhs : MixedHodgeStructure hℚ hℂ)
    {pq : ℤ × ℤ} (hpq : pq ∉ mhs.deligneSupportBox) :
    mhs.deligneSplitting pq.1 pq.2 = ⊥ := by
  let b := mhs.F_bot.choose
  have hb : mhs.F b = ⊥ := mhs.F_bot.choose_spec
  let k₀ := mhs.WC_bot.choose
  have hk₀ : mhs.WC k₀ = ⊥ := mhs.WC_bot.choose_spec
  change pq ∉ Finset.Icc (k₀ - b) b ×ˢ Finset.Icc (k₀ - b) b at hpq
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, not_and_or] at hpq
  by_cases hp_hi : b ≤ pq.1
  · exact mhs.deligneSplitting_eq_bot_of_F_eq_bot_left hb hp_hi
  · by_cases hq_hi : b ≤ pq.2
    · exact mhs.deligneSplitting_eq_bot_of_F_eq_bot_right hb hq_hi
    · refine mhs.deligneSplitting_eq_bot_of_WC_eq_bot hk₀ ?_
      rcases hpq with h1 | h2 <;> omega

/-- The Deligne projections over `mhs.deligneSupportBox` sum to `LinearMap.id`. -/
theorem sum_deligneProj_eq_id (mhs : MixedHodgeStructure hℚ hℂ) :
    (∑ pq ∈ mhs.deligneSupportBox, mhs.deligneProj pq.1 pq.2) = LinearMap.id := by
  suffices htop : (⊤ : Submodule ℂ Vℂ) ≤
      LinearMap.ker ((∑ pq ∈ mhs.deligneSupportBox, mhs.deligneProj pq.1 pq.2) - LinearMap.id) by
    exact sub_eq_zero.1 (LinearMap.ext fun x ↦ htop Submodule.mem_top)
  rw [← mhs.iSup_deligneSplittingFamily_eq_top]
  refine iSup_le fun rs x hx ↦ ?_
  rw [deligneSplittingFamily_apply] at hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply]
  by_cases hrs : rs ∈ mhs.deligneSupportBox
  · rw [Finset.sum_eq_single rs (fun pq _ hpq ↦ ?_) (fun h ↦ absurd hrs h),
      mhs.deligneProj_of_mem hx, sub_self]
    exact mhs.deligneProj_of_mem_ne hpq.symm hx
  · have hx0 : x = 0 :=
      (Submodule.mem_bot ℂ).1 (mhs.deligneSplitting_eq_bot_of_notMem_box hrs ▸ hx)
    simp [hx0]

/-- Every vector decomposes as the finite sum of its Deligne projections over
`deligneSupportBox`. -/
theorem sum_deligneProj_apply (mhs : MixedHodgeStructure hℚ hℂ) (x : Vℂ) :
    ∑ pq ∈ mhs.deligneSupportBox, mhs.deligneProj pq.1 pq.2 x = x := by
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using
    LinearMap.congr_fun mhs.sum_deligneProj_eq_id x

/-! #### Pearlstein–Fernandez opposite filtration and minus Lie subalgebra -/

/-- **Pearlstein–Fernandez opposite filtration**:
`U'_p = ⨆ (a ≤ p) (q : ℤ), I^{a, q}`. -/
noncomputable def pearlsteinOppositeFiltration (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    Submodule ℂ Vℂ :=
  ⨆ (a : ℤ) (_ : a ≤ p) (q : ℤ), mhs.deligneSplitting a q

/-- Definitional formula for `pearlsteinOppositeFiltration`. -/
theorem pearlsteinOppositeFiltration_def (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    mhs.pearlsteinOppositeFiltration p =
      ⨆ (a : ℤ) (_ : a ≤ p) (q : ℤ), mhs.deligneSplitting a q := by
  rw [pearlsteinOppositeFiltration]

/-- Product-indexed form of `pearlsteinOppositeFiltration`. -/
theorem pearlsteinOppositeFiltration_eq_biSup (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    mhs.pearlsteinOppositeFiltration p =
      ⨆ (pq : ℤ × ℤ) (_ : pq.1 ≤ p), mhs.deligneSplitting pq.1 pq.2 := by
  rw [pearlsteinOppositeFiltration_def]
  refine le_antisymm
    (iSup₂_le fun a ha ↦ iSup_le fun q ↦ le_iSup₂_of_le (a, q) ha le_rfl)
    (iSup₂_le fun pq hpq ↦ le_iSup₂_of_le pq.1 hpq (le_iSup_of_le pq.2 le_rfl))

/-- Every Deligne piece `I^{a,q}` with `a ≤ p` lies in `pearlsteinOppositeFiltration p`. -/
theorem deligneSplitting_le_pearlsteinOppositeFiltration (mhs : MixedHodgeStructure hℚ hℂ)
    {a p : ℤ} (hap : a ≤ p) (q : ℤ) :
    mhs.deligneSplitting a q ≤ mhs.pearlsteinOppositeFiltration p := by
  rw [pearlsteinOppositeFiltration_eq_biSup]
  exact le_iSup₂_of_le (a, q) hap le_rfl

/-- `pearlsteinOppositeFiltration` is monotone. -/
theorem pearlsteinOppositeFiltration_monotone (mhs : MixedHodgeStructure hℚ hℂ) :
    Monotone mhs.pearlsteinOppositeFiltration := fun _ _ hab ↦ by
  rw [pearlsteinOppositeFiltration_eq_biSup, pearlsteinOppositeFiltration_eq_biSup]
  exact iSup₂_mono' fun pq hpq ↦ ⟨pq, hpq.trans hab, le_rfl⟩

/-- **Pearlstein–Fernandez opposite filtration theorem (a)**: `mhs.F` and
`mhs.pearlsteinOppositeFiltration` are opposite filtrations on `Vℂ`. -/
theorem isOppositeFiltration_F_pearlsteinOppositeFiltration (mhs : MixedHodgeStructure hℚ hℂ) :
    IsOppositeFiltration mhs.F mhs.pearlsteinOppositeFiltration := by
  refine ⟨mhs.F_antitone, mhs.pearlsteinOppositeFiltration_monotone, fun p ↦ ?_⟩
  have hdisj : mhs.F p ⊓ mhs.pearlsteinOppositeFiltration (p - 1) = ⊥ := by
    rw [mhs.F_eq_iSup_deligneSplitting p, mhs.pearlsteinOppositeFiltration_eq_biSup (p - 1)]
    have h := iSupIndep.iSup₂_inf_iSup₂_eq_iSup₂_and
      (A := mhs.deligneSplittingFamily) mhs.iSupIndep_deligneSplittingFamily
      (fun pq ↦ p ≤ pq.1) (fun pq ↦ pq.1 ≤ p - 1)
    simp only [deligneSplittingFamily_apply] at h
    rw [h, iSup_eq_bot]
    intro pq; rw [iSup_eq_bot]; rintro ⟨h1, h2⟩; omega
  refine ⟨disjoint_iff.2 hdisj, codisjoint_iff.2 (top_unique ?_)⟩
  rw [← mhs.iSup_deligneSplittingFamily_eq_top]
  refine iSup_le fun pq ↦ ?_
  rw [deligneSplittingFamily_apply]
  rcases le_or_gt p pq.1 with hp | hp
  · exact ((mhs.deligneSplitting_le_F pq.1 pq.2).trans (mhs.F_antitone hp)).trans le_sup_left
  · exact (mhs.deligneSplitting_le_pearlsteinOppositeFiltration (by omega) pq.2).trans le_sup_right

/-- Intersecting `pearlsteinOppositeFiltration p` with `F^p` recovers the `p`-th column
`⨆ q : ℤ, I^{p,q}` of Deligne's bigrading. -/
theorem pearlsteinOppositeFiltration_inf_F (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    mhs.pearlsteinOppositeFiltration p ⊓ mhs.F p = ⨆ q : ℤ, mhs.deligneSplitting p q := by
  rw [mhs.pearlsteinOppositeFiltration_eq_biSup p, mhs.F_eq_iSup_deligneSplitting p]
  have h := iSupIndep.iSup₂_inf_iSup₂_eq_iSup₂_and
    (A := mhs.deligneSplittingFamily) mhs.iSupIndep_deligneSplittingFamily
    (fun pq ↦ pq.1 ≤ p) (fun pq ↦ p ≤ pq.1)
  simp only [deligneSplittingFamily_apply] at h
  rw [h]
  refine le_antisymm (iSup₂_le fun pq ⟨h1, h2⟩ ↦ ?_)
    (iSup_le fun q ↦ le_iSup₂_of_le (p, q) ⟨le_rfl, le_rfl⟩ le_rfl)
  have hp : pq.1 = p := by omega
  rw [hp]
  exact le_iSup (fun q : ℤ ↦ mhs.deligneSplitting p q) pq.2

/-- For a mixed Tate structure, `pearlsteinOppositeFiltration p` agrees with `W_{2p}`. -/
theorem pearlsteinOppositeFiltration_eq_WC_two_mul_of_isMixedTate
    {mhs : MixedHodgeStructure hℚ hℂ} (h : mhs.IsMixedTate) (p : ℤ) :
    mhs.pearlsteinOppositeFiltration p = mhs.WC (2 * p) := by
  rw [mhs.pearlsteinOppositeFiltration_eq_biSup p, mhs.WC_eq_iSup_deligneSplitting (2 * p)]
  refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (iSup₂_le fun pq hpq ↦ ?_)
  · by_cases heq : pq.1 = pq.2
    · exact le_iSup₂_of_le pq (by omega) le_rfl
    · rw [h pq.1 pq.2 heq]; exact bot_le
  · by_cases heq : pq.1 = pq.2
    · exact le_iSup₂_of_le pq (by omega) le_rfl
    · rw [h pq.1 pq.2 heq]; exact bot_le

/-- **Pearlstein–Fernandez minus subspace** `𝔤_- = {α ∈ End_ℂ(Vℂ) | ∀ p, α(U'_p) ⊆ U'_{p - 1}}`. -/
noncomputable def pearlsteinMinusSubspace (mhs : MixedHodgeStructure hℚ hℂ) :
    Submodule ℂ (Module.End ℂ Vℂ) where
  carrier := {α | ∀ p : ℤ, (mhs.pearlsteinOppositeFiltration p).map α ≤
    mhs.pearlsteinOppositeFiltration (p - 1)}
  zero_mem' p := by simp
  add_mem' {α β} hα hβ p := by
    rintro _ ⟨x, hx, rfl⟩
    exact add_mem (hα p ⟨x, hx, rfl⟩) (hβ p ⟨x, hx, rfl⟩)
  smul_mem' c {α} hα p := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ c (hα p ⟨x, hx, rfl⟩)

/-- Membership in `pearlsteinMinusSubspace`. -/
@[simp, grind =]
theorem mem_pearlsteinMinusSubspace_iff (mhs : MixedHodgeStructure hℚ hℂ)
    (α : Module.End ℂ Vℂ) :
    α ∈ mhs.pearlsteinMinusSubspace ↔
      ∀ p : ℤ, (mhs.pearlsteinOppositeFiltration p).map α ≤
        mhs.pearlsteinOppositeFiltration (p - 1) := by
  rw [pearlsteinMinusSubspace]; rfl

/-- `pearlsteinMinusSubspace` is closed under composition/multiplication of endomorphisms. -/
theorem mul_mem_pearlsteinMinusSubspace {mhs : MixedHodgeStructure hℚ hℂ}
    {α β : Module.End ℂ Vℂ} (hα : α ∈ mhs.pearlsteinMinusSubspace)
    (hβ : β ∈ mhs.pearlsteinMinusSubspace) :
    α * β ∈ mhs.pearlsteinMinusSubspace := by
  rw [mem_pearlsteinMinusSubspace_iff] at hα hβ ⊢
  intro p
  rw [Module.End.mul_eq_comp, Submodule.map_comp]
  exact (Submodule.map_mono (hβ p)).trans
    ((hα (p - 1)).trans (mhs.pearlsteinOppositeFiltration_monotone (by omega)))

/-- Positive powers of an element of `pearlsteinMinusSubspace` remain in
`pearlsteinMinusSubspace`. -/
theorem pow_mem_pearlsteinMinusSubspace {mhs : MixedHodgeStructure hℚ hℂ}
    {α : Module.End ℂ Vℂ} (hα : α ∈ mhs.pearlsteinMinusSubspace) {k : ℕ} (hk : 1 ≤ k) :
    α ^ k ∈ mhs.pearlsteinMinusSubspace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simpa using hα
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ]
    exact mhs.mul_mem_pearlsteinMinusSubspace ih hα

section LieMinus

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `pearlsteinMinusSubspace` is closed under the commutator bracket `⁅α, β⁆ = α * β - β * α`. -/
theorem lie_mem_pearlsteinMinusSubspace {mhs : MixedHodgeStructure hℚ hℂ}
    {α β : Module.End ℂ Vℂ} (hα : α ∈ mhs.pearlsteinMinusSubspace)
    (hβ : β ∈ mhs.pearlsteinMinusSubspace) :
    ⁅α, β⁆ ∈ mhs.pearlsteinMinusSubspace := by
  rw [LieRing.of_associative_ring_bracket]
  exact sub_mem (mhs.mul_mem_pearlsteinMinusSubspace hα hβ)
    (mhs.mul_mem_pearlsteinMinusSubspace hβ hα)

/-- `pearlsteinMinusSubspace` bundled as a `ℂ`-Lie subalgebra of `Module.End ℂ Vℂ`. -/
noncomputable def pearlsteinMinusLieSubalgebra (mhs : MixedHodgeStructure hℚ hℂ) :
    LieSubalgebra ℂ (Module.End ℂ Vℂ) where
  toSubmodule := mhs.pearlsteinMinusSubspace
  lie_mem' hα hβ := mhs.lie_mem_pearlsteinMinusSubspace hα hβ

/-- Membership in `pearlsteinMinusLieSubalgebra` agrees with `pearlsteinMinusSubspace`. -/
@[simp]
theorem mem_pearlsteinMinusLieSubalgebra_iff (mhs : MixedHodgeStructure hℚ hℂ)
    (α : Module.End ℂ Vℂ) :
    α ∈ mhs.pearlsteinMinusLieSubalgebra ↔ α ∈ mhs.pearlsteinMinusSubspace := by
  change α ∈ mhs.pearlsteinMinusLieSubalgebra.toSubmodule ↔ _
  rw [pearlsteinMinusLieSubalgebra]

end LieMinus

private lemma map_pow_pearlsteinOppositeFiltration_le {mhs : MixedHodgeStructure hℚ hℂ}
    {α : Module.End ℂ Vℂ} (hα : α ∈ mhs.pearlsteinMinusSubspace) (k : ℕ) (p : ℤ) :
    (mhs.pearlsteinOppositeFiltration p).map (α ^ k) ≤
      mhs.pearlsteinOppositeFiltration (p - (k : ℤ)) := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]
    exact le_of_eq (congrArg mhs.pearlsteinOppositeFiltration (by omega))
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
    refine (Submodule.map_mono (ih p)).trans (((mem_pearlsteinMinusSubspace_iff mhs α).1 hα _).trans
      ?_)
    exact le_of_eq (congrArg mhs.pearlsteinOppositeFiltration (by push_cast; omega))

/-- Every endomorphism in `pearlsteinMinusSubspace` is nilpotent. -/
theorem isNilpotent_of_mem_pearlsteinMinusSubspace {mhs : MixedHodgeStructure hℚ hℂ}
    {α : Module.End ℂ Vℂ} (hα : α ∈ mhs.pearlsteinMinusSubspace) :
    IsNilpotent α := by
  obtain ⟨a, ha⟩ := mhs.F_top
  obtain ⟨b, hb⟩ := mhs.F_bot
  have hopp := mhs.isOppositeFiltration_F_pearlsteinOppositeFiltration
  have hbot : mhs.pearlsteinOppositeFiltration (a - 1) = ⊥ := hopp.U_pred_eq_bot_of_F_eq_top ha
  have htop : mhs.pearlsteinOppositeFiltration (b - 1) = ⊤ := hopp.U_pred_eq_top_of_F_eq_bot hb
  let k : ℕ := (b - a).toNat
  refine ⟨k, LinearMap.ext fun x ↦ ?_⟩
  have hmem : (α ^ k) x ∈ (mhs.pearlsteinOppositeFiltration (b - 1)).map (α ^ k) :=
    ⟨x, htop ▸ Submodule.mem_top, rfl⟩
  have hle := (mhs.map_pow_pearlsteinOppositeFiltration_le hα k (b - 1)).trans
    ((mhs.pearlsteinOppositeFiltration_monotone (show b - 1 - (k : ℤ) ≤ a - 1 by omega)).trans_eq
      hbot)
  exact (Submodule.mem_bot ℂ).1 (hle hmem)

/-- If `Γ ∈ pearlsteinMinusSubspace`, then `IsNilpotent.exp Γ - 1 ∈ pearlsteinMinusSubspace`. -/
theorem exp_sub_one_mem_pearlsteinMinusSubspace {mhs : MixedHodgeStructure hℚ hℂ}
    {Γ : Module.End ℂ Vℂ} (hΓ : Γ ∈ mhs.pearlsteinMinusSubspace) :
    IsNilpotent.exp Γ - 1 ∈ mhs.pearlsteinMinusSubspace := by
  obtain ⟨n, hn⟩ := mhs.isNilpotent_of_mem_pearlsteinMinusSubspace hΓ
  have hn1 : Γ ^ (n + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ n) hn
  rw [IsNilpotent.exp_eq_sum hn1, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  change ((algebraMap ℚ ℂ (((i + 1)! : ℚ)⁻¹)) • Γ ^ (i + 1)) ∈ mhs.pearlsteinMinusSubspace
  exact Submodule.smul_mem _ _ (mhs.pow_mem_pearlsteinMinusSubspace hΓ (by omega))

/-- If `u - 1 ∈ pearlsteinMinusSubspace`, then `IsNilpotent.log u ∈ pearlsteinMinusSubspace`. -/
theorem log_mem_pearlsteinMinusSubspace {mhs : MixedHodgeStructure hℚ hℂ}
    {u : Module.End ℂ Vℂ} (hu : u - 1 ∈ mhs.pearlsteinMinusSubspace) :
    IsNilpotent.log u ∈ mhs.pearlsteinMinusSubspace := by
  obtain ⟨n, hn⟩ := mhs.isNilpotent_of_mem_pearlsteinMinusSubspace hu
  have hn1 : (u - 1) ^ (n + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ n) hn
  rw [IsNilpotent.log_eq_sum hn1, Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, pow_zero, zero_smul, add_zero]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  change (algebraMap ℚ ℂ ((-1 : ℚ) ^ (i + 1 + 1) / (i + 1 : ℕ)) • (u - 1) ^ (i + 1)) ∈
    mhs.pearlsteinMinusSubspace
  exact Submodule.smul_mem _ _ (mhs.pow_mem_pearlsteinMinusSubspace hu (by omega))

/-- If `Γ ∈ pearlsteinMinusSubspace`, `IsNilpotent.exp Γ` stabilizes every step of
`pearlsteinOppositeFiltration`. -/
theorem map_pearlsteinOppositeFiltration_exp {mhs : MixedHodgeStructure hℚ hℂ}
    {Γ : Module.End ℂ Vℂ} (hΓ : Γ ∈ mhs.pearlsteinMinusSubspace) (p : ℤ) :
    (mhs.pearlsteinOppositeFiltration p).map (IsNilpotent.exp Γ) =
      mhs.pearlsteinOppositeFiltration p := by
  have hle : ∀ α ∈ mhs.pearlsteinMinusSubspace,
      (mhs.pearlsteinOppositeFiltration p).map (IsNilpotent.exp α) ≤
        mhs.pearlsteinOppositeFiltration p := fun α hα ↦ by
    rintro _ ⟨x, hx, rfl⟩
    have hsub := (mem_pearlsteinMinusSubspace_iff mhs _).1
      (mhs.exp_sub_one_mem_pearlsteinMinusSubspace hα) p ⟨x, hx, rfl⟩
    have hdiff : (IsNilpotent.exp α - 1) x ∈ mhs.pearlsteinOppositeFiltration p :=
      mhs.pearlsteinOppositeFiltration_monotone (by omega) hsub
    have hsum : IsNilpotent.exp α x = (IsNilpotent.exp α - 1) x + x := by
      simp [LinearMap.sub_apply]
    rw [hsum]
    exact add_mem hdiff hx
  refine le_antisymm (hle Γ hΓ) fun x hx ↦ ?_
  have hnil := mhs.isNilpotent_of_mem_pearlsteinMinusSubspace hΓ
  refine ⟨IsNilpotent.exp (-Γ) x, hle (-Γ) (neg_mem hΓ) ⟨x, hx, rfl⟩, ?_⟩
  rw [← _root_.mul_apply_eq_comp, IsNilpotent.exp_mul_exp_neg_self hnil, one_apply_eq_self]

/-- **Pearlstein–Fernandez unique unipotent logarithm representation (b.1)**: for any linear
equivalence `g : Vℂ ≃ₗ[ℂ] Vℂ` with `g.toLinearMap - id ∈ pearlsteinMinusSubspace`, there exists a
unique `Γ ∈ pearlsteinMinusSubspace` (namely `IsNilpotent.log g.toLinearMap`) such that
`IsNilpotent.exp Γ = g.toLinearMap`. -/
theorem existsUnique_mem_pearlsteinMinusSubspace_exp_eq (mhs : MixedHodgeStructure hℚ hℂ)
    (g : Vℂ ≃ₗ[ℂ] Vℂ) (hg : g.toLinearMap - LinearMap.id ∈ mhs.pearlsteinMinusSubspace) :
    ∃! Γ, Γ ∈ mhs.pearlsteinMinusSubspace ∧ IsNilpotent.exp Γ = g.toLinearMap := by
  have hg1 : g.toLinearMap - 1 ∈ mhs.pearlsteinMinusSubspace := hg
  have hnil : IsNilpotent (g.toLinearMap - 1) := mhs.isNilpotent_of_mem_pearlsteinMinusSubspace hg1
  refine ⟨IsNilpotent.log g.toLinearMap,
    ⟨mhs.log_mem_pearlsteinMinusSubspace hg1, IsNilpotent.exp_log hnil⟩, ?_⟩
  rintro Γ ⟨hΓ, hexp⟩
  rw [← hexp, IsNilpotent.log_exp (mhs.isNilpotent_of_mem_pearlsteinMinusSubspace hΓ)]

/-- Under `g.toLinearMap - id ∈ pearlsteinMinusSubspace`, the filtration `p ↦ g(F^p)` is given by
`p ↦ (IsNilpotent.exp (IsNilpotent.log g.toLinearMap))(F^p)`. -/
theorem map_F_exp_log_eq_of_sub_id_mem_pearlsteinMinusSubspace (mhs : MixedHodgeStructure hℚ hℂ)
    (g : Vℂ ≃ₗ[ℂ] Vℂ) (hg : g.toLinearMap - LinearMap.id ∈ mhs.pearlsteinMinusSubspace) (p : ℤ) :
    (mhs.F p).map (IsNilpotent.exp (IsNilpotent.log g.toLinearMap)) =
      (mhs.F p).map g.toLinearMap := by
  have hnil : IsNilpotent (g.toLinearMap - 1) := mhs.isNilpotent_of_mem_pearlsteinMinusSubspace hg
  rw [IsNilpotent.exp_log hnil]

/-- **Pearlstein–Fernandez period-orbit uniqueness (b.2)**: if two operators
`Γ₁, Γ₂ ∈ pearlsteinMinusSubspace` satisfy `(mhs.F p).map (exp Γ₁) = (mhs.F p).map (exp Γ₂)` for all
`p : ℤ`, then `Γ₁ = Γ₂`. -/
theorem eq_of_mem_pearlsteinMinusSubspace_of_map_F_exp_eq {mhs : MixedHodgeStructure hℚ hℂ}
    {Γ₁ Γ₂ : Module.End ℂ Vℂ} (hΓ₁ : Γ₁ ∈ mhs.pearlsteinMinusSubspace)
    (hΓ₂ : Γ₂ ∈ mhs.pearlsteinMinusSubspace)
    (hF : ∀ p : ℤ, (mhs.F p).map (IsNilpotent.exp Γ₁) = (mhs.F p).map (IsNilpotent.exp Γ₂)) :
    Γ₁ = Γ₂ := by
  have hnil₁ := mhs.isNilpotent_of_mem_pearlsteinMinusSubspace hΓ₁
  have hnil₂ := mhs.isNilpotent_of_mem_pearlsteinMinusSubspace hΓ₂
  set u : Module.End ℂ Vℂ := IsNilpotent.exp (-Γ₁) * IsNilpotent.exp Γ₂
  have hu_F (p : ℤ) : (mhs.F p).map u = mhs.F p := by
    rw [show u = IsNilpotent.exp (-Γ₁) ∘ₗ IsNilpotent.exp Γ₂ from rfl, Submodule.map_comp,
      ← hF p, ← Submodule.map_comp, ← Module.End.mul_eq_comp,
      IsNilpotent.exp_neg_mul_exp_self hnil₁, Module.End.one_eq_id, Submodule.map_id]
  have hu_sub : u - 1 ∈ mhs.pearlsteinMinusSubspace := by
    have ha := mhs.exp_sub_one_mem_pearlsteinMinusSubspace (neg_mem hΓ₁)
    have hb := mhs.exp_sub_one_mem_pearlsteinMinusSubspace hΓ₂
    have hsplit : u - 1 = (IsNilpotent.exp (-Γ₁) - 1) + (IsNilpotent.exp Γ₂ - 1) +
        (IsNilpotent.exp (-Γ₁) - 1) * (IsNilpotent.exp Γ₂ - 1) := by
      dsimp only [u]; noncomm_ring
    rw [hsplit]
    exact add_mem (add_mem ha hb) (mhs.mul_mem_pearlsteinMinusSubspace ha hb)
  have hu_zero : u - 1 = 0 := by
    refine mhs.ext_of_deligneSplitting fun p q x hx ↦ ?_
    rw [LinearMap.zero_apply]
    have hxF : (u - 1) x ∈ mhs.F p := by
      rw [LinearMap.sub_apply, one_apply_eq_self]
      have hx1 := mhs.deligneSplitting_le_F p q hx
      exact sub_mem ((hu_F p).le ⟨x, hx1, rfl⟩) hx1
    have hxU : (u - 1) x ∈ mhs.pearlsteinOppositeFiltration (p - 1) :=
      (mem_pearlsteinMinusSubspace_iff mhs _).1 hu_sub p
        ⟨x, mhs.deligneSplitting_le_pearlsteinOppositeFiltration le_rfl q hx, rfl⟩
    exact (Submodule.mem_bot ℂ).1
      ((mhs.isOppositeFiltration_F_pearlsteinOppositeFiltration.isCompl p).disjoint.le_bot
        ⟨hxF, hxU⟩)
  have hu_eq : u = 1 := sub_eq_zero.1 hu_zero
  have hexp_eq : IsNilpotent.exp Γ₁ = IsNilpotent.exp Γ₂ := by
    calc
      IsNilpotent.exp Γ₁ = IsNilpotent.exp Γ₁ * u := by rw [hu_eq, mul_one]
      _ = (IsNilpotent.exp Γ₁ * IsNilpotent.exp (-Γ₁)) * IsNilpotent.exp Γ₂ := by
        dsimp only [u]; rw [mul_assoc]
      _ = IsNilpotent.exp Γ₂ := by rw [IsNilpotent.exp_mul_exp_neg_self hnil₁, one_mul]
  rw [← IsNilpotent.log_exp hnil₁, hexp_eq, IsNilpotent.log_exp hnil₂]

/-- Every twisted `(-1, -1)` rational endomorphism `N` complexifies into
`mhs.pearlsteinMinusSubspace`. -/
theorem rationalMapToComplex_mem_pearlsteinMinusSubspace (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) :
    (rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ∈ mhs.pearlsteinMinusSubspace := by
  rw [mem_pearlsteinMinusSubspace_iff]
  intro p
  rw [mhs.pearlsteinOppositeFiltration_eq_biSup p, Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun pq hpq ↦ ?_
  rw [← Submodule.map_le_iff_le_comap]
  exact (mhs.map_deligneSplitting_twistedEnd_le N hW hF pq.1 pq.2).trans
    (mhs.deligneSplitting_le_pearlsteinOppositeFiltration (by omega) (pq.2 - 1))

/-- **Conjugate dual filtration**: `conjDualFiltration Q w r = Q_ℂ^⊥(conjF (w + 1 + r))`. -/
noncomputable def conjDualFiltration (mhs : MixedHodgeStructure hℚ hℂ)
    (Q : LinearMap.BilinForm ℚ Vℚ) (w r : ℤ) : Submodule ℂ Vℂ :=
  (ratBilinFormToComplex hℚ hℂ Q).orthogonal (mhs.conjF (w + 1 + r))

/-- Definitional formula for `conjDualFiltration`. -/
theorem conjDualFiltration_def (mhs : MixedHodgeStructure hℚ hℂ)
    (Q : LinearMap.BilinForm ℚ Vℚ) (w r : ℤ) :
    mhs.conjDualFiltration Q w r =
      (ratBilinFormToComplex hℚ hℂ Q).orthogonal (mhs.conjF (w + 1 + r)) := by
  rw [conjDualFiltration]

/-- `conjDualFiltration Q w` is monotone in `r`. -/
theorem conjDualFiltration_monotone (mhs : MixedHodgeStructure hℚ hℂ)
    (Q : LinearMap.BilinForm ℚ Vℚ) (w : ℤ) :
    Monotone (mhs.conjDualFiltration Q w) := fun _ _ _ y hy x hx ↦
  hy x (mhs.conjF_antitone (by omega) hx)

end MixedHodgeStructure

/-! #### Bilinear-form exponential isometry and Deligne-splitting `Q_ℂ`-orthogonality -/

private lemma isInfinitesimalIsometry_ratBilinFormToComplex {Q : LinearMap.BilinForm ℚ Vℚ}
    {N : Module.End ℚ Vℚ} (hIso : Q.IsInfinitesimalIsometry N) :
    (ratBilinFormToComplex hℚ hℂ Q).IsInfinitesimalIsometry
      (rationalMapToComplex hℚ hℂ hℚ hℂ N) := by
  rw [LinearMap.BilinForm.isInfinitesimalIsometry_iff]
  intro x y
  obtain ⟨t₁, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective x
  obtain ⟨t₂, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective y
  induction t₁ using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply] at ha hb ⊢
    rw [add_add_add_comm, ha, hb, add_zero]
  | tmul z₁ u =>
    induction t₂ using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add] at ha hb ⊢
      rw [add_add_add_comm, ha, hb, add_zero]
    | tmul z₂ v =>
      rw [rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
        rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
        ratBilinFormToComplex_apply_tmul, ratBilinFormToComplex_apply_tmul, ← mul_add,
        ← Rat.cast_add, LinearMap.BilinForm.isInfinitesimalIsometry_iff.1 hIso u v,
        Rat.cast_zero, mul_zero]

/-- Exponentiating a nilpotent infinitesimal isometry of a complex bilinear form `B` yields an
isometry of `B`. -/
theorem bilinForm_exp_isometry {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : LinearMap.BilinForm ℂ W) {D : Module.End ℂ W} (hD : IsNilpotent D)
    (hIso : B.IsInfinitesimalIsometry D) (x y : W) :
    B (IsNilpotent.exp D x) (IsNilpotent.exp D y) = B x y := by
  have hadj : ∀ u v : W, B (IsNilpotent.exp D u) v = B u (IsNilpotent.exp (-D) v) := fun u v ↦ by
    obtain ⟨m, hm⟩ := hD
    have hm_neg : (-D) ^ m = 0 := by rw [neg_pow, hm, mul_zero]
    rw [IsNilpotent.exp_eq_sum hm, IsNilpotent.exp_eq_sum hm_neg, LinearMap.sum_apply,
      LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change B (algebraMap ℚ ℂ ((k ! : ℚ)⁻¹) • (D ^ k) u) v =
      B u (algebraMap ℚ ℂ ((k ! : ℚ)⁻¹) • ((-D) ^ k) v)
    have hneg_k : ((-D) ^ k) v = (-1 : ℂ) ^ k • (D ^ k) v := by
      rw [neg_eq_neg_one_mul, Commute.mul_pow (Commute.neg_one_left D), _root_.mul_apply_eq_comp]
      change ((-1 : Module.End ℂ W) ^ k) ((D ^ k) v) = _
      rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
      split_ifs <;> simp
    rw [LinearMap.BilinForm.smul_left, map_smul, hIso.apply_pow_left k u v, hneg_k, map_smul]
    simp only [smul_eq_mul]
  rw [hadj x (IsNilpotent.exp D y), ← _root_.mul_apply_eq_comp,
    IsNilpotent.exp_neg_mul_exp_self hD, one_apply_eq_self]

namespace IsPolarizedLimitingMHS

variable {w : ℤ} {mhs : MixedHodgeStructure hℚ hℂ} {Q : LinearMap.BilinForm ℚ Vℚ}
variable {N : Module.End ℚ Vℚ}

/-- On a polarized limiting mixed Hodge structure, `ratBilinFormToComplex hℚ hℂ Q` vanishes on
`mhs.WC k × mhs.WC l` whenever `k + l < 2 * w`. -/
theorem WC_orthogonal_of_lt (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {k l : ℤ}
    (hkl : k + l < 2 * w) {x y : Vℂ} (hx : x ∈ mhs.WC k) (hy : y ∈ mhs.WC l) :
    ratBilinFormToComplex hℚ hℂ Q x y = 0 := by
  rw [MixedHodgeStructure.WC_def, hL.WQ_eq,
    rationalToComplexSubmodule_endMonodromyWeightFiltration] at hx hy
  exact Module.End.bilinForm_eq_zero_of_mem_monodromyWeightFiltration
    (LinearMap.BilinForm.isInfinitesimalIsometry_iff.1
      (isInfinitesimalIsometry_ratBilinFormToComplex hL.infinitesimal_isometry))
    hkl hx hy

/-- On a polarized limiting mixed Hodge structure, `conjF p` and `conjF (w + 1 - p)` are orthogonal
under `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem orthogonal_conjF (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (p : ℤ)
    {x y : Vℂ} (hx : x ∈ mhs.conjF p) (hy : y ∈ mhs.conjF (w + 1 - p)) :
    ratBilinFormToComplex hℚ hℂ Q x y = 0 := by
  rw [MixedHodgeStructure.mem_conjF_iff] at hx hy
  have h0 := hL.orthogonal_F p (latticeConj hℂ x) hx (latticeConj hℂ y) hy
  rw [ratBilinFormToComplex_latticeConj] at h0
  exact (map_eq_zero (starRingEnd ℂ)).1 h0

/-- **Deligne-splitting `Q_ℂ`-orthogonality**: on any polarized limiting mixed Hodge structure of
weight `w`, `mhs.deligneSplitting p q` and `mhs.deligneSplitting r s` are `Q_ℂ`-orthogonal whenever
`(r, s) ≠ (w - p, w - q)`. -/
theorem deligneSplitting_orthogonal_of_ne (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (p q r s : ℤ) (hne : (r, s) ≠ (w - p, w - q))
    {x y : Vℂ} (hx : x ∈ mhs.deligneSplitting p q) (hy : y ∈ mhs.deligneSplitting r s) :
    ratBilinFormToComplex hℚ hℂ Q x y = 0 := by
  set Qℂ := ratBilinFormToComplex hℚ hℂ Q
  obtain ⟨k₀, hk₀⟩ := mhs.WC_bot
  have key : ∀ m : ℤ, 2 * k₀ ≤ m → ∀ a b c d : ℤ, (a + b) + (c + d) ≤ m →
      (c, d) ≠ (w - a, w - b) →
      ∀ u ∈ mhs.deligneSplitting a b, ∀ v ∈ mhs.deligneSplitting c d, Qℂ u v = 0 := by
    refine Int.leInduction ?_ ?_
    · intro a b c d hsum _ u hu v hv
      rcases le_or_gt (a + b) k₀ with hab | hab
      · have hu0 : u = 0 :=
          (Submodule.mem_bot ℂ).1 (mhs.deligneSplitting_eq_bot_of_WC_eq_bot hk₀ hab ▸ hu)
        rw [hu0, map_zero, LinearMap.zero_apply]
      · have hv0 : v = 0 := (Submodule.mem_bot ℂ).1
          (mhs.deligneSplitting_eq_bot_of_WC_eq_bot hk₀ (show c + d ≤ k₀ by omega) ▸ hv)
        rw [hv0, map_zero]
    · intro m _ ih a b c d hsum hcd_ne u hu v hv
      by_cases hF_gt : w < a + c
      · exact hL.orthogonal_F a u (mhs.deligneSplitting_le_F a b hu)
          v (mhs.F_antitone (by omega) (mhs.deligneSplitting_le_F c d hv))
      · by_cases hW_lt : (a + b) + (c + d) < 2 * w
        · exact hL.WC_orthogonal_of_lt hW_lt
            (mhs.deligneSplitting_le_WC a b hu) (mhs.deligneSplitting_le_WC c d hv)
        · have hbd_gt : w < b + d := by
            by_contra hle
            exact hcd_ne (Prod.ext (by omega) (by omega))
          suffices hconj : Qℂ (latticeConj hℂ u) (latticeConj hℂ v) = 0 by
            rw [ratBilinFormToComplex_latticeConj] at hconj
            exact (map_eq_zero (starRingEnd ℂ)).1 hconj
          have hu_mem : latticeConj hℂ u ∈
              mhs.deligneSplitting b a ⊔ mhs.deligneSplittingBelow b a := by
            rw [← mhs.map_latticeConj_deligneSplitting_sup_below a b]
            exact Submodule.mem_sup_left ⟨u, hu, rfl⟩
          have hv_mem : latticeConj hℂ v ∈
              mhs.deligneSplitting d c ⊔ mhs.deligneSplittingBelow d c := by
            rw [← mhs.map_latticeConj_deligneSplitting_sup_below c d]
            exact Submodule.mem_sup_left ⟨v, hv, rfl⟩
          have hpair : mhs.deligneSplitting b a ⊔ mhs.deligneSplittingBelow b a ≤
              LinearMap.ker (LinearMap.flip Qℂ (latticeConj hℂ v)) := by
            refine sup_le (fun u₀ hu₀ ↦ ?_)
              (mhs.deligneSplittingBelow_le_iff.2 fun a' ha' b' hb' u' hu' ↦ ?_)
            · rw [LinearMap.mem_ker, LinearMap.flip_apply]
              have hr : mhs.deligneSplitting d c ⊔ mhs.deligneSplittingBelow d c ≤
                  LinearMap.ker (Qℂ u₀) := by
                refine sup_le (fun v₀ hv₀ ↦ ?_)
                  (mhs.deligneSplittingBelow_le_iff.2 fun c' hc' d' hd' v' hv' ↦ ?_)
                · exact hL.orthogonal_F b u₀ (mhs.deligneSplitting_le_F b a hu₀)
                    v₀ (mhs.F_antitone (by omega) (mhs.deligneSplitting_le_F d c hv₀))
                · exact ih b a c' d' (by omega)
                    (fun h ↦ absurd (Prod.mk.inj h).2 (by omega)) u₀ hu₀ v' hv'
              exact hr hv_mem
            · rw [LinearMap.mem_ker, LinearMap.flip_apply]
              have hr : mhs.deligneSplitting d c ⊔ mhs.deligneSplittingBelow d c ≤
                  LinearMap.ker (Qℂ u') := by
                refine sup_le (fun v₀ hv₀ ↦ ?_)
                  (mhs.deligneSplittingBelow_le_iff.2 fun c' hc' d' hd' v' hv' ↦ ?_)
                · exact ih a' b' d c (by omega)
                    (fun h ↦ absurd (Prod.mk.inj h).2 (by omega)) u' hu' v₀ hv₀
                · exact ih a' b' c' d' (by omega)
                    (fun h ↦ absurd (Prod.mk.inj h).2 (by omega)) u' hu' v' hv'
              exact hr hv_mem
          exact hpair hu_mem
  exact key (max (2 * k₀) ((p + q) + (r + s))) (le_max_left _ _) p q r s
    (le_max_right _ _) hne x hx y hy

/-- **Pearlstein–Fernandez convolution theorem (c)**: for any polarized limiting mixed Hodge
structure of weight `w`, `pearlsteinOppositeFiltration` equals the convolution of
`mhs.conjDualFiltration Q w` with `mhs.WC`. -/
theorem pearlsteinOppositeFiltration_eq_filtrationConv
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) :
    mhs.pearlsteinOppositeFiltration =
      filtrationConv (mhs.conjDualFiltration Q w) mhs.WC := by
  set Qℂ := ratBilinFormToComplex hℚ hℂ Q
  have hQ_nondeg : Qℂ.Nondegenerate := nondegenerate_ratBilinFormToComplex hℚ hℂ hL.nondegenerate
  funext p
  rw [filtrationConv_def]
  refine le_antisymm ?_ (iSup_le fun r ↦ ?_)
  · rw [mhs.pearlsteinOppositeFiltration_eq_biSup p]
    refine iSup₂_le fun aq haq ↦ ?_
    rcases aq with ⟨a, q⟩
    dsimp only at haq ⊢
    rw [mhs.deligneSplitting_def a q]
    refine inf_le_right.trans (sup_le ?_ (iSup_le fun j ↦ ?_))
    · refine le_iSup_of_le (p - (a + q)) ?_
      rw [mhs.conjDualFiltration_def, sub_sub_cancel]
      refine inf_le_inf (fun y hy z hz ↦ ?_) le_rfl
      exact hL.orthogonal_conjF (w + 1 + (p - (a + q))) hz (mhs.conjF_antitone (by omega) hy)
    · refine le_iSup_of_le (p - (a + q - (j : ℤ) - 2)) ?_
      rw [mhs.conjDualFiltration_def, sub_sub_cancel]
      refine inf_le_inf (fun y hy z hz ↦ ?_) le_rfl
      exact hL.orthogonal_conjF (w + 1 + (p - (a + q - (j : ℤ) - 2))) hz
        (mhs.conjF_antitone (by omega) hy)
  · set k := p - r
    have hr_eq : w + 1 + r = w + 1 + p - k := by omega
    rw [mhs.conjDualFiltration_def, hr_eq]
    rintro x ⟨hx_orth, hxW⟩
    let comp (ab : ℤ × ℤ) : Vℂ := mhs.deligneProj ab.1 ab.2 x
    have hcomp_mem (ab : ℤ × ℤ) : comp ab ∈ mhs.deligneSplitting ab.1 ab.2 :=
      mhs.deligneProj_mem ab.1 ab.2 x
    have hsum_x : ∑ ab ∈ mhs.deligneSupportBox, comp ab = x := mhs.sum_deligneProj_apply x
    have hcomp_gt_k (ab : ℤ × ℤ) (hab : k < ab.1 + ab.2) : comp ab = 0 := by
      have hW_ker : mhs.WC k ≤ LinearMap.ker (mhs.deligneProj ab.1 ab.2) := by
        rw [mhs.WC_eq_iSup_deligneSplitting k]
        refine iSup₂_le fun rs hrs u hu ↦ ?_
        rw [LinearMap.mem_ker]
        exact mhs.deligneProj_of_mem_ne (fun h ↦ by have := Prod.mk.inj h; omega) hu
      exact hW_ker hxW
    obtain ⟨k₀, hk₀⟩ := mhs.WC_bot
    have hvanish : ∀ m : ℤ, m ≤ k + 1 → ∀ ab : ℤ × ℤ, m ≤ ab.1 + ab.2 → p < ab.1 →
        comp ab = 0 := by
      refine Int.leInductionDown ?_ ?_
      · intro ab hab _
        exact hcomp_gt_k ab (by omega)
      · intro m _ ih ab hab hp_lt
        rcases lt_or_eq_of_le (show m - 1 ≤ ab.1 + ab.2 from hab) with hlt | heq
        · exact ih ab (by omega) hp_lt
        · have hab_le_k : ab.1 + ab.2 ≤ k := by omega
          apply hQ_nondeg.2 (comp ab)
          have hker : (⊤ : Submodule ℂ Vℂ) ≤ LinearMap.ker (LinearMap.flip Qℂ (comp ab)) := by
            rw [← mhs.iSup_deligneSplittingFamily_eq_top]
            refine iSup_le fun rs z₀ hz₀ ↦ ?_
            rw [MixedHodgeStructure.deligneSplittingFamily_apply] at hz₀
            rw [LinearMap.mem_ker, LinearMap.flip_apply]
            by_cases hrs : rs = (w - ab.1, w - ab.2)
            · subst hrs
              have hz₀_eq : Qℂ z₀ (comp ab) = Qℂ z₀ x := by
                rw [← hsum_x, map_sum]
                by_cases hmem : ab ∈ mhs.deligneSupportBox
                · rw [Finset.sum_eq_single ab (fun cd _ hcd ↦ ?_) (fun h ↦ absurd hmem h)]
                  exact hL.deligneSplitting_orthogonal_of_ne (w - ab.1) (w - ab.2) cd.1 cd.2
                    (fun h ↦ hcd (Prod.ext (by have := (Prod.mk.inj h).1; omega)
                      (by have := (Prod.mk.inj h).2; omega))) hz₀ (hcomp_mem cd)
                · rw [Finset.sum_eq_zero fun cd hcd ↦ ?_]
                  · have hc0 : comp ab = 0 := (Submodule.mem_bot ℂ).1
                      (mhs.deligneSplitting_eq_bot_of_notMem_box hmem ▸ hcomp_mem ab)
                    rw [hc0, map_zero]
                  · have hne : cd ≠ ab := fun h ↦ hmem (h ▸ hcd)
                    exact hL.deligneSplitting_orthogonal_of_ne (w - ab.1) (w - ab.2) cd.1 cd.2
                      (fun h ↦ hne (Prod.ext (by have := (Prod.mk.inj h).1; omega)
                        (by have := (Prod.mk.inj h).2; omega))) hz₀ (hcomp_mem cd)
              rw [hz₀_eq]
              have hz₀_sup : z₀ ∈
                  (mhs.deligneSplitting (w - ab.2) (w - ab.1)).map (latticeConj hℂ) ⊔
                    mhs.deligneSplittingBelow (w - ab.1) (w - ab.2) := by
                rw [mhs.map_latticeConj_deligneSplitting_sup_below (w - ab.2) (w - ab.1)]
                exact Submodule.mem_sup_left hz₀
              have hsup_ker :
                  (mhs.deligneSplitting (w - ab.2) (w - ab.1)).map (latticeConj hℂ) ⊔
                    mhs.deligneSplittingBelow (w - ab.1) (w - ab.2) ≤
                    LinearMap.ker (LinearMap.flip Qℂ x) := by
                refine sup_le ?_ (mhs.deligneSplittingBelow_le_iff.2 fun c hc d hd u hu ↦ ?_)
                · rintro _ ⟨w₀, hw₀, rfl⟩
                  refine hx_orth _ (mhs.conjF_antitone (show w + 1 + p - k ≤ w - ab.2 by omega) ?_)
                  rw [MixedHodgeStructure.conjF_def]
                  exact ⟨w₀, mhs.deligneSplitting_le_F _ _ hw₀, rfl⟩
                · rw [LinearMap.mem_ker, LinearMap.flip_apply, ← hsum_x, map_sum]
                  refine Finset.sum_eq_zero fun cd _ ↦ ?_
                  by_cases hcd : cd = (w - c, w - d)
                  · subst hcd
                    rw [ih (w - c, w - d) (by dsimp only; omega) (by dsimp only; omega), map_zero]
                  · exact hL.deligneSplitting_orthogonal_of_ne c d cd.1 cd.2 hcd hu (hcomp_mem cd)
              exact hsup_ker hz₀_sup
            · exact hL.deligneSplitting_orthogonal_of_ne rs.1 rs.2 ab.1 ab.2
                (fun h ↦ hrs (Prod.ext (by have := (Prod.mk.inj h).1; omega)
                  (by have := (Prod.mk.inj h).2; omega))) hz₀ (hcomp_mem ab)
          exact fun v ↦ hker Submodule.mem_top
    rw [← hsum_x]
    refine Submodule.sum_mem _ fun ab _ ↦ ?_
    rcases le_or_gt ab.1 p with hab | hab
    · exact mhs.deligneSplitting_le_pearlsteinOppositeFiltration hab ab.2 (hcomp_mem ab)
    · rcases le_or_gt (ab.1 + ab.2) k₀ with hbot | hbot
      · have hc0 : comp ab = 0 := (Submodule.mem_bot ℂ).1
          (mhs.deligneSplitting_eq_bot_of_WC_eq_bot hk₀ hbot ▸ hcomp_mem ab)
        rw [hc0]; exact zero_mem _
      · rw [hvanish (min k₀ (k + 1)) (min_le_right _ _) ab (by omega) hab]
        exact zero_mem _

/-- **Nilpotent-orbit invariance of the Pearlstein–Fernandez convolution**: for every `z : ℂ`,
replacing `mhs.conjF (w + 1 + r)` by its image under
`IsNilpotent.exp (starRingEnd ℂ z • N_ℂ)` leaves the convolution equal to
`mhs.pearlsteinOppositeFiltration`. -/
theorem filtrationConv_orthogonal_map_exp_conjF_eq
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (z : ℂ) :
    filtrationConv
      (fun r ↦ (ratBilinFormToComplex hℚ hℂ Q).orthogonal
        ((mhs.conjF (w + 1 + r)).map
          (IsNilpotent.exp (starRingEnd ℂ z • rationalMapToComplex hℚ hℂ hℚ hℂ N))))
      mhs.WC = mhs.pearlsteinOppositeFiltration := by
  set Qℂ := ratBilinFormToComplex hℚ hℂ Q
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  set D : Module.End ℂ Vℂ := starRingEnd ℂ z • Nℂ
  have hW_N : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2) :=
    hL.WQ_eq ▸ N.map_monodromyWeightFiltration_le w
  have hD_minus : D ∈ mhs.pearlsteinMinusSubspace :=
    Submodule.smul_mem _ _ (mhs.rationalMapToComplex_mem_pearlsteinMinusSubspace N hW_N hL.map_F_le)
  have hD_nil : IsNilpotent D := mhs.isNilpotent_of_mem_pearlsteinMinusSubspace hD_minus
  have hD_iso : Qℂ.IsInfinitesimalIsometry D :=
    (isInfinitesimalIsometry_ratBilinFormToComplex hL.infinitesimal_isometry).smul (starRingEnd ℂ z)
  let e : Vℂ ≃ₗ[ℂ] Vℂ := LinearEquiv.ofLinearMap (IsNilpotent.exp D) (IsNilpotent.exp (-D))
    (IsNilpotent.exp_mul_exp_neg_self hD_nil) (IsNilpotent.exp_neg_mul_exp_self hD_nil)
  have horth_map (S : Submodule ℂ Vℂ) :
      Qℂ.orthogonal (S.map e.toLinearMap) = (Qℂ.orthogonal S).map e.toLinearMap := by
    ext y
    refine ⟨fun hy ↦ ⟨e.symm y, fun s hs ↦ ?_, e.apply_symm_apply y⟩, ?_⟩
    · rw [← bilinForm_exp_isometry Qℂ hD_nil hD_iso s (e.symm y)]
      change Qℂ (e s) (e (e.symm y)) = 0
      rw [e.apply_symm_apply]
      exact hy (e s) ⟨s, hs, rfl⟩
    · rintro ⟨u, hu, rfl⟩ _ ⟨s, hs, rfl⟩
      change Qℂ (IsNilpotent.exp D s) (IsNilpotent.exp D u) = 0
      rw [bilinForm_exp_isometry Qℂ hD_nil hD_iso s u]
      exact hu s hs
  have hWC_map (k : ℤ) : (mhs.WC k).map e.toLinearMap = mhs.WC k := by
    have hmap_le : ∀ E : Module.End ℂ Vℂ, ∀ m : ℕ, E ^ m = 0 →
        (∀ l, (mhs.WC l).map E ≤ mhs.WC l) → (mhs.WC k).map (IsNilpotent.exp E) ≤ mhs.WC k := by
      intro E m hm hEW
      have hpow : ∀ i : ℕ, (mhs.WC k).map (E ^ i) ≤ mhs.WC k := fun i ↦ by
        induction i with
        | zero => simp [Module.End.one_eq_id]
        | succ i ih =>
          rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
          exact (Submodule.map_mono ih).trans (hEW k)
      rw [IsNilpotent.exp_eq_sum hm]
      rintro _ ⟨x, hx, rfl⟩
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      change algebraMap ℚ ℂ ((i ! : ℚ)⁻¹) • (E ^ i) x ∈ mhs.WC k
      exact Submodule.smul_mem _ _ (hpow i ⟨x, hx, rfl⟩)
    have hDW : ∀ l, (mhs.WC l).map D ≤ mhs.WC l := fun l ↦ by
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.smul_mem _ (starRingEnd ℂ z) ?_
      exact mhs.WC_monotone (by omega)
        (map_rationalToComplexSubmodule_le hℚ hℂ hℚ hℂ N (hW_N l) ⟨x, hx, rfl⟩)
    obtain ⟨m, hm⟩ := hD_nil
    refine le_antisymm (hmap_le D m hm hDW) fun x hx ↦ ?_
    have hm_neg : (-D) ^ m = 0 := by rw [neg_pow, hm, mul_zero]
    refine ⟨e.symm x, hmap_le (-D) m hm_neg (fun l ↦ ?_) ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
    rintro _ ⟨y, hy, rfl⟩; exact neg_mem (hDW l ⟨y, hy, rfl⟩)
  funext p
  rw [filtrationConv_def]
  have hcongr (r : ℤ) :
      Qℂ.orthogonal ((mhs.conjF (w + 1 + r)).map (IsNilpotent.exp D)) ⊓ mhs.WC (p - r) =
        (mhs.conjDualFiltration Q w r ⊓ mhs.WC (p - r)).map e.toLinearMap := by
    rw [mhs.conjDualFiltration_def, Submodule.map_inf e.toLinearMap e.injective, hWC_map (p - r),
      ← horth_map]
    rfl
  simp_rw [hcongr, ← Submodule.map_iSup]
  rw [← filtrationConv_def, ← hL.pearlsteinOppositeFiltration_eq_filtrationConv]
  exact mhs.map_pearlsteinOppositeFiltration_exp hD_minus p

end IsPolarizedLimitingMHS

end PearlsteinOpposite

end TauCeti.Hodge
