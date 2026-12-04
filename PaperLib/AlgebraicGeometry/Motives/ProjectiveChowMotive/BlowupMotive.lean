module

public import PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.ProjectiveBundleMotive
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion

/-!
# Manin's Blowup Motive Formula and Exceptional Excess Splittings

Following Manin (*Correspondences, Motifs and Monoidal Transformations*, §9) and Fulton
(*Intersection Theory*, Proposition 6.7), this module establishes codimension-$c$ motivic blowup
decompositions $M_{\widetilde{X}} \cong M_X \oplus \bigoplus_{k=1}^{c-1} M_Z(-k)$ across
preadditive and spherical monoidal categories (`IsMotivicBlowupDecomp`, `blowupIso`, `codimOneIso`),
Grothendieck's projective bundle algebra $A_n$ (`excessKerCoord`, `kerRelPushforwardBasis`,
`blowupFiberedQuotientEquiv`), and `TauCeti.AlgebraicGeometry.Chow.ChowGroup`, together with
Euler-characteristic and point-counting identities. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.blowupSummandObj`, `PaperLib.CategoryTheory.blowupSummandIncl`,
  `PaperLib.CategoryTheory.blowupSummandProj`, `PaperLib.CategoryTheory.IsMotivicBlowupDecomp`,
  `PaperLib.CategoryTheory.IsMotivicBlowupDecomp.blowupIso`,
  `PaperLib.CategoryTheory.IsMotivicBlowupDecomp.baseProjector`,
  `PaperLib.CategoryTheory.IsMotivicBlowupDecomp.excProjector`,
  `PaperLib.CategoryTheory.IsMotivicBlowupDecomp.codimOneIso`:
  categorical motivic blowup systems, canonical biproduct isomorphisms, complementary base and
  exceptional projectors, and codimension-one collapse isomorphisms.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.excessKerCoord`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.kerRelPushforwardEquiv`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.kerRelPushforwardBasis`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.relPushforwardTensor`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.excessKerTensorProj`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowupExcessMap`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowupExcessRetract`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowupFiberedQuotientEquiv`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowupQuotientPull`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowupQuotientPush`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowupQuotientExcPush`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowupQuotientExcPull`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.chowBlowupFiberedQuotientEquiv`:
  excess kernel coordinates, free basis of $\ker(\pi_*)$, diagonal excess embedding and retraction,
  and algebraic and Chow-group fibered blowup quotient equivalences.

## Main results

* `PaperLib.CategoryTheory.isMotivicBlowupDecomp_iff_isSplitBiproductDecomp`,
  `PaperLib.CategoryTheory.IsMotivicBlowupDecomp.isCompleteOrthogonalProjectors`,
  `PaperLib.CategoryTheory.IsMotivicBlowupDecomp.excProjector_eq_zero_of_eq_one`,
  `PaperLib.CategoryTheory.IsMotivicBlowupDecomp.quantumDim_eq_add_sum`,
  `PaperLib.CategoryTheory.IsMotivicBlowupDecomp.quantumDim_eq_add_sum_of_iso_tensorPow`:
  equivalence with split biproduct decompositions, orthogonal projector completeness,
  codimension-one collapse, and spherical quantum-dimension blowup formulas.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.eq_relPushforward_hornerDualClass_zero_add_sum`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowupExcessRetract_comp_blowupExcessMap`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.injective_blowupExcessMap`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.isMotivicBlowupDecomp_prodPi`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.isMotivicBlowupDecomp_fiberedQuotient`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.isMotivicBlowupDecomp_chowFiberedQuotient`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.isMotivicBlowupDecomp_chowClosedImmersion`:
  excess-basis splitting, split monomorphism of the diagonal excess map, and algebraic and
  scheme-grounded Chow-group blowup decompositions.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowup_euler_char_eval_one`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.mul_sum_blowup_geom_pow`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.excessKerCoord_fin_two_tautologicalClass`,
  `PaperLib.CategoryTheory.not_isMotivicBlowupDecomp_ratProdZero`:
  Euler-characteristic and geometric point-counting identities, codimension-two coordinate formula,
  and negative sharpness witness on `ModuleCat ℚ`.

## References

* Yu. I. Manin, *Correspondences, motifs and monoidal transformations*, Mathematics of the
  USSR-Sbornik **6** (1968), no. 4, 439–470, DOI: `10.1070/sm1968v006n04abeh001070`.
* W. Fulton, *Intersection Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer,
  1998, DOI: `10.1007/978-1-4612-1700-8`.
* A. J. Scholl, *Classical motives*, in *Motives (Seattle, WA, 1991), Part 1*, Proceedings of
  Symposia in Pure Mathematics, American Mathematical Society, 1994,
  DOI: `10.1090/pspum/055.1/1265529`.
* J. P. Murre, J. Nagel, and C. A. M. Peters, *Lectures on the Theory of Pure Motives*,
  University Lecture Series, American Mathematical Society, 2013, DOI: `10.1090/ulect/061`.

## Tags

blowup motive, Manin's blowup formula, excess intersection, Grothendieck ring, projective bundle,
orthogonal projectors, Chow motives, Chow groups, spherical category
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.ProjectiveBundle
open PaperLib.CategoryTheory PaperLib.AlgebraicGeometry.ProjectiveBundle

namespace PaperLib.CategoryTheory

/-! ### 1. Categorical motivic blowup decomposition and codimension-one collapse -/

section SummandIndexing
variable {M : Type*} {c : ℕ}

/-- Combined summand family indexed by `Option (Fin (c - 1))` sending `none` to `MX` and `some k`
to `MZ k`. -/
@[expose] def blowupSummandObj (MX : M) (MZ : Fin (c - 1) → M) : Option (Fin (c - 1)) → M :=
  fun o ↦ Option.elim o MX MZ

/-- Defining formula for `blowupSummandObj`. -/
theorem blowupSummandObj_def (MX : M) (MZ : Fin (c - 1) → M) :
    blowupSummandObj MX MZ = fun o ↦ Option.elim o MX MZ := rfl

/-- On `none`, `blowupSummandObj MX MZ` evaluates to the base motive `MX`. -/
@[simp, grind =] theorem blowupSummandObj_none (MX : M) (MZ : Fin (c - 1) → M) :
    blowupSummandObj MX MZ none = MX := rfl

/-- On `some k`, `blowupSummandObj MX MZ` evaluates to the `k`-th exceptional summand `MZ k`. -/
@[simp, grind =] theorem blowupSummandObj_some (MX : M) (MZ : Fin (c - 1) → M) (k : Fin (c - 1)) :
    blowupSummandObj MX MZ (some k) = MZ k := rfl

variable [Category* M] {MX MXtilde : M} {MZ : Fin (c - 1) → M}

/-- Combined inclusion family out of `blowupSummandObj MX MZ` into `MXtilde`, sending `none` to
`pPull` and `some k` to `excPush k`. -/
@[expose] def blowupSummandIncl (pPull : MX ⟶ MXtilde) (excPush : ∀ k : Fin (c -
  1), MZ k ⟶ MXtilde) :
    ∀ o : Option (Fin (c - 1)), blowupSummandObj MX MZ o ⟶ MXtilde
  | none => pPull
  | some k => excPush k

/-- Defining formula for `blowupSummandIncl`. -/
theorem blowupSummandIncl_def (pPull : MX ⟶ MXtilde) (excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde) :
    blowupSummandIncl pPull excPush = fun o ↦
      match o with | none => pPull | some k => excPush k := rfl

/-- On `none`, `blowupSummandIncl` evaluates to `pPull`. -/
@[simp, grind =] theorem blowupSummandIncl_none (pPull : MX ⟶ MXtilde)
    (excPush : ∀ k, MZ k ⟶ MXtilde) : blowupSummandIncl pPull excPush none = pPull := rfl

/-- On `some k`, `blowupSummandIncl` evaluates to `excPush k`. -/
@[simp, grind =] theorem blowupSummandIncl_some (pPull : MX ⟶ MXtilde)
    (excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde) (k : Fin (c - 1)) :
    blowupSummandIncl pPull excPush (some k) = excPush k := rfl

/-- Combined projection family from `MXtilde` onto `blowupSummandObj MX MZ`, sending `none` to
`pPush` and `some k` to `excPull k`. -/
@[expose] def blowupSummandProj (pPush : MXtilde ⟶ MX) (excPull : ∀ k : Fin (c -
  1), MXtilde ⟶ MZ k) :
    ∀ o : Option (Fin (c - 1)), MXtilde ⟶ blowupSummandObj MX MZ o
  | none => pPush
  | some k => excPull k

/-- Defining formula for `blowupSummandProj`. -/
theorem blowupSummandProj_def (pPush : MXtilde ⟶ MX) (excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k) :
    blowupSummandProj pPush excPull = fun o ↦
      match o with | none => pPush | some k => excPull k := rfl

/-- On `none`, `blowupSummandProj` evaluates to `pPush`. -/
@[simp, grind =] theorem blowupSummandProj_none (pPush : MXtilde ⟶ MX)
    (excPull : ∀ k, MXtilde ⟶ MZ k) : blowupSummandProj pPush excPull none = pPush := rfl

/-- On `some k`, `blowupSummandProj` evaluates to `excPull k`. -/
@[simp, grind =] theorem blowupSummandProj_some (pPush : MXtilde ⟶ MX)
    (excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k) (k : Fin (c - 1)) :
    blowupSummandProj pPush excPull (some k) = excPull k := rfl
end SummandIndexing

section CategoricalBlowup
variable {M : Type*} [Category* M] [Preadditive M] {c : ℕ}
  {MX MXtilde : M} {MZ : Fin (c - 1) → M}

/-- Codimension-`c` motivic blowup decomposition in a preadditive category `M`: pullback
`pPull : MX ⟶ MXtilde` and pushforward `pPush : MXtilde ⟶ MX` satisfy `pPull ≫ pPush = 𝟙 MX`, while
the `c - 1` exceptional pushforwards `excPush` and dual pullbacks `excPull` are mutually orthogonal
to `(pPull, pPush)`, satisfy Kronecker duality, and complete `𝟙 MXtilde`. -/
@[expose] def IsMotivicBlowupDecomp (pPull : MX ⟶ MXtilde) (pPush : MXtilde ⟶ MX)
    (excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde)
    (excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k) : Prop :=
  pPull ≫ pPush = 𝟙 MX ∧
    ((∀ k, excPush k ≫ pPush = 0) ∧ (∀ k, pPull ≫ excPull k = 0)) ∧
    ((∀ k, excPush k ≫ excPull k = 𝟙 (MZ k)) ∧ (∀ k l, k ≠ l → excPush k ≫ excPull l = 0)) ∧
    pPush ≫ pPull + ∑ k, excPull k ≫ excPush k = 𝟙 MXtilde

/-- Defining equality for `IsMotivicBlowupDecomp`. -/
theorem isMotivicBlowupDecomp_def (pPull : MX ⟶ MXtilde) (pPush : MXtilde ⟶ MX)
    (excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde) (excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k) :
    IsMotivicBlowupDecomp pPull pPush excPush excPull =
      (pPull ≫ pPush = 𝟙 MX ∧ ((∀ k, excPush k ≫ pPush = 0) ∧ (∀ k, pPull ≫ excPull k = 0)) ∧
        ((∀ k, excPush k ≫ excPull k = 𝟙 (MZ k)) ∧ (∀ k l, k ≠ l → excPush k ≫ excPull l = 0)) ∧
        pPush ≫ pPull + ∑ k, excPull k ≫ excPush k = 𝟙 MXtilde) := rfl

/-- Logical unfolding of `IsMotivicBlowupDecomp`. -/
@[grind =] theorem isMotivicBlowupDecomp_iff (pPull : MX ⟶ MXtilde) (pPush : MXtilde ⟶ MX)
    (excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde) (excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k) :
    IsMotivicBlowupDecomp pPull pPush excPush excPull ↔
      pPull ≫ pPush = 𝟙 MX ∧ ((∀ k, excPush k ≫ pPush = 0) ∧ (∀ k, pPull ≫ excPull k = 0)) ∧
        ((∀ k, excPush k ≫ excPull k = 𝟙 (MZ k)) ∧ (∀ k l, k ≠ l → excPush k ≫ excPull l = 0)) ∧
        pPush ≫ pPull + ∑ k, excPull k ≫ excPush k = 𝟙 MXtilde := Iff.rfl

/-- `IsMotivicBlowupDecomp` is equivalent to `IsSplitBiproductDecomp` on the combined
`Option (Fin (c - 1))`-indexed summand family. -/
theorem isMotivicBlowupDecomp_iff_isSplitBiproductDecomp (pPull : MX ⟶ MXtilde)
    (pPush : MXtilde ⟶ MX) (excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde)
    (excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k) :
    IsMotivicBlowupDecomp pPull pPush excPush excPull ↔
      IsSplitBiproductDecomp (blowupSummandIncl pPull excPush)
        (blowupSummandProj pPush excPull) := by
  rw [isSplitBiproductDecomp_iff, isMotivicBlowupDecomp_iff]
  refine ⟨fun ⟨hb, ⟨h1, h2⟩, ⟨h3, h4⟩, hs⟩ ↦ ⟨by rintro (_ | k); exacts [hb, h3 k], ?_, ?_⟩,
    fun ⟨hd, ho, hs⟩ ↦ ⟨hd none, ⟨fun k ↦ ho (some k) none (Option.some_ne_none k),
      fun k ↦ ho none (some k) (Option.some_ne_none k).symm⟩,
      ⟨fun k ↦ hd (some k), fun k l hkl ↦ ho (some k) (some l) ((Option.some_injective _).ne hkl)⟩,
      by rw [Fintype.sum_option, blowupSummandProj_none, blowupSummandIncl_none] at hs; exact hs⟩⟩
  · rintro (_ | k) (_ | l) hne
    exacts [absurd rfl hne, h2 l, h1 k, h4 k l fun hkl ↦ hne (congr_arg some hkl)]
  · rw [Fintype.sum_option, blowupSummandProj_none, blowupSummandIncl_none]; exact hs

namespace IsMotivicBlowupDecomp
variable {pPull : MX ⟶ MXtilde} {pPush : MXtilde ⟶ MX}
  {excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde} {excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k}

/-- Birational splitting relation `pPull ≫ pPush = 𝟙 MX`. -/
@[reassoc] theorem pPull_pPush (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    pPull ≫ pPush = 𝟙 MX := h.1
/-- Exceptional pushforwards vanish under `pPush`: `excPush k ≫ pPush = 0`. -/
@[reassoc] theorem excPush_pPush (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (k : Fin (c - 1)) : excPush k ≫ pPush = 0 := h.2.1.1 k
/-- Pullback from the base vanishes under each `excPull k`: `pPull ≫ excPull k = 0`. -/
@[reassoc] theorem pPull_excPull (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (k : Fin (c - 1)) : pPull ≫ excPull k = 0 := h.2.1.2 k
/-- Diagonal Kronecker identity `excPush k ≫ excPull k = 𝟙 (MZ k)` on exceptional summands. -/
@[reassoc] theorem excPush_excPull_self (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (k : Fin (c - 1)) : excPush k ≫ excPull k = 𝟙 (MZ k) := h.2.2.1.1 k
/-- Off-diagonal orthogonality `excPush k ≫ excPull l = 0` (`k ≠ l`) on exceptional summands. -/
@[reassoc] theorem excPush_excPull_of_ne (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    {k l : Fin (c - 1)} (hkl : k ≠ l) : excPush k ≫ excPull l = 0 := h.2.2.1.2 k l hkl
/-- Completeness identity `pPush ≫ pPull + ∑ k, excPull k ≫ excPush k = 𝟙 MXtilde`. -/
theorem total (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    pPush ≫ pPull + ∑ k : Fin (c - 1), excPull k ≫ excPush k = 𝟙 MXtilde := h.2.2.2
/-- Viewing a motivic blowup decomposition as a split biproduct system indexed by
`Option (Fin (c - 1))`. -/
theorem isSplitBiproductDecomp (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    IsSplitBiproductDecomp (blowupSummandIncl pPull excPush) (blowupSummandProj pPush excPull) :=
  (isMotivicBlowupDecomp_iff_isSplitBiproductDecomp pPull pPush excPush excPull).mp h

/-- Additive functors preserve motivic blowup decompositions. -/
theorem map {D : Type*} [Category* D] [Preadditive D]
    (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) (F : M ⥤ D) [F.Additive] :
    IsMotivicBlowupDecomp (F.map pPull) (F.map pPush) (fun k ↦ F.map (excPush k))
      (fun k ↦ F.map (excPull k)) := by
  refine ⟨by rw [← F.map_comp, h.pPull_pPush, F.map_id],
    ⟨fun k ↦ by rw [← F.map_comp, h.excPush_pPush, F.map_zero],
      fun k ↦ by rw [← F.map_comp, h.pPull_excPull, F.map_zero]⟩,
    ⟨fun k ↦ by rw [← F.map_comp, h.excPush_excPull_self, F.map_id],
      fun k l hkl ↦ by rw [← F.map_comp, h.excPush_excPull_of_ne hkl, F.map_zero]⟩, ?_⟩
  simp_rw [← F.map_comp]; rw [← F.map_sum, ← F.map_add, h.total, F.map_id]

/-- Transporting a motivic blowup decomposition along an isomorphism `e : MXtilde ≅ N`. -/
theorem ofIso {N : M} (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) (e : MXtilde ≅ N) :
    IsMotivicBlowupDecomp (pPull ≫ e.hom) (e.inv ≫ pPush) (fun k ↦ excPush k ≫ e.hom)
      (fun k ↦ e.inv ≫ excPull k) := by
  refine ⟨by simp [h.pPull_pPush],
    ⟨fun k ↦ by simp [h.excPush_pPush k], fun k ↦ by simp [h.pPull_excPull k]⟩,
    ⟨fun k ↦ by simp [h.excPush_excPull_self k],
      fun k l hkl ↦ by simp [h.excPush_excPull_of_ne hkl]⟩, ?_⟩
  calc
    (e.inv ≫ pPush) ≫ (pPull ≫ e.hom) + ∑ k, (e.inv ≫ excPull k) ≫ (excPush k ≫ e.hom)
      = e.inv ≫ (pPush ≫ pPull + ∑ k, excPull k ≫ excPush k) ≫ e.hom := by
          simp [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sum,
            Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 N := by rw [h.total, Category.id_comp, e.inv_hom_id]

/-- Canonical Manin blowup isomorphism `MX ⊞ (⨁ MZ) ≅ MXtilde` induced by a codimension-`c`
motivic blowup decomposition whenever `⨁ MZ` and `MX ⊞ (⨁ MZ)` exist in `M`. -/
@[expose] noncomputable def blowupIso [HasBiproduct MZ] [HasBinaryBiproduct MX (⨁ MZ)]
    (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) : MX ⊞ (⨁ MZ) ≅ MXtilde where
  hom := biprod.desc pPull (biproduct.desc excPush)
  inv := biprod.lift pPush (biproduct.lift excPull)
  hom_inv_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [h.pPull_pPush]
    · apply biproduct.hom_ext; intro k; simp [h.pPull_excPull k]
    · apply biproduct.hom_ext'; intro k; simp [h.excPush_pPush k]
    · apply biproduct.hom_ext'; intro k; apply biproduct.hom_ext; intro l
      simp only [Category.assoc, biprod.inr_desc_assoc, biproduct.ι_desc_assoc,
        biprod.lift_snd_assoc, biproduct.lift_π, biprod.inr_snd_assoc, Category.id_comp]
      obtain rfl | hkl := eq_or_ne k l
      · rw [h.excPush_excPull_self, biproduct.ι_π_self]
      · rw [h.excPush_excPull_of_ne hkl, biproduct.ι_π_ne _ hkl]
  inv_hom_id := by rw [biprod.lift_desc, biproduct.lift_desc, h.total]

/-- Defining formula for `IsMotivicBlowupDecomp.blowupIso`. -/
theorem blowupIso_def [HasBiproduct MZ] [HasBinaryBiproduct MX (⨁ MZ)]
    (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    h.blowupIso = { hom := biprod.desc pPull (biproduct.desc excPush),
                    inv := biprod.lift pPush (biproduct.lift excPull),
                    hom_inv_id := h.blowupIso.hom_inv_id,
                    inv_hom_id := h.blowupIso.inv_hom_id } := rfl

/-- Forward morphism of `IsMotivicBlowupDecomp.blowupIso`. -/
@[simp, grind =] theorem blowupIso_hom [HasBiproduct MZ] [HasBinaryBiproduct MX (⨁ MZ)]
    (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    h.blowupIso.hom = biprod.desc pPull (biproduct.desc excPush) := rfl

/-- Inverse morphism of `IsMotivicBlowupDecomp.blowupIso`. -/
@[simp, grind =] theorem blowupIso_inv [HasBiproduct MZ] [HasBinaryBiproduct MX (⨁ MZ)]
    (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    h.blowupIso.inv = biprod.lift pPush (biproduct.lift excPull) := rfl

omit [Preadditive M] in
/-- Base projector `e_base = pPush ≫ pPull : MXtilde ⟶ MXtilde` cutting out `MX`. -/
@[expose] def baseProjector (pPull : MX ⟶ MXtilde) (pPush : MXtilde ⟶ MX) : MXtilde ⟶ MXtilde :=
  pPush ≫ pPull

omit [Preadditive M] in
/-- Defining formula for `IsMotivicBlowupDecomp.baseProjector`. -/
theorem baseProjector_def (pPull : MX ⟶ MXtilde) (pPush : MXtilde ⟶ MX) :
    baseProjector pPull pPush = pPush ≫ pPull := rfl

/-- Complementary exceptional projector `e_exc = 𝟙 MXtilde - pPush ≫ pPull : MXtilde ⟶ MXtilde`. -/
@[expose] def excProjector (pPull : MX ⟶ MXtilde) (pPush : MXtilde ⟶ MX) : MXtilde ⟶ MXtilde :=
  𝟙 MXtilde - pPush ≫ pPull

/-- Defining formula for `IsMotivicBlowupDecomp.excProjector`. -/
theorem excProjector_def (pPull : MX ⟶ MXtilde) (pPush : MXtilde ⟶ MX) :
    excProjector pPull pPush = 𝟙 MXtilde - pPush ≫ pPull := rfl

/-- Completeness `baseProjector + excProjector = 𝟙 MXtilde`. -/
@[simp, grind =] theorem baseProjector_add_excProjector (pPull : MX ⟶ MXtilde)
    (pPush : MXtilde ⟶ MX) :
    baseProjector pPull pPush + excProjector pPull pPush = 𝟙 MXtilde := add_sub_cancel _ _
/-- Decomposition of `excProjector` into the sum of `excPull k ≫ excPush k`. -/
theorem excProjector_eq_sum (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    excProjector pPull pPush = ∑ k : Fin (c - 1), excPull k ≫ excPush k :=
  sub_eq_of_eq_add' h.total.symm
/-- Idempotency `baseProjector ≫ baseProjector = baseProjector`. -/
theorem baseProjector_idem (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    baseProjector pPull pPush ≫ baseProjector pPull pPush = baseProjector pPull pPush := by
  simpa [baseProjector_def] using h.isSplitBiproductDecomp.projector_idem none
/-- Idempotency `excProjector ≫ excProjector = excProjector`. -/
theorem excProjector_idem (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    excProjector pPull pPush ≫ excProjector pPull pPush = excProjector pPull pPush := by
  have heq : excProjector pPull pPush = 𝟙 MXtilde - baseProjector pPull pPush := rfl
  rw [heq, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id,
    h.baseProjector_idem, sub_self, sub_zero]
/-- Orthogonality `baseProjector ≫ excProjector = 0`. -/
theorem baseProjector_comp_excProjector (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    baseProjector pPull pPush ≫ excProjector pPull pPush = 0 := by
  have heq : excProjector pPull pPush = 𝟙 MXtilde - baseProjector pPull pPush := rfl
  rw [heq, Preadditive.comp_sub, Category.comp_id, h.baseProjector_idem, sub_self]
/-- Orthogonality `excProjector ≫ baseProjector = 0`. -/
theorem excProjector_comp_baseProjector (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    excProjector pPull pPush ≫ baseProjector pPull pPush = 0 := by
  have heq : excProjector pPull pPush = 𝟙 MXtilde - baseProjector pPull pPush := rfl
  rw [heq, Preadditive.sub_comp, Category.id_comp, h.baseProjector_idem, sub_self]
/-- Each individual exceptional projector `excPull k ≫ excPush k` is idempotent. -/
theorem excSummandProjector_idem (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (k : Fin (c - 1)) :
    (excPull k ≫ excPush k) ≫ (excPull k ≫ excPush k) = excPull k ≫ excPush k :=
  h.isSplitBiproductDecomp.projector_idem (some k)
/-- Combined `Option (Fin (c - 1))`-indexed family of base and exceptional projectors forms a
complete mutually orthogonal projector family on `MXtilde`. -/
theorem isCompleteOrthogonalProjectors (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    IsCompleteOrthogonalProjectors
      (fun o : Option (Fin (c - 1)) ↦ Option.elim o (baseProjector pPull pPush)
        (fun k ↦ excPull k ≫ excPush k)) := by
  convert h.isSplitBiproductDecomp.isCompleteOrthogonalProjectors with o; cases o <;> rfl
/-- Codimension-one collapse of `excProjector` for `c ≤ 1`. -/
theorem excProjector_eq_zero_of_le_one (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (hc : c ≤ 1) : excProjector pPull pPush = 0 := by
  have hempty : IsEmpty (Fin (c - 1)) := ⟨fun k ↦ by have := k.isLt; omega⟩
  rw [h.excProjector_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]
/-- Codimension-one collapse of `excProjector` at `c = 1`: `excProjector = 0`. -/
theorem excProjector_eq_zero_of_eq_one (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (hc : c = 1) : excProjector pPull pPush = 0 := h.excProjector_eq_zero_of_le_one hc.le
/-- Codimension-one blowup isomorphism `MX ≅ MXtilde` at `c = 1` with `.hom = pPull` and
`.inv = pPush`. -/
@[expose] def codimOneIso (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) (hc : c = 1) :
    MX ≅ MXtilde where
  hom := pPull
  inv := pPush
  hom_inv_id := h.pPull_pPush
  inv_hom_id := (sub_eq_zero.mp (h.excProjector_eq_zero_of_eq_one hc)).symm

/-- Defining formula for `IsMotivicBlowupDecomp.codimOneIso`. -/
theorem codimOneIso_def (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) (hc : c = 1) :
    h.codimOneIso hc = { hom := pPull, inv := pPush, hom_inv_id := h.pPull_pPush,
                         inv_hom_id := (h.codimOneIso hc).inv_hom_id } := rfl

/-- Forward morphism of `IsMotivicBlowupDecomp.codimOneIso`. -/
@[simp, grind =] theorem codimOneIso_hom (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (hc : c = 1) : (h.codimOneIso hc).hom = pPull := rfl

/-- Inverse morphism of `IsMotivicBlowupDecomp.codimOneIso`. -/
@[simp, grind =] theorem codimOneIso_inv (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (hc : c = 1) : (h.codimOneIso hc).inv = pPush := rfl

/-- In codimension `c = 1`, `pPull : MX ⟶ MXtilde` is an isomorphism. -/
theorem isIso_pPull_of_eq_one (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (hc : c = 1) : IsIso pPull := (h.codimOneIso hc).isIso_hom
/-- In codimension `c = 1`, `pPush : MXtilde ⟶ MX` is an isomorphism. -/
theorem isIso_pPush_of_eq_one (h : IsMotivicBlowupDecomp pPull pPush excPush excPull)
    (hc : c = 1) : IsIso pPush := (h.codimOneIso hc).isIso_inv
end IsMotivicBlowupDecomp
end CategoricalBlowup

/-! ### 2. Spherical quantum dimension blowup formula -/

section SphericalBlowup
variable {M : Type*} [Category* M] [Preadditive M] [MonoidalCategory M] [MonoidalPreadditive M]
  [RigidCategory M] [TauCeti.PivotalCategory M] [TauCeti.SphericalCategory M] {c : ℕ}

namespace IsMotivicBlowupDecomp
variable {MX MXtilde : M} {MZ : Fin (c - 1) → M} {pPull : MX ⟶ MXtilde} {pPush : MXtilde ⟶ MX}
  {excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde} {excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k}

/-- Additivity of spherical quantum dimension across any codimension-`c` motivic blowup
decomposition: `dim(MXtilde) = dim(MX) + ∑ k, dim(MZ k)`. -/
theorem quantumDim_eq_add_sum (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    TauCeti.quantumDim MXtilde =
      TauCeti.quantumDim MX + ∑ k : Fin (c - 1), TauCeti.quantumDim (MZ k) := by
  rw [h.isSplitBiproductDecomp.quantumDim_eq_sum, Fintype.sum_option, blowupSummandObj_none]; rfl

/-- Spherical quantum-dimension blowup formula: if `MZ k ≅ Z_obj ⊗ L^{\otimes (k + 1)}` for
`0 ≤ k < c - 1` (corresponding to twists `1 ≤ m ≤ c - 1`), then
`dim(MXtilde) = dim(MX) + ∑ k : Fin (c - 1), dim(Z_obj) ≫ (dim(L))^{k + 1}`. -/
theorem quantumDim_eq_add_sum_of_iso_tensorPow
    (h : IsMotivicBlowupDecomp pPull pPush excPush excPull) {Z_obj L : M}
    (e : ∀ k : Fin (c - 1), MZ k ≅ Z_obj ⊗ TauCeti.tensorPow L ((k : ℕ) + 1)) :
    TauCeti.quantumDim MXtilde = TauCeti.quantumDim MX +
      ∑ k : Fin (c - 1),
        TauCeti.quantumDim Z_obj ≫ ((End.of (TauCeti.quantumDim L)) ^ ((k : ℕ) + 1)).asHom := by
  rw [h.quantumDim_eq_add_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.quantumDim_congr (e k), TauCeti.quantumDim_tensor, quantumDim_tensorPow]
end IsMotivicBlowupDecomp
end SphericalBlowup
end PaperLib.CategoryTheory

namespace PaperLib.AlgebraicGeometry.ProjectiveBundle
/-! ### 3. Excess kernel coordinates and free basis of `ker(relPushforward)` -/

section ExcessKernel
open Polynomial TensorProduct

variable {R : Type*} [CommRing R] {c : ℕ} [NeZero c]

/-- The `k`-th excess kernel coordinate functional `b_k : A_n →ₗ[R] R` (`0 ≤ k < c - 1`,
corresponding to the shifted index `1 ≤ k + 1 ≤ c - 1`) sending `u ∈ A_n` to
`u_k - π_*(u) * a_{k+1}(n)`, where `u = ∑_{m=0}^{c-1} u_m ξ_n^m`. -/
@[expose] noncomputable def excessKerCoord (n : Fin c → R) (k : Fin (c - 1)) :
    AdjoinRoot (grothendieckChernPoly n) →ₗ[R] R :=
  LinearMap.proj ⟨(k : ℕ), by omega⟩ ∘ₗ (grothendieckCoordEquiv n).toLinearMap -
    LinearMap.smulRight (relPushforward n) (chernPolyCoeff n ⟨(k : ℕ) + 1, by omega⟩)
/-- Defining formula for `excessKerCoord`. -/
lemma excessKerCoord_def (n : Fin c → R) (k : Fin (c - 1)) :
    excessKerCoord n k =
      LinearMap.proj ⟨(k : ℕ), by omega⟩ ∘ₗ (grothendieckCoordEquiv n).toLinearMap -
        LinearMap.smulRight (relPushforward n) (chernPolyCoeff n ⟨(k : ℕ) + 1, by omega⟩) := rfl

/-- Evaluation formula for `excessKerCoord`. -/
lemma excessKerCoord_apply (n : Fin c → R) (k : Fin (c - 1))
    (u : AdjoinRoot (grothendieckChernPoly n)) :
    excessKerCoord n k u = grothendieckCoordEquiv n u ⟨(k : ℕ), by omega⟩ -
      relPushforward n u * chernPolyCoeff n ⟨(k : ℕ) + 1, by omega⟩ := by simp [excessKerCoord_def]

/-- Excess-basis decomposition in Grothendieck's projective bundle algebra `A_n`: every `u ∈ A_n`
splits uniquely as `u = π_*(u) • η_{n, 0} + ∑ k : Fin (c - 1), b_k(u) • ξ_n^k`, where
`η_{n, 0} = hornerDualClass n 0` is the top excess Horner class. -/
theorem eq_relPushforward_hornerDualClass_zero_add_sum (n : Fin c → R)
    (u : AdjoinRoot (grothendieckChernPoly n)) :
    u = relPushforward n u • hornerDualClass n 0 +
      ∑ k : Fin (c - 1), excessKerCoord n k u • tautologicalClass n ^ (k : ℕ) := by
  have hc : 1 ≤ c := NeZero.one_le
  conv_lhs =>
    rw [← (grothendieckCoordEquiv n).symm_apply_apply u, grothendieckCoordEquiv_symm_apply]
  rw [hornerDualClass_eq]
  simp only [Fin.val_zero, Nat.sub_zero, smul_add, Finset.smul_sum, smul_smul,
    excessKerCoord_apply, sub_smul, Finset.sum_sub_distrib]
  have hsplit : ∑ i : Fin c, grothendieckCoordEquiv n u i • tautologicalClass n ^ (i : ℕ) =
      grothendieckCoordEquiv n u ⟨c - 1, by omega⟩ • tautologicalClass n ^ (c - 1) +
        ∑ k : Fin (c - 1),
          grothendieckCoordEquiv n u ⟨(k : ℕ), by omega⟩ • tautologicalClass n ^ (k : ℕ) := by
    let e : Option (Fin (c - 1)) ≃ Fin c :=
      { toFun := fun o ↦ Option.elim o ⟨c - 1, by omega⟩ fun k ↦ ⟨(k : ℕ), by omega⟩
        invFun := fun i ↦ if hi : (i : ℕ) < c - 1 then some ⟨(i : ℕ), hi⟩ else none
        left_inv := by
          rintro (_ | k)
          · simp
          · simp [k.isLt]
        right_inv := fun i ↦ by
          by_cases hi : (i : ℕ) < c - 1
          · simp [hi]
          · have h_eq : (i : ℕ) = c - 1 := by have := i.isLt; omega
            ext; simp [h_eq] }
    rw [← Equiv.sum_comp e, Fintype.sum_option]; rfl
  have hfilt : ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ (0 : Fin c) < j),
        (relPushforward n u * chernPolyCoeff n j) • tautologicalClass n ^ ((j : ℕ) - 1) =
      ∑ k : Fin (c - 1),
        (relPushforward n u * chernPolyCoeff n ⟨(k : ℕ) + 1, by omega⟩) •
          tautologicalClass n ^ (k : ℕ) := by
    refine Finset.sum_bij'
      (fun j hj ↦ ⟨(j : ℕ) - 1, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩)
      (fun k _ ↦ ⟨(k : ℕ) + 1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        show (0 : Fin c) < ⟨(k : ℕ) + 1, by omega⟩ from Nat.succ_pos _⟩)
      (fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; ext; dsimp only; omega)
      (fun _ _ ↦ by ext; dsimp only; omega)
      (fun j hj ↦ by
        have : (⟨(j : ℕ) - 1 + 1, by have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩ :
            Fin c) = j := by have := (Finset.mem_filter.mp hj).2; ext; dsimp only; omega
        rw [this])
  rw [hsplit, ← relPushforward_apply, hfilt]; abel

/-- Each excess kernel coordinate `excessKerCoord n k` vanishes on `hornerDualClass n 0`. -/
@[simp, grind =] theorem excessKerCoord_hornerDualClass_zero (n : Fin c → R) (k : Fin (c - 1)) :
    excessKerCoord n k (hornerDualClass n 0) = 0 := by
  have hc : 1 ≤ c := NeZero.one_le
  have hk_lt : (k : ℕ) < c - 1 := k.isLt
  rw [excessKerCoord_apply, relPushforward_hornerDualClass_zero, one_mul, hornerDualClass_eq]
  simp only [Fin.val_zero, Nat.sub_zero, map_add, map_sum, map_smul, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : grothendieckCoordEquiv n (tautologicalClass n ^ (c - 1)) ⟨(k : ℕ), by omega⟩ = 0 := by
    change grothendieckCoordEquiv n (tautologicalClass n ^ ((⟨c - 1, by omega⟩ : Fin c) : ℕ)) _ = 0
    rw [grothendieckCoordEquiv_tautologicalClass_pow,
      ite_eq_right (Fin.ne_of_val_ne (by dsimp only; omega))]
  let k1 : Fin c := ⟨(k : ℕ) + 1, by omega⟩
  have h2 : ∑ i ∈ Finset.univ.filter (fun j : Fin c ↦ (0 : Fin c) < j),
        chernPolyCoeff n i *
          grothendieckCoordEquiv n (tautologicalClass n ^ ((i : ℕ) - 1)) ⟨(k : ℕ), by omega⟩ =
      chernPolyCoeff n k1 := by
    rw [Finset.sum_eq_single k1]
    · simp only [k1, Nat.add_sub_cancel]
      change _ * grothendieckCoordEquiv n
        (tautologicalClass n ^ ((⟨(k : ℕ), by omega⟩ : Fin c) : ℕ)) _ = _
      rw [grothendieckCoordEquiv_tautologicalClass_pow, ite_eq_left rfl, mul_one]
    · intro j hj hne
      have hj0 : 0 < (j : ℕ) := (Finset.mem_filter.mp hj).2
      change _ * grothendieckCoordEquiv n
        (tautologicalClass n ^ ((⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin c) : ℕ)) _ = 0
      rw [grothendieckCoordEquiv_tautologicalClass_pow,
        ite_eq_right (Fin.ne_of_val_ne fun hv ↦ hne (Fin.ext (by dsimp only [k1] at hv ⊢; omega))),
        mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k1,
        show (0 : Fin c) < k1 from Nat.succ_pos _⟩) hmem
  rw [h1, zero_add, h2, sub_self]

/-- Kronecker duality `b_k(ξ_n^l) = δ_{k, l}` on low-degree tautological powers
`0 ≤ k, l < c - 1`. -/
theorem excessKerCoord_tautologicalClass_pow (n : Fin c → R) (k l : Fin (c - 1)) :
    excessKerCoord n k (tautologicalClass n ^ (l : ℕ)) = if k = l then 1 else 0 := by
  rw [excessKerCoord_apply, relPushforward_tautologicalClass_pow_of_lt n l.isLt, zero_mul, sub_zero]
  change grothendieckCoordEquiv n (tautologicalClass n ^ ((⟨(l : ℕ), by omega⟩ : Fin c) : ℕ)) _ = _
  rw [grothendieckCoordEquiv_tautologicalClass_pow]
  have heq : ((⟨(l : ℕ), by omega⟩ : Fin c) = ⟨(k : ℕ), by omega⟩) ↔ k = l :=
    ⟨fun h ↦ Fin.ext (Fin.mk.inj h).symm, fun h ↦ by subst h; rfl⟩
  simp [heq]

/-- Diagonal Kronecker evaluation `b_k(ξ_n^k) = 1`. -/
@[simp, grind =] lemma excessKerCoord_tautologicalClass_pow_self (n : Fin c → R)
    (k : Fin (c - 1)) : excessKerCoord n k (tautologicalClass n ^ (k : ℕ)) = 1 := by
  rw [excessKerCoord_tautologicalClass_pow, ite_eq_left rfl]

/-- Off-diagonal Kronecker evaluation `b_k(ξ_n^l) = 0` for `k ≠ l`. -/
@[simp, grind =] lemma excessKerCoord_tautologicalClass_pow_of_ne (n : Fin c → R)
    {k l : Fin (c - 1)} (hkl : k ≠ l) :
    excessKerCoord n k (tautologicalClass n ^ (l : ℕ)) = 0 := by
  rw [excessKerCoord_tautologicalClass_pow, ite_eq_right hkl]

/-- Explicit $R$-linear isomorphism identifying $\ker(\pi_*) \subseteq A_n$ with $R^{c-1}$ via
`excessKerCoord` and $(\xi_n^k)_{0 \le k < c - 1}$. -/
@[expose] noncomputable def kerRelPushforwardEquiv (n : Fin c → R) :
    LinearMap.ker (relPushforward n) ≃ₗ[R] (Fin (c - 1) → R) where
  toFun u k := excessKerCoord n k (u : AdjoinRoot (grothendieckChernPoly n))
  map_add' _ _ := funext fun k ↦ map_add (excessKerCoord n k) _ _
  map_smul' a _ := funext fun k ↦ map_smul (excessKerCoord n k) a _
  invFun w := ⟨∑ k : Fin (c - 1), w k • tautologicalClass n ^ (k : ℕ), by
    rw [LinearMap.mem_ker, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, relPushforward_tautologicalClass_pow_of_lt n k.isLt, smul_zero]⟩
  left_inv u := Subtype.ext <| by
    have hsplit := eq_relPushforward_hornerDualClass_zero_add_sum n u.1
    rw [show relPushforward n u.1 = 0 from u.2, zero_smul, zero_add] at hsplit; exact hsplit.symm
  right_inv w := funext fun k ↦ by
    simp only [map_sum, map_smul, excessKerCoord_tautologicalClass_pow, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by rw [ite_eq_right hlk.symm, mul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), ite_eq_left rfl, mul_one]

/-- Defining formula for `kerRelPushforwardEquiv`. -/
lemma kerRelPushforwardEquiv_def (n : Fin c → R) :
    kerRelPushforwardEquiv n =
      { toFun := fun u k ↦ excessKerCoord n k u.1,
        map_add' := (kerRelPushforwardEquiv n).map_add',
        map_smul' := (kerRelPushforwardEquiv n).map_smul',
        invFun := (kerRelPushforwardEquiv n).invFun,
        left_inv := (kerRelPushforwardEquiv n).left_inv,
        right_inv := (kerRelPushforwardEquiv n).right_inv } := rfl

/-- Forward coordinate evaluation of `kerRelPushforwardEquiv`. -/
@[simp, grind =] lemma kerRelPushforwardEquiv_apply (n : Fin c → R)
    (u : LinearMap.ker (relPushforward n)) (k : Fin (c - 1)) :
    kerRelPushforwardEquiv n u k =
      excessKerCoord n k (u : AdjoinRoot (grothendieckChernPoly n)) := rfl

/-- Coerced inverse evaluation of `kerRelPushforwardEquiv`. -/
@[simp, grind =] lemma kerRelPushforwardEquiv_symm_apply_coe (n : Fin c → R)
    (w : Fin (c - 1) → R) :
    ((kerRelPushforwardEquiv n).symm w : AdjoinRoot (grothendieckChernPoly n)) =
      ∑ k : Fin (c - 1), w k • tautologicalClass n ^ (k : ℕ) := rfl

/-- Free $R$-basis $(1, \xi_n, \dots, \xi_n^{c-2})$ of $\ker(\pi_*) \subseteq A_n$ indexed by
`Fin (c - 1)`. -/
@[expose] noncomputable def kerRelPushforwardBasis (n : Fin c → R) :
    Module.Basis (Fin (c - 1)) R (LinearMap.ker (relPushforward n)) :=
  Module.Basis.ofEquivFun (kerRelPushforwardEquiv n)

/-- Defining formula for `kerRelPushforwardBasis`. -/
lemma kerRelPushforwardBasis_def (n : Fin c → R) :
    kerRelPushforwardBasis n = Module.Basis.ofEquivFun (kerRelPushforwardEquiv n) := rfl

/-- The `k`-th basis vector of `kerRelPushforwardBasis n` coerces to `ξ_n ^ k`. -/
@[simp, grind =] lemma kerRelPushforwardBasis_apply_coe (n : Fin c → R) (k : Fin (c - 1)) :
    (kerRelPushforwardBasis n k : AdjoinRoot (grothendieckChernPoly n)) =
      tautologicalClass n ^ (k : ℕ) := by
  rw [kerRelPushforwardBasis_def, Module.Basis.coe_ofEquivFun]; dsimp only
  rw [kerRelPushforwardEquiv_symm_apply_coe, Finset.sum_eq_single k
    (fun l _ hlk ↦ by rw [Pi.single_eq_of_ne hlk, zero_smul])
    (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same, one_smul]

/-- Coordinates of `u` in `kerRelPushforwardBasis n` are given by `excessKerCoord n k u`. -/
@[simp, grind =] lemma kerRelPushforwardBasis_repr_apply (n : Fin c → R)
    (u : LinearMap.ker (relPushforward n)) (k : Fin (c - 1)) :
    (kerRelPushforwardBasis n).repr u k =
      excessKerCoord n k (u : AdjoinRoot (grothendieckChernPoly n)) := by
  rw [kerRelPushforwardBasis_def, Module.Basis.ofEquivFun_repr_apply, kerRelPushforwardEquiv_apply]
end ExcessKernel

/-! ### 4. Split blowup exact sequence and fibered blowup quotient isomorphism -/

section BlowupExactSequence
open TensorProduct

universe u v w

variable {R : Type u} [CommRing R] {c : ℕ} [NeZero c]

/-- Tensored relative pushforward $\pi_* \otimes \mathrm{id}_M : A_n \otimes_R M \to_R M$ sending
pure tensors $u \otimes m \mapsto \pi_*(u) \cdot m$. -/
@[expose] noncomputable def relPushforwardTensor (n : Fin c → R) (M : Type*) [AddCommGroup M]
    [Module R M] : AdjoinRoot (grothendieckChernPoly n) ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M (relPushforward n))

/-- Defining formula for `relPushforwardTensor`. -/
lemma relPushforwardTensor_def (n : Fin c → R) (M : Type*) [AddCommGroup M] [Module R M] :
    relPushforwardTensor n M =
      (TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M (relPushforward n)) := rfl

/-- Evaluation of `relPushforwardTensor` on pure tensors. -/
@[simp, grind =] lemma relPushforwardTensor_tmul (n : Fin c → R) {M : Type*} [AddCommGroup M]
    [Module R M] (u : AdjoinRoot (grothendieckChernPoly n)) (m : M) :
    relPushforwardTensor n M (u ⊗ₜ[R] m) = relPushforward n u • m := rfl

/-- Tensored excess kernel coordinate map $b_k \otimes \mathrm{id}_M : A_n \otimes_R M \to_R M$
sending pure tensors $u \otimes m \mapsto b_k(u) \cdot m$. -/
@[expose] noncomputable def excessKerTensorProj (n : Fin c → R) (M : Type*) [AddCommGroup M]
    [Module R M] (k : Fin (c - 1)) : AdjoinRoot (grothendieckChernPoly n) ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M (excessKerCoord n k))

/-- Defining formula for `excessKerTensorProj`. -/
lemma excessKerTensorProj_def (n : Fin c → R) (M : Type*) [AddCommGroup M] [Module R M]
    (k : Fin (c - 1)) : excessKerTensorProj n M k =
      (TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M (excessKerCoord n k)) := rfl

/-- Evaluation of `excessKerTensorProj` on pure tensors. -/
@[simp, grind =] lemma excessKerTensorProj_tmul (n : Fin c → R) {M : Type*} [AddCommGroup M]
    [Module R M] (k : Fin (c - 1)) (u : AdjoinRoot (grothendieckChernPoly n)) (m : M) :
    excessKerTensorProj n M k (u ⊗ₜ[R] m) = excessKerCoord n k u • m := rfl

private lemma tensor_eq_hornerDualClass_zero_add_sum (n : Fin c → R) {M : Type*} [AddCommGroup M]
    [Module R M] (w : AdjoinRoot (grothendieckChernPoly n) ⊗[R] M) :
    w = (hornerDualClass n 0) ⊗ₜ[R] relPushforwardTensor n M w +
      ∑ k : Fin (c - 1), (tautologicalClass n ^ (k : ℕ)) ⊗ₜ[R] excessKerTensorProj n M k w := by
  let rhs : AdjoinRoot (grothendieckChernPoly n) ⊗[R] M →ₗ[R]
      AdjoinRoot (grothendieckChernPoly n) ⊗[R] M :=
    (TensorProduct.mk R _ M (hornerDualClass n 0)).comp (relPushforwardTensor n M) +
      ∑ k : Fin (c - 1),
        (TensorProduct.mk R _ M (tautologicalClass n ^ (k : ℕ))).comp (excessKerTensorProj n M k)
  have hid : LinearMap.id = rhs := TensorProduct.ext' fun u m ↦ by
    simp only [rhs, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply, relPushforwardTensor_tmul, LinearMap.sum_apply,
      excessKerTensorProj_tmul]
    conv_lhs => rw [eq_relPushforward_hornerDualClass_zero_add_sum n u]
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.sum_tmul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ TensorProduct.smul_tmul _ _ _
  simpa only [rhs, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply, LinearMap.sum_apply] using LinearMap.congr_fun hid w

section FiberedQuotient
variable {HX : Type v} [AddCommGroup HX] [Module R HX]
  {HZ : Type w} [AddCommGroup HZ] [Module R HZ]

/-- Diagonal excess embedding $\alpha : H_Z \to_R H_X \times (A_n \otimes_R H_Z)$ from the key
blowup exact sequence, sending $z \mapsto (j_*(z), -\epsilon_n \otimes z)$. -/
@[expose] noncomputable def blowupExcessMap (n : Fin c → R) (jPush : HZ →ₗ[R] HX) :
    HZ →ₗ[R] HX × (AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ) :=
  jPush.prod (-(TensorProduct.mk R (AdjoinRoot (grothendieckChernPoly n)) HZ (hornerDualClass n 0)))

/-- Defining formula for `blowupExcessMap`. -/
lemma blowupExcessMap_def (n : Fin c → R) (jPush : HZ →ₗ[R] HX) :
    blowupExcessMap n jPush = jPush.prod
      (-(TensorProduct.mk R (AdjoinRoot (grothendieckChernPoly n)) HZ (hornerDualClass n 0))) := rfl

/-- Evaluation formula for `blowupExcessMap`. -/
@[simp, grind =] lemma blowupExcessMap_apply (n : Fin c → R) (jPush : HZ →ₗ[R] HX) (z : HZ) :
    blowupExcessMap n jPush z = (jPush z, -((hornerDualClass n 0) ⊗ₜ[R] z)) := rfl

variable (HX HZ) in
/-- Explicit $R$-linear retraction $\rho : H_X \times (A_n \otimes_R H_Z) \to_R H_Z$ of
`blowupExcessMap`, sending $(x, w) \mapsto -(\pi_* \otimes \mathrm{id}_{H_Z})(w)$. -/
@[expose] noncomputable def blowupExcessRetract (n : Fin c → R) :
    HX × (AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ) →ₗ[R] HZ :=
  -(relPushforwardTensor n HZ).comp (LinearMap.snd R HX _)

variable (HX HZ) in
/-- Defining formula for `blowupExcessRetract`. -/
lemma blowupExcessRetract_def (n : Fin c → R) :
    blowupExcessRetract HX HZ n = -(relPushforwardTensor n HZ).comp (LinearMap.snd R HX _) := rfl

/-- Evaluation formula for `blowupExcessRetract`. -/
@[simp, grind =] lemma blowupExcessRetract_apply (n : Fin c → R) (x : HX)
    (w : AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ) :
    blowupExcessRetract HX HZ n (x, w) = -relPushforwardTensor n HZ w := rfl

/-- Evaluation of `blowupExcessRetract` on pairs with a pure tensor second component. -/
@[grind =] lemma blowupExcessRetract_tmul (n : Fin c → R) (x : HX)
    (u : AdjoinRoot (grothendieckChernPoly n)) (z : HZ) :
    blowupExcessRetract HX HZ n (x, u ⊗ₜ[R] z) = -(relPushforward n u • z) := rfl

/-- Splitting identity $\rho \circ \alpha = \mathrm{id}_{H_Z}$ for the key blowup exact sequence. -/
@[simp, grind =] theorem blowupExcessRetract_comp_blowupExcessMap (n : Fin c → R)
    (jPush : HZ →ₗ[R] HX) :
    (blowupExcessRetract HX HZ n).comp (blowupExcessMap n jPush) = LinearMap.id := by
  ext z; simp [relPushforward_hornerDualClass_zero]
/-- The diagonal excess map $\alpha : H_Z \to_R H_X \times (A_n \otimes_R H_Z)$ is injective for
every $R$-linear map $j_* : H_Z \to_R H_X$. -/
theorem injective_blowupExcessMap (n : Fin c → R) (jPush : HZ →ₗ[R] HX) :
    Function.Injective (blowupExcessMap n jPush) :=
  Function.LeftInverse.injective (g := blowupExcessRetract HX HZ n) fun z ↦
    LinearMap.congr_fun (blowupExcessRetract_comp_blowupExcessMap n jPush) z

/-- Canonical $R$-linear isomorphism from the fibered blowup quotient
`(HX × (A_n ⊗[R] HZ)) ⧸ LinearMap.range (blowupExcessMap n jPush)` onto the algebraic blowup module
`HX × (Fin (c - 1) → HZ)`, sending `[(x, u ⊗ z)]` to `(x + π_*(u) • j_*(z), k ↦ b_k(u) • z)` and
with explicit inverse `(x, z) ↦ [(x, ∑ k : Fin (c - 1), ξ_n^k ⊗ z_k)]`. -/
@[expose] noncomputable def blowupFiberedQuotientEquiv (n : Fin c → R) (jPush : HZ →ₗ[R] HX) :
    ((HX × (AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ)) ⧸
        LinearMap.range (blowupExcessMap n jPush)) ≃ₗ[R]
      HX × (Fin (c - 1) → HZ) where
  __ := Submodule.liftQ (LinearMap.range (blowupExcessMap n jPush))
    ((LinearMap.fst R HX _ +
        (jPush.comp (relPushforwardTensor n HZ)).comp (LinearMap.snd R HX _)).prod
      ((LinearMap.pi fun k : Fin (c - 1) ↦ excessKerTensorProj n HZ k).comp
        (LinearMap.snd R HX _)))
    (by
      rintro _ ⟨z, rfl⟩; rw [LinearMap.mem_ker]; refine Prod.ext (by simp) (funext fun k ↦ ?_)
      change excessKerTensorProj n HZ k (-((hornerDualClass n 0) ⊗ₜ[R] z)) = 0
      rw [map_neg, excessKerTensorProj_tmul, excessKerCoord_hornerDualClass_zero, zero_smul,
        neg_zero])
  invFun p := Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush))
    (p.1, ∑ k : Fin (c - 1), (tautologicalClass n ^ (k : ℕ)) ⊗ₜ[R] p.2 k)
  left_inv q := by
    obtain ⟨⟨x, w⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (x + jPush (relPushforwardTensor n HZ w),
        ∑ k : Fin (c - 1), (tautologicalClass n ^ (k : ℕ)) ⊗ₜ[R] excessKerTensorProj n HZ k w) =
      Submodule.Quotient.mk (x, w)
    rw [Submodule.Quotient.eq, LinearMap.mem_range]; refine ⟨relPushforwardTensor n HZ w, ?_⟩
    rw [blowupExcessMap_apply]; refine Prod.ext (by simp) ?_
    have hsub : ∀ a b d : AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ,
        d = a + b → -a = b - d := fun _ _ _ h ↦ by subst h; abel
    exact hsub _ _ _ (tensor_eq_hornerDualClass_zero_add_sum n w)
  right_inv := by
    rintro ⟨x, z⟩
    change (x + jPush (relPushforwardTensor n HZ
          (∑ l : Fin (c - 1), (tautologicalClass n ^ (l : ℕ)) ⊗ₜ[R] z l)),
        fun k : Fin (c - 1) ↦ excessKerTensorProj n HZ k
          (∑ l : Fin (c - 1), (tautologicalClass n ^ (l : ℕ)) ⊗ₜ[R] z l)) = (x, z)
    refine Prod.ext ?_ (funext fun k ↦ ?_)
    · dsimp only; rw [map_sum, Finset.sum_eq_zero fun l _ ↦ by
        rw [relPushforwardTensor_tmul, relPushforward_tautologicalClass_pow_of_lt n l.isLt,
          zero_smul], map_zero, add_zero]
    · dsimp only; rw [map_sum, Finset.sum_eq_single k (fun l _ hlk ↦ by
        rw [excessKerTensorProj_tmul, excessKerCoord_tautologicalClass_pow_of_ne n hlk.symm,
          zero_smul]) (fun hk ↦ absurd (Finset.mem_univ k) hk),
        excessKerTensorProj_tmul, excessKerCoord_tautologicalClass_pow_self, one_smul]

/-- Evaluation of `blowupFiberedQuotientEquiv` on a quotient class `[(x, w)]`. -/
@[simp, grind =] lemma blowupFiberedQuotientEquiv_mk (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (x : HX) (w : AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ) :
    blowupFiberedQuotientEquiv n jPush
        (Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush)) (x, w)) =
      (x + jPush (relPushforwardTensor n HZ w), fun k ↦ excessKerTensorProj n HZ k w) := rfl

/-- Evaluation of `blowupFiberedQuotientEquiv` on a pure-tensor quotient class `[(x, u ⊗ z)]`. -/
@[grind =] lemma blowupFiberedQuotientEquiv_mk_tmul (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (x : HX) (u : AdjoinRoot (grothendieckChernPoly n)) (z : HZ) :
    blowupFiberedQuotientEquiv n jPush
        (Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush)) (x, u ⊗ₜ[R] z)) =
      (x + relPushforward n u • jPush z, fun k ↦ excessKerCoord n k u • z) := by
  rw [blowupFiberedQuotientEquiv_mk, relPushforwardTensor_tmul, map_smul]; rfl

/-- Inverse evaluation of `blowupFiberedQuotientEquiv`. -/
@[simp, grind =] lemma blowupFiberedQuotientEquiv_symm_apply (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (x : HX) (z : Fin (c - 1) → HZ) :
    (blowupFiberedQuotientEquiv n jPush).symm (x, z) =
      Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush))
        (x, ∑ k : Fin (c - 1), (tautologicalClass n ^ (k : ℕ)) ⊗ₜ[R] z k) := rfl

/-- Base pullback `HX →ₗ[R] (HX × (A_n ⊗[R] HZ)) ⧸ range α` sending `x ↦ [(x, 0)]`. -/
@[expose] noncomputable def blowupQuotientPull (n : Fin c → R) (jPush : HZ →ₗ[R] HX) :
    HX →ₗ[R] ((HX × (AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ)) ⧸
      LinearMap.range (blowupExcessMap n jPush)) :=
  (Submodule.mkQ (LinearMap.range (blowupExcessMap n jPush))).comp (LinearMap.inl R HX _)

/-- Defining formula for `blowupQuotientPull`. -/
lemma blowupQuotientPull_def (n : Fin c → R) (jPush : HZ →ₗ[R] HX) :
    blowupQuotientPull n jPush =
      (Submodule.mkQ (LinearMap.range (blowupExcessMap n jPush))).comp (LinearMap.inl R HX _) := rfl

/-- Evaluation formula for `blowupQuotientPull`. -/
@[simp, grind =] lemma blowupQuotientPull_apply (n : Fin c → R) (jPush : HZ →ₗ[R] HX) (x : HX) :
    blowupQuotientPull n jPush x =
      Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush)) (x, 0) := rfl

/-- Base pushforward `(HX × (A_n ⊗[R] HZ)) ⧸ range α →ₗ[R] HX` sending
`[(x, u ⊗ z)] ↦ x + π_*(u) • j_*(z)`. -/
@[expose] noncomputable def blowupQuotientPush (n : Fin c → R) (jPush : HZ →ₗ[R] HX) :
    ((HX × (AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ)) ⧸
      LinearMap.range (blowupExcessMap n jPush)) →ₗ[R] HX :=
  (LinearMap.fst R HX (Fin (c - 1) → HZ)).comp (blowupFiberedQuotientEquiv n jPush).toLinearMap

/-- Defining formula for `blowupQuotientPush`. -/
lemma blowupQuotientPush_def (n : Fin c → R) (jPush : HZ →ₗ[R] HX) :
    blowupQuotientPush n jPush = (LinearMap.fst R HX (Fin (c - 1) → HZ)).comp
      (blowupFiberedQuotientEquiv n jPush).toLinearMap := rfl

/-- Evaluation of `blowupQuotientPush` on a quotient class `[(x, w)]`. -/
@[simp, grind =] lemma blowupQuotientPush_mk (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (x : HX) (w : AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ) :
    blowupQuotientPush n jPush
        (Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush)) (x, w)) =
      x + jPush (relPushforwardTensor n HZ w) := by simp [blowupQuotientPush_def]

/-- Evaluation of `blowupQuotientPush` on a pure-tensor quotient class `[(x, u ⊗ z)]`. -/
@[grind =] lemma blowupQuotientPush_mk_tmul (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (x : HX) (u : AdjoinRoot (grothendieckChernPoly n)) (z : HZ) :
    blowupQuotientPush n jPush
        (Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush)) (x, u ⊗ₜ[R] z)) =
      x + relPushforward n u • jPush z := by
  rw [blowupQuotientPush_mk, relPushforwardTensor_tmul, map_smul]

/-- Exceptional pushforward `γ_k : HZ →ₗ[R] (HX × (A_n ⊗[R] HZ)) ⧸ range α` sending
`z ↦ [(0, ξ_n^k ⊗ z)]`. -/
@[expose] noncomputable def blowupQuotientExcPush (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (k : Fin (c - 1)) :
    HZ →ₗ[R] ((HX × (AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ)) ⧸
      LinearMap.range (blowupExcessMap n jPush)) :=
  (Submodule.mkQ (LinearMap.range (blowupExcessMap n jPush))).comp
    ((LinearMap.inr R HX _).comp (TensorProduct.mk R _ HZ (tautologicalClass n ^ (k : ℕ))))

/-- Defining formula for `blowupQuotientExcPush`. -/
lemma blowupQuotientExcPush_def (n : Fin c → R) (jPush : HZ →ₗ[R] HX) (k : Fin (c - 1)) :
    blowupQuotientExcPush n jPush k = (Submodule.mkQ (LinearMap.range _)).comp
      ((LinearMap.inr R HX _).comp (TensorProduct.mk R _ HZ (tautologicalClass n ^ (k : ℕ)))) := rfl

/-- Evaluation formula for `blowupQuotientExcPush`. -/
@[simp, grind =] lemma blowupQuotientExcPush_apply (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (k : Fin (c - 1)) (z : HZ) :
    blowupQuotientExcPush n jPush k z =
      Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush))
        (0, (tautologicalClass n ^ (k : ℕ)) ⊗ₜ[R] z) := rfl

/-- Dual exceptional pullback `δ_k : (HX × (A_n ⊗[R] HZ)) ⧸ range α →ₗ[R] HZ` sending
`[(x, u ⊗ z)] ↦ b_k(u) • z`. -/
@[expose] noncomputable def blowupQuotientExcPull (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (k : Fin (c - 1)) :
    ((HX × (AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ)) ⧸
      LinearMap.range (blowupExcessMap n jPush)) →ₗ[R] HZ :=
  (LinearMap.proj k).comp
    ((LinearMap.snd R HX (Fin (c - 1) → HZ)).comp (blowupFiberedQuotientEquiv n jPush).toLinearMap)

/-- Defining formula for `blowupQuotientExcPull`. -/
lemma blowupQuotientExcPull_def (n : Fin c → R) (jPush : HZ →ₗ[R] HX) (k : Fin (c - 1)) :
    blowupQuotientExcPull n jPush k = (LinearMap.proj k).comp
      ((LinearMap.snd R HX (Fin (c - 1) → HZ)).comp
        (blowupFiberedQuotientEquiv n jPush).toLinearMap) := rfl

/-- Evaluation of `blowupQuotientExcPull` on a quotient class `[(x, w)]`. -/
@[simp, grind =] lemma blowupQuotientExcPull_mk (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (k : Fin (c - 1)) (x : HX) (w : AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ) :
    blowupQuotientExcPull n jPush k
        (Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush)) (x, w)) =
      excessKerTensorProj n HZ k w := by simp [blowupQuotientExcPull_def]

/-- Evaluation of `blowupQuotientExcPull` on a pure-tensor quotient class `[(x, u ⊗ z)]`. -/
@[grind =] lemma blowupQuotientExcPull_mk_tmul (n : Fin c → R) (jPush : HZ →ₗ[R] HX)
    (k : Fin (c - 1)) (x : HX) (u : AdjoinRoot (grothendieckChernPoly n)) (z : HZ) :
    blowupQuotientExcPull n jPush k
        (Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush)) (x, u ⊗ₜ[R] z)) =
      excessKerCoord n k u • z := by rw [blowupQuotientExcPull_mk, excessKerTensorProj_tmul]
end FiberedQuotient

/-- Canonical motivic blowup decomposition on the algebraic blowup module
`ModuleCat.of R (HX × (Fin (d - 1) → HZ))` in `ModuleCat R`. -/
theorem isMotivicBlowupDecomp_prodPi (HX HZ : Type (max u v))
    [AddCommGroup HX] [Module R HX] [AddCommGroup HZ] [Module R HZ] (d : ℕ) :
    IsMotivicBlowupDecomp (c := d)
      (MX := ModuleCat.of R HX) (MXtilde := ModuleCat.of R (HX × (Fin (d - 1) → HZ)))
      (MZ := fun _ : Fin (d - 1) ↦ ModuleCat.of R HZ)
      (ModuleCat.ofHom (LinearMap.inl R HX (Fin (d - 1) → HZ)))
      (ModuleCat.ofHom (LinearMap.fst R HX (Fin (d - 1) → HZ)))
      (fun k ↦ ModuleCat.ofHom
        ((LinearMap.inr R HX (Fin (d - 1) → HZ)).comp (LinearMap.single R (fun _ ↦ HZ) k)))
      (fun k ↦ ModuleCat.ofHom
        ((LinearMap.proj k).comp (LinearMap.snd R HX (Fin (d - 1) → HZ)))) := by
  refine ⟨by ext x; rfl, ⟨fun _ ↦ by ext z; rfl, fun _ ↦ by ext x; rfl⟩,
    ⟨fun _ ↦ by ext z; simp, fun _ _ hkl ↦ by ext z; simp [Pi.single_eq_of_ne hkl.symm]⟩, ?_⟩
  apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x, z⟩
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_sum,
    ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
    LinearMap.fst_apply, LinearMap.sum_apply, LinearMap.inr_apply, LinearMap.single_apply,
    LinearMap.proj_apply, LinearMap.snd_apply, LinearMap.id_apply]
  refine Prod.ext (by simp [Prod.fst_sum]) (funext fun k ↦ ?_)
  simp only [Prod.snd_add, zero_add, Prod.snd_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ Pi.single_eq_of_ne hlk.symm _)
    (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]

/-- The fibered blowup quotient `(HX × (A_n ⊗[R] HZ)) ⧸ range (blowupExcessMap n jPush)` carries a
genuine codimension-`c` motivic blowup decomposition in `ModuleCat R` transported from
`isMotivicBlowupDecomp_prodPi` along `blowupFiberedQuotientEquiv`. -/
theorem isMotivicBlowupDecomp_fiberedQuotient (HX HZ : Type (max u v))
    [AddCommGroup HX] [Module R HX] [AddCommGroup HZ] [Module R HZ]
    (n : Fin c → R) (jPush : HZ →ₗ[R] HX) :
    IsMotivicBlowupDecomp (c := c) (MX := ModuleCat.of R HX)
      (MXtilde := ModuleCat.of R
        ((HX × (AdjoinRoot (grothendieckChernPoly n) ⊗[R] HZ)) ⧸
          LinearMap.range (blowupExcessMap n jPush)))
      (MZ := fun _ : Fin (c - 1) ↦ ModuleCat.of R HZ)
      (ModuleCat.ofHom (blowupQuotientPull n jPush))
      (ModuleCat.ofHom (blowupQuotientPush n jPush))
      (fun k ↦ ModuleCat.ofHom (blowupQuotientExcPush n jPush k))
      (fun k ↦ ModuleCat.ofHom (blowupQuotientExcPull n jPush k)) := by
  have htrans := (isMotivicBlowupDecomp_prodPi (R := R) HX HZ c).ofIso
    (blowupFiberedQuotientEquiv n jPush).symm.toModuleIso
  let e := (blowupFiberedQuotientEquiv n jPush).symm.toModuleIso
  have hpPull : ModuleCat.ofHom (blowupQuotientPull n jPush) =
      ModuleCat.ofHom (LinearMap.inl R HX (Fin (c - 1) → HZ)) ≫ e.hom := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; simp [e, LinearEquiv.toModuleIso]
  have hpPush : ModuleCat.ofHom (blowupQuotientPush n jPush) =
      e.inv ≫ ModuleCat.ofHom (LinearMap.fst R HX (Fin (c - 1) → HZ)) := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
    obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [e, LinearEquiv.toModuleIso]
  have hexcPush : (fun k : Fin (c - 1) ↦ ModuleCat.ofHom (blowupQuotientExcPush n jPush k)) =
      fun k ↦ ModuleCat.ofHom ((LinearMap.inr R HX _).comp (LinearMap.single R (fun _ ↦ HZ) k)) ≫
        e.hom := by
    funext k; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    change Submodule.Quotient.mk (0, (tautologicalClass n ^ (k : ℕ)) ⊗ₜ[R] z) =
      (blowupFiberedQuotientEquiv n jPush).symm (0, Pi.single k z)
    rw [blowupFiberedQuotientEquiv_symm_apply]; congr 2
    rw [Finset.sum_eq_single k
      (fun l _ hlk ↦ by rw [Pi.single_eq_of_ne hlk, TensorProduct.tmul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
  have hexcPull : (fun k : Fin (c - 1) ↦ ModuleCat.ofHom (blowupQuotientExcPull n jPush k)) =
      fun k ↦ e.inv ≫ ModuleCat.ofHom ((LinearMap.proj k).comp (LinearMap.snd R HX _)) := by
    funext k; apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
    obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [e, LinearEquiv.toModuleIso]
  rwa [hpPull, hpPush, hexcPush, hexcPull]
end BlowupExactSequence

/-! ### 5. Scheme-grounded Chow-group blowup decomposition -/

section ChowBlowup
open TensorProduct TauCeti.AlgebraicGeometry.Chow

universe u

variable {c : ℕ} [NeZero c]

/-- Scheme-grounded fibered blowup quotient $\mathbb{Z}$-linear isomorphism for locally Noetherian
schemes $X, Z$ in cycle dimensions $d, d' \in \mathbb{Z}$ with pushforward
$j_* : \mathrm{CH}_{d'}(Z) \to_{\mathbb{Z}} \mathrm{CH}_d(X)$. -/
@[expose] noncomputable def chowBlowupFiberedQuotientEquiv (X Z : Scheme.{u})
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] (d d' : ℤ) (n : Fin c → ℤ)
    (jPush : ChowGroup Z d' →ₗ[ℤ] ChowGroup X d) :
    ((ChowGroup X d × (AdjoinRoot (grothendieckChernPoly n) ⊗[ℤ] ChowGroup Z d')) ⧸
        LinearMap.range (blowupExcessMap n jPush)) ≃ₗ[ℤ]
      ChowGroup X d × (Fin (c - 1) → ChowGroup Z d') :=
  blowupFiberedQuotientEquiv n jPush

/-- Defining formula for `chowBlowupFiberedQuotientEquiv`. -/
lemma chowBlowupFiberedQuotientEquiv_def (X Z : Scheme.{u}) [IsLocallyNoetherian X]
    [IsLocallyNoetherian Z] (d d' : ℤ) (n : Fin c → ℤ)
    (jPush : ChowGroup Z d' →ₗ[ℤ] ChowGroup X d) :
    chowBlowupFiberedQuotientEquiv X Z d d' n jPush = blowupFiberedQuotientEquiv n jPush := rfl

/-- Evaluation of `chowBlowupFiberedQuotientEquiv` on a pure-tensor class `[(x, u ⊗ z)]`. -/
@[simp, grind =] lemma chowBlowupFiberedQuotientEquiv_mk_tmul (X Z : Scheme.{u})
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] (d d' : ℤ) (n : Fin c → ℤ)
    (jPush : ChowGroup Z d' →ₗ[ℤ] ChowGroup X d) (x : ChowGroup X d)
    (u : AdjoinRoot (grothendieckChernPoly n)) (z : ChowGroup Z d') :
    chowBlowupFiberedQuotientEquiv X Z d d' n jPush
        (Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush)) (x, u ⊗ₜ[ℤ] z)) =
      (x + relPushforward n u • jPush z, fun k : Fin (c - 1) ↦ excessKerCoord n k u • z) :=
  blowupFiberedQuotientEquiv_mk_tmul n jPush x u z

/-- Inverse evaluation of `chowBlowupFiberedQuotientEquiv`. -/
@[simp, grind =] lemma chowBlowupFiberedQuotientEquiv_symm_apply (X Z : Scheme.{u})
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] (d d' : ℤ) (n : Fin c → ℤ)
    (jPush : ChowGroup Z d' →ₗ[ℤ] ChowGroup X d) (x : ChowGroup X d)
    (z : Fin (c - 1) → ChowGroup Z d') :
    (chowBlowupFiberedQuotientEquiv X Z d d' n jPush).symm (x, z) =
      Submodule.Quotient.mk (p := LinearMap.range (blowupExcessMap n jPush))
        (x, ∑ k : Fin (c - 1), (tautologicalClass n ^ (k : ℕ)) ⊗ₜ[ℤ] z k) := rfl

/-- Scheme-grounded codimension-`c` motivic blowup decomposition in `ModuleCat.{u} ℤ` on the
fibered Chow blowup quotient associated to locally Noetherian schemes `X, Z`, cycle dimensions
`d, d' : ℤ`, and `jPush : ChowGroup Z d' →ₗ[ℤ] ChowGroup X d`. -/
theorem isMotivicBlowupDecomp_chowFiberedQuotient (X Z : Scheme.{u}) [IsLocallyNoetherian X]
    [IsLocallyNoetherian Z] (d d' : ℤ) (n : Fin c → ℤ)
    (jPush : ChowGroup Z d' →ₗ[ℤ] ChowGroup X d) :
    IsMotivicBlowupDecomp (c := c) (MX := ModuleCat.of ℤ (ChowGroup X d))
      (MXtilde := ModuleCat.of ℤ
        ((ChowGroup X d × (AdjoinRoot (grothendieckChernPoly n) ⊗[ℤ] ChowGroup Z d')) ⧸
          LinearMap.range (blowupExcessMap n jPush)))
      (MZ := fun _ : Fin (c - 1) ↦ ModuleCat.of ℤ (ChowGroup Z d'))
      (ModuleCat.ofHom (blowupQuotientPull n jPush))
      (ModuleCat.ofHom (blowupQuotientPush n jPush))
      (fun k ↦ ModuleCat.ofHom (blowupQuotientExcPush n jPush k))
      (fun k ↦ ModuleCat.ofHom (blowupQuotientExcPull n jPush k)) :=
  isMotivicBlowupDecomp_fiberedQuotient.{0, u} (ChowGroup X d) (ChowGroup Z d') n jPush

/-- Closed-immersion specialization of `isMotivicBlowupDecomp_chowFiberedQuotient` using
`TauCeti.AlgebraicGeometry.Chow.ChowGroup.pushforward j` for `j : Z ⟶ X`. -/
theorem isMotivicBlowupDecomp_chowClosedImmersion {Z X : Scheme.{u}} [IsLocallyNoetherian Z]
    [IsLocallyNoetherian X] (j : Z ⟶ X) [IsClosedImmersion j] (d : ℤ) (n : Fin c → ℤ) :
    IsMotivicBlowupDecomp (c := c) (MX := ModuleCat.of ℤ (ChowGroup X d))
      (MXtilde := ModuleCat.of ℤ
        ((ChowGroup X d × (AdjoinRoot (grothendieckChernPoly n) ⊗[ℤ] ChowGroup Z d)) ⧸
          LinearMap.range (blowupExcessMap n (ChowGroup.pushforward j).toIntLinearMap)))
      (MZ := fun _ : Fin (c - 1) ↦ ModuleCat.of ℤ (ChowGroup Z d))
      (ModuleCat.ofHom (blowupQuotientPull n (ChowGroup.pushforward j).toIntLinearMap))
      (ModuleCat.ofHom (blowupQuotientPush n (ChowGroup.pushforward j).toIntLinearMap))
      (fun k ↦ ModuleCat.ofHom (blowupQuotientExcPush n (ChowGroup.pushforward j).toIntLinearMap k))
      (fun k ↦ ModuleCat.ofHom
        (blowupQuotientExcPull n (ChowGroup.pushforward j).toIntLinearMap k)) :=
  isMotivicBlowupDecomp_chowFiberedQuotient X Z d d n (ChowGroup.pushforward j).toIntLinearMap
end ChowBlowup

/-! ### 6. Euler-characteristic and point-counting blowup identities -/

section ArithmeticIdentities
/-- Topological Euler-characteristic specialization (`q = 1`) in any commutative ring `S`:
`x + ∑ k : Fin (c - 1), z * 1^(k + 1) = x + (c - 1) • z` (`χ(Bl_Z X) = χ(X) + (c - 1) χ(Z)`). -/
theorem blowup_euler_char_eval_one {S : Type*} [CommRing S] (c : ℕ) (x z : S) :
    x + ∑ k : Fin (c - 1), z * (1 : S) ^ ((k : ℕ) + 1) = x + (c - 1 : ℕ) • z := by simp

/-- Geometric telescoping identity for the blowup exceptional point-count sum in any commutative
ring `S` (`1 ≤ c`): `(q - 1) * (∑ k : Fin (c - 1), q ^ (k + 1)) = q ^ c - q`. -/
theorem mul_sum_blowup_geom_pow {S : Type*} [CommRing S] {c : ℕ} (hc : 1 ≤ c) (q : S) :
    (q - 1) * (∑ k : Fin (c - 1), q ^ ((k : ℕ) + 1)) = q ^ c - q := by
  have hsum : (∑ k : Fin (c - 1), q ^ ((k : ℕ) + 1)) =
      (∑ m ∈ Finset.range (c - 1), q ^ m) * q := by
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ pow_succ _ _
  calc
    (q - 1) * (∑ k : Fin (c - 1), q ^ ((k : ℕ) + 1))
      = ((∑ m ∈ Finset.range (c - 1), q ^ m) * (q - 1)) * q := by rw [hsum]; ring
    _ = q ^ c - q := by rw [geom_sum_mul, sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hc]
end ArithmeticIdentities

/-! ### 7. Domain-authentic blowup witnesses (`c = 1` vs `c = 2` vs `c = 3`) -/

section BlowupWitnesses
open TensorProduct

/-- Codimension-two excess kernel coordinate formula: for `n : Fin 2 → R` and `k = 0 : Fin 1`,
`excessKerCoord n 0 (tautologicalClass n) = n 0`, reflecting `ξ_n = 1 • (ξ_n - n_0) + n_0 • 1`. -/
theorem excessKerCoord_fin_two_tautologicalClass {R : Type*} [CommRing R] (n : Fin 2 → R) :
    excessKerCoord n 0 (tautologicalClass n) = n 0 := by
  rw [excessKerCoord_apply, relPushforward_tautologicalClass_fin_two, one_mul]
  simp only [Fin.val_zero, zero_add]
  have h0 : grothendieckCoordEquiv n (tautologicalClass n) ⟨0, by omega⟩ = 0 := by
    have hpow : tautologicalClass n = tautologicalClass n ^ ((1 : Fin 2) : ℕ) := (pow_one _).symm
    rw [hpow, grothendieckCoordEquiv_tautologicalClass_pow, ite_eq_right (by decide)]
  have hrev : (⟨1, by omega⟩ : Fin 2).rev = 0 := by decide
  rw [h0, zero_sub, chernPolyCoeff_apply]
  simp only [Nat.reduceSub, pow_one, hrev, neg_one_mul, neg_neg]

/-- Domain-authentic blowup witness comparing codimension `c = 1` (Cartier divisor collapse),
codimension `c = 2` (blowing up a point in `ℙ²`: `χ(Bl_pt ℙ²) = 3 + (2 - 1) · 1 = 4`,
`|Bl_pt ℙ²(𝔽_q)| = (1 + q + q²) + q = 1 + 2q + q²`, and twisted normal Chern tuple
`n = (3, 2) ∈ ℤ²` yielding exceptional coordinate `3` on `[(0, ξ_n ⊗ 1)]`), and codimension
`c = 3` (`(q - 1)(q + q²) = q³ - q`). -/
private theorem blowupPointProjPlane_witness :
    Nontrivial ((ℤ × (AdjoinRoot (grothendieckChernPoly intTwistedRankTwoChern) ⊗[ℤ] ℤ)) ⧸
      LinearMap.range (blowupExcessMap intTwistedRankTwoChern (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) ∧
    (3 : ℤ) + ∑ k : Fin (2 - 1), (1 : ℤ) * (1 : ℤ) ^ ((k : ℕ) + 1) = 4 ∧
    (∀ q : ℤ, ((1 + q + q ^ 2) + ∑ k : Fin (2 - 1), q ^ ((k : ℕ) + 1)) = 1 + 2 * q + q ^ 2) ∧
    (∀ q : ℤ, (q - 1) * (∑ k : Fin (3 - 1), q ^ ((k : ℕ) + 1)) = q ^ 3 - q) ∧
    blowupFiberedQuotientEquiv intTwistedRankTwoChern (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
      (Submodule.Quotient.mk (p := LinearMap.range
        (blowupExcessMap intTwistedRankTwoChern (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))
        (0, tautologicalClass intTwistedRankTwoChern ⊗ₜ[ℤ] (1 : ℤ))) = (1, fun _ : Fin 1 ↦ 3) := by
  refine ⟨(blowupFiberedQuotientEquiv intTwistedRankTwoChern LinearMap.id).toEquiv.nontrivial,
    by simp, fun q ↦ by simp; ring, fun q ↦ mul_sum_blowup_geom_pow (by decide : 1 ≤ 3) q, ?_⟩
  rw [blowupFiberedQuotientEquiv_mk_tmul, relPushforward_tautologicalClass_fin_two]
  refine Prod.ext (by simp) (funext fun k ↦ ?_); fin_cases k
  change excessKerCoord intTwistedRankTwoChern 0 (tautologicalClass intTwistedRankTwoChern) •
    (1 : ℤ) = 3
  rw [excessKerCoord_fin_two_tautologicalClass, intTwistedRankTwoChern_zero, smul_eq_mul, mul_one]
end BlowupWitnesses
end PaperLib.AlgebraicGeometry.ProjectiveBundle

namespace PaperLib.CategoryTheory
/-- Negative witness on the nontrivial carrier `ModuleCat.of ℚ (ℚ × ℚ)`: the zero pullback morphism
`0 : ℚ ⟶ ℚ × ℚ` cannot participate in any codimension-`2` `IsMotivicBlowupDecomp`. -/
theorem not_isMotivicBlowupDecomp_ratProdZero
    (pPush : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ ℚ)
    (excPush : Fin (2 - 1) → (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℚ × ℚ)))
    (excPull : Fin (2 - 1) → (ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ ℚ)) :
    ¬ IsMotivicBlowupDecomp (c := 2)
      (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℚ × ℚ)) pPush excPush excPull := by
  intro h; have hid := h.pPull_pPush; rw [Limits.zero_comp] at hid
  exact one_ne_zero (congrArg (fun (f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) ↦ f.hom (1 : ℚ))
    hid.symm)
end PaperLib.CategoryTheory
