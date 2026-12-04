module

public import PaperLib.Combinatorics.Matroid.QPolymatroid.Basic
public import Mathlib.Order.ModularLattice
public import TauCeti.Order.Catenary

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Atoms

/-!
# `q`-Polymatroids: Closure Operator, Flat Lattices, and Flat Systems

Theory of flats, hyperplanes, and closure operators for `q`-polymatroids and `q`-matroids over a
field `F` on an ambient `F`-vector space `E`, including the complete lattice of flats, the
MacLane--Steinitz exchange property for `q`-matroids, upper semimodularity and catenarity of the
flat lattice, height reconstruction of a `q`-matroid from a flat system, and a finite-field
counterexample to MacLane--Steinitz exchange for general `q`-polymatroids.

## Main definitions

- `PaperLib.QPolymatroid.IsFlat`, `PaperLib.QPolymatroid.Flat`,
  `PaperLib.QPolymatroid.IsHyperplane`, `PaperLib.QPolymatroid.closure`,
  `PaperLib.QPolymatroid.Flat.ofClosure`: flats, bundled flats (`SetLike`, `PartialOrder`,
  `CompleteLattice`), hyperplanes, and the closure operator.
- `PaperLib.QPolymatroid.IsFlatSystem`, `PaperLib.QPolymatroid.ofFlatSystem`: axiomatic flat
  systems and height reconstruction of `q`-matroids.

## Main results

- `PaperLib.QPolymatroid.isFlat_iff_forall_lt`, `PaperLib.QPolymatroid.isHyperplane_iff_covBy_top`,
  `PaperLib.QPolymatroid.exists_isHyperplane_of_rk_top_pos`: flat characterizations and hyperplane
  existence.
- `PaperLib.QPolymatroid.mem_closure_iff`, `PaperLib.QPolymatroid.rk_closure`,
  `PaperLib.QPolymatroid.isFlat_iff_closure_eq`, `PaperLib.QPolymatroid.le_closure`,
  `PaperLib.QPolymatroid.closure_mono`, `PaperLib.QPolymatroid.closure_closure`,
  `PaperLib.QPolymatroid.isFlat_iInf`, `PaperLib.QPolymatroid.closure_eq_biInf_isFlat`: closure
  operator axioms and complete lattice of flats.
- `PaperLib.QPolymatroid.IsQMatroid.macLaneSteinitz_exchange`,
  `PaperLib.QPolymatroid.IsQMatroid.existsUnique_covBy_of_notMem`,
  `PaperLib.QPolymatroid.IsQMatroid.covBy_iff`,
  `PaperLib.QPolymatroid.IsQMatroid.isUpperModularLattice_flat`,
  `PaperLib.QPolymatroid.IsQMatroid.isCatenary_flat`,
  `PaperLib.QPolymatroid.IsQMatroid.rk_eq_of_isHyperplane`: geometric lattice structure of
  `q`-matroid flats.
- `PaperLib.QPolymatroid.ofFlatSystem_isQMatroid`, `PaperLib.QPolymatroid.isFlat_ofFlatSystem_iff`,
  `PaperLib.QPolymatroid.eq_ofFlatSystem_of_isQMatroid`,
  `PaperLib.QPolymatroid.exists_not_macLaneSteinitz_exchange`: flat-system height reconstruction
  and failure of MacLane--Steinitz exchange for general `q`-polymatroids.

## References

- E. Byrne, M. Ceria, and R. Jurrius, *Constructions of new $q$-cryptomorphisms* (2021),
  Journal of Combinatorial Theory, Series B, doi:10.1016/j.jctb.2021.12.001.
- H. Gluesing-Luerssen and B. Jany, *$q$-polymatroids and their relation to rank-metric codes*
  (2022), Journal of Algebraic Combinatorics, doi:10.1007/s10801-022-01129-y.
- R. Jurrius and R. Pellikaan, *Defining the $q$-analogue of a matroid* (2018), The Electronic
  Journal of Combinatorics, doi:10.37236/6569.
- R. Lidl and H. Niederreiter, *Finite Fields* (1996), Cambridge University Press,
  doi:10.1017/cbo9780511525926.
- J. Oxley, *Matroid Theory* (2011), Oxford University Press,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
-/

public section

namespace PaperLib
namespace QPolymatroid

/-! ### 1. Flats, Bundled Flats, Hyperplanes, and Closure Operator -/

section Defs
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- A subspace `U ≤ E` is a flat of `M` if adjoining any vector outside `U` strictly increases
the rank of `U`. -/
@[expose] def IsFlat (M : QPolymatroid F E) (U : Submodule F E) : Prop :=
  ∀ x : E, x ∉ U → M.rk U < M.rk (U ⊔ Submodule.span F {x})

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsFlat`. -/
lemma isFlat_def (M : QPolymatroid F E) (U : Submodule F E) :
    M.IsFlat U = (∀ x : E, x ∉ U → M.rk U < M.rk (U ⊔ Submodule.span F {x})) := rfl

/-- Characterization of `PaperLib.QPolymatroid.IsFlat`. -/
lemma isFlat_iff (M : QPolymatroid F E) (U : Submodule F E) :
    M.IsFlat U ↔ ∀ x : E, x ∉ U → M.rk U < M.rk (U ⊔ Submodule.span F {x}) := Iff.rfl

/-- A subspace `U ≤ E` is a flat of `M` if and only if every strictly larger subspace has strictly
larger rank. -/
theorem isFlat_iff_forall_lt (M : QPolymatroid F E) (U : Submodule F E) :
    M.IsFlat U ↔ ∀ W : Submodule F E, U < W → M.rk U < M.rk W := by
  refine ⟨fun hU W hUW ↦ ?_, fun hW x hx ↦ ?_⟩
  · obtain ⟨x, hxW, hxU⟩ : ∃ x ∈ W, x ∉ U := by
      by_contra! hsub
      exact hUW.not_ge (fun z hz ↦ hsub z hz)
    have hle : U ⊔ Submodule.span F {x} ≤ W :=
      sup_le hUW.le ((Submodule.span_singleton_le_iff_mem x W).mpr hxW)
    exact (hU x hxU).trans_le (M.rk_mono hle)
  · refine hW (U ⊔ Submodule.span F {x}) (lt_of_le_of_ne le_sup_left ?_)
    intro heq
    apply hx
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

/-- The ambient subspace `⊤` is always a flat of `M`. -/
theorem isFlat_top (M : QPolymatroid F E) : M.IsFlat ⊤ :=
  fun _ hx ↦ (hx Submodule.mem_top).elim

/-- A bundled flat of a `q`-polymatroid `M`. -/
structure Flat (M : QPolymatroid F E) where
  /-- The underlying submodule of `E`. -/
  carrier : Submodule F E
  /-- Proof that `carrier` is a flat of `M`. -/
  isFlat : M.IsFlat carrier

namespace Flat

instance instSetLike {M : QPolymatroid F E} : SetLike (Flat M) E where
  coe U := U.carrier
  coe_injective U₁ U₂ h := by cases U₁; cases U₂; congr; exact SetLike.coe_injective h

instance instPartialOrder {M : QPolymatroid F E} : PartialOrder (Flat M) :=
  .ofSetLike (Flat M)

/-- Underlying submodule of a bundled flat. -/
@[expose, coe] def toSubmodule {M : QPolymatroid F E} (U : Flat M) : Submodule F E := U.carrier

instance instCoeSubmodule {M : QPolymatroid F E} : CoeOut (Flat M) (Submodule F E) where
  coe := Flat.toSubmodule

instance instOrderTop {M : QPolymatroid F E} : OrderTop (Flat M) where
  top := ⟨⊤, isFlat_top M⟩
  le_top U := le_top (a := U.carrier)

/-- Extensionality for bundled flats of `M`. -/
@[ext] theorem ext {M : QPolymatroid F E} {F₁ F₂ : Flat M}
    (h : ∀ x, x ∈ F₁ ↔ x ∈ F₂) : F₁ = F₂ :=
  SetLike.ext h

/-- Coercing a constructed bundled flat `⟨U, hU⟩` to `Submodule F E` yields `U`. -/
@[simp, norm_cast] lemma coe_mk {M : QPolymatroid F E} (U : Submodule F E) (hU : M.IsFlat U) :
    ((⟨U, hU⟩ : Flat M) : Submodule F E) = U := rfl

/-- Membership in a constructed bundled flat `⟨U, hU⟩` reduces to membership in `U`. -/
@[simp, grind =] lemma mem_mk {M : QPolymatroid F E} (U : Submodule F E) (hU : M.IsFlat U)
    (x : E) : x ∈ (⟨U, hU⟩ : Flat M) ↔ x ∈ U := Iff.rfl

/-- The underlying submodule of any bundled flat `U : Flat M` satisfies `M.IsFlat`. -/
lemma coe_isFlat {M : QPolymatroid F E} (U : Flat M) : M.IsFlat (U : Submodule F E) := U.isFlat

/-- The underlying submodule of `⊤ : Flat M` is `⊤`. -/
@[simp] lemma coe_top {M : QPolymatroid F E} : ((⊤ : Flat M) : Submodule F E) = ⊤ := rfl

end Flat

/-- A subspace `H ≤ E` is a hyperplane of `M` if `H` is a maximal proper flat of `M`. -/
@[expose] def IsHyperplane (M : QPolymatroid F E) (H : Submodule F E) : Prop :=
  M.IsFlat H ∧ H ≠ ⊤ ∧ ∀ G : Submodule F E, M.IsFlat G → H ≤ G → G = H ∨ G = ⊤

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsHyperplane`. -/
lemma isHyperplane_def (M : QPolymatroid F E) (H : Submodule F E) :
    M.IsHyperplane H =
      (M.IsFlat H ∧ H ≠ ⊤ ∧ ∀ G : Submodule F E, M.IsFlat G → H ≤ G → G = H ∨ G = ⊤) := rfl

/-- A bundled flat `H : Flat M` is a hyperplane of `M` if and only if `H ⋖ ⊤` in `Flat M`. -/
theorem isHyperplane_iff_covBy_top (M : QPolymatroid F E) (H : Flat M) :
    M.IsHyperplane H ↔ H ⋖ ⊤ := by
  rw [covBy_top_iff, IsCoatom, isHyperplane_def]
  refine ⟨fun ⟨_, hne, hmax⟩ ↦ ⟨fun htop ↦ hne (congrArg Flat.carrier htop), fun G hHG ↦ ?_⟩,
    fun ⟨hne, hmax⟩ ↦ ⟨H.isFlat, fun htop ↦ hne (Flat.ext fun x ↦ by
      change x ∈ (H : Submodule F E) ↔ x ∈ (⊤ : Submodule F E); rw [htop]),
      fun G hG hHG ↦ ?_⟩⟩
  · rcases hmax G.carrier G.isFlat hHG.le with heq | heq
    · exact (hHG.ne (Flat.ext fun x ↦ by
        change x ∈ (H : Submodule F E) ↔ x ∈ G.carrier; rw [heq])).elim
    · exact Flat.ext fun x ↦ by change x ∈ G.carrier ↔ x ∈ (⊤ : Submodule F E); rw [heq]
  · by_cases hEq : G = H.carrier
    · exact Or.inl hEq
    · exact Or.inr (congrArg Flat.carrier (hmax ⟨G, hG⟩
        (lt_of_le_of_ne hHG fun h ↦ hEq (congrArg Flat.carrier h).symm)))

/-- The closure `M.closure V` of a subspace `V ≤ E`, defined as the supremum of all
`1`-dimensional subspaces `X ≤ E` whose join with `V` has the same rank as `V`. -/
@[expose] def closure (M : QPolymatroid F E) (V : Submodule F E) : Submodule F E :=
  sSup { X : Submodule F E | Module.finrank F X = 1 ∧ M.rk (V ⊔ X) = M.rk V }

/-- Definitional unfolding of `PaperLib.QPolymatroid.closure`. -/
lemma closure_def (M : QPolymatroid F E) (V : Submodule F E) :
    M.closure V =
      sSup { X : Submodule F E | Module.finrank F X = 1 ∧ M.rk (V ⊔ X) = M.rk V } := rfl

end Defs

/-! ### 2. Closure Axioms and Complete Lattice of Flats -/

section ClosureProperties
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

private def closureSubmodule (M : QPolymatroid F E) (V : Submodule F E) : Submodule F E where
  carrier := { x : E | M.rk (V ⊔ Submodule.span F {x}) = M.rk V }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hsup : V ⊔ Submodule.span F {x} ⊔ Submodule.span F {y} =
        V ⊔ Submodule.span F {x + y} ⊔ Submodule.span F {x} ⊔ Submodule.span F {y} := by
      refine le_antisymm
        (sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
          (le_sup_right.trans le_sup_left)) le_sup_right)
        (sup_le (sup_le (sup_le (le_sup_left.trans le_sup_left)
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (add_mem
            (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))))
          (le_sup_right.trans le_sup_left)) le_sup_right)
    have hle2 : M.rk (V ⊔ Submodule.span F {x + y}) ≤
        M.rk (V ⊔ Submodule.span F {x + y} ⊔ Submodule.span F {x} ⊔ Submodule.span F {y}) :=
      M.rk_mono (le_sup_left.trans le_sup_left)
    rw [← hsup, M.rk_sup_sup_eq hx hy] at hle2
    exact le_antisymm hle2 (M.rk_mono le_sup_left)
  smul_mem' c {x} hx := by
    have hle2 : M.rk (V ⊔ Submodule.span F {c • x}) ≤ M.rk (V ⊔ Submodule.span F {x}) :=
      M.rk_mono (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x)))))
    rw [hx] at hle2; exact le_antisymm hle2 (M.rk_mono le_sup_left)

private lemma closure_eq_closureSubmodule (M : QPolymatroid F E) (V : Submodule F E) :
    M.closure V = closureSubmodule M V := by
  rw [closure_def]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro X ⟨_, hXrk⟩ x hxX
    change M.rk (V ⊔ Submodule.span F {x}) = M.rk V
    have hle1 : M.rk V ≤ M.rk (V ⊔ Submodule.span F {x}) := M.rk_mono le_sup_left
    have hle2 : M.rk (V ⊔ Submodule.span F {x}) ≤ M.rk (V ⊔ X) :=
      M.rk_mono (sup_le le_sup_left
        (((Submodule.span_singleton_le_iff_mem x X).mpr hxX).trans le_sup_right))
    rw [hXrk] at hle2
    exact le_antisymm hle2 hle1
  · intro x hx
    change M.rk (V ⊔ Submodule.span F {x}) = M.rk V at hx
    rcases eq_or_ne x 0 with rfl | hxne
    · exact Submodule.zero_mem _
    · have hX : Submodule.span F {x} ∈
          { X : Submodule F E | Module.finrank F X = 1 ∧ M.rk (V ⊔ X) = M.rk V } :=
        ⟨finrank_span_singleton hxne, hx⟩
      exact (le_sSup hX) (Submodule.mem_span_singleton_self x)

/-- Membership in `M.closure V` is equivalent to `V ⊔ span F {x}` having the same rank as `V`. -/
theorem mem_closure_iff (M : QPolymatroid F E) (V : Submodule F E) (x : E) :
    x ∈ M.closure V ↔ M.rk (V ⊔ Submodule.span F {x}) = M.rk V := by
  rw [closure_eq_closureSubmodule]
  rfl

/-- Extensivity `(CL1)`: every subspace `V ≤ E` is contained in its closure `M.closure V`. -/
theorem le_closure (M : QPolymatroid F E) (V : Submodule F E) : V ≤ M.closure V := by
  intro v hv
  rw [mem_closure_iff]
  have hle : Submodule.span F {v} ≤ V := (Submodule.span_singleton_le_iff_mem v V).mpr hv
  rw [sup_eq_left.mpr hle]

/-- Monotonicity `(CL2)` of the closure operator `M.closure`. -/
theorem closure_mono (M : QPolymatroid F E) : Monotone M.closure := by
  intro U V hUV x hx
  rw [mem_closure_iff] at hx ⊢
  have hsup : (U ⊔ Submodule.span F {x}) ⊔ V = V ⊔ Submodule.span F {x} := by
    rw [sup_comm U (Submodule.span F {x}), sup_assoc, sup_eq_right.mpr hUV, sup_comm]
  have hinf_le : U ≤ (U ⊔ Submodule.span F {x}) ⊓ V := le_inf le_sup_left hUV
  have hsub := M.rk_submod (U ⊔ Submodule.span F {x}) V
  rw [hsup, hx] at hsub
  have hmono1 : M.rk U ≤ M.rk ((U ⊔ Submodule.span F {x}) ⊓ V) := M.rk_mono hinf_le
  have hmono2 : M.rk V ≤ M.rk (V ⊔ Submodule.span F {x}) := M.rk_mono le_sup_left
  linarith

section FiniteDim
variable [FiniteDimensional F E]

/-- Rank preservation: taking the closure of a subspace `V` does not change its rank. -/
theorem rk_closure (M : QPolymatroid F E) (V : Submodule F E) :
    M.rk (M.closure V) = M.rk V := by
  have hsup : V ⊔ M.closure V = M.closure V := sup_eq_right.mpr (le_closure M V)
  rw [← hsup]
  exact M.rk_sup_eq_of_forall_mem fun x hx ↦ (mem_closure_iff M V x).mp hx

/-- A subspace `U ≤ E` is a flat of `M` if and only if `M.closure U = U`. -/
theorem isFlat_iff_closure_eq (M : QPolymatroid F E) (U : Submodule F E) :
    M.IsFlat U ↔ M.closure U = U := by
  refine ⟨fun hU ↦ le_antisymm ?_ (le_closure M U), fun heq x hx ↦ ?_⟩
  · by_contra hnot
    have hlt : U < M.closure U :=
      lt_of_le_of_ne (le_closure M U) fun heq ↦ hnot (heq ▸ le_rfl)
    exact ((isFlat_iff_forall_lt M U).mp hU (M.closure U) hlt).ne (rk_closure M U).symm
  · have hxcl : x ∉ M.closure U := by rwa [heq]
    have hne : M.rk (U ⊔ Submodule.span F {x}) ≠ M.rk U :=
      fun h ↦ hxcl ((mem_closure_iff M U x).mpr h)
    exact lt_of_le_of_ne (M.rk_mono le_sup_left) hne.symm

/-- Idempotence `(CL3)` of the closure operator `M.closure`. -/
theorem closure_closure (M : QPolymatroid F E) (V : Submodule F E) :
    M.closure (M.closure V) = M.closure V := by
  refine le_antisymm (fun x hx ↦ ?_) (le_closure M (M.closure V))
  rw [mem_closure_iff] at hx ⊢
  have hle1 : M.rk V ≤ M.rk (V ⊔ Submodule.span F {x}) := M.rk_mono le_sup_left
  have hle2 : M.rk (V ⊔ Submodule.span F {x}) ≤ M.rk (M.closure V ⊔ Submodule.span F {x}) :=
    M.rk_mono (sup_le_sup_right (le_closure M V) _)
  rw [hx, rk_closure M V] at hle2
  exact le_antisymm hle2 hle1

/-- The closure `M.closure V` of any subspace `V` is a flat of `M`. -/
lemma isFlat_closure (M : QPolymatroid F E) (V : Submodule F E) :
    M.IsFlat (M.closure V) :=
  (isFlat_iff_closure_eq M (M.closure V)).mpr (closure_closure M V)

/-- Intersection closure `(F2)` for binary meets of flats. -/
theorem IsFlat.inf {M : QPolymatroid F E} {F₁ F₂ : Submodule F E}
    (h₁ : M.IsFlat F₁) (h₂ : M.IsFlat F₂) : M.IsFlat (F₁ ⊓ F₂) := by
  rw [isFlat_iff_closure_eq]
  refine le_antisymm (le_inf ?_ ?_) (le_closure M (F₁ ⊓ F₂))
  · exact (closure_mono M inf_le_left).trans_eq ((isFlat_iff_closure_eq M F₁).mp h₁)
  · exact (closure_mono M inf_le_right).trans_eq ((isFlat_iff_closure_eq M F₂).mp h₂)

/-- Arbitrary indexed infima of flats are flats of `M`. -/
theorem isFlat_iInf {M : QPolymatroid F E} {ι : Sort*} {Fs : ι → Submodule F E}
    (h : ∀ i, M.IsFlat (Fs i)) : M.IsFlat (⨅ i, Fs i) := by
  rw [isFlat_iff_closure_eq]
  refine le_antisymm (le_iInf fun i ↦ ?_) (le_closure M (⨅ i, Fs i))
  exact (closure_mono M (iInf_le Fs i)).trans_eq ((isFlat_iff_closure_eq M (Fs i)).mp (h i))

/-- Flat-intersection formula: `M.closure V` is the infimum of all flats containing `V`. -/
theorem closure_eq_biInf_isFlat (M : QPolymatroid F E) (V : Submodule F E) :
    M.closure V = ⨅ (U : Submodule F E) (_ : M.IsFlat U ∧ V ≤ U), U := by
  refine le_antisymm (le_iInf₂ fun U ⟨hU, hVU⟩ ↦ ?_) ?_
  · exact (closure_mono M hVU).trans_eq ((isFlat_iff_closure_eq M U).mp hU)
  · exact iInf₂_le (M.closure V) ⟨isFlat_closure M V, le_closure M V⟩

namespace Flat

/-- The bundled flat `M.closure V` generated by a subspace `V ≤ E`. -/
@[expose] def ofClosure (M : QPolymatroid F E) (V : Submodule F E) : Flat M :=
  ⟨M.closure V, isFlat_closure M V⟩

/-- Underlying submodule of `Flat.ofClosure M V`. -/
@[simp] lemma coe_ofClosure (M : QPolymatroid F E) (V : Submodule F E) :
    (ofClosure M V : Submodule F E) = M.closure V := rfl

lemma ofClosure_le_iff {M : QPolymatroid F E} {V : Submodule F E} {G : Flat M} :
    ofClosure M V ≤ G ↔ V ≤ G.carrier :=
  ⟨(le_closure M V).trans,
    fun h ↦ (closure_mono M h).trans_eq ((isFlat_iff_closure_eq M G.carrier).mp G.isFlat)⟩

/-- Complete lattice structure on `Flat M`. -/
instance instCompleteLattice {M : QPolymatroid F E} : CompleteLattice (Flat M) where
  toPartialOrder := instPartialOrder
  sup F₁ F₂ := ofClosure M (F₁.carrier ⊔ F₂.carrier)
  le_sup_left F₁ F₂ := (le_sup_left : F₁.carrier ≤ F₁.carrier ⊔ F₂.carrier).trans (le_closure M _)
  le_sup_right F₁ F₂ :=
    (le_sup_right : F₂.carrier ≤ F₁.carrier ⊔ F₂.carrier).trans (le_closure M _)
  sup_le _ _ _ h₁ h₂ := ofClosure_le_iff.mpr (sup_le h₁ h₂)
  inf F₁ F₂ := ⟨F₁.carrier ⊓ F₂.carrier, F₁.isFlat.inf F₂.isFlat⟩
  inf_le_left F₁ F₂ := show F₁.carrier ⊓ F₂.carrier ≤ F₁.carrier from inf_le_left
  inf_le_right F₁ F₂ := show F₁.carrier ⊓ F₂.carrier ≤ F₂.carrier from inf_le_right
  le_inf G F₁ F₂ h₁ h₂ := show G.carrier ≤ F₁.carrier ⊓ F₂.carrier from le_inf h₁ h₂
  sSup S := ofClosure M (⨆ U ∈ S, U.carrier)
  isLUB_sSup S :=
    ⟨fun U hU ↦ (le_iSup_of_le U (le_iSup (fun _ : U ∈ S ↦ U.carrier) hU)).trans (le_closure M _),
      fun _ hG ↦ ofClosure_le_iff.mpr (iSup_le fun _ ↦ iSup_le fun hU ↦ hG hU)⟩
  sInf S := ⟨⨅ U ∈ S, U.carrier, isFlat_iInf fun U ↦ isFlat_iInf fun _ ↦ U.isFlat⟩
  isGLB_sInf S :=
    ⟨fun U hU ↦ show (⨅ U ∈ S, U.carrier) ≤ U.carrier from
        iInf_le_of_le U (iInf_le (fun _ : U ∈ S ↦ U.carrier) hU),
      fun G hG ↦ show G.carrier ≤ ⨅ U ∈ S, U.carrier from
        le_iInf fun _ ↦ le_iInf fun hU ↦ hG hU⟩
  top := ⟨⊤, isFlat_top M⟩
  le_top U := le_top (a := U.carrier)
  bot := ofClosure M ⊥
  bot_le _ := ofClosure_le_iff.mpr bot_le

/-- The underlying submodule of `⊥ : Flat M` is `M.closure ⊥`. -/
@[simp] lemma coe_bot {M : QPolymatroid F E} :
    ((⊥ : Flat M) : Submodule F E) = M.closure ⊥ := rfl

/-- The underlying submodule of `F₁ ⊓ F₂` in `Flat M` is `F₁ ⊓ F₂`. -/
@[simp] lemma coe_inf {M : QPolymatroid F E} (F₁ F₂ : Flat M) :
    ((F₁ ⊓ F₂ : Flat M) : Submodule F E) = (F₁ : Submodule F E) ⊓ (F₂ : Submodule F E) := rfl

/-- The underlying submodule of `F₁ ⊔ F₂` in `Flat M` is `M.closure (F₁ ⊔ F₂)`. -/
@[simp] lemma coe_sup {M : QPolymatroid F E} (F₁ F₂ : Flat M) :
    ((F₁ ⊔ F₂ : Flat M) : Submodule F E) =
      M.closure ((F₁ : Submodule F E) ⊔ (F₂ : Submodule F E)) := rfl

end Flat

/-- Every nontrivial `q`-polymatroid (`0 < M.rk ⊤`) on a finite-dimensional space admits at least
one hyperplane. -/
theorem exists_isHyperplane_of_rk_top_pos {M : QPolymatroid F E} (h : 0 < M.rk ⊤) :
    ∃ H : Submodule F E, M.IsHyperplane H := by
  classical
  have hbot_ne : (⊥ : Flat M) ≠ ⊤ := by
    intro heq
    have hrk : M.rk ((⊥ : Flat M) : Submodule F E) = M.rk ⊤ := by rw [heq]; rfl
    rw [Flat.coe_bot, rk_closure, rk_bot] at hrk
    exact h.ne' hrk.symm
  let P : ℕ → Prop := fun k ↦
    ∃ G : Flat M, G ≠ ⊤ ∧ Module.finrank F E - Module.finrank F (G : Submodule F E) = k
  have hP_ex : ∃ k, P k :=
    ⟨Module.finrank F E - Module.finrank F ((⊥ : Flat M) : Submodule F E), ⊥, hbot_ne, rfl⟩
  obtain ⟨H, hH_ne, hH_dim⟩ := Nat.find_spec hP_ex
  have hH_le_dim : Module.finrank F (H : Submodule F E) ≤ Module.finrank F E :=
    Submodule.finrank_le _
  have hcov : H ⋖ ⊤ := by
    refine ⟨lt_of_le_of_ne le_top hH_ne, fun G hHG hGtop ↦ ?_⟩
    have hlt_sub : (H : Submodule F E) < (G : Submodule F E) := hHG
    have hlt_dim : Module.finrank F (H : Submodule F E) < Module.finrank F (G : Submodule F E) :=
      Submodule.finrank_lt_finrank_of_lt hlt_sub
    have hG_le_dim : Module.finrank F (G : Submodule F E) ≤ Module.finrank F E :=
      Submodule.finrank_le _
    have hk_lt : Module.finrank F E - Module.finrank F (G : Submodule F E) < Nat.find hP_ex := by
      omega
    exact Nat.find_min hP_ex hk_lt ⟨G, hGtop.ne, rfl⟩
  exact ⟨H, (isHyperplane_iff_covBy_top M H).mpr hcov⟩

end FiniteDim

end ClosureProperties

/-! ### 3. Geometric Lattice Characterization of `q`-Matroids and Flat Systems -/

section QMatroidFlats
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] {M : QPolymatroid F E}

private lemma IsQMatroid.rk_sup_span_singleton_eq_or_add_one (hM : M.IsQMatroid)
    (V : Submodule F E) (z : E) :
    M.rk (V ⊔ Submodule.span F {z}) = M.rk V ∨
      M.rk (V ⊔ Submodule.span F {z}) = M.rk V + 1 := by
  obtain ⟨k₁, hk₁⟩ := hM V
  obtain ⟨k₂, hk₂⟩ := hM (V ⊔ Submodule.span F {z})
  have hle : M.rk V ≤ M.rk (V ⊔ Submodule.span F {z}) := M.rk_mono le_sup_left
  have hk_le : k₁ ≤ k₂ := by
    rw [hk₁, hk₂] at hle
    exact Nat.cast_le.mp hle
  have hsub := M.rk_submod V (Submodule.span F {z})
  have hnn : 0 ≤ M.rk (V ⊓ Submodule.span F {z}) := M.rk_nonneg _
  have hdim_z : (Module.finrank F (Submodule.span F {z}) : ℚ) ≤ 1 := by
    rcases eq_or_ne z 0 with rfl | hzne
    · have h0 : Submodule.span F {(0 : E)} = ⊥ := Submodule.span_eq_bot.mpr (by simp)
      rw [h0, finrank_bot, Nat.cast_zero]
      exact zero_le_one
    · rw [finrank_span_singleton hzne, Nat.cast_one]
  have hrz : M.rk (Submodule.span F {z}) ≤ 1 := (M.rk_le_finrank _).trans hdim_z
  have hk_upper : k₂ ≤ k₁ + 1 := by
    have hrat : (k₂ : ℚ) ≤ k₁ + 1 := by linarith
    exact_mod_cast hrat
  rcases Nat.eq_or_lt_of_le hk_le with rfl | hlt
  · exact Or.inl (hk₂.trans hk₁.symm)
  · have hk₂_eq : k₂ = k₁ + 1 := by omega
    exact Or.inr (by rw [hk₂, hk₁, hk₂_eq, Nat.cast_add, Nat.cast_one])

private lemma IsQMatroid.rk_sup_span_singleton_of_notMem_closure (hM : M.IsQMatroid)
    (V : Submodule F E) {z : E} (hz : z ∉ M.closure V) :
    M.rk (V ⊔ Submodule.span F {z}) = M.rk V + 1 := by
  rcases hM.rk_sup_span_singleton_eq_or_add_one V z with heq | hadd
  · exact (hz ((mem_closure_iff M V z).mpr heq)).elim
  · exact hadd

/-- MacLane--Steinitz exchange `(CL4)` for the closure operator of a `q`-matroid. -/
theorem IsQMatroid.macLaneSteinitz_exchange (hM : M.IsQMatroid) (V : Submodule F E)
    {x y : E} (hx : x ∉ M.closure V) (hy : y ∉ M.closure V) :
    y ∈ M.closure (V ⊔ Submodule.span F {x}) ↔ x ∈ M.closure (V ⊔ Submodule.span F {y}) := by
  have hrx : M.rk (V ⊔ Submodule.span F {x}) = M.rk V + 1 :=
    hM.rk_sup_span_singleton_of_notMem_closure V hx
  have hry : M.rk (V ⊔ Submodule.span F {y}) = M.rk V + 1 :=
    hM.rk_sup_span_singleton_of_notMem_closure V hy
  rw [mem_closure_iff, mem_closure_iff, hrx, hry, sup_right_comm]

section FiniteDimQMatroid
variable [FiniteDimensional F E]

/-- Unique cover property `(F3)`: for every flat `U` of a `q`-matroid and every vector `x ∉ U.1`,
there exists a unique flat `F'` covering `U` in `Flat M` and containing `x`. -/
theorem IsQMatroid.existsUnique_covBy_of_notMem (hM : M.IsQMatroid) (U : Flat M)
    {x : E} (hx : x ∉ U.1) : ∃! F' : Flat M, U ⋖ F' ∧ x ∈ F'.1 := by
  have hxcl : x ∉ M.closure U := by
    rwa [(isFlat_iff_closure_eq M U).mp U.isFlat]
  let F' : Flat M := Flat.ofClosure M ((U : Submodule F E) ⊔ Submodule.span F {x})
  have hF'_rk : M.rk F' = M.rk U + 1 := by
    change M.rk (M.closure ((U : Submodule F E) ⊔ Submodule.span F {x})) = M.rk U + 1
    rw [rk_closure]
    exact hM.rk_sup_span_singleton_of_notMem_closure U hxcl
  have hxF' : x ∈ F'.1 :=
    (le_closure M ((U : Submodule F E) ⊔ Submodule.span F {x}))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  have hUF'_le : U ≤ F' :=
    (le_sup_left : (U : Submodule F E) ≤ (U : Submodule F E) ⊔ Submodule.span F {x}).trans
      (le_closure M _)
  have hUF'_lt : U < F' := lt_of_le_of_ne hUF'_le fun heq ↦ hx (heq ▸ hxF')
  have hcov : U ⋖ F' := by
    refine ⟨hUF'_lt, fun G hUG hGF' ↦ ?_⟩
    have hrk1 : M.rk U < M.rk G := (isFlat_iff_forall_lt M U).mp U.isFlat G hUG
    have hrk2 : M.rk G < M.rk F' := (isFlat_iff_forall_lt M G).mp G.isFlat F' hGF'
    obtain ⟨k₁, hk₁⟩ := hM U
    obtain ⟨k₂, hk₂⟩ := hM G
    rw [hk₁, hk₂] at hrk1
    rw [hF'_rk, hk₁, hk₂] at hrk2
    have hnat1 : k₁ < k₂ := by exact_mod_cast hrk1
    have hnat2 : k₂ < k₁ + 1 := by exact_mod_cast hrk2
    omega
  refine ⟨F', ⟨hcov, hxF'⟩, fun G ⟨hUG, hxG⟩ ↦ ?_⟩
  have hle_G : F' ≤ G := by
    change M.closure ((U : Submodule F E) ⊔ Submodule.span F {x}) ≤ G.carrier
    refine (closure_mono M (sup_le hUG.le ?_)).trans_eq
      ((isFlat_iff_closure_eq M G.carrier).mp G.isFlat)
    exact (Submodule.span_singleton_le_iff_mem x G.carrier).mpr hxG
  exact ((le_iff_eq_or_lt.mp hle_G).resolve_right (hUG.2 hUF'_lt)).symm

/-- Covering characterization in the flat lattice of a `q`-matroid: `F₁ ⋖ F₂` if and only if
`F₁ < F₂` and `M.rk F₂ = M.rk F₁ + 1`. -/
theorem IsQMatroid.covBy_iff (hM : M.IsQMatroid) {F₁ F₂ : Flat M} :
    F₁ ⋖ F₂ ↔ F₁ < F₂ ∧ M.rk F₂ = M.rk F₁ + 1 := by
  refine ⟨fun hcov ↦ ⟨hcov.lt, ?_⟩, fun ⟨hlt, hrk⟩ ↦ ⟨hlt, fun G h₁ h₂ ↦ ?_⟩⟩
  · obtain ⟨x, hx₂, hx₁⟩ : ∃ x ∈ F₂.1, x ∉ F₁.1 := by
      by_contra! hsub
      exact hcov.lt.not_ge (fun z hz ↦ hsub z hz)
    obtain ⟨F', ⟨_, hxF'⟩, huniq⟩ := hM.existsUnique_covBy_of_notMem F₁ hx₁
    have hF₂_eq : F₂ = F' := huniq F₂ ⟨hcov, hx₂⟩
    have hxcl : x ∉ M.closure F₁ := by
      rwa [(isFlat_iff_closure_eq M F₁).mp F₁.isFlat]
    let C : Flat M := Flat.ofClosure M ((F₁ : Submodule F E) ⊔ Submodule.span F {x})
    have hx_cl : x ∈ C.1 :=
      (le_closure M _) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    have hlt_cl : F₁ < C :=
      lt_of_le_of_ne ((le_sup_left : (F₁ : Submodule F E) ≤ _).trans (le_closure M _))
        fun heq ↦ hx₁ (heq ▸ hx_cl)
    have hF₂_le : F₂.carrier ≤ F'.carrier := le_of_eq (congrArg Flat.carrier hF₂_eq)
    have hle_F' : C ≤ F' :=
      (closure_mono M (sup_le ((hcov.lt.le : F₁.carrier ≤ F₂.carrier).trans hF₂_le)
        ((Submodule.span_singleton_le_iff_mem x F'.carrier).mpr hxF'))).trans_eq
        ((isFlat_iff_closure_eq M F'.carrier).mp F'.isFlat)
    have hF'_cov : F₁ ⋖ F' := hF₂_eq ▸ hcov
    have hC_eq : C = F' := (le_iff_eq_or_lt.mp hle_F').resolve_right (hF'_cov.2 hlt_cl)
    rw [hF₂_eq, ← hC_eq]
    change M.rk (M.closure ((F₁ : Submodule F E) ⊔ Submodule.span F {x})) = M.rk F₁ + 1
    rw [rk_closure]
    exact hM.rk_sup_span_singleton_of_notMem_closure F₁ hxcl
  · have hrk1 : M.rk F₁ < M.rk G := (isFlat_iff_forall_lt M F₁).mp F₁.isFlat G h₁
    have hrk2 : M.rk G < M.rk F₂ := (isFlat_iff_forall_lt M G).mp G.isFlat F₂ h₂
    obtain ⟨k₁, hk₁⟩ := hM F₁; obtain ⟨k₂, hk₂⟩ := hM G
    rw [hk₁, hk₂] at hrk1; rw [hrk, hk₁, hk₂] at hrk2
    have : k₁ < k₂ := by exact_mod_cast hrk1
    have : k₂ < k₁ + 1 := by exact_mod_cast hrk2
    omega

/-- The lattice of flats `Flat M` of a `q`-matroid is upper semimodular. -/
theorem IsQMatroid.isUpperModularLattice_flat (hM : M.IsQMatroid) :
    IsUpperModularLattice (Flat M) where
  covBy_sup_of_inf_covBy {F₁ F₂} hcov := by
    obtain ⟨hlt, hrk⟩ := hM.covBy_iff.mp hcov
    have hF₂_lt : F₂ < F₁ ⊔ F₂ :=
      lt_of_le_of_ne le_sup_right fun heq ↦ hlt.ne (inf_eq_left.mpr (le_sup_left.trans heq.symm.le))
    have hrk_sup : M.rk ((F₁ ⊔ F₂ : Flat M) : Submodule F E) = M.rk F₂ + 1 := by
      have hlt_rk : M.rk F₂ < M.rk ((F₁ ⊔ F₂ : Flat M) : Submodule F E) :=
        (isFlat_iff_forall_lt M F₂).mp F₂.isFlat ((F₁ ⊔ F₂ : Flat M) : Submodule F E) hF₂_lt
      have hsub := M.rk_submod (F₁ : Submodule F E) (F₂ : Submodule F E)
      have hcl : M.rk ((F₁ ⊔ F₂ : Flat M) : Submodule F E) =
          M.rk ((F₁ : Submodule F E) ⊔ (F₂ : Submodule F E)) := rk_closure M _
      have hinf : M.rk ((F₁ ⊓ F₂ : Flat M) : Submodule F E) =
          M.rk ((F₁ : Submodule F E) ⊓ (F₂ : Submodule F E)) := rfl
      obtain ⟨k₂, hk₂⟩ := hM F₂; obtain ⟨ks, hks⟩ := hM ((F₁ ⊔ F₂ : Flat M) : Submodule F E)
      have hle_rat : M.rk ((F₁ ⊔ F₂ : Flat M) : Submodule F E) ≤ M.rk F₂ + 1 := by linarith
      rw [hk₂, hks] at hlt_rk hle_rat
      have : k₂ < ks := by exact_mod_cast hlt_rk
      have : ks ≤ k₂ + 1 := by exact_mod_cast hle_rat
      rw [hks, hk₂, show ks = k₂ + 1 by omega, Nat.cast_add, Nat.cast_one]
    exact hM.covBy_iff.mpr ⟨hF₂_lt, hrk_sup⟩

private lemma IsQMatroid.natRk_last_of_covBy (hM : M.IsQMatroid)
    (s : RelSeries {(x, y) : Flat M × Flat M | x ⋖ y}) :
    M.natRk s.last = M.natRk s.head + s.length := by
  induction s using RelSeries.inductionOn with
  | singleton x => simp
  | cons p x hx ih =>
    have hrk : M.rk p.head = M.rk x + 1 := (hM.covBy_iff.mp hx).2
    have hnat : M.natRk p.head = M.natRk x + 1 := by
      rw [← Nat.cast_inj (R := ℚ), Nat.cast_add, Nat.cast_one,
        hM.natCast_natRk, hM.natCast_natRk, hrk]
    rw [RelSeries.last_cons, RelSeries.cons_length]
    change M.natRk p.last = M.natRk x + (p.length + 1); omega

/-- The lattice of flats `Flat M` of a `q`-matroid is catenary (Jordan--Dedekind chain length
invariance). -/
theorem IsQMatroid.isCatenary_flat (hM : M.IsQMatroid) :
    TauCeti.Order.IsCatenary (Flat M) where
  exists_length_le a b := by
    refine ⟨M.natRk b, fun s _ hsb ↦ ?_⟩
    have hle : ∀ t : LTSeries (Flat M), M.natRk t.head + t.length ≤ M.natRk t.last := by
      intro t; induction t using RelSeries.inductionOn with
      | singleton x => simp
      | cons p x hx ih =>
        have hnat : M.natRk x < M.natRk p.head := by
          rw [← Nat.cast_lt (α := ℚ), hM.natCast_natRk, hM.natCast_natRk]
          exact (isFlat_iff_forall_lt M x).mp x.isFlat p.head hx
        rw [RelSeries.last_cons, RelSeries.cons_length]
        change M.natRk x + (p.length + 1) ≤ M.natRk p.last
        change M.natRk p.head + p.length ≤ M.natRk p.last at ih; omega
    have hs := hle s; rw [hsb] at hs; omega
  length_eq_of_covBy {s t} hhead hlast := by
    have hs := hM.natRk_last_of_covBy s; have ht := hM.natRk_last_of_covBy t
    rw [hhead, hlast] at hs; omega

/-- Every hyperplane `H` of a `q`-matroid `M` has rank `M.rk ⊤ - 1`. -/
theorem IsQMatroid.rk_eq_of_isHyperplane (hM : M.IsQMatroid) {H : Submodule F E}
    (hH : M.IsHyperplane H) : M.rk H = M.rk ⊤ - 1 := by
  have hrk := (hM.covBy_iff.mp ((isHyperplane_iff_covBy_top M ⟨H, hH.1⟩).mp hH)).2
  change M.rk ⊤ = M.rk H + 1 at hrk; linarith

end FiniteDimQMatroid
end QMatroidFlats

/-! #### Flat Systems and Height Reconstruction -/

/-- A family `ℱ` of subspaces of `E` is a flat system if it satisfies `(F1)` `⊤ ∈ ℱ`, `(F2)`
closure under binary intersections, and `(F3)` unique covering flats containing any vector outside
a given flat. -/
@[expose] def IsFlatSystem (F E : Type*) [Field F] [AddCommGroup E] [Module F E]
    (ℱ : Set (Submodule F E)) : Prop :=
  ⊤ ∈ ℱ ∧ (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ⊓ F₂ ∈ ℱ) ∧
    ∀ U ∈ ℱ, ∀ x : E, x ∉ U →
      ∃! F' : Submodule F E, F' ∈ ℱ ∧ U < F' ∧
        (∀ G ∈ ℱ, U ≤ G → G ≤ F' → G = U ∨ G = F') ∧ x ∈ F'

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsFlatSystem`. -/
lemma isFlatSystem_def (F E : Type*) [Field F] [AddCommGroup E] [Module F E]
    (ℱ : Set (Submodule F E)) :
    IsFlatSystem F E ℱ =
      (⊤ ∈ ℱ ∧ (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ⊓ F₂ ∈ ℱ) ∧
        ∀ U ∈ ℱ, ∀ x : E, x ∉ U →
          ∃! F' : Submodule F E, F' ∈ ℱ ∧ U < F' ∧
            (∀ G ∈ ℱ, U ≤ G → G ≤ F' → G = U ∨ G = F') ∧ x ∈ F') := rfl

/-- Characterization of `PaperLib.QPolymatroid.IsFlatSystem`. -/
@[grind =] lemma isFlatSystem_iff (F E : Type*) [Field F] [AddCommGroup E] [Module F E]
    (ℱ : Set (Submodule F E)) :
    IsFlatSystem F E ℱ ↔
      ⊤ ∈ ℱ ∧ (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ⊓ F₂ ∈ ℱ) ∧
        ∀ U ∈ ℱ, ∀ x : E, x ∉ U →
          ∃! F' : Submodule F E, F' ∈ ℱ ∧ U < F' ∧
            (∀ G ∈ ℱ, U ≤ G → G ≤ F' → G = U ∨ G = F') ∧ x ∈ F' := Iff.rfl

section FlatSystem
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- `(F1)` Top membership for a flat system. -/
lemma IsFlatSystem.top_mem {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ) : ⊤ ∈ ℱ := hℱ.1

/-- `(F2)` Binary intersection closure for a flat system. -/
lemma IsFlatSystem.inf_mem {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    {F₁ F₂ : Submodule F E} (h₁ : F₁ ∈ ℱ) (h₂ : F₂ ∈ ℱ) : F₁ ⊓ F₂ ∈ ℱ := hℱ.2.1 F₁ h₁ F₂ h₂

/-- `(F3)` Unique cover property for a flat system. -/
lemma IsFlatSystem.existsUnique_covBy {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    {F₁ : Submodule F E} (h₁ : F₁ ∈ ℱ) {x : E} (hx : x ∉ F₁) :
    ∃! F' : Submodule F E, F' ∈ ℱ ∧ F₁ < F' ∧
      (∀ G ∈ ℱ, F₁ ≤ G → G ≤ F' → G = F₁ ∨ G = F') ∧ x ∈ F' := hℱ.2.2 F₁ h₁ x hx

/-- The family of flats of any `q`-matroid on a finite-dimensional space is a flat system. -/
theorem IsQMatroid.isFlatSystem [FiniteDimensional F E] {M : QPolymatroid F E} (hM : M.IsQMatroid) :
    IsFlatSystem F E { U : Submodule F E | M.IsFlat U } := by
  refine ⟨isFlat_top M, fun F₁ h₁ F₂ h₂ ↦ h₁.inf h₂, fun U hU x hx ↦ ?_⟩
  obtain ⟨F', ⟨hcov, hxF'⟩, huniq⟩ := hM.existsUnique_covBy_of_notMem ⟨U, hU⟩ hx
  refine ⟨F'.1, ⟨F'.isFlat, hcov.lt, fun G hG hUG hGF' ↦ ?_, hxF'⟩,
    fun G ⟨hG, hlt, hmin, hxG⟩ ↦ ?_⟩
  · have hcov_sub : ∀ H : Flat M, (⟨U, hU⟩ : Flat M) < H → ¬ H < F' := hcov.2
    by_cases h1 : G = U
    · exact Or.inl h1
    · by_cases h2 : G = F'.1
      · exact Or.inr h2
      · exfalso
        have hlt1 : (⟨U, hU⟩ : Flat M) < ⟨G, hG⟩ :=
          lt_of_le_of_ne hUG fun h ↦ h1 (congrArg Flat.carrier h).symm
        have hlt2 : (⟨G, hG⟩ : Flat M) < F' :=
          lt_of_le_of_ne hGF' fun h ↦ h2 (congrArg Flat.carrier h)
        exact hcov_sub ⟨G, hG⟩ hlt1 hlt2
  · have hGcov : (⟨U, hU⟩ : Flat M) ⋖ ⟨G, hG⟩ := by
      refine ⟨hlt, fun H hUH hHG ↦ ?_⟩
      rcases hmin H.1 H.isFlat hUH.le hHG.le with heq | heq
      · exact hUH.ne (Flat.ext fun z ↦ by
          change z ∈ U ↔ z ∈ H.carrier
          rw [heq])
      · exact hHG.ne (Flat.ext fun z ↦ by
          change z ∈ H.carrier ↔ z ∈ G
          rw [heq])
    exact congrArg Flat.carrier (huniq ⟨G, hG⟩ ⟨hGcov, hxG⟩)

section Reconstruction

private def sysClosure (ℱ : Set (Submodule F E)) (U : Submodule F E) : Submodule F E :=
  ⨅ (G : Submodule F E) (_ : G ∈ ℱ ∧ U ≤ G), G

private lemma le_sysClosure (ℱ : Set (Submodule F E)) (U : Submodule F E) :
    U ≤ sysClosure ℱ U :=
  le_iInf₂ fun _ h ↦ h.2

private lemma sysClosure_le_of_mem {ℱ : Set (Submodule F E)} {U G : Submodule F E}
    (hG : G ∈ ℱ) (hUG : U ≤ G) : sysClosure ℱ U ≤ G :=
  iInf₂_le G ⟨hG, hUG⟩

private lemma sysClosure_mono (ℱ : Set (Submodule F E)) : Monotone (sysClosure ℱ) :=
  fun _ _ hUV ↦ le_iInf₂ fun _ ⟨hG, hVG⟩ ↦ sysClosure_le_of_mem hG (hUV.trans hVG)

private lemma sysClosure_eq_self {ℱ : Set (Submodule F E)} {G : Submodule F E} (hG : G ∈ ℱ) :
    sysClosure ℱ G = G :=
  le_antisymm (sysClosure_le_of_mem hG le_rfl) (le_sysClosure ℱ G)

private abbrev FlatSub (ℱ : Set (Submodule F E)) := { U : Submodule F E // U ∈ ℱ }

private lemma flatSub_head_le_last {ℱ : Set (Submodule F E)}
    (s : RelSeries {(x, y) : FlatSub ℱ × FlatSub ℱ | x ⋖ y}) : s.head ≤ s.last := by
  induction s using RelSeries.inductionOn with
  | singleton x => simp
  | cons p x hx ih =>
    rw [RelSeries.last_cons]
    exact hx.le.trans ih

private lemma flatSub_head_lt_of_length_ne_zero {ℱ : Set (Submodule F E)}
    (s : RelSeries {(x, y) : FlatSub ℱ × FlatSub ℱ | x ⋖ y}) (hs : s.length ≠ 0) :
    s.head < s.last := by
  induction s using RelSeries.inductionOn with
  | singleton x => simp at hs
  | cons p x hx ih =>
    rw [RelSeries.last_cons]
    rcases eq_or_ne p.length 0 with hp0 | hp_ne
    · have heq : p.head = p.last := congrArg p (Fin.ext (by simp [hp0]))
      rw [← heq]
      exact hx.lt
    · exact hx.lt.trans (ih hp_ne)

private lemma flatSub_step_zero_covBy {ℱ : Set (Submodule F E)}
    (s : RelSeries {(x, y) : FlatSub ℱ × FlatSub ℱ | x ⋖ y}) (hs : s.length ≠ 0) :
    s.head ⋖ (s.tail hs).head := by
  have h : s 0 ⋖ s 1 := by
    have hstep := s.step ⟨0, Nat.pos_of_ne_zero hs⟩
    have e : (Fin.succ ⟨0, Nat.pos_of_ne_zero hs⟩ : Fin (s.length + 1)) = 1 :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < s.length + 1 by omega)])
    rw [e] at hstep
    exact hstep
  rw [RelSeries.apply_zero, ← RelSeries.head_tail s hs] at h
  exact h

section FiniteDimRec
variable [FiniteDimensional F E]

private lemma iInf_mem_of_isFlatSystem {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (𝒢 : Set (Submodule F E)) (h𝒢 : ∀ G ∈ 𝒢, G ∈ ℱ) : (⨅ G ∈ 𝒢, G) ∈ ℱ := by
  classical
  let K : Submodule F E := ⨅ G ∈ 𝒢, G
  let P : ℕ → Prop := fun d ↦ ∃ U ∈ ℱ, K ≤ U ∧ Module.finrank F U = d
  have hP : ∃ d, P d := ⟨Module.finrank F E, ⊤, hℱ.top_mem, le_top, finrank_top F E⟩
  obtain ⟨U₀, hU₀ℱ, hKU₀, hU₀dim⟩ := Nat.find_spec hP
  have hU₀_eq : U₀ = K := by
    refine le_antisymm (le_iInf₂ fun G hG ↦ ?_) hKU₀
    by_contra hnot
    have hlt : U₀ ⊓ G < U₀ := lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
    have hdim_lt : Module.finrank F ↥(U₀ ⊓ G) < Nat.find hP := by
      rw [← hU₀dim]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    exact Nat.find_min hP hdim_lt
      ⟨U₀ ⊓ G, hℱ.inf_mem hU₀ℱ (h𝒢 G hG), le_inf hKU₀ (biInf_le _ hG), rfl⟩
  change K ∈ ℱ
  rwa [← hU₀_eq]

private lemma sysClosure_mem {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (U : Submodule F E) : sysClosure ℱ U ∈ ℱ :=
  iInf_mem_of_isFlatSystem hℱ { G : Submodule F E | G ∈ ℱ ∧ U ≤ G } fun _ h ↦ h.1

private lemma sysClosure_sysClosure {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (U : Submodule F E) : sysClosure ℱ (sysClosure ℱ U) = sysClosure ℱ U :=
  sysClosure_eq_self (sysClosure_mem hℱ U)

private def flatSubBot {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ) : FlatSub ℱ :=
  ⟨sysClosure ℱ ⊥, sysClosure_mem hℱ ⊥⟩

private def flatSubInf {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (a b : FlatSub ℱ) : FlatSub ℱ :=
  ⟨a.1 ⊓ b.1, hℱ.inf_mem a.2 b.2⟩

private def flatSubSup {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (a b : FlatSub ℱ) : FlatSub ℱ :=
  ⟨sysClosure ℱ (a.1 ⊔ b.1), sysClosure_mem hℱ _⟩

private lemma flatSub_covBy_sysClosure {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (a : FlatSub ℱ) {x : E} (hx : x ∉ a.1) :
    a ⋖ ⟨sysClosure ℱ (a.1 ⊔ Submodule.span F {x}), sysClosure_mem hℱ _⟩ := by
  obtain ⟨F', ⟨hF'ℱ, haF', hmin, hxF'⟩, _⟩ := hℱ.existsUnique_covBy a.2 hx
  let c : FlatSub ℱ := ⟨sysClosure ℱ (a.1 ⊔ Submodule.span F {x}), sysClosure_mem hℱ _⟩
  have hxc : x ∈ c.1 :=
    (le_sysClosure ℱ _) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  have hac_lt : a < c :=
    lt_of_le_of_ne ((le_sup_left : a.1 ≤ _).trans (le_sysClosure ℱ _)) fun heq ↦ hx (heq ▸ hxc)
  have hcF'_le : c.1 ≤ F' :=
    sysClosure_le_of_mem hF'ℱ (sup_le haF'.le ((Submodule.span_singleton_le_iff_mem x F').mpr hxF'))
  have hc_eq : c.1 = F' :=
    (hmin c.1 c.2 hac_lt.le hcF'_le).resolve_left fun h ↦ hac_lt.ne' (Subtype.ext h)
  refine ⟨hac_lt, fun d had hdc ↦ ?_⟩
  rcases hmin d.1 d.2 had.le (le_trans (a := d.1) (b := c.1) (c := F') hdc.le hc_eq.le) with
      heq | heq
  · exact had.ne (Subtype.ext heq.symm)
  · exact hdc.ne (Subtype.ext (heq.trans hc_eq.symm))

private lemma flatSub_eq_sysClosure_of_covBy {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    {a b : FlatSub ℱ} (hcov : a ⋖ b) {x : E} (hx : x ∈ b.1) (hxa : x ∉ a.1) :
    b.1 = sysClosure ℱ (a.1 ⊔ Submodule.span F {x}) := by
  let c : FlatSub ℱ := ⟨sysClosure ℱ (a.1 ⊔ Submodule.span F {x}), sysClosure_mem hℱ _⟩
  have hxc : x ∈ c.1 :=
    (le_sysClosure ℱ _) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  have hac_lt : a < c :=
    lt_of_le_of_ne ((le_sup_left : a.1 ≤ _).trans (le_sysClosure ℱ _)) fun heq ↦ hxa (heq ▸ hxc)
  have hcb_le : c ≤ b :=
    sysClosure_le_of_mem b.2 (sup_le hcov.le ((Submodule.span_singleton_le_iff_mem x b.1).mpr hx))
  have hcb_eq : c = b := (le_iff_eq_or_lt.mp hcb_le).resolve_right (hcov.2 hac_lt)
  exact congrArg Subtype.val hcb_eq.symm

private lemma flatSub_covBy_sup_of_inf_covBy {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    {a b : FlatSub ℱ} (hcov : flatSubInf hℱ a b ⋖ a) :
    b ⋖ flatSubSup hℱ a b := by
  obtain ⟨x, hxa, hxab⟩ : ∃ x ∈ a.1, x ∉ (flatSubInf hℱ a b).1 := by
    by_contra! hsub
    exact hcov.lt.not_ge (fun z hz ↦ hsub z hz)
  have hxb : x ∉ b.1 := fun hmem ↦ hxab ⟨hxa, hmem⟩
  have ha_eq : a.1 = sysClosure ℱ ((a.1 ⊓ b.1) ⊔ Submodule.span F {x}) :=
    flatSub_eq_sysClosure_of_covBy hℱ hcov hxa hxab
  let c : FlatSub ℱ := ⟨sysClosure ℱ (b.1 ⊔ Submodule.span F {x}), sysClosure_mem hℱ _⟩
  have hbc : b ⋖ c := flatSub_covBy_sysClosure hℱ b hxb
  have hsup_eq : flatSubSup hℱ a b = c := by
    apply Subtype.ext
    refine le_antisymm ?_ ?_
    · change sysClosure ℱ (a.1 ⊔ b.1) ≤ c.1
      refine sysClosure_le_of_mem c.2
        (sup_le ?_ ((le_sup_left : b.1 ≤ _).trans (le_sysClosure ℱ _)))
      rw [ha_eq]
      exact sysClosure_le_of_mem c.2
        ((sup_le_sup_right inf_le_right _).trans (le_sysClosure ℱ _))
    · change c.1 ≤ sysClosure ℱ (a.1 ⊔ b.1)
      refine sysClosure_le_of_mem (sysClosure_mem hℱ _) (sup_le ?_ ?_)
      · exact (le_sup_right : b.1 ≤ a.1 ⊔ b.1).trans (le_sysClosure ℱ _)
      · exact ((Submodule.span_singleton_le_iff_mem x a.1).mpr hxa).trans
          ((le_sup_left : a.1 ≤ a.1 ⊔ b.1).trans (le_sysClosure ℱ _))
  rwa [hsup_eq]

private lemma flatSub_covBy_sup_of_inf_covBy_right {ℱ : Set (Submodule F E)}
    (hℱ : IsFlatSystem F E ℱ) {a b : FlatSub ℱ} (hcov : flatSubInf hℱ a b ⋖ b) :
    a ⋖ flatSubSup hℱ a b := by
  have hinf_comm : flatSubInf hℱ b a = flatSubInf hℱ a b :=
    Subtype.ext (inf_comm (a := b.1) (b := a.1))
  have hsup_comm : flatSubSup hℱ b a = flatSubSup hℱ a b := Subtype.ext (by
    change sysClosure ℱ (b.1 ⊔ a.1) = sysClosure ℱ (a.1 ⊔ b.1)
    rw [sup_comm])
  rw [← hsup_comm]
  exact flatSub_covBy_sup_of_inf_covBy hℱ (hinf_comm.symm ▸ hcov)

private lemma flatSub_exists_covBy_series {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    {a b : FlatSub ℱ} (hab : a ≤ b) :
    ∃ s : RelSeries {(x, y) : FlatSub ℱ × FlatSub ℱ | x ⋖ y}, s.head = a ∧ s.last = b := by
  suffices ∀ d : ℕ, ∀ x y : FlatSub ℱ, x ≤ y →
      Module.finrank F y.1 - Module.finrank F x.1 = d →
      ∃ s : RelSeries {(u, v) : FlatSub ℱ × FlatSub ℱ | u ⋖ v}, s.head = x ∧ s.last = y from
    this (Module.finrank F b.1 - Module.finrank F a.1) a b hab rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x y hxy hd
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact ⟨RelSeries.singleton _ x, rfl, rfl⟩
    · obtain ⟨v, hvy, hvx⟩ : ∃ v ∈ y.1, v ∉ x.1 := by
        by_contra! hsub
        exact hlt.not_ge (fun z hz ↦ hsub z hz)
      let x' : FlatSub ℱ := ⟨sysClosure ℱ (x.1 ⊔ Submodule.span F {v}), sysClosure_mem hℱ _⟩
      have hcov : x ⋖ x' := flatSub_covBy_sysClosure hℱ x hvx
      have hx'y : x' ≤ y :=
        sysClosure_le_of_mem y.2 (sup_le hxy ((Submodule.span_singleton_le_iff_mem v y.1).mpr hvy))
      have hdim_lt : Module.finrank F x.1 < Module.finrank F x'.1 :=
        Submodule.finrank_lt_finrank_of_lt hcov.lt
      have hdim_le : Module.finrank F x'.1 ≤ Module.finrank F y.1 :=
        Submodule.finrank_mono hx'y
      have hd' : Module.finrank F y.1 - Module.finrank F x'.1 < d := by omega
      obtain ⟨s, hs_head, hs_last⟩ := ih _ hd' x' y hx'y rfl
      exact ⟨s.cons x (hs_head ▸ hcov), rfl, by simpa using hs_last⟩

private lemma flatSub_diamond_upper {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    {x a b : FlatSub ℱ} (hxa : x ⋖ a) (hxb : x ⋖ b) (hab : a ≠ b) :
    a ⋖ flatSubSup hℱ a b ∧ b ⋖ flatSubSup hℱ a b := by
  have hinf_eq : flatSubInf hℱ a b = x := by
    apply Subtype.ext
    change a.1 ⊓ b.1 = x.1
    refine le_antisymm ?_ (le_inf hxa.le hxb.le)
    by_cases h_eq : a.1 ⊓ b.1 = a.1
    · exfalso
      have hab_le : a.1 ≤ b.1 := h_eq ▸ (inf_le_right : a.1 ⊓ b.1 ≤ b.1)
      exact hxb.2 hxa.lt (lt_of_le_of_ne hab_le hab)
    · have hlt_a : flatSubInf hℱ a b < a :=
        lt_of_le_of_ne (inf_le_left (a := a.1) (b := b.1)) fun h ↦ h_eq (congrArg Subtype.val h)
      by_contra hnot
      have hlt_x : x < flatSubInf hℱ a b :=
        lt_of_le_of_ne (show x.1 ≤ a.1 ⊓ b.1 from le_inf hxa.le hxb.le)
          fun h ↦ hnot (congrArg Subtype.val h).ge
      exact hxa.2 hlt_x hlt_a
  exact ⟨flatSub_covBy_sup_of_inf_covBy_right hℱ (hinf_eq.symm ▸ hxb),
    flatSub_covBy_sup_of_inf_covBy hℱ (hinf_eq.symm ▸ hxa)⟩

private lemma flatSub_isCatenary {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ) :
    TauCeti.Order.IsCatenary (FlatSub ℱ) where
  exists_length_le a b := by
    refine ⟨Module.finrank F E, fun s _ _ ↦ ?_⟩
    have hlen : ∀ t : LTSeries (FlatSub ℱ),
        Module.finrank F t.head.1 + t.length ≤ Module.finrank F t.last.1 := by
      intro t
      induction t using RelSeries.inductionOn with
      | singleton x =>
        rw [RelSeries.head_singleton, RelSeries.last_singleton, RelSeries.singleton_length,
          add_zero]
      | cons p x hx ih =>
        have hlt : Module.finrank F x.1 < Module.finrank F p.head.1 :=
          Submodule.finrank_lt_finrank_of_lt hx
        rw [RelSeries.last_cons, RelSeries.cons_length]
        change Module.finrank F x.1 + (p.length + 1) ≤ Module.finrank F p.last.1
        change Module.finrank F p.head.1 + p.length ≤ Module.finrank F p.last.1 at ih
        omega
    have hs := hlen s
    have hle_top : Module.finrank F s.last.1 ≤ Module.finrank F E := Submodule.finrank_le _
    omega
  length_eq_of_covBy {s t} hhead hlast := by
    suffices ∀ n : ℕ, ∀ s t : RelSeries {(x, y) : FlatSub ℱ × FlatSub ℱ | x ⋖ y},
        s.length = n → s.head = t.head → s.last = t.last → s.length = t.length from
      this s.length s t rfl hhead hlast
    intro n
    induction n with
    | zero =>
      intro s t hs0 hhead hlast
      by_contra hne
      have ht_ne : t.length ≠ 0 := by omega
      have ht_lt : t.head < t.last := flatSub_head_lt_of_length_ne_zero t ht_ne
      have hs_eq : s.head = s.last := congrArg s (Fin.ext (by simp [hs0]))
      rw [← hhead, ← hlast, hs_eq] at ht_lt
      exact lt_irrefl _ ht_lt
    | succ n ih =>
      intro s t hsn hhead hlast
      have hs_ne : s.length ≠ 0 := by omega
      have ht_ne : t.length ≠ 0 := by
        intro ht0
        have ht_eq : t.head = t.last := congrArg t (Fin.ext (by simp [ht0]))
        have hs_lt : s.head < s.last := flatSub_head_lt_of_length_ne_zero s hs_ne
        rw [hhead, hlast, ht_eq] at hs_lt
        exact lt_irrefl _ hs_lt
      let s' := s.tail hs_ne
      let t' := t.tail ht_ne
      have hs'_len : s'.length = n := by simp [s', hsn]
      have h01_s : s.head ⋖ s'.head := flatSub_step_zero_covBy s hs_ne
      have h01_t : s.head ⋖ t'.head := hhead ▸ flatSub_step_zero_covBy t ht_ne
      by_cases h1 : s'.head = t'.head
      · have heq := ih s' t' hs'_len h1 (by simp [s', t', hlast])
        simp only [s', t', RelSeries.tail_length] at heq
        omega
      · obtain ⟨hsup_s, hsup_t⟩ := flatSub_diamond_upper hℱ h01_s h01_t h1
        have hsup_le : flatSubSup hℱ s'.head t'.head ≤ s.last :=
          sysClosure_le_of_mem s.last.2 (sup_le
            (show s'.head.1 ≤ s.last.1 from
              (flatSub_head_le_last s').trans_eq (RelSeries.last_tail s hs_ne))
            (show t'.head.1 ≤ s.last.1 from
              (flatSub_head_le_last t').trans_eq ((RelSeries.last_tail t ht_ne).trans hlast.symm)))
        obtain ⟨u, hu_head, hu_last⟩ := flatSub_exists_covBy_series hℱ hsup_le
        let us := u.cons s'.head (hu_head ▸ hsup_s)
        let ut := u.cons t'.head (hu_head ▸ hsup_t)
        have h_us : s'.length = us.length :=
          ih s' us hs'_len rfl (by simp [us, hu_last, s'])
        have hus_len : us.length = n := h_us.symm.trans hs'_len
        have hut_len : ut.length = n := by
          dsimp [ut]; rw [RelSeries.cons_length]
          dsimp [us] at hus_len; rw [RelSeries.cons_length] at hus_len; exact hus_len
        have h_ut : ut.length = t'.length :=
          ih ut t' hut_len rfl (by simp [ut, hu_last, t', hlast])
        simp only [s', t', us, ut, RelSeries.tail_length, RelSeries.cons_length] at h_us h_ut
        omega

private noncomputable def flatSubHeight {ℱ : Set (Submodule F E)}
    (a : { U : Submodule F E // U ∈ ℱ }) : ℕ :=
  (Order.height a).toNat

private lemma flatSubHeight_eq_length {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (a : FlatSub ℱ) (s : RelSeries {(x, y) : FlatSub ℱ × FlatSub ℱ | x ⋖ y})
    (hhead : s.head = flatSubBot hℱ) (hlast : s.last = a) :
    flatSubHeight a = s.length := by
  let _ := flatSub_isCatenary hℱ
  have h1 : (s.length : ℕ∞) ≤ Order.height a := by
    rw [← hlast]
    exact Order.length_le_height_last (p := s.map ⟨id, fun h ↦ h.lt⟩)
  have h2 : Order.height a ≤ s.length := by
    refine Order.height_le_iff.mpr fun t ht ↦ ?_
    have hhead_le : s.head ≤ t.head := hhead ▸ sysClosure_le_of_mem t.head.2 bot_le
    rw [← hlast] at ht
    exact Nat.cast_le.mpr (TauCeti.Order.IsCatenary.length_le_of_covBy s t hhead_le ht)
  have heq : Order.height a = s.length := le_antisymm h2 h1
  simp [flatSubHeight, heq]

private lemma flatSubBot_le {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ) (a : FlatSub ℱ) :
    flatSubBot hℱ ≤ a :=
  sysClosure_le_of_mem a.2 bot_le

private lemma flatSubHeight_bot {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ) :
    flatSubHeight (flatSubBot hℱ) = 0 :=
  flatSubHeight_eq_length hℱ (flatSubBot hℱ) (RelSeries.singleton _ (flatSubBot hℱ)) rfl rfl

private lemma flatSub_exists_append_covBy_series {ℱ : Set (Submodule F E)}
    (hℱ : IsFlatSystem F E ℱ) {a b : FlatSub ℱ}
    (s : RelSeries {(x, y) : FlatSub ℱ × FlatSub ℱ | x ⋖ y})
    (hs1 : s.head = flatSubBot hℱ) (hs2 : s.last = a)
    (t : RelSeries {(x, y) : FlatSub ℱ × FlatSub ℱ | x ⋖ y})
    (ht1 : t.head = a) (ht2 : t.last = b) (ht_ne : t.length ≠ 0) :
    ∃ st : RelSeries {(x, y) : FlatSub ℱ × FlatSub ℱ | x ⋖ y},
      st.head = flatSubBot hℱ ∧ st.last = b ∧ st.length = s.length + t.length := by
  have hcov : a ⋖ (t.tail ht_ne).head := ht1 ▸ flatSub_step_zero_covBy t ht_ne
  let st := s.append (t.tail ht_ne) (hs2.symm ▸ hcov)
  refine ⟨st, ?_, ?_, ?_⟩
  · dsimp [st]
    rw [RelSeries.head_append, hs1]
  · dsimp [st]
    rw [RelSeries.last_append, RelSeries.last_tail, ht2]
  · dsimp [st]
    rw [RelSeries.append_length, RelSeries.tail_length]
    omega

private lemma flatSubHeight_mono {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    {a b : FlatSub ℱ} (hab : a.1 ≤ b.1) : flatSubHeight a ≤ flatSubHeight b := by
  obtain ⟨s, hs1, hs2⟩ := flatSub_exists_covBy_series hℱ (flatSubBot_le hℱ a)
  obtain ⟨t, ht1, ht2⟩ := flatSub_exists_covBy_series hℱ (hab : a ≤ b)
  rcases eq_or_ne t.length 0 with ht0 | ht_ne
  · have heq : t.head = t.last := congrArg t (Fin.ext (by simp [ht0]))
    rw [ht1, ht2] at heq
    rw [heq]
  · obtain ⟨st, hst1, hst2, hst_len⟩ :=
      flatSub_exists_append_covBy_series hℱ s hs1 hs2 t ht1 ht2 ht_ne
    rw [flatSubHeight_eq_length hℱ a s hs1 hs2, flatSubHeight_eq_length hℱ b st hst1 hst2, hst_len]
    omega

private lemma flatSubHeight_strictMono {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    {a b : FlatSub ℱ} (hab : a.1 < b.1) : flatSubHeight a < flatSubHeight b := by
  obtain ⟨s, hs1, hs2⟩ := flatSub_exists_covBy_series hℱ (flatSubBot_le hℱ a)
  obtain ⟨t, ht1, ht2⟩ := flatSub_exists_covBy_series hℱ (hab.le : a ≤ b)
  have ht_ne : t.length ≠ 0 := by
    intro h0
    have heq : t.head = t.last := congrArg t (Fin.ext (by simp [h0]))
    rw [ht1, ht2] at heq
    exact hab.ne (congrArg Subtype.val heq)
  obtain ⟨st, hst1, hst2, hst_len⟩ :=
    flatSub_exists_append_covBy_series hℱ s hs1 hs2 t ht1 ht2 ht_ne
  rw [flatSubHeight_eq_length hℱ a s hs1 hs2, flatSubHeight_eq_length hℱ b st hst1 hst2, hst_len]
  omega

private lemma flatSubHeight_covBy {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    {a b : FlatSub ℱ} (hcov : a ⋖ b) :
    flatSubHeight b = flatSubHeight a + 1 := by
  obtain ⟨s, hs1, hs2⟩ := flatSub_exists_covBy_series hℱ (flatSubBot_le hℱ a)
  let s' := s.snoc b (hs2.symm ▸ hcov)
  rw [flatSubHeight_eq_length hℱ a s hs1 hs2,
    flatSubHeight_eq_length hℱ b s' (by simpa [s'] using hs1) (by simp [s'])]
  simp [s']

private lemma flatSubHeight_submod {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (a b : FlatSub ℱ) :
    flatSubHeight (flatSubSup hℱ a b) + flatSubHeight (flatSubInf hℱ a b) ≤
      flatSubHeight a + flatSubHeight b := by
  suffices ∀ m : ℕ, ∀ x y : FlatSub ℱ,
      flatSubHeight y - flatSubHeight (flatSubInf hℱ x y) = m →
      flatSubHeight (flatSubSup hℱ x y) + flatSubHeight (flatSubInf hℱ x y) ≤
        flatSubHeight x + flatSubHeight y from
    this (flatSubHeight b - flatSubHeight (flatSubInf hℱ a b)) a b rfl
  intro m
  induction m with
  | zero =>
    intro x y hm
    have hinf_le : flatSubInf hℱ x y ≤ y := inf_le_right (a := x.1) (b := y.1)
    have hle : flatSubHeight (flatSubInf hℱ x y) ≤ flatSubHeight y :=
      flatSubHeight_mono hℱ hinf_le
    have heq_h : flatSubHeight (flatSubInf hℱ x y) = flatSubHeight y := by omega
    have heq : flatSubInf hℱ x y = y := by
      rcases le_iff_eq_or_lt.mp hinf_le with h | hlt
      · exact h
      · exact ((flatSubHeight_strictMono hℱ hlt).ne heq_h).elim
    have hyx : y.1 ≤ x.1 := inf_eq_right.mp (congrArg Subtype.val heq)
    have hsup : flatSubSup hℱ x y = x :=
      Subtype.ext ((sysClosure_le_of_mem x.2 (sup_le le_rfl hyx)).antisymm
        ((le_sup_left : x.1 ≤ x.1 ⊔ y.1).trans (le_sysClosure ℱ _)))
    rw [hsup, heq]
  | succ k ih =>
    intro x y hm
    have hinf_le : flatSubInf hℱ x y ≤ y := inf_le_right (a := x.1) (b := y.1)
    have hlt_h : flatSubHeight (flatSubInf hℱ x y) < flatSubHeight y := by
      have hle : flatSubHeight (flatSubInf hℱ x y) ≤ flatSubHeight y :=
        flatSubHeight_mono hℱ hinf_le
      omega
    have hlt : flatSubInf hℱ x y < y :=
      lt_of_le_of_ne hinf_le fun heq ↦ hlt_h.ne (congrArg flatSubHeight heq)
    cases k with
    | zero =>
      have hcov : flatSubInf hℱ x y ⋖ y := by
        refine ⟨hlt, fun z h1 h2 ↦ ?_⟩
        have hz1 := flatSubHeight_strictMono hℱ h1
        have hz2 := flatSubHeight_strictMono hℱ h2
        omega
      have hsup_cov : x ⋖ flatSubSup hℱ x y := flatSub_covBy_sup_of_inf_covBy_right hℱ hcov
      rw [flatSubHeight_covBy hℱ hsup_cov]
      omega
    | succ k' =>
      obtain ⟨s, hs1, hs2⟩ := flatSub_exists_covBy_series hℱ hinf_le
      have hs_pos : s.length ≠ 0 := by
        intro hs0
        have heq : s.head = s.last := congrArg s (Fin.ext (by simp [hs0]))
        rw [hs1, hs2] at heq
        exact hlt.ne heq
      let c : FlatSub ℱ := s.eraseLast.last
      have hcb_cov : c ⋖ y := hs2 ▸ s.eraseLast_last_rel_last hs_pos
      have hac_le : flatSubInf hℱ x y ≤ c := by
        rw [← hs1, ← s.head_eraseLast]; exact flatSub_head_le_last s.eraseLast
      have hinf_xc : flatSubInf hℱ x c = flatSubInf hℱ x y :=
        Subtype.ext (le_antisymm (inf_le_inf_left x.1 hcb_cov.le) (le_inf inf_le_left hac_le))
      have hcy : flatSubHeight y = flatSubHeight c + 1 := flatSubHeight_covBy hℱ hcb_cov
      have hm' : flatSubHeight c - flatSubHeight (flatSubInf hℱ x c) = k' + 1 := by
        rw [hinf_xc]; omega
      have h_ih := ih x c hm'
      rw [hinf_xc] at h_ih
      have hxc_le : c ≤ flatSubInf hℱ (flatSubSup hℱ x c) y :=
        le_inf ((le_sup_right : c.1 ≤ x.1 ⊔ c.1).trans (le_sysClosure ℱ _)) hcb_cov.le
      rcases le_iff_eq_or_lt.mp
          (inf_le_right : (flatSubInf hℱ (flatSubSup hℱ x c) y).1 ≤ y.1) with htop | hlt_y
      · have hy_le : y.1 ≤ (flatSubSup hℱ x c).1 := inf_eq_right.mp htop
        have hsup_eq : flatSubSup hℱ x y = flatSubSup hℱ x c := Subtype.ext (le_antisymm
          (sysClosure_le_of_mem (flatSubSup hℱ x c).2
            (sup_le ((le_sup_left : x.1 ≤ x.1 ⊔ c.1).trans (le_sysClosure ℱ _)) hy_le))
          (sysClosure_mono ℱ (sup_le_sup_left hcb_cov.le x.1)))
        rw [hsup_eq]; omega
      · have hxc_eq : flatSubInf hℱ (flatSubSup hℱ x c) y = c :=
          ((le_iff_eq_or_lt.mp hxc_le).resolve_right (hcb_cov.2 · hlt_y)).symm
        have hcov_xc : flatSubInf hℱ (flatSubSup hℱ x c) y ⋖ y := by rw [hxc_eq]; exact hcb_cov
        have hsup_cov : flatSubSup hℱ x c ⋖ flatSubSup hℱ (flatSubSup hℱ x c) y :=
          flatSub_covBy_sup_of_inf_covBy_right hℱ hcov_xc
        have hsup_eq : flatSubSup hℱ (flatSubSup hℱ x c) y = flatSubSup hℱ x y := Subtype.ext
          (le_antisymm
            (sysClosure_le_of_mem (flatSubSup hℱ x y).2
              (sup_le (sysClosure_mono ℱ (sup_le_sup_left hcb_cov.le x.1))
                ((le_sup_right : y.1 ≤ x.1 ⊔ y.1).trans (le_sysClosure ℱ _))))
            (sysClosure_le_of_mem (flatSubSup hℱ (flatSubSup hℱ x c) y).2
              (sup_le (((le_sup_left : x.1 ≤ x.1 ⊔ c.1).trans (le_sysClosure ℱ _)).trans
                ((le_sup_left : (flatSubSup hℱ x c).1 ≤ _).trans (le_sysClosure ℱ _)))
                ((le_sup_right : y.1 ≤ _).trans (le_sysClosure ℱ _)))))
        rw [hsup_eq] at hsup_cov
        rw [flatSubHeight_covBy hℱ hsup_cov]; omega

private lemma flatSubHeight_sysClosure_le_finrank {ℱ : Set (Submodule F E)}
    (hℱ : IsFlatSystem F E ℱ) (U : Submodule F E) :
    flatSubHeight ⟨sysClosure ℱ U, sysClosure_mem hℱ U⟩ ≤ Module.finrank F U := by
  suffices ∀ d : ℕ, ∀ W : Submodule F E, Module.finrank F W = d →
      flatSubHeight ⟨sysClosure ℱ W, sysClosure_mem hℱ W⟩ ≤ d from
    this (Module.finrank F U) U rfl
  intro d
  induction d with
  | zero =>
    intro W hW
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    subst hbot; exact (flatSubHeight_bot hℱ).le
  | succ n ih =>
    intro W hW
    have hNontriv : Nontrivial W :=
      Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank F W)
    obtain ⟨⟨x, hxW⟩, hx0⟩ := exists_ne (0 : W)
    have hxne : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    let L : Submodule F E := Submodule.span F {x}
    have hL_le : L ≤ W := (Submodule.span_singleton_le_iff_mem x W).mpr hxW
    obtain ⟨V', hCompl⟩ := Submodule.exists_isCompl (L.comap W.subtype)
    let V : Submodule F E := V'.map W.subtype
    have hmapL : (L.comap W.subtype).map W.subtype = L :=
      Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hL_le)
    have hsup : L ⊔ V = W := by
      rw [← hmapL, ← Submodule.map_sup, hCompl.sup_eq_top, Submodule.map_subtype_top]
    have hinf : L ⊓ V = ⊥ := by
      rw [← hmapL, ← Submodule.map_inf _ (Submodule.injective_subtype W),
        hCompl.inf_eq_bot, Submodule.map_bot]
    have hdimV : Module.finrank F V = n := by
      have hd := Submodule.finrank_sup_add_finrank_inf_eq L V
      rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hxne, hW] at hd; omega
    have hih := ih V hdimV
    have hcl_eq : sysClosure ℱ W = sysClosure ℱ (sysClosure ℱ V ⊔ L) := by
      rw [← hsup, sup_comm L V]
      exact le_antisymm
        (sysClosure_le_of_mem (sysClosure_mem hℱ _)
          ((sup_le_sup_right (le_sysClosure ℱ V) L).trans (le_sysClosure ℱ _)))
        (sysClosure_le_of_mem (sysClosure_mem hℱ _)
          (sup_le (sysClosure_mono ℱ le_sup_left)
            ((le_sup_right : L ≤ V ⊔ L).trans (le_sysClosure ℱ _))))
    let a : FlatSub ℱ := ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩
    change flatSubHeight a ≤ n at hih
    by_cases hxV : x ∈ sysClosure ℱ V
    · have hVL : sysClosure ℱ V ⊔ L = sysClosure ℱ V :=
        sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem x _).mpr hxV)
      have hW_eq : (⟨sysClosure ℱ W, sysClosure_mem hℱ W⟩ : FlatSub ℱ) = a := Subtype.ext
        (by change sysClosure ℱ W = sysClosure ℱ V; rw [hcl_eq, hVL, sysClosure_sysClosure hℱ])
      rw [hW_eq]; exact hih.trans (Nat.le_succ n)
    · have hcov := flatSub_covBy_sysClosure hℱ a hxV
      have hW_eq : (⟨sysClosure ℱ W, sysClosure_mem hℱ W⟩ : FlatSub ℱ) =
          ⟨sysClosure ℱ (a.1 ⊔ L), sysClosure_mem hℱ _⟩ := Subtype.ext hcl_eq
      rw [hW_eq, flatSubHeight_covBy hℱ hcov]; omega

private lemma flatSubHeight_submod_raw {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (U V : Submodule F E) :
    flatSubHeight ⟨sysClosure ℱ (U ⊔ V), sysClosure_mem hℱ (U ⊔ V)⟩ +
      flatSubHeight ⟨sysClosure ℱ (U ⊓ V), sysClosure_mem hℱ (U ⊓ V)⟩ ≤
      flatSubHeight ⟨sysClosure ℱ U, sysClosure_mem hℱ U⟩ +
        flatSubHeight ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩ := by
  let a : FlatSub ℱ := ⟨sysClosure ℱ U, sysClosure_mem hℱ U⟩
  let b : FlatSub ℱ := ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩
  have h1 := flatSubHeight_mono hℱ (a := ⟨sysClosure ℱ (U ⊔ V), sysClosure_mem hℱ _⟩)
    (b := flatSubSup hℱ a b) (sysClosure_le_of_mem (flatSubSup hℱ a b).2
      (sup_le ((le_sysClosure ℱ U).trans ((le_sup_left : a.1 ≤ a.1 ⊔ b.1).trans
        (le_sysClosure ℱ _)))
        ((le_sysClosure ℱ V).trans ((le_sup_right : b.1 ≤ a.1 ⊔ b.1).trans
          (le_sysClosure ℱ _)))))
  have h2 := flatSubHeight_mono hℱ (a := ⟨sysClosure ℱ (U ⊓ V), sysClosure_mem hℱ _⟩)
    (b := flatSubInf hℱ a b) (sysClosure_le_of_mem (flatSubInf hℱ a b).2
      (le_inf (inf_le_left.trans (le_sysClosure ℱ U)) (inf_le_right.trans (le_sysClosure ℱ V))))
  have h3 := flatSubHeight_submod hℱ a b
  change flatSubHeight _ + flatSubHeight _ ≤ flatSubHeight a + flatSubHeight b; omega

end FiniteDimRec
end Reconstruction
end FlatSystem

section ReconstructionPublic
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Height reconstruction of a `q`-matroid from a flat system `ℱ`: assigns to each subspace `V ≤ E`
the lattice height of its `ℱ`-closure `⋂ { U ∈ ℱ | V ≤ U }` in `{ U : Submodule F E // U ∈ ℱ }`. -/
noncomputable def ofFlatSystem {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ) :
    QPolymatroid F E where
  rk V := (flatSubHeight ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩ : ℚ)
  rk_nonneg _ := Nat.cast_nonneg _
  rk_le_finrank' V _ := Nat.cast_le.mpr (flatSubHeight_sysClosure_le_finrank hℱ V)
  rk_mono' _ _ hUV := Nat.cast_le.mpr (flatSubHeight_mono hℱ (sysClosure_mono ℱ hUV))
  rk_submod' U V := by exact_mod_cast flatSubHeight_submod_raw hℱ U V

private lemma ofFlatSystem_rk_eq {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (V : Submodule F E) :
    (ofFlatSystem hℱ).rk V = (flatSubHeight ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩ : ℚ) := rfl

/-- The `q`-polymatroid reconstructed from a flat system is a `q`-matroid. -/
theorem ofFlatSystem_isQMatroid {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ) :
    (ofFlatSystem hℱ).IsQMatroid :=
  fun V ↦ ⟨flatSubHeight ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩, ofFlatSystem_rk_eq hℱ V⟩

/-- The flats of `ofFlatSystem hℱ` are precisely the members of `ℱ`. -/
theorem isFlat_ofFlatSystem_iff {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (G : Submodule F E) : (ofFlatSystem hℱ).IsFlat G ↔ G ∈ ℱ := by
  rw [isFlat_iff_forall_lt]
  refine ⟨fun hG ↦ ?_, fun hG W hGW ↦ ?_⟩
  · rcases le_iff_eq_or_lt.mp (le_sysClosure ℱ G) with heq | hlt
    · rw [heq]; exact sysClosure_mem hℱ G
    · exfalso
      have hrk : (ofFlatSystem hℱ).rk G = (ofFlatSystem hℱ).rk (sysClosure ℱ G) := by
        rw [ofFlatSystem_rk_eq, ofFlatSystem_rk_eq]
        congr 2; exact Subtype.ext (sysClosure_sysClosure hℱ G).symm
      exact (hG (sysClosure ℱ G) hlt).ne hrk
  · have hlt : (⟨G, hG⟩ : FlatSub ℱ).1 < (⟨sysClosure ℱ W, sysClosure_mem hℱ W⟩ : FlatSub ℱ).1 :=
      hGW.trans_le (le_sysClosure ℱ W)
    have hG_eq : (⟨sysClosure ℱ G, sysClosure_mem hℱ G⟩ : FlatSub ℱ) = ⟨G, hG⟩ :=
      Subtype.ext (sysClosure_eq_self hG)
    rw [ofFlatSystem_rk_eq, ofFlatSystem_rk_eq, hG_eq]
    exact Nat.cast_lt.mpr (flatSubHeight_strictMono hℱ hlt)

/-- Uniqueness of height reconstruction: any `q`-matroid `M` whose flats coincide with `ℱ` equals
`ofFlatSystem hℱ`. -/
theorem eq_ofFlatSystem_of_isQMatroid {M : QPolymatroid F E} (hM : M.IsQMatroid)
    {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (hflat : ∀ G : Submodule F E, M.IsFlat G ↔ G ∈ ℱ) : M = ofFlatSystem hℱ := by
  have hcl : ∀ U : Submodule F E, M.closure U = sysClosure ℱ U := fun U ↦ by
    rw [closure_eq_biInf_isFlat]; simp only [sysClosure, hflat]
  have hrk_flat : ∀ a : FlatSub ℱ, M.natRk a.1 = flatSubHeight a := fun a ↦ by
    obtain ⟨s, hs1, hs2⟩ := flatSub_exists_covBy_series hℱ (flatSubBot_le hℱ a)
    rw [flatSubHeight_eq_length hℱ a s hs1 hs2]
    let f : FlatSub ℱ → Flat M := fun b ↦ ⟨b.1, (hflat b.1).mpr b.2⟩
    let sM : RelSeries {(x, y) : Flat M × Flat M | x ⋖ y} :=
      s.map { toFun := f, map_rel' := fun huv ↦
        ⟨huv.lt, fun H huH hHv ↦ huv.2 (c := ⟨H.1, (hflat H.1).mp H.isFlat⟩) huH hHv⟩ }
    have hlen := hM.natRk_last_of_covBy sM
    have hhead : sM.head = (⊥ : Flat M) := Flat.ext fun x ↦ by
      change x ∈ (s.head).1 ↔ x ∈ M.closure ⊥; rw [hs1, hcl ⊥]; rfl
    have hlast : sM.last = f a := Flat.ext fun x ↦ by
      change x ∈ (s.last).1 ↔ x ∈ a.1; rw [hs2]
    have hbot_rk : M.natRk (⊥ : Flat M) = 0 := by
      rw [← Nat.cast_inj (R := ℚ), hM.natCast_natRk, Nat.cast_zero, Flat.coe_bot, rk_closure,
        rk_bot]
    rw [hhead, hlast, hbot_rk, zero_add] at hlen; exact hlen
  ext U
  rw [← rk_closure M U, hcl U, ← hM.natCast_natRk, ofFlatSystem_rk_eq]
  exact congrArg (Nat.cast (R := ℚ)) (hrk_flat ⟨sysClosure ℱ U, sysClosure_mem hℱ U⟩)

/-- The closure operator of `ofFlatSystem hℱ` coincides with the intersection of all members of
`ℱ` containing `V`. -/
theorem ofFlatSystem_closure_eq {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (V : Submodule F E) :
    (ofFlatSystem hℱ).closure V = ⨅ G ∈ { U : Submodule F E | U ∈ ℱ ∧ V ≤ U }, G := by
  rw [closure_eq_biInf_isFlat]; simp only [isFlat_ofFlatSystem_iff hℱ]; rfl

/-- The rank of `V` in `ofFlatSystem hℱ` equals the lattice height of its closure in
`{ U : Submodule F E // U ∈ ℱ }`. -/
theorem ofFlatSystem_rk_eq_height {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (V : Submodule F E) :
    (ofFlatSystem hℱ).rk V =
      ((Order.height (⟨(ofFlatSystem hℱ).closure V,
        (isFlat_ofFlatSystem_iff hℱ _).mp ((ofFlatSystem hℱ).isFlat_closure V)⟩ :
        { U : Submodule F E // U ∈ ℱ })).toNat : ℚ) := by
  have hcl : (⟨(ofFlatSystem hℱ).closure V,
      (isFlat_ofFlatSystem_iff hℱ _).mp ((ofFlatSystem hℱ).isFlat_closure V)⟩ : FlatSub ℱ) =
      ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩ :=
    Subtype.ext (ofFlatSystem_closure_eq hℱ V)
  rw [ofFlatSystem_rk_eq, ← hcl]; rfl

/-- For every covering chain `s` in `{ U : Submodule F E // U ∈ ℱ }` from
`(ofFlatSystem hℱ).closure ⊥` to `(ofFlatSystem hℱ).closure V`, its length equals
`(ofFlatSystem hℱ).rk V`. -/
theorem ofFlatSystem_rk_eq_length_of_covBy {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (V : Submodule F E)
    (s : RelSeries {(x, y) : { U : Submodule F E // U ∈ ℱ } × { U : Submodule F E // U ∈ ℱ } |
      x ⋖ y})
    (hhead : s.head.1 = (ofFlatSystem hℱ).closure ⊥)
    (hlast : s.last.1 = (ofFlatSystem hℱ).closure V) :
    (ofFlatSystem hℱ).rk V = (s.length : ℚ) := by
  rw [ofFlatSystem_rk_eq]
  have h1 : s.head = flatSubBot hℱ :=
    Subtype.ext (hhead.trans (ofFlatSystem_closure_eq hℱ ⊥))
  have h2 : s.last = ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩ :=
    Subtype.ext (hlast.trans (ofFlatSystem_closure_eq hℱ V))
  exact_mod_cast flatSubHeight_eq_length hℱ ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩ s h1 h2

/-- There exists a covering chain in `{ U : Submodule F E // U ∈ ℱ }` from
`(ofFlatSystem hℱ).closure ⊥` to `(ofFlatSystem hℱ).closure V` whose length equals
`(ofFlatSystem hℱ).rk V`. -/
theorem ofFlatSystem_exists_covBy_series {ℱ : Set (Submodule F E)} (hℱ : IsFlatSystem F E ℱ)
    (V : Submodule F E) :
    ∃ s : RelSeries {(x, y) : { U : Submodule F E // U ∈ ℱ } × { U : Submodule F E // U ∈ ℱ } |
      x ⋖ y},
      s.head.1 = (ofFlatSystem hℱ).closure ⊥ ∧
      s.last.1 = (ofFlatSystem hℱ).closure V ∧
      (ofFlatSystem hℱ).rk V = (s.length : ℚ) := by
  obtain ⟨s, hs1, hs2⟩ :=
    flatSub_exists_covBy_series hℱ (flatSubBot_le hℱ ⟨sysClosure ℱ V, sysClosure_mem hℱ V⟩)
  have hhead : s.head.1 = (ofFlatSystem hℱ).closure ⊥ :=
    (congrArg Subtype.val hs1).trans (ofFlatSystem_closure_eq hℱ ⊥).symm
  have hlast : s.last.1 = (ofFlatSystem hℱ).closure V :=
    (congrArg Subtype.val hs2).trans (ofFlatSystem_closure_eq hℱ V).symm
  exact ⟨s, hhead, hlast, ofFlatSystem_rk_eq_length_of_covBy hℱ V s hhead hlast⟩

end ReconstructionPublic

/-! #### Counterexample to MacLane--Steinitz Exchange for `q`-Polymatroids -/

/-- Concrete witness on `Fin 2 → ZMod 2` showing that MacLane--Steinitz exchange `(CL4)` fails
for a non-`q`-matroid `q`-polymatroid. -/
theorem exists_not_macLaneSteinitz_exchange :
    ∃ (M : QPolymatroid (ZMod 2) (Fin 2 → ZMod 2))
      (V : Submodule (ZMod 2) (Fin 2 → ZMod 2))
      (x y : Fin 2 → ZMod 2),
      ¬ M.IsQMatroid ∧ x ∉ M.closure V ∧ y ∉ M.closure V ∧
        ¬ (y ∈ M.closure (V ⊔ Submodule.span (ZMod 2) {x}) ↔
          x ∈ M.closure (V ⊔ Submodule.span (ZMod 2) {y})) := by
  classical
  let e₁ : Fin 2 → ZMod 2 := ![1, 0]
  let e₂ : Fin 2 → ZMod 2 := ![0, 1]
  let L₁ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₁}
  let L₂ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₂}
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 0
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by simpa [e₂] using congrFun h 1
  have hL₁_ne : L₁ ≠ ⊥ := fun h ↦
    he₁_ne ((Submodule.mem_bot (ZMod 2)).mp (h ▸ Submodule.mem_span_singleton_self e₁))
  have hL₂_ne : L₂ ≠ ⊥ := fun h ↦
    he₂_ne ((Submodule.mem_bot (ZMod 2)).mp (h ▸ Submodule.mem_span_singleton_self e₂))
  have hL₂_dim : Module.finrank (ZMod 2) L₂ = 1 := finrank_span_singleton he₂_ne
  have hE_dim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := by simp
  have he₁_notMem : e₁ ∉ L₂ := by
    rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩; simpa [e₁, e₂] using congrFun hc 0
  let rkFun : Submodule (ZMod 2) (Fin 2 → ZMod 2) → ℚ :=
    fun U ↦ if U = ⊥ then 0 else if U = L₂ then 1 / 2 else 1
  have hrk_bot : rkFun ⊥ = 0 := by simp [rkFun]
  have hrk_L₂ : rkFun L₂ = 1 / 2 := by simp [rkFun, hL₂_ne]
  have hrk_other : ∀ U, U ≠ ⊥ → U ≠ L₂ → rkFun U = 1 := fun U h1 h2 ↦ by simp [rkFun, h1, h2]
  have hrk_pos : ∀ U, U ≠ ⊥ → 1 / 2 ≤ rkFun U := fun U hU ↦ by
    by_cases hL : U = L₂
    · rw [hL, hrk_L₂]
    · rw [hrk_other U hU hL]; norm_num
  have hrk_le_one : ∀ U, rkFun U ≤ 1 := fun U ↦ by
    by_cases h0 : U = ⊥
    · rw [h0, hrk_bot]; norm_num
    · by_cases hL : U = L₂
      · rw [hL, hrk_L₂]; norm_num
      · rw [hrk_other U h0 hL]
  let M : QPolymatroid (ZMod 2) (Fin 2 → ZMod 2) :=
    { rk := rkFun
      rk_nonneg := fun U ↦ by
        rcases eq_or_ne U ⊥ with rfl | h0
        · rw [hrk_bot]
        · exact (by norm_num : (0 : ℚ) ≤ 1 / 2).trans (hrk_pos U h0)
      rk_le_finrank' := fun U _ ↦ by
        rcases eq_or_ne U ⊥ with rfl | hU
        · rw [hrk_bot]; simp
        · exact (hrk_le_one U).trans (by
            exact_mod_cast Nat.pos_iff_ne_zero.mpr fun h0 ↦ hU (Submodule.finrank_eq_zero.mp h0))
      rk_mono' := fun U V hUV ↦ by
        rcases eq_or_ne U ⊥ with rfl | hU
        · rw [hrk_bot]
          rcases eq_or_ne V ⊥ with rfl | hV
          · rw [hrk_bot]
          · exact (by norm_num : (0 : ℚ) ≤ 1 / 2).trans (hrk_pos V hV)
        · have hV : V ≠ ⊥ := fun hV0 ↦ hU (le_bot_iff.mp (hV0 ▸ hUV))
          rcases eq_or_ne U L₂ with rfl | hUL₂
          · rw [hrk_L₂]; exact hrk_pos V hV
          · have hVL₂ : V ≠ L₂ := by
              rintro rfl
              have := hL₂_dim ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUV hUL₂)
              exact hU (Submodule.finrank_eq_zero.mp (by omega))
            rw [hrk_other U hU hUL₂, hrk_other V hV hVL₂]
      rk_submod' := fun U V ↦ by
        by_cases hUV : U ≤ V
        · rw [sup_eq_right.mpr hUV, inf_eq_left.mpr hUV, add_comm]
        · by_cases hVU : V ≤ U
          · rw [sup_eq_left.mpr hVU, inf_eq_right.mpr hVU, add_comm]
          · have hU_ne : U ≠ ⊥ := fun h ↦ hUV (h ▸ bot_le)
            have hV_ne : V ≠ ⊥ := fun h ↦ hVU (h ▸ bot_le)
            have hdim_pos : ∀ W : Submodule (ZMod 2) (Fin 2 → ZMod 2),
                W ≠ ⊥ → 0 < Module.finrank (ZMod 2) W := fun W hW ↦
              Nat.pos_iff_ne_zero.mpr fun h0 ↦ hW (Submodule.finrank_eq_zero.mp h0)
            have hdim_lt : ∀ W : Submodule (ZMod 2) (Fin 2 → ZMod 2),
                W ≠ ⊤ → Module.finrank (ZMod 2) W < 2 := fun W hW ↦ by
              have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_top : W ≤ ⊤) hW)
              rwa [finrank_top, hE_dim] at hlt
            have := hdim_pos U hU_ne; have := hdim_pos V hV_ne
            have := hdim_lt U (fun h ↦ hVU (h ▸ le_top))
            have := hdim_lt V (fun h ↦ hUV (h ▸ le_top))
            have := Submodule.finrank_lt_finrank_of_lt
              (lt_of_le_of_ne (inf_le_left : U ⊓ V ≤ U) fun heq ↦ hUV (heq ▸ inf_le_right))
            have hinf_zero : Module.finrank (ZMod 2) ↥(U ⊓ V) = 0 := by omega
            have hsup_dim : Module.finrank (ZMod 2) ↥(U ⊔ V) = 2 := by
              have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
              rw [hinf_zero, add_zero] at hd; omega
            rw [hrk_other (U ⊔ V) (fun h0 ↦ by rw [h0, finrank_bot] at hsup_dim; omega)
                (fun hL ↦ by rw [hL, hL₂_dim] at hsup_dim; omega),
              Submodule.finrank_eq_zero.mp hinf_zero, hrk_bot]
            have := hrk_pos U hU_ne; have := hrk_pos V hV_ne; linarith }
  refine ⟨M, ⊥, e₁, e₂, ?_, ?_, ?_, ?_⟩
  · rintro hQ; obtain ⟨k, hk⟩ := hQ L₂; change rkFun L₂ = (k : ℚ) at hk; rw [hrk_L₂] at hk
    have : 1 = 2 * k := Nat.cast_injective (by push_cast; linarith : (1 : ℚ) = (2 * k : ℕ)); omega
  · rw [mem_closure_iff, bot_sup_eq]; intro heq
    have := hrk_pos L₁ hL₁_ne; change rkFun L₁ = rkFun ⊥ at heq; rw [hrk_bot] at heq; linarith
  · rw [mem_closure_iff, bot_sup_eq]; intro heq
    have := hrk_pos L₂ hL₂_ne; change rkFun L₂ = rkFun ⊥ at heq; rw [hrk_bot] at heq; linarith
  · rw [bot_sup_eq, bot_sup_eq, mem_closure_iff, mem_closure_iff]
    have hL₁_ne_L₂ : L₁ ≠ L₂ := fun h ↦ he₁_notMem (h ▸ Submodule.mem_span_singleton_self e₁)
    change ¬ (rkFun (L₁ ⊔ L₂) = rkFun L₁ ↔ rkFun (L₂ ⊔ L₁) = rkFun L₂)
    rw [sup_comm L₂ L₁,
      hrk_other (L₁ ⊔ L₂) (fun h0 ↦ hL₁_ne (le_bot_iff.mp (h0 ▸ le_sup_left)))
        (fun hL ↦ he₁_notMem (hL ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self e₁))),
      hrk_other L₁ hL₁_ne hL₁_ne_L₂, hrk_L₂]; norm_num

end QPolymatroid
end PaperLib
end
