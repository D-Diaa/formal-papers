module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Riesz Function Subspaces and Elementary Daniell Integrals

Riesz spaces (vector lattices) of real-valued functions on an arbitrary domain `Z` and elementary
Daniell integrals on them.

Given `Z : Type*`, a Riesz space over `Z` is modeled both as an unbundled predicate
`MeasureTheory.IsRieszSpace` on `Set (Z → ℝ)` and as a bundled subobject
`MeasureTheory.RieszSubspace Z` extending `Submodule ℝ (Z → ℝ)` by closure under pointwise `|f|`.
Closure under `f ⊔ g`, `f ⊓ g`, `f⁺`, and `f⁻` follows from `f ⊔ g = 2⁻¹ • (f + g + |f - g|)` and
`f ⊓ g = 2⁻¹ • (f + g - |f - g|)`. `RieszSubspace Z` forms a complete lattice with Galois insertion
`RieszSubspace.gi` for `RieszSubspace.span`, pullbacks `RieszSubspace.comap`, and order
isomorphisms `RieszSubspace.congr`.

An elementary Daniell integral `MeasureTheory.DaniellIntegral R` on `R : RieszSubspace Z` is an
`ℝ`-linear functional `I : R →ₗ[ℝ] ℝ` satisfying `I f ≤ I |f|` and Daniell order continuity along
antitone sequences with pointwise greatest lower bound `0`. We prove positivity, monotonicity,
`|I f| ≤ I |f|`, sequential convergence `I (f n) → 0`, upward Dini–Daniell monotone comparison in
`EReal`, restriction/pullback/cone operations, concrete examples (Dirac, Bochner `L¹(μ)`, compact
`C(X, ℝ)`), and a sharpness counterexample on convergent sequences where `I f ≤ I |f|` holds while
Daniell order continuity fails.

## Main declarations

* `MeasureTheory.IsRieszSpace`, `MeasureTheory.isRieszSpace_def`,
  `MeasureTheory.isRieszSpace_iff`: unbundled Riesz space predicate and closure lemmas.
* `MeasureTheory.RieszSubspace`: bundled Riesz subspace of `Z → ℝ`, subtype vector-lattice
  instances, `CompleteLattice`, `RieszSubspace.span`, `RieszSubspace.gi`, `RieszSubspace.comap`,
  and `RieszSubspace.congr`.
* `MeasureTheory.DaniellIntegral`, `MeasureTheory.DaniellIntegral.ofTendstoZero`,
  `MeasureTheory.DaniellIntegral.le_iSup_of_monotone`,
  `MeasureTheory.DaniellIntegral.iSup_le_iSup_of_monotone`,
  `MeasureTheory.DaniellIntegral.iSup_eq_iSup_of_monotone`,
  `MeasureTheory.DaniellIntegral.restrict`, `MeasureTheory.DaniellIntegral.comap`.
* `MeasureTheory.diracDaniellIntegral`, `MeasureTheory.integrableRieszSubspace`,
  `MeasureTheory.bochnerDaniellIntegral`, `MeasureTheory.continuousRieszSubspace`,
  `MeasureTheory.continuousDaniellIntegral`, `MeasureTheory.convergentSeqRieszSubspace`,
  `MeasureTheory.limSeqLinearMap`, `MeasureTheory.not_exists_daniellIntegral_eq_limSeqLinearMap`.
-/

@[expose] public section

namespace MeasureTheory

open Filter Set Topology
open scoped NNReal

/-! ### 1. Pointwise vector-lattice identities and unbundled Riesz spaces -/

section UnbundledRieszSpace

private lemma pi_sup_eq_inv_two_smul {Z : Type*} (f g : Z → ℝ) :
    f ⊔ g = (2 : ℝ)⁻¹ • (f + g + |f - g|) := by
  ext z
  simp only [Pi.sup_apply, Pi.smul_apply, Pi.add_apply, Pi.abs_apply, Pi.sub_apply, smul_eq_mul]
  rcases le_total (f z) (g z) with h | h
  · rw [sup_eq_right.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [sup_eq_left.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma pi_inf_eq_inv_two_smul {Z : Type*} (f g : Z → ℝ) :
    f ⊓ g = (2 : ℝ)⁻¹ • (f + g - |f - g|) := by
  ext z
  simp only [Pi.inf_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.abs_apply, smul_eq_mul]
  rcases le_total (f z) (g z) with h | h
  · rw [inf_eq_left.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [inf_eq_right.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- An unbundled Riesz space (vector lattice) of real-valued functions on `Z`: a nonempty subset
`R ⊆ (Z → ℝ)` closed under pointwise addition, real scalar multiplication, and `|f|`. -/
def IsRieszSpace {Z : Type*} (R : Set (Z → ℝ)) : Prop :=
  R.Nonempty ∧ (∀ ⦃f g : Z → ℝ⦄, f ∈ R → g ∈ R → f + g ∈ R) ∧
    (∀ (r : ℝ) ⦃f : Z → ℝ⦄, f ∈ R → r • f ∈ R) ∧ (∀ ⦃f : Z → ℝ⦄, f ∈ R → |f| ∈ R)

/-- Unfolded propositional definition of `MeasureTheory.IsRieszSpace`. -/
theorem isRieszSpace_def {Z : Type*} (R : Set (Z → ℝ)) :
    IsRieszSpace R = (R.Nonempty ∧ (∀ ⦃f g : Z → ℝ⦄, f ∈ R → g ∈ R → f + g ∈ R) ∧
      (∀ (r : ℝ) ⦃f : Z → ℝ⦄, f ∈ R → r • f ∈ R) ∧ (∀ ⦃f : Z → ℝ⦄, f ∈ R → |f| ∈ R)) := rfl

@[simp, grind =] theorem isRieszSpace_iff {Z : Type*} {R : Set (Z → ℝ)} :
    IsRieszSpace R ↔ R.Nonempty ∧ (∀ ⦃f g : Z → ℝ⦄, f ∈ R → g ∈ R → f + g ∈ R) ∧
      (∀ (r : ℝ) ⦃f : Z → ℝ⦄, f ∈ R → r • f ∈ R) ∧ (∀ ⦃f : Z → ℝ⦄, f ∈ R → |f| ∈ R) := Iff.rfl

namespace IsRieszSpace
variable {Z : Type*} {R : Set (Z → ℝ)}

/-- A Riesz space of functions is nonempty. -/
theorem nonempty (hR : IsRieszSpace R) : R.Nonempty := hR.1

/-- A Riesz space of functions contains the zero function. -/
theorem zero_mem (hR : IsRieszSpace R) : (0 : Z → ℝ) ∈ R := by
  obtain ⟨f, hf⟩ := hR.1; simpa using hR.2.2.1 0 hf

/-- A Riesz space of functions is closed under pointwise addition. -/
theorem add_mem (hR : IsRieszSpace R) {f g : Z → ℝ} (hf : f ∈ R) (hg : g ∈ R) : f + g ∈ R :=
  hR.2.1 hf hg

/-- A Riesz space of functions is closed under real scalar multiplication. -/
theorem smul_mem (hR : IsRieszSpace R) (r : ℝ) {f : Z → ℝ} (hf : f ∈ R) : r • f ∈ R :=
  hR.2.2.1 r hf

/-- A Riesz space of functions is closed under pointwise negation. -/
theorem neg_mem (hR : IsRieszSpace R) {f : Z → ℝ} (hf : f ∈ R) : -f ∈ R := by
  simpa using hR.smul_mem (-1) hf

/-- A Riesz space of functions is closed under pointwise subtraction. -/
theorem sub_mem (hR : IsRieszSpace R) {f g : Z → ℝ} (hf : f ∈ R) (hg : g ∈ R) : f - g ∈ R :=
  sub_eq_add_neg f g ▸ hR.add_mem hf (hR.neg_mem hg)

/-- A Riesz space of functions is closed under pointwise absolute value. -/
theorem abs_mem (hR : IsRieszSpace R) {f : Z → ℝ} (hf : f ∈ R) : |f| ∈ R := hR.2.2.2 hf

/-- Closure under pointwise supremum `f ⊔ g = 2⁻¹ • (f + g + |f - g|)`. -/
theorem sup_mem (hR : IsRieszSpace R) {f g : Z → ℝ} (hf : f ∈ R) (hg : g ∈ R) : f ⊔ g ∈ R := by
  rw [pi_sup_eq_inv_two_smul]
  exact hR.smul_mem 2⁻¹ (hR.add_mem (hR.add_mem hf hg) (hR.abs_mem (hR.sub_mem hf hg)))

/-- Closure under pointwise infimum `f ⊓ g = 2⁻¹ • (f + g - |f - g|)`. -/
theorem inf_mem (hR : IsRieszSpace R) {f g : Z → ℝ} (hf : f ∈ R) (hg : g ∈ R) : f ⊓ g ∈ R := by
  rw [pi_inf_eq_inv_two_smul]
  exact hR.smul_mem 2⁻¹ (hR.sub_mem (hR.add_mem hf hg) (hR.abs_mem (hR.sub_mem hf hg)))

/-- Closure under pointwise positive part `f⁺ = f ⊔ 0`. -/
theorem posPart_mem (hR : IsRieszSpace R) {f : Z → ℝ} (hf : f ∈ R) : f⁺ ∈ R :=
  hR.sup_mem hf hR.zero_mem

/-- Closure under pointwise negative part `f⁻ = (-f) ⊔ 0`. -/
theorem negPart_mem (hR : IsRieszSpace R) {f : Z → ℝ} (hf : f ∈ R) : f⁻ ∈ R :=
  hR.sup_mem (hR.neg_mem hf) hR.zero_mem

end IsRieszSpace
end UnbundledRieszSpace

/-! ### 2. Bundled Riesz subspaces (`RieszSubspace`) -/

/-- A bundled Riesz subspace of real-valued functions on `Z`: an `ℝ`-submodule of `Z → ℝ` closed
under pointwise absolute value `|f|`. -/
structure RieszSubspace (Z : Type*) extends Submodule ℝ (Z → ℝ) where
  /-- Closure of the function subspace under pointwise absolute value `|f|`. -/
  abs_mem' : ∀ {f : Z → ℝ}, f ∈ carrier → |f| ∈ carrier

/-- The underlying `ℝ`-submodule of a `RieszSubspace`. -/
add_decl_doc RieszSubspace.toSubmodule

namespace RieszSubspace

section Basic
variable {Z : Type*}

/-- Membership in a `RieszSubspace` as a subset of `Z → ℝ`. -/
instance instSetLike : SetLike (RieszSubspace Z) (Z → ℝ) where
  coe R := R.carrier
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `RieszSubspace Z`. -/
instance instPartialOrder : PartialOrder (RieszSubspace Z) := .ofSetLike (RieszSubspace Z)

/-- Additive subgroup class structure on `RieszSubspace Z`. -/
instance instAddSubgroupClass : AddSubgroupClass (RieszSubspace Z) (Z → ℝ) where
  add_mem {R} := R.add_mem'
  zero_mem R := R.zero_mem'
  neg_mem {R} _ hf := R.toSubmodule.neg_mem hf

/-- Real scalar multiplication closure class on `RieszSubspace Z`. -/
instance instSMulMemClass : SMulMemClass (RieszSubspace Z) ℝ (Z → ℝ) where
  smul_mem {R} r _ hf := R.smul_mem' r hf

/-- Two Riesz subspaces are equal iff they contain the same functions. -/
@[ext] theorem ext {R₁ R₂ : RieszSubspace Z} (h : ∀ f : Z → ℝ, f ∈ R₁ ↔ f ∈ R₂) : R₁ = R₂ :=
  SetLike.ext h

@[simp] theorem mem_mk {p : Submodule ℝ (Z → ℝ)} {h} {f : Z → ℝ} :
    f ∈ (⟨p, h⟩ : RieszSubspace Z) ↔ f ∈ p := Iff.rfl

@[simp] theorem coe_mk (p : Submodule ℝ (Z → ℝ)) (h) :
    ((⟨p, h⟩ : RieszSubspace Z) : Set (Z → ℝ)) = p := rfl

@[simp] theorem mem_toSubmodule {R : RieszSubspace Z} {f : Z → ℝ} :
    f ∈ R.toSubmodule ↔ f ∈ R := Iff.rfl

@[simp] theorem coe_toSubmodule (R : RieszSubspace Z) : (R.toSubmodule : Set (Z → ℝ)) = R := rfl

/-- Forgetting absolute-value closure to `Submodule ℝ (Z → ℝ)` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : RieszSubspace Z → Submodule ℝ (Z → ℝ)) :=
  fun _ _ h ↦ ext fun f ↦ by rw [← mem_toSubmodule, ← mem_toSubmodule, h]

@[simp] theorem toSubmodule_inj {R₁ R₂ : RieszSubspace Z} :
    R₁.toSubmodule = R₂.toSubmodule ↔ R₁ = R₂ := toSubmodule_injective.eq_iff

@[simp] theorem toSubmodule_le_toSubmodule {R₁ R₂ : RieszSubspace Z} :
    R₁.toSubmodule ≤ R₂.toSubmodule ↔ R₁ ≤ R₂ := Iff.rfl

/-- Copy of a `RieszSubspace` replacing the carrier with an equal set `s`. -/
protected def copy (R : RieszSubspace Z) (s : Set (Z → ℝ)) (hs : s = ↑R) : RieszSubspace Z where
  toSubmodule := R.toSubmodule.copy s hs
  abs_mem' {f} hf := hs.symm ▸ R.abs_mem' (hs ▸ hf : f ∈ (R : Set (Z → ℝ)))

@[simp, norm_cast] theorem coe_copy (R : RieszSubspace Z) (s : Set (Z → ℝ)) (hs : s = ↑R) :
    (R.copy s hs : Set (Z → ℝ)) = s := rfl

/-- `RieszSubspace.copy` equals the original Riesz subspace. -/
theorem copy_eq (R : RieszSubspace Z) (s : Set (Z → ℝ)) (hs : s = ↑R) : R.copy s hs = R :=
  SetLike.coe_injective hs

/-- A `RieszSubspace` contains the zero function. -/
protected theorem zero_mem (R : RieszSubspace Z) : (0 : Z → ℝ) ∈ R := R.toSubmodule.zero_mem

/-- A `RieszSubspace` is closed under pointwise addition. -/
protected theorem add_mem {R : RieszSubspace Z} {f g : Z → ℝ} (hf : f ∈ R) (hg : g ∈ R) :
    f + g ∈ R := R.toSubmodule.add_mem hf hg

/-- A `RieszSubspace` is closed under real scalar multiplication. -/
protected theorem smul_mem {R : RieszSubspace Z} (r : ℝ) {f : Z → ℝ} (hf : f ∈ R) :
    r • f ∈ R := R.toSubmodule.smul_mem r hf

/-- A `RieszSubspace` is closed under pointwise negation. -/
protected theorem neg_mem {R : RieszSubspace Z} {f : Z → ℝ} (hf : f ∈ R) :
    -f ∈ R := R.toSubmodule.neg_mem hf

/-- A `RieszSubspace` is closed under pointwise subtraction. -/
protected theorem sub_mem {R : RieszSubspace Z} {f g : Z → ℝ} (hf : f ∈ R) (hg : g ∈ R) :
    f - g ∈ R := R.toSubmodule.sub_mem hf hg

/-- A `RieszSubspace` is closed under pointwise absolute value. -/
theorem abs_mem {R : RieszSubspace Z} {f : Z → ℝ} (hf : f ∈ R) : |f| ∈ R := R.abs_mem' hf

/-- The underlying set of a `RieszSubspace` satisfies `IsRieszSpace`. -/
theorem isRieszSpace_coe (R : RieszSubspace Z) : IsRieszSpace (R : Set (Z → ℝ)) :=
  ⟨⟨0, R.zero_mem⟩, fun _ _ hf hg ↦ R.add_mem hf hg, fun r _ hf ↦ R.smul_mem r hf,
    fun _ hf ↦ R.abs_mem hf⟩

/-- A `RieszSubspace` is closed under pointwise binary supremum `f ⊔ g`. -/
theorem sup_mem {R : RieszSubspace Z} {f g : Z → ℝ} (hf : f ∈ R) (hg : g ∈ R) : f ⊔ g ∈ R :=
  R.isRieszSpace_coe.sup_mem hf hg

/-- A `RieszSubspace` is closed under pointwise binary infimum `f ⊓ g`. -/
theorem inf_mem {R : RieszSubspace Z} {f g : Z → ℝ} (hf : f ∈ R) (hg : g ∈ R) : f ⊓ g ∈ R :=
  R.isRieszSpace_coe.inf_mem hf hg

/-- A `RieszSubspace` is closed under pointwise positive part `f⁺`. -/
theorem posPart_mem {R : RieszSubspace Z} {f : Z → ℝ} (hf : f ∈ R) : f⁺ ∈ R :=
  R.isRieszSpace_coe.posPart_mem hf

/-- A `RieszSubspace` is closed under pointwise negative part `f⁻`. -/
theorem negPart_mem {R : RieszSubspace Z} {f : Z → ℝ} (hf : f ∈ R) : f⁻ ∈ R :=
  R.isRieszSpace_coe.negPart_mem hf

/-- A `RieszSubspace` is closed under finite sums. -/
theorem finset_sum_mem {ι : Type*} {R : RieszSubspace Z} {s : Finset ι} {f : ι → Z → ℝ}
    (hf : ∀ i ∈ s, f i ∈ R) : (∑ i ∈ s, f i) ∈ R := sum_mem hf

end Basic
end RieszSubspace

/-- Bundle a set `R : Set (Z → ℝ)` satisfying `IsRieszSpace R` as a `RieszSubspace Z`. -/
def IsRieszSpace.toRieszSubspace {Z : Type*} {R : Set (Z → ℝ)} (hR : IsRieszSpace R) :
    RieszSubspace Z where
  carrier := R
  zero_mem' := hR.zero_mem
  add_mem' hf hg := hR.add_mem hf hg
  smul_mem' r _ hf := hR.smul_mem r hf
  abs_mem' hf := hR.abs_mem hf

@[simp, norm_cast] theorem IsRieszSpace.coe_toRieszSubspace {Z : Type*} {R : Set (Z → ℝ)}
    (hR : IsRieszSpace R) : (hR.toRieszSubspace : Set (Z → ℝ)) = R := rfl

@[simp] theorem IsRieszSpace.mem_toRieszSubspace {Z : Type*} {R : Set (Z → ℝ)}
    (hR : IsRieszSpace R) {f : Z → ℝ} : f ∈ hR.toRieszSubspace ↔ f ∈ R := Iff.rfl

namespace RieszSubspace

/-! ### 3. Subtype vector-lattice structure on `↥R` -/

section SubtypeInstances
variable {Z : Type*} (R : RieszSubspace Z)

/-- Pointwise binary supremum on elements of a `RieszSubspace`. -/
instance instMaxCoe : Max R where max f g := ⟨(f : Z → ℝ) ⊔ g, R.sup_mem f.2 g.2⟩

/-- Pointwise binary infimum on elements of a `RieszSubspace`. -/
instance instMinCoe : Min R where min f g := ⟨(f : Z → ℝ) ⊓ g, R.inf_mem f.2 g.2⟩

/-- Lattice structure on `↥R` inherited from pointwise order on `Z → ℝ`. -/
instance instLatticeCoe : Lattice R :=
  Subtype.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Ordered additive monoid structure on `↥R`. -/
instance instIsOrderedAddMonoidCoe : IsOrderedAddMonoid R :=
  Function.Injective.isOrderedAddMonoid Subtype.val (fun _ _ ↦ rfl) .rfl

/-- Nonnegative real scalar multiplication is monotone on `↥R`. -/
instance instPosSMulMonoCoe : PosSMulMono ℝ R where
  smul_le_smul_of_nonneg_left _ hr _ _ hfg z := mul_le_mul_of_nonneg_left (hfg z) hr

variable {R}

@[simp, norm_cast] theorem coe_zero : ((0 : R) : Z → ℝ) = 0 := rfl

@[simp, norm_cast] theorem coe_add (f g : R) : ((f + g : R) : Z → ℝ) = f + g := rfl

@[simp, norm_cast] theorem coe_neg (f : R) : ((-f : R) : Z → ℝ) = -f := rfl

@[simp, norm_cast] theorem coe_sub (f g : R) : ((f - g : R) : Z → ℝ) = f - g := rfl

@[simp, norm_cast] theorem coe_smul (r : ℝ) (f : R) : ((r • f : R) : Z → ℝ) = r • f := rfl

@[simp, norm_cast] theorem coe_sup (f g : R) :
    ((f ⊔ g : R) : Z → ℝ) = (f : Z → ℝ) ⊔ (g : Z → ℝ) := rfl

@[simp, norm_cast] theorem coe_inf (f g : R) :
    ((f ⊓ g : R) : Z → ℝ) = (f : Z → ℝ) ⊓ (g : Z → ℝ) := rfl

@[simp, norm_cast] theorem coe_abs (f : R) : ((|f| : R) : Z → ℝ) = |(f : Z → ℝ)| := rfl

@[simp, norm_cast] theorem coe_posPart (f : R) : ((f⁺ : R) : Z → ℝ) = (f : Z → ℝ)⁺ := rfl

@[simp, norm_cast] theorem coe_negPart (f : R) : ((f⁻ : R) : Z → ℝ) = (f : Z → ℝ)⁻ := rfl

@[norm_cast] theorem coe_le_coe {f g : R} : (f : Z → ℝ) ≤ g ↔ f ≤ g := Iff.rfl

end SubtypeInstances

/-! ### 4. Complete lattice, `span`, Galois insertion, `comap`, and `congr` -/

section CompleteLatticeAndSpan
variable {Z : Type*}

/-- The top `RieszSubspace` of `Z → ℝ`, consisting of all functions `Z → ℝ`. -/
instance instTop : Top (RieszSubspace Z) where
  top := { toSubmodule := ⊤, abs_mem' := fun _ ↦ trivial }

/-- The bottom `RieszSubspace` of `Z → ℝ`, consisting only of `{0}`. -/
instance instBot : Bot (RieszSubspace Z) where
  bot :=
    { toSubmodule := ⊥
      abs_mem' := fun {f} (hf : f ∈ ({0} : Set (Z → ℝ))) ↦ by
        rw [mem_singleton_iff.mp hf, abs_zero]; exact mem_singleton 0 }

/-- Inhabited instance on `RieszSubspace Z` with default `⊥`. -/
instance instInhabited : Inhabited (RieszSubspace Z) := ⟨⊥⟩

/-- Intersection of two Riesz subspaces as their binary infimum. -/
instance instMin : Min (RieszSubspace Z) where
  min R₁ R₂ :=
    { toSubmodule := R₁.toSubmodule ⊓ R₂.toSubmodule
      abs_mem' := fun hf ↦ ⟨R₁.abs_mem hf.1, R₂.abs_mem hf.2⟩ }

/-- Intersection of an arbitrary family of Riesz subspaces. -/
instance instInfSet : InfSet (RieszSubspace Z) where
  sInf S :=
    { carrier := ⋂ R ∈ S, (R : Set (Z → ℝ))
      zero_mem' := mem_iInter₂.mpr fun R _ ↦ R.zero_mem
      add_mem' := fun hf hg ↦ mem_iInter₂.mpr fun R hR ↦
        R.add_mem (mem_iInter₂.mp hf R hR) (mem_iInter₂.mp hg R hR)
      smul_mem' := fun r _ hf ↦ mem_iInter₂.mpr fun R hR ↦
        R.smul_mem r (mem_iInter₂.mp hf R hR)
      abs_mem' := fun hf ↦ mem_iInter₂.mpr fun R hR ↦
        R.abs_mem (mem_iInter₂.mp hf R hR) }

@[simp, norm_cast] theorem coe_top : ((⊤ : RieszSubspace Z) : Set (Z → ℝ)) = univ := rfl

@[simp] theorem mem_top (f : Z → ℝ) : f ∈ (⊤ : RieszSubspace Z) := trivial

@[simp, norm_cast] theorem coe_bot : ((⊥ : RieszSubspace Z) : Set (Z → ℝ)) = {0} := rfl

@[simp] theorem mem_bot {f : Z → ℝ} : f ∈ (⊥ : RieszSubspace Z) ↔ f = 0 := mem_singleton_iff

@[simp, norm_cast] theorem coe_inf' (R₁ R₂ : RieszSubspace Z) :
    ((R₁ ⊓ R₂ : RieszSubspace Z) : Set (Z → ℝ)) = (R₁ : Set (Z → ℝ)) ∩ R₂ := rfl

@[simp] theorem mem_inf {R₁ R₂ : RieszSubspace Z} {f : Z → ℝ} :
    f ∈ R₁ ⊓ R₂ ↔ f ∈ R₁ ∧ f ∈ R₂ := Iff.rfl

@[simp, norm_cast] theorem coe_sInf (S : Set (RieszSubspace Z)) :
    ((sInf S : RieszSubspace Z) : Set (Z → ℝ)) = ⋂ R ∈ S, (R : Set (Z → ℝ)) := rfl

@[simp] theorem mem_sInf {S : Set (RieszSubspace Z)} {f : Z → ℝ} :
    f ∈ sInf S ↔ ∀ R ∈ S, f ∈ R := mem_iInter₂

/-- The smallest `RieszSubspace Z` containing a given set `M` of real-valued functions on `Z`. -/
def span (M : Set (Z → ℝ)) : RieszSubspace Z := sInf {R : RieszSubspace Z | M ⊆ R}

/-- Every generating set `M` is contained in `RieszSubspace.span M`. -/
theorem subset_span {M : Set (Z → ℝ)} : M ⊆ span M :=
  fun _ hf ↦ mem_sInf.mpr fun _ hR ↦ hR hf

/-- Any element of `M` belongs to `RieszSubspace.span M`. -/
theorem mem_span_of_mem {M : Set (Z → ℝ)} {f : Z → ℝ} (hf : f ∈ M) : f ∈ span M := subset_span hf

@[simp] theorem span_le {M : Set (Z → ℝ)} {R : RieszSubspace Z} : span M ≤ R ↔ M ⊆ R :=
  ⟨subset_span.trans, fun h _ hf ↦ mem_sInf.mp hf R h⟩

/-- Monotonicity of `RieszSubspace.span` with respect to set inclusion. -/
theorem span_mono {M₁ M₂ : Set (Z → ℝ)} (h : M₁ ⊆ M₂) : span M₁ ≤ span M₂ :=
  span_le.mpr (h.trans subset_span)

/-- Galois connection between `RieszSubspace.span` and coercion to `Set (Z → ℝ)`. -/
theorem gc_span_coe : GaloisConnection (span : Set (Z → ℝ) → RieszSubspace Z) (↑) :=
  fun _ _ ↦ span_le

/-- Galois insertion between `RieszSubspace.span` and coercion to `Set (Z → ℝ)`. -/
protected def gi (Z : Type*) : GaloisInsertion (span : Set (Z → ℝ) → RieszSubspace Z) (↑) where
  choice M hM := (span M).copy M <| le_antisymm (gc_span_coe.le_u_l M) hM
  gc := gc_span_coe
  le_l_u _ := subset_span
  choice_eq _ _ := copy_eq _ _ _

/-- Complete lattice structure on `RieszSubspace Z` with `⊥ = {0}`, `⊤ = Set.univ`, `⊓ = (∩)`,
`sInf = ⋂`, and suprema generated via `RieszSubspace.span`. -/
instance instCompleteLattice : CompleteLattice (RieszSubspace Z) where
  bot := ⊥
  bot_le R _ hf := (mem_bot.mp hf).symm ▸ R.zero_mem
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hf := ⟨h₁ hf, h₂ hf⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  sup R₁ R₂ := span ((R₁ : Set (Z → ℝ)) ∪ R₂)
  le_sup_left _ _ := subset_union_left.trans subset_span
  le_sup_right _ _ := subset_union_right.trans subset_span
  sup_le _ _ _ h₁ h₂ := span_le.mpr (union_subset h₁ h₂)
  sSup S := span (⋃ R ∈ S, (R : Set (Z → ℝ)))
  sInf := sInf
  isLUB_sSup _ := ⟨fun _ hR ↦ (subset_biUnion_of_mem hR).trans subset_span,
    fun _ hB ↦ span_le.mpr (iUnion₂_subset hB)⟩
  isGLB_sInf _ := ⟨fun _ hR _ hf ↦ mem_sInf.mp hf _ hR,
    fun _ hB _ hf ↦ mem_sInf.mpr fun _ hR ↦ hB hR hf⟩

@[simp, norm_cast] theorem coe_iInf {ι : Sort*} (R : ι → RieszSubspace Z) :
    ((⨅ i, R i : RieszSubspace Z) : Set (Z → ℝ)) = ⋂ i, (R i : Set (Z → ℝ)) := by simp [iInf]

@[simp] theorem mem_iInf {ι : Sort*} {R : ι → RieszSubspace Z} {f : Z → ℝ} :
    f ∈ ⨅ i, R i ↔ ∀ i, f ∈ R i := by rw [← SetLike.mem_coe, coe_iInf, mem_iInter]; rfl

@[simp] theorem span_coe (R : RieszSubspace Z) : span (R : Set (Z → ℝ)) = R :=
  (RieszSubspace.gi Z).l_u_eq R

@[simp] theorem span_empty : span (∅ : Set (Z → ℝ)) = ⊥ := (RieszSubspace.gi Z).gc.l_bot

/-- Structural induction principle for elements of `RieszSubspace.span M`. -/
@[elab_as_elim]
theorem span_induction {M : Set (Z → ℝ)} {p : (f : Z → ℝ) → f ∈ span M → Prop}
    (mem : ∀ (f : Z → ℝ) (hf : f ∈ M), p f (mem_span_of_mem hf))
    (zero : p 0 (RieszSubspace.zero_mem _))
    (add : ∀ f g hf hg, p f hf → p g hg → p (f + g) (RieszSubspace.add_mem hf hg))
    (smul : ∀ (r : ℝ) f hf, p f hf → p (r • f) (RieszSubspace.smul_mem r hf))
    (abs : ∀ f hf, p f hf → p |f| (abs_mem hf))
    {f : Z → ℝ} (hf : f ∈ span M) : p f hf := by
  let S : RieszSubspace Z :=
    { carrier := {g : Z → ℝ | ∃ hg : g ∈ span M, p g hg}
      zero_mem' := ⟨RieszSubspace.zero_mem _, zero⟩
      add_mem' := fun ⟨hf', pf⟩ ⟨hg', pg⟩ ↦
        ⟨RieszSubspace.add_mem hf' hg', add _ _ hf' hg' pf pg⟩
      smul_mem' := fun r _ ⟨hf', pf⟩ ↦ ⟨RieszSubspace.smul_mem r hf', smul r _ hf' pf⟩
      abs_mem' := fun ⟨hf', pf⟩ ↦ ⟨abs_mem hf', abs _ hf' pf⟩ }
  have hle : span M ≤ S := span_le.mpr fun g hg ↦ ⟨mem_span_of_mem hg, mem g hg⟩
  obtain ⟨_, hpf⟩ := hle hf; exact hpf

end CompleteLatticeAndSpan

section ComapAndCongr
variable {X Y W : Type*}

/-- Contravariant pullback of `R : RieszSubspace Y` along `e : X → Y`, consisting of all `g ∘ e`
for `g ∈ R`. When `e : X ≃ Y`, `f ∈ R.comap e ↔ f ∘ e.symm ∈ R`. -/
def comap (e : X → Y) (R : RieszSubspace Y) : RieszSubspace X where
  carrier := (· ∘ e) '' (R : Set (Y → ℝ))
  zero_mem' := ⟨0, R.zero_mem, rfl⟩
  add_mem' := by rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩; exact ⟨g₁ + g₂, R.add_mem hg₁ hg₂, rfl⟩
  smul_mem' := by rintro r _ ⟨g, hg, rfl⟩; exact ⟨r • g, R.smul_mem r hg, rfl⟩
  abs_mem' := by rintro _ ⟨g, hg, rfl⟩; exact ⟨|g|, R.abs_mem hg, rfl⟩

@[simp, norm_cast] theorem coe_comap (e : X → Y) (R : RieszSubspace Y) :
    (R.comap e : Set (X → ℝ)) = (· ∘ e) '' (R : Set (Y → ℝ)) := rfl

/-- Characterization of membership in `R.comap e`. -/
theorem mem_comap {e : X → Y} {R : RieszSubspace Y} {f : X → ℝ} :
    f ∈ R.comap e ↔ ∃ g ∈ R, g ∘ e = f := Iff.rfl

/-- Precomposing any `g ∈ R` with `e : X → Y` produces an element of `R.comap e`. -/
theorem comp_mem_comap {e : X → Y} {R : RieszSubspace Y} {g : Y → ℝ} (hg : g ∈ R) :
    g ∘ e ∈ R.comap e := ⟨g, hg, rfl⟩

@[simp] theorem mem_comap_equiv {e : X ≃ Y} {R : RieszSubspace Y} {f : X → ℝ} :
    f ∈ R.comap e ↔ f ∘ e.symm ∈ R := by
  refine ⟨?_, fun hf ↦ ⟨f ∘ e.symm, hf, by ext x; simp⟩⟩
  rintro ⟨g, hg, rfl⟩; have hge : (g ∘ e) ∘ e.symm = g := by ext y; simp
  rwa [hge]

/-- `RieszSubspace.comap` is monotone with respect to inclusion. -/
theorem comap_mono (e : X → Y) : Monotone (comap e : RieszSubspace Y → RieszSubspace X) :=
  fun _ _ h ↦ image_mono h

@[simp] theorem comap_id (R : RieszSubspace X) : R.comap id = R := by ext f; simp [mem_comap]

/-- Functoriality of `RieszSubspace.comap` under function composition. -/
theorem comap_comp (e₂ : Y → W) (e₁ : X → Y) (R : RieszSubspace W) :
    R.comap (e₂ ∘ e₁) = (R.comap e₂).comap e₁ := by
  ext f; simp only [mem_comap]
  exact ⟨fun ⟨g, hg, h⟩ ↦ ⟨g ∘ e₂, ⟨g, hg, rfl⟩, h⟩, fun ⟨_, ⟨g, hg, rfl⟩, h⟩ ↦ ⟨g, hg, h⟩⟩

@[simp] theorem comap_symm_comap (e : X ≃ Y) (R : RieszSubspace X) :
    (R.comap e.symm).comap e = R := by
  rw [← comap_comp]; have hid : (e.symm : Y → X) ∘ (e : X → Y) = id := by ext x; simp
  rw [hid, comap_id]

/-- Pulling back `RieszSubspace.span M` along `e : X ≃ Y` commutes with `span`. -/
theorem comap_equiv_span (e : X ≃ Y) (M : Set (Y → ℝ)) :
    (span M).comap e = span ((· ∘ e) '' M) := by
  apply le_antisymm
  · intro f hf; rw [mem_comap_equiv] at hf
    have h_pre : ∀ (g : Y → ℝ), g ∈ span M → g ∘ e ∈ span ((· ∘ e) '' M) := fun g hg ↦ by
      induction hg using span_induction with
      | mem h hh => exact mem_span_of_mem ⟨h, hh, rfl⟩
      | zero => exact RieszSubspace.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => exact RieszSubspace.add_mem ih₁ ih₂
      | smul r _ _ ih => exact RieszSubspace.smul_mem r ih
      | abs _ _ ih => exact abs_mem ih
    have hfe := h_pre (f ∘ e.symm) hf
    have hcomp : (f ∘ e.symm) ∘ e = f := by ext x; simp
    rwa [hcomp] at hfe
  · rw [span_le]; rintro _ ⟨g, hg, rfl⟩; exact comp_mem_comap (mem_span_of_mem hg)

/-- Order isomorphism `RieszSubspace X ≃o RieszSubspace Y` induced by `e : X ≃ Y`. -/
def congr (e : X ≃ Y) : RieszSubspace X ≃o RieszSubspace Y where
  toFun R := R.comap e.symm
  invFun R := R.comap e
  left_inv := comap_symm_comap e
  right_inv R := comap_symm_comap e.symm R
  map_rel_iff' {R₁ R₂} :=
    ⟨fun h ↦ by rw [← comap_symm_comap e R₁, ← comap_symm_comap e R₂]; exact comap_mono e h,
     fun h ↦ comap_mono e.symm h⟩

@[simp] theorem congr_apply (e : X ≃ Y) (R : RieszSubspace X) : congr e R = R.comap e.symm := rfl

@[simp] theorem congr_symm (e : X ≃ Y) : (congr e).symm = congr e.symm := rfl

/-- Characterization of membership in `RieszSubspace.congr e R`. -/
theorem mem_congr {e : X ≃ Y} {R : RieszSubspace X} {g : Y → ℝ} :
    g ∈ congr e R ↔ g ∘ e ∈ R := by simp

end ComapAndCongr
end RieszSubspace

/-! ### 5. Elementary Daniell integrals (`DaniellIntegral`) -/

/-- An elementary Daniell integral on `R : RieszSubspace Z`: an `ℝ`-linear functional
`I : R →ₗ[ℝ] ℝ` satisfying `I f ≤ I |f|` and Daniell order continuity along antitone sequences
with pointwise greatest lower bound `0`. -/
structure DaniellIntegral {Z : Type*} (R : RieszSubspace Z) extends R →ₗ[ℝ] ℝ where
  /-- Monotonicity via absolute value: `I(f) ≤ I(|f|)` for all `f ∈ R`. -/
  le_map_abs' : ∀ f : R, toLinearMap f ≤ toLinearMap |f|
  /-- Daniell order continuity: for every antitone sequence `f : ℕ → R` whose pointwise
  infimum is `0`, the sequence of integrals `I(f n)` has greatest lower bound `0`. -/
  isGLB_range_of_antitone' :
    ∀ f : ℕ → R, Antitone f →
      (∀ z : Z, IsGLB (Set.range fun n ↦ (f n : Z → ℝ) z) 0) →
      IsGLB (Set.range fun n ↦ toLinearMap (f n)) 0

/-- The underlying `ℝ`-linear functional of a `DaniellIntegral`. -/
add_decl_doc DaniellIntegral.toLinearMap

namespace DaniellIntegral

section Core
variable {Z : Type*} {R : RieszSubspace Z}

/-- Coercion of a `DaniellIntegral` to a function `R → ℝ`. -/
instance instFunLike : FunLike (DaniellIntegral R) R ℝ where
  coe I := I.toLinearMap
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact DFunLike.coe_injective h

/-- `ℝ`-linear map class structure on `DaniellIntegral R`. -/
instance instLinearMapClass : LinearMapClass (DaniellIntegral R) ℝ R ℝ where
  map_add I := I.toLinearMap.map_add
  map_smulₛₗ I := I.toLinearMap.map_smul'

/-- Two Daniell integrals agree iff they take equal values on every element of `R`. -/
@[ext] theorem ext {I₁ I₂ : DaniellIntegral R} (h : ∀ f : R, I₁ f = I₂ f) : I₁ = I₂ :=
  DFunLike.ext I₁ I₂ h

@[simp] theorem coe_toLinearMap (I : DaniellIntegral R) : (I.toLinearMap : R → ℝ) = I := rfl

/-- Agreement between `DaniellIntegral.toLinearMap` and the `LinearMapClass` coercion. -/
theorem toLinearMap_eq_coe (I : DaniellIntegral R) : I.toLinearMap = (I : R →ₗ[ℝ] ℝ) := rfl

/-- Forgetting positivity and order continuity to `R →ₗ[ℝ] ℝ` is injective. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : DaniellIntegral R → (R →ₗ[ℝ] ℝ)) :=
  fun _ _ h ↦ ext fun f ↦ congrArg (fun L : R →ₗ[ℝ] ℝ ↦ L f) h

@[simp] theorem toLinearMap_inj {I₁ I₂ : DaniellIntegral R} :
    I₁.toLinearMap = I₂.toLinearMap ↔ I₁ = I₂ := toLinearMap_injective.eq_iff

/-- Every Daniell integral satisfies `I f ≤ I |f|`. -/
theorem le_map_abs (I : DaniellIntegral R) (f : R) : I f ≤ I |f| := I.le_map_abs' f

/-- Triangle inequality for Daniell integrals: `|I f| ≤ I |f|`. -/
theorem abs_map_le_map_abs (I : DaniellIntegral R) (f : R) : |I f| ≤ I |f| := by
  refine abs_le.mpr ⟨?_, I.le_map_abs f⟩
  have hneg : -I f ≤ I |f| := by
    calc -I f = I (-f) := (map_neg I f).symm
      _ ≤ I |-f| := I.le_map_abs (-f)
      _ = I |f| := by rw [abs_neg]
  linarith

/-- Positivity of Daniell integrals: `0 ≤ f` implies `0 ≤ I f`. -/
theorem map_nonneg (I : DaniellIntegral R) {f : R} (hf : 0 ≤ f) : 0 ≤ I f := by
  have hneg : -I f ≤ I f := by
    calc -I f = I (-f) := (map_neg I f).symm
      _ ≤ I |-f| := I.le_map_abs (-f)
      _ = I f := by rw [abs_neg, abs_of_nonneg hf]
  linarith

/-- Monotonicity of Daniell integrals: `f ≤ g` implies `I f ≤ I g`. -/
theorem mono (I : DaniellIntegral R) {f g : R} (hfg : f ≤ g) : I f ≤ I g := by
  have hsub : 0 ≤ I (g - f) := I.map_nonneg (sub_nonneg.mpr hfg)
  rw [map_sub] at hsub; linarith

/-- Order continuity of a Daniell integral in `IsGLB` form. -/
theorem isGLB_range_of_antitone (I : DaniellIntegral R) {f : ℕ → R} (hf_anti : Antitone f)
    (hf_glb : ∀ z : Z, IsGLB (Set.range fun n ↦ (f n : Z → ℝ) z) 0) :
    IsGLB (Set.range fun n ↦ I (f n)) 0 := I.isGLB_range_of_antitone' f hf_anti hf_glb

/-- Sequential Daniell order continuity: if `f : ℕ → R` is antitone and converges pointwise to `0`,
then `I (f n) → 0` as `n → ∞`. -/
theorem tendsto_zero_of_antitone (I : DaniellIntegral R) {f : ℕ → R} (hf_anti : Antitone f)
    (hf_tendsto : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ I (f n)) Filter.atTop (nhds 0) := by
  have hf_glb : ∀ z : Z, IsGLB (Set.range fun n ↦ (f n : Z → ℝ) z) 0 := fun z ↦
    isGLB_of_tendsto_atTop (fun _ _ hmn ↦ hf_anti hmn z) (hf_tendsto z)
  exact tendsto_atTop_isGLB (fun _ _ hmn ↦ I.mono (hf_anti hmn))
    (I.isGLB_range_of_antitone hf_anti hf_glb)

/-- Infimum form of Daniell order continuity: `sInf (Set.range fun n ↦ I (f n)) = 0`. -/
theorem sInf_range_eq_zero_of_antitone (I : DaniellIntegral R) {f : ℕ → R} (hf_anti : Antitone f)
    (hf_glb : ∀ z : Z, IsGLB (Set.range fun n ↦ (f n : Z → ℝ) z) 0) :
    sInf (Set.range fun n ↦ I (f n)) = 0 :=
  (I.isGLB_range_of_antitone hf_anti hf_glb).csInf_eq (Set.range_nonempty _)

/-- Construct a `DaniellIntegral R` from a nonnegative linear functional and sequential convergence
to `0` along nonnegative antitone sequences converging pointwise to `0`. -/
def ofTendstoZero (toLinearMap : R →ₗ[ℝ] ℝ)
    (map_nonneg : ∀ f : R, 0 ≤ f → 0 ≤ toLinearMap f)
    (tendsto_zero : ∀ f : ℕ → R, Antitone f → (∀ n, 0 ≤ f n) →
      (∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds 0)) →
      Filter.Tendsto (fun n ↦ toLinearMap (f n)) Filter.atTop (nhds 0)) :
    DaniellIntegral R where
  toLinearMap := toLinearMap
  le_map_abs' f := by
    have h0 : 0 ≤ toLinearMap (|f| - f) := map_nonneg (|f| - f) (sub_nonneg.mpr (le_abs_self f))
    rw [map_sub] at h0; linarith
  isGLB_range_of_antitone' f hf_anti hf_glb := by
    have hf_nonneg : ∀ n, 0 ≤ f n := fun n z ↦ (hf_glb z).1 ⟨n, rfl⟩
    have hf_tendsto : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds 0) :=
      fun z ↦ tendsto_atTop_isGLB (fun _ _ hmn ↦ hf_anti hmn z) (hf_glb z)
    have hI_anti : Antitone (fun n ↦ toLinearMap (f n)) := fun m n hmn ↦ by
      have h0 : 0 ≤ toLinearMap (f m - f n) := map_nonneg _ (sub_nonneg.mpr (hf_anti hmn))
      rw [map_sub] at h0; linarith
    exact isGLB_of_tendsto_atTop hI_anti (tendsto_zero f hf_anti hf_nonneg hf_tendsto)

@[simp] theorem ofTendstoZero_apply (toLinearMap : R →ₗ[ℝ] ℝ) (map_nonneg) (tendsto_zero) (f : R) :
    ofTendstoZero toLinearMap map_nonneg tendsto_zero f = toLinearMap f := rfl

@[simp] theorem toLinearMap_ofTendstoZero (toLinearMap : R →ₗ[ℝ] ℝ) (map_nonneg) (tendsto_zero) :
    (ofTendstoZero toLinearMap map_nonneg tendsto_zero).toLinearMap = toLinearMap := rfl

end Core

/-! ### 6. Upward Dini–Daniell monotone comparison theorems -/

section DiniDaniell
variable {Z : Type*} {R : RieszSubspace Z}

/-- **Upward Dini–Daniell comparison (single lower bound).** If `f : ℕ → R` is monotone and
`g ∈ R` satisfies `g z ≤ ⨆ n, f n z` in `EReal` for every `z : Z`, then
`I g ≤ ⨆ n, I (f n)` in `EReal`. -/
theorem le_iSup_of_monotone (I : DaniellIntegral R) {f : ℕ → R} (hf : Monotone f) {g : R}
    (hle : ∀ z : Z, ((g : Z → ℝ) z : EReal) ≤ ⨆ n : ℕ, ((f n : Z → ℝ) z : EReal)) :
    (I g : EReal) ≤ ⨆ n : ℕ, (I (f n) : EReal) := by
  let h : ℕ → R := fun n ↦ (g - f n) ⊔ 0
  have hh_anti : Antitone h := fun m n hmn ↦ sup_le_sup_right (sub_le_sub_left (hf hmn) g) 0
  have hh_glb : ∀ z : Z, IsGLB (Set.range fun n ↦ (h n : Z → ℝ) z) 0 := by
    intro z; refine ⟨?_, fun c hc ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩; change 0 ≤ ((g : Z → ℝ) z - (f n : Z → ℝ) z) ⊔ 0; exact le_sup_right
    · by_contra! hc_pos
      have hfn_le : ∀ n : ℕ, (((f n : Z → ℝ) z : ℝ) : EReal) ≤
          (((g : Z → ℝ) z - c : ℝ) : EReal) := by
        intro n
        have hcn : c ≤ (h n : Z → ℝ) z := hc ⟨n, rfl⟩
        change c ≤ ((g : Z → ℝ) z - (f n : Z → ℝ) z) ⊔ 0 at hcn
        rcases le_total 0 ((g : Z → ℝ) z - (f n : Z → ℝ) z) with h0 | h0
        · rw [sup_eq_left.mpr h0] at hcn; exact EReal.coe_le_coe_iff.mpr (by linarith)
        · rw [sup_eq_right.mpr h0] at hcn; linarith
      have hreal : (g : Z → ℝ) z ≤ (g : Z → ℝ) z - c :=
        EReal.coe_le_coe_iff.mp ((hle z).trans (iSup_le hfn_le))
      linarith
  have hI_glb : IsGLB (Set.range fun n ↦ I (h n)) 0 := I.isGLB_range_of_antitone hh_anti hh_glb
  generalize hS : (⨆ n : ℕ, (I (f n) : EReal)) = S
  induction S using EReal.rec with
  | bot =>
    exfalso
    have h0 : ((I (f 0) : ℝ) : EReal) ≤ ⊥ := hS ▸ le_iSup (fun n : ℕ ↦ (I (f n) : EReal)) 0
    exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
  | top => exact le_top
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    have h_lb : I g - s ∈ lowerBounds (Set.range fun n ↦ I (h n)) := by
      rintro _ ⟨n, rfl⟩
      have hfn_s : I (f n) ≤ s := by
        rw [← EReal.coe_le_coe_iff, ← hS]; exact le_iSup (fun k : ℕ ↦ (I (f k) : EReal)) n
      have hdiff_le : I g - I (f n) ≤ I (h n) := by rw [← map_sub]; exact I.mono le_sup_left
      linarith
    linarith [hI_glb.2 h_lb]

/-- **Upward Dini–Daniell comparison (two monotone sequences).** If `f g : ℕ → R` are monotone and
`⨆ n, f n z ≤ ⨆ m, g m z` in `EReal` at every `z : Z`, then
`⨆ n, I (f n) ≤ ⨆ m, I (g m)` in `EReal`. -/
theorem iSup_le_iSup_of_monotone (I : DaniellIntegral R) {f g : ℕ → R}
    (hf : Monotone f) (hg : Monotone g)
    (hle : ∀ z : Z, (⨆ n : ℕ, ((f n : Z → ℝ) z : EReal)) ≤
      ⨆ m : ℕ, ((g m : Z → ℝ) z : EReal)) :
    (⨆ n : ℕ, (I (f n) : EReal)) ≤ ⨆ m : ℕ, (I (g m) : EReal) := by
  have hIf_mono : Monotone (fun n : ℕ ↦ (I (f n) : EReal)) :=
    fun _ _ hmn ↦ EReal.coe_le_coe_iff.mpr (I.mono (hf hmn))
  refine le_of_tendsto' (tendsto_atTop_iSup hIf_mono) fun n ↦ ?_
  exact I.le_iSup_of_monotone hg fun z ↦
    (le_iSup (fun k : ℕ ↦ ((f k : Z → ℝ) z : EReal)) n).trans (hle z)

/-- **Upward Dini–Daniell well-definedness.** Two monotone sequences in `R` with equal pointwise
suprema in `EReal` have equal suprema of Daniell integrals in `EReal`. -/
theorem iSup_eq_iSup_of_monotone (I : DaniellIntegral R) {f g : ℕ → R}
    (hf : Monotone f) (hg : Monotone g)
    (heq : ∀ z : Z, (⨆ n : ℕ, ((f n : Z → ℝ) z : EReal)) =
      ⨆ m : ℕ, ((g m : Z → ℝ) z : EReal)) :
    (⨆ n : ℕ, (I (f n) : EReal)) = ⨆ m : ℕ, (I (g m) : EReal) :=
  le_antisymm (I.iSup_le_iSup_of_monotone hf hg fun z ↦ (heq z).le)
    (I.iSup_le_iSup_of_monotone hg hf fun z ↦ (heq z).ge)

end DiniDaniell

/-! ### 7. Structural and algebraic operations on Daniell integrals -/

section Operations
variable {Z X Y : Type*}

/-- Restrict a `DaniellIntegral` from `R₂` to a smaller Riesz subspace `R₁ ≤ R₂`. -/
def restrict {R₁ R₂ : RieszSubspace Z} (I : DaniellIntegral R₂) (h : R₁ ≤ R₂) :
    DaniellIntegral R₁ where
  toLinearMap :=
    { toFun := fun f ↦ I ⟨f.1, h f.2⟩
      map_add' := fun f g ↦ map_add I ⟨f.1, h f.2⟩ ⟨g.1, h g.2⟩
      map_smul' := fun r f ↦ map_smul I r ⟨f.1, h f.2⟩ }
  le_map_abs' f := I.le_map_abs ⟨f.1, h f.2⟩
  isGLB_range_of_antitone' f hf_anti hf_glb :=
    I.isGLB_range_of_antitone (f := fun n ↦ ⟨(f n).1, h (f n).2⟩)
      (fun _ _ hmn ↦ hf_anti hmn) hf_glb

@[simp] theorem restrict_apply {R₁ R₂ : RieszSubspace Z} (I : DaniellIntegral R₂) (h : R₁ ≤ R₂)
    (f : R₁) : I.restrict h f = I ⟨(f : Z → ℝ), h f.2⟩ := rfl

/-- Pull back a `DaniellIntegral` on `R : RieszSubspace Y` along `e : X ≃ Y` to `R.comap e`. -/
def comap (e : X ≃ Y) {R : RieszSubspace Y} (I : DaniellIntegral R) :
    DaniellIntegral (R.comap e) where
  toLinearMap :=
    { toFun := fun f ↦ I ⟨(f : X → ℝ) ∘ e.symm, RieszSubspace.mem_comap_equiv.mp f.2⟩
      map_add' := fun f g ↦ map_add I
        ⟨(f : X → ℝ) ∘ e.symm, RieszSubspace.mem_comap_equiv.mp f.2⟩
        ⟨(g : X → ℝ) ∘ e.symm, RieszSubspace.mem_comap_equiv.mp g.2⟩
      map_smul' := fun r f ↦ map_smul I r
        ⟨(f : X → ℝ) ∘ e.symm, RieszSubspace.mem_comap_equiv.mp f.2⟩ }
  le_map_abs' f := I.le_map_abs ⟨(f : X → ℝ) ∘ e.symm, RieszSubspace.mem_comap_equiv.mp f.2⟩
  isGLB_range_of_antitone' f hf_anti hf_glb :=
    I.isGLB_range_of_antitone
      (f := fun n ↦ ⟨(f n : X → ℝ) ∘ e.symm, RieszSubspace.mem_comap_equiv.mp (f n).2⟩)
      (fun _ _ hmn y ↦ hf_anti hmn (e.symm y)) (fun y ↦ hf_glb (e.symm y))

@[simp] theorem comap_apply (e : X ≃ Y) {R : RieszSubspace Y} (I : DaniellIntegral R)
    (f : R.comap e) :
    I.comap e f = I ⟨(f : X → ℝ) ∘ e.symm, RieszSubspace.mem_comap_equiv.mp f.2⟩ := rfl

/-- Evaluating `I.comap e` on `g ∘ e` recovers `I g`. -/
theorem comap_comp_apply (e : X ≃ Y) {R : RieszSubspace Y} (I : DaniellIntegral R) (g : R) :
    I.comap e ⟨(g : Y → ℝ) ∘ e, RieszSubspace.comp_mem_comap g.2⟩ = I g := by
  rw [comap_apply]; congr 1; ext y; simp

variable {R : RieszSubspace Z}

/-- The zero Daniell integral on `R`. -/
instance instZero : Zero (DaniellIntegral R) where
  zero := ofTendstoZero 0 (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ tendsto_const_nhds)

/-- Inhabited instance on `DaniellIntegral R` with default `0`. -/
instance instInhabited : Inhabited (DaniellIntegral R) := ⟨0⟩

/-- Pointwise sum of two Daniell integrals on `R`. -/
instance instAdd : Add (DaniellIntegral R) where
  add I J := ofTendstoZero (I.toLinearMap + J.toLinearMap)
    (fun _ hf ↦ add_nonneg (I.map_nonneg hf) (J.map_nonneg hf))
    (fun _ hf _ hlim ↦ by
      simpa using (I.tendsto_zero_of_antitone hf hlim).add (J.tendsto_zero_of_antitone hf hlim))

/-- Nonnegative scalar multiple of a Daniell integral by `c : ℝ≥0`. -/
instance instSMulNNReal : SMul ℝ≥0 (DaniellIntegral R) where
  smul c I := ofTendstoZero ((c : ℝ) • I.toLinearMap)
    (fun _ hf ↦ mul_nonneg c.2 (I.map_nonneg hf))
    (fun _ hf _ hlim ↦ by
      simpa using (I.tendsto_zero_of_antitone hf hlim).const_mul (c : ℝ))

@[simp] theorem zero_apply (f : R) : (0 : DaniellIntegral R) f = 0 := rfl

@[simp] theorem toLinearMap_zero : (0 : DaniellIntegral R).toLinearMap = 0 := rfl

@[simp] theorem add_apply (I J : DaniellIntegral R) (f : R) : (I + J) f = I f + J f := rfl

@[simp] theorem toLinearMap_add (I J : DaniellIntegral R) :
    (I + J).toLinearMap = I.toLinearMap + J.toLinearMap := rfl

@[simp] theorem smul_apply (c : ℝ≥0) (I : DaniellIntegral R) (f : R) :
    (c • I) f = (c : ℝ) * I f := rfl

@[simp] theorem toLinearMap_smul (c : ℝ≥0) (I : DaniellIntegral R) :
    (c • I).toLinearMap = (c : ℝ) • I.toLinearMap := rfl

end Operations
end DaniellIntegral

/-! ### 8. Concrete benchmark examples -/

section ConcreteExamples

/-- Point-evaluation (Dirac) Daniell integral `f ↦ f z` at `z : Z` on any `R : RieszSubspace Z`. -/
def diracDaniellIntegral {Z : Type*} (R : RieszSubspace Z) (z : Z) : DaniellIntegral R where
  toLinearMap :=
    { toFun := fun f ↦ (f : Z → ℝ) z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  le_map_abs' f := le_abs_self ((f : Z → ℝ) z)
  isGLB_range_of_antitone' _ _ hf := hf z

@[simp] theorem diracDaniellIntegral_apply {Z : Type*} (R : RieszSubspace Z) (z : Z) (f : R) :
    diracDaniellIntegral R z f = (f : Z → ℝ) z := rfl

/-- The Riesz subspace of `μ`-integrable real-valued functions `{f : Z → ℝ | Integrable f μ}`. -/
def integrableRieszSubspace {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) : RieszSubspace Z where
  carrier := {f : Z → ℝ | Integrable f μ}
  zero_mem' := integrable_zero Z ℝ μ
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r
  abs_mem' hf := hf.norm

@[simp] theorem mem_integrableRieszSubspace {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {f : Z → ℝ} : f ∈ integrableRieszSubspace μ ↔ Integrable f μ := Iff.rfl

/-- The Bochner integral `f ↦ ∫ z, f z ∂μ` as a `DaniellIntegral` on `integrableRieszSubspace μ`. -/
noncomputable def bochnerDaniellIntegral {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) :
    DaniellIntegral (integrableRieszSubspace μ) :=
  DaniellIntegral.ofTendstoZero
    { toFun := fun f ↦ ∫ z, (f : Z → ℝ) z ∂μ
      map_add' := fun f g ↦ integral_add f.2 g.2
      map_smul' := fun r f ↦ by
        simp only [RieszSubspace.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul r (f : Z → ℝ) }
    (fun _ hf ↦ integral_nonneg hf)
    (fun f hf_anti hf_nonneg hf_tendsto ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h_dom := tendsto_integral_of_dominated_convergence (fun z ↦ ‖(f 0 : Z → ℝ) z‖)
        (fun n ↦ (f n).2.1) (f 0).2.norm
        (fun n ↦ Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg n z), Real.norm_eq_abs]
          exact (hf_anti (Nat.zero_le n) z).trans (le_abs_self _))
        (Filter.Eventually.of_forall hf_tendsto)
      simpa using h_dom)

@[simp] theorem bochnerDaniellIntegral_apply {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f : integrableRieszSubspace μ) :
    bochnerDaniellIntegral μ f = ∫ z, (f : Z → ℝ) z ∂μ := rfl

/-- The Riesz subspace `C(X, ℝ)` of continuous real-valued functions on `X`. -/
def continuousRieszSubspace (X : Type*) [TopologicalSpace X] : RieszSubspace X where
  carrier := {f : X → ℝ | Continuous f}
  zero_mem' := continuous_zero
  add_mem' hf hg := hf.add hg
  smul_mem' _ _ hf := continuous_const.smul hf
  abs_mem' hf := hf.abs

@[simp] theorem mem_continuousRieszSubspace {X : Type*} [TopologicalSpace X] {f : X → ℝ} :
    f ∈ continuousRieszSubspace X ↔ Continuous f := Iff.rfl

/-- On a compact space `X` equipped with a finite measure `μ` making open sets measurable, every
continuous function `X → ℝ` is `μ`-integrable. -/
theorem continuousRieszSubspace_le_integrableRieszSubspace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] :
    continuousRieszSubspace X ≤ integrableRieszSubspace μ := by
  intro f hf; rw [mem_integrableRieszSubspace]
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf.norm).bddAbove
  exact ⟨hf.measurable.aestronglyMeasurable,
    .of_bounded (C := C) (Filter.Eventually.of_forall fun x ↦ hC ⟨x, mem_univ x, rfl⟩)⟩

/-- Integration `f ↦ ∫ x, f x ∂μ` on a compact space `X` with finite measure `μ` as a
`DaniellIntegral` on `continuousRieszSubspace X`. -/
noncomputable def continuousDaniellIntegral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    DaniellIntegral (continuousRieszSubspace X) :=
  (bochnerDaniellIntegral μ).restrict (continuousRieszSubspace_le_integrableRieszSubspace μ)

@[simp] theorem continuousDaniellIntegral_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : continuousRieszSubspace X) :
    continuousDaniellIntegral μ f = ∫ x, (f : X → ℝ) x ∂μ := rfl

end ConcreteExamples

/-! ### 9. Sharpness counterexample: positive linear functional failing Daniell continuity -/

section SharpnessCounterexample

/-- The Riesz subspace `c ⊆ (ℕ → ℝ)` of convergent real sequences. -/
def convergentSeqRieszSubspace : RieszSubspace ℕ where
  carrier := {f : ℕ → ℝ | ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by rintro _ _ ⟨L₁, h₁⟩ ⟨L₂, h₂⟩; exact ⟨L₁ + L₂, h₁.add h₂⟩
  smul_mem' := by rintro r _ ⟨L, h⟩; exact ⟨r * L, h.const_mul r⟩
  abs_mem' := by rintro _ ⟨L, h⟩; exact ⟨|L|, h.abs⟩

@[simp] theorem mem_convergentSeqRieszSubspace {f : ℕ → ℝ} :
    f ∈ convergentSeqRieszSubspace ↔ ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L) := Iff.rfl

/-- The limit functional `f ↦ lim_{n → ∞} f n` as an `ℝ`-linear map on
`convergentSeqRieszSubspace`. -/
noncomputable def limSeqLinearMap : convergentSeqRieszSubspace →ₗ[ℝ] ℝ where
  toFun f := Classical.choose f.2
  map_add' f g :=
    tendsto_nhds_unique (Classical.choose_spec (f + g).2)
      ((Classical.choose_spec f.2).add (Classical.choose_spec g.2))
  map_smul' r f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact tendsto_nhds_unique (Classical.choose_spec (r • f).2)
      ((Classical.choose_spec f.2).const_mul r)

/-- Every sequence `f ∈ convergentSeqRieszSubspace` converges to `limSeqLinearMap f`. -/
theorem tendsto_limSeqLinearMap (f : convergentSeqRieszSubspace) :
    Filter.Tendsto (f : ℕ → ℝ) Filter.atTop (nhds (limSeqLinearMap f)) := Classical.choose_spec f.2

/-- If `f ∈ convergentSeqRieszSubspace` converges to `L`, then `limSeqLinearMap f = L`. -/
theorem limSeqLinearMap_eq_of_tendsto {f : convergentSeqRieszSubspace} {L : ℝ}
    (hL : Filter.Tendsto (f : ℕ → ℝ) Filter.atTop (nhds L)) : limSeqLinearMap f = L :=
  tendsto_nhds_unique (tendsto_limSeqLinearMap f) hL

/-- `limSeqLinearMap` satisfies `I f ≤ I |f|` for all `f ∈ convergentSeqRieszSubspace`. -/
theorem le_map_abs_limSeqLinearMap (f : convergentSeqRieszSubspace) :
    limSeqLinearMap f ≤ limSeqLinearMap |f| :=
  le_of_tendsto_of_tendsto' (tendsto_limSeqLinearMap f) (tendsto_limSeqLinearMap |f|)
    fun n ↦ le_abs_self ((f : ℕ → ℝ) n)

private lemma tendsto_tailIndicator (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ if k ≤ n then (1 : ℝ) else 0) Filter.atTop (nhds 1) :=
  tendsto_atTop_of_eventually_const fun n (hn : k ≤ n) ↦ by simp [hn]

/-- **Sharpness of Daniell order continuity.** Although `limSeqLinearMap` is `ℝ`-linear and
satisfies `limSeqLinearMap f ≤ limSeqLinearMap |f|`, no `DaniellIntegral` on
`convergentSeqRieszSubspace` has underlying linear map `limSeqLinearMap`: the tail-indicator
sequence `f k n = if k ≤ n then 1 else 0` decreases pointwise to `0` while every limit equals `1`.
-/
theorem not_exists_daniellIntegral_eq_limSeqLinearMap :
    ¬ ∃ I : DaniellIntegral convergentSeqRieszSubspace, I.toLinearMap = limSeqLinearMap := by
  rintro ⟨I, hI⟩
  let tailSeq : ℕ → convergentSeqRieszSubspace := fun k ↦
    ⟨fun n ↦ if k ≤ n then 1 else 0, 1, tendsto_tailIndicator k⟩
  have h_anti : Antitone tailSeq := by
    intro k₁ k₂ hk n; change (if k₂ ≤ n then (1 : ℝ) else 0) ≤ if k₁ ≤ n then 1 else 0
    split_ifs with h₂ h₁
    · exact le_rfl
    · exact absurd (hk.trans h₂) h₁
    · exact zero_le_one
    · exact le_rfl
  have h_glb : ∀ n : ℕ, IsGLB (Set.range fun k ↦ (tailSeq k : ℕ → ℝ) n) 0 := by
    intro n; refine ⟨?_, fun c hc ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩; change 0 ≤ if k ≤ n then (1 : ℝ) else 0; split_ifs <;> linarith
    · have h0 : c ≤ (tailSeq (n + 1) : ℕ → ℝ) n := hc ⟨n + 1, rfl⟩
      change c ≤ if n + 1 ≤ n then (1 : ℝ) else 0 at h0; simpa [Nat.not_succ_le_self n] using h0
  have hI_one : ∀ k : ℕ, I (tailSeq k) = 1 := fun k ↦ by
    rw [show I (tailSeq k) = limSeqLinearMap (tailSeq k) from
      congrArg (fun L : convergentSeqRieszSubspace →ₗ[ℝ] ℝ ↦ L (tailSeq k)) hI]
    exact limSeqLinearMap_eq_of_tendsto (tendsto_tailIndicator k)
  have hI_glb := I.isGLB_range_of_antitone h_anti h_glb
  linarith [show (1 : ℝ) ≤ 0 from hI_glb.2 fun _ ⟨k, hk⟩ ↦ hk ▸ (hI_one k).ge]

end SharpnessCounterexample

end MeasureTheory
