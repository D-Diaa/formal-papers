module

public import PaperLib.RingTheory.RotaBaxter.DendriformIdeal
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotient Dendriform Algebras, First Isomorphism Theorem, and Witnesses

This module develops quotient dendriform algebras, homomorphism kernels and images, the
First Isomorphism Theorem, compatibility with ring/algebra quotients, and concrete nontrivial
realizations and sharpness counterexamples:

- **Quotient dendriform algebras and universal property**: `DendriformAlgebra.quotient` via
  `Submodule.liftQ` and `DendriformAlgebra.ofIsDendriformPair`, canonical surjection
  `RotaBaxter.DendriformIdeal.mkHom`, and universal factorization
  `RotaBaxter.DendriformIdeal.liftHom`.
- **Kernel ideals, image subalgebras, and the First Isomorphism Theorem**: `DendriformHom.ker`,
  `DendriformHom.isDendriformIdeal_ker`, `DendriformHom.rangeDendriformAlgebra`, and the
  isomorphism `DendriformHom.quotientKerEquivRange` (with bundled inverse homomorphisms
  `DendriformHom.quotientKerEquivRangeHom` and `DendriformHom.quotientKerEquivRangeSymmHom`)
  together with `DendriformHom.quotientKerEquivOfSurjective`.
- **Associative quotient-ring compatibility**: when `D.totalMul = LinearMap.mul R A` and
  `I : Ideal A` satisfies `RotaBaxter.IsDendriformIdeal D (I.restrictScalars R)`,
  `(D.quotient hI).totalMul = LinearMap.mul R (A ⧸ I)` and `Ideal.Quotient.mkₐ R I` is a
  dendriform homomorphism.
- **Concrete `[Nontrivial]` realizations and sharpness witnesses**: positive dendriform ideals
  `RotaBaxter.fstKerSubmodule` and `RotaBaxter.sndKerSubmodule` vs diagonal failure
  `RotaBaxter.diagSubmodule` on `Prod.fstProjDendriformAlgebra R`, orthogonal-idempotent
  `Ideal.Quotient` compatibility on `RotaBaxter.idempDendriformAlgebra R`, and
  `RotaBaxter.twoFourSubmodule` on `RotaBaxter.shiftNilDendriformAlgebra` over $\mathbb{Z}$
  showing `RotaBaxter.IsOpIdeal D.totalMul M` does not imply `RotaBaxter.IsDendriformIdeal D M`.

## Main declarations

- `DendriformAlgebra.quotient`, `RotaBaxter.DendriformIdeal.mkHom`,
  `RotaBaxter.DendriformIdeal.liftHom`.
- `DendriformHom.ker`, `DendriformHom.kerIdeal`, `DendriformHom.range`,
  `DendriformHom.rangeDendriformAlgebra`, `DendriformHom.rangeRestrict`,
  `DendriformHom.rangeSubtype`, `DendriformHom.quotientKerEquivRange`,
  `DendriformHom.quotientKerEquivRangeHom`, `DendriformHom.quotientKerEquivRangeSymmHom`,
  `DendriformHom.quotientKerEquivOfSurjective`.
- `DendriformAlgebra.quotient_totalMul_eq_mul`, `RotaBaxter.DendriformIdeal.isDendriformHom_mkₐ`,
  `RotaBaxter.DendriformIdeal.mkAlgHom`.
- `RotaBaxter.fstKerSubmodule`, `RotaBaxter.sndKerSubmodule`, `RotaBaxter.diagSubmodule`,
  `RotaBaxter.idempDendriformAlgebra`, `RotaBaxter.shiftNilDendriformAlgebra`,
  `RotaBaxter.twoFourSubmodule`.
-/

@[expose] public section

open RotaBaxter

/-! ### 1. Quotient dendriform algebras and universal property -/

section DendriformQuotient

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

theorem RotaBaxter.IsDendriformIdeal.isDendriformPair_quotOp {D : DendriformAlgebra R A}
    {M : Submodule R A} (hM : IsDendriformIdeal D M) :
    IsDendriformPair hM.1.quotOp hM.2.quotOp := by
  rw [isDendriformPair_iff]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · induction x, y, z using Quotient.inductionOn₃' with | _ a b c =>
      simp only [Submodule.Quotient.mk''_eq_mk, IsOpIdeal.quotOp_mk, ← Submodule.Quotient.mk_add]
      exact congrArg Submodule.Quotient.mk (D.prec_prec a b c)
  · induction x, y, z using Quotient.inductionOn₃' with | _ a b c =>
      simp only [Submodule.Quotient.mk''_eq_mk, IsOpIdeal.quotOp_mk]
      exact congrArg Submodule.Quotient.mk (D.prec_succ a b c)
  · induction x, y, z using Quotient.inductionOn₃' with | _ a b c =>
      simp only [Submodule.Quotient.mk''_eq_mk, IsOpIdeal.quotOp_mk, ← Submodule.Quotient.mk_add]
      exact congrArg Submodule.Quotient.mk (D.succ_succ a b c)

namespace DendriformAlgebra

/-- Quotient dendriform algebra structure on $A / M$ for a dendriform ideal $M \le A$,
constructed via `Submodule.liftQ` and `DendriformAlgebra.ofIsDendriformPair`. -/
def quotient (D : DendriformAlgebra R A) {M : Submodule R A} (hM : IsDendriformIdeal D M) :
    DendriformAlgebra R (A ⧸ M) :=
  ofIsDendriformPair hM.1.quotOp hM.2.quotOp hM.isDendriformPair_quotOp

theorem quotient_def (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) :
    D.quotient hM = ofIsDendriformPair hM.1.quotOp hM.2.quotOp hM.isDendriformPair_quotOp := rfl

theorem quotient_prec (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) : (D.quotient hM).prec = hM.1.quotOp := rfl

theorem quotient_succ (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) : (D.quotient hM).succ = hM.2.quotOp := rfl

@[simp, grind =]
theorem quotient_prec_mk (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) (x y : A) :
    (D.quotient hM).prec (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (D.prec x y) := rfl

@[simp, grind =]
theorem quotient_succ_mk (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) (x y : A) :
    (D.quotient hM).succ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (D.succ x y) := rfl

@[simp, grind =]
theorem quotient_totalMul_mk (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) (x y : A) :
    (D.quotient hM).totalMul (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (D.totalMul x y) := by
  rw [totalMul_apply, quotient_prec_mk, quotient_succ_mk, ← Submodule.Quotient.mk_add,
    ← totalMul_apply]

theorem quotient_totalMul (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) :
    (D.quotient hM).totalMul = hM.isOpIdeal_totalMul.quotOp := by
  ext a b
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, quotient_totalMul_mk, IsOpIdeal.quotOp_mk]

end DendriformAlgebra

namespace RotaBaxter.DendriformIdeal

/-- Canonical surjective dendriform quotient homomorphism $D \to D / M$. -/
def mkHom (D : DendriformAlgebra R A) {M : Submodule R A} (hM : IsDendriformIdeal D M) :
    DendriformHom D (D.quotient hM) where
  toLinearMap := M.mkQ
  map_prec' _ _ := rfl
  map_succ' _ _ := rfl

theorem mkHom_def (D : DendriformAlgebra R A) {M : Submodule R A} (hM : IsDendriformIdeal D M) :
    mkHom D hM = ⟨M.mkQ, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem toLinearMap_mkHom (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) : (mkHom D hM).toLinearMap = M.mkQ := rfl

@[simp, grind =]
theorem mkHom_apply (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) (x : A) : mkHom D hM x = Submodule.Quotient.mk x := rfl

theorem mkHom_surjective (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) : Function.Surjective (mkHom D hM) := M.mkQ_surjective

/-- Universal lift of a dendriform homomorphism $f : D \to D_2$ vanishing on $M$ to
$D / M \to D_2$. -/
def liftHom (D : DendriformAlgebra R A) {M : Submodule R A} (hM : IsDendriformIdeal D M)
    {B : Type*} [AddCommGroup B] [Module R B] {D₂ : DendriformAlgebra R B}
    (f : DendriformHom D D₂) (hf : M ≤ LinearMap.ker f.toLinearMap) :
    DendriformHom (D.quotient hM) D₂ where
  toLinearMap := M.liftQ f.toLinearMap hf
  map_prec' x y := by
    induction x, y using Quotient.inductionOn₂' with | _ a b => exact f.map_prec a b
  map_succ' x y := by
    induction x, y using Quotient.inductionOn₂' with | _ a b => exact f.map_succ a b

theorem liftHom_def (D : DendriformAlgebra R A) {M : Submodule R A} (hM : IsDendriformIdeal D M)
    {B : Type*} [AddCommGroup B] [Module R B] {D₂ : DendriformAlgebra R B}
    (f : DendriformHom D D₂) (hf : M ≤ LinearMap.ker f.toLinearMap) :
    (liftHom D hM f hf).toLinearMap = M.liftQ f.toLinearMap hf := rfl

@[simp, grind =]
theorem toLinearMap_liftHom (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) {B : Type*} [AddCommGroup B] [Module R B]
    {D₂ : DendriformAlgebra R B} (f : DendriformHom D D₂)
    (hf : M ≤ LinearMap.ker f.toLinearMap) :
    (liftHom D hM f hf).toLinearMap = M.liftQ f.toLinearMap hf := rfl

@[simp, grind =]
theorem liftHom_mk (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) {B : Type*} [AddCommGroup B] [Module R B]
    {D₂ : DendriformAlgebra R B} (f : DendriformHom D D₂)
    (hf : M ≤ LinearMap.ker f.toLinearMap) (x : A) :
    liftHom D hM f hf (Submodule.Quotient.mk x) = f x := rfl

@[simp, grind =]
theorem liftHom_comp_mkHom (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) {B : Type*} [AddCommGroup B] [Module R B]
    {D₂ : DendriformAlgebra R B} (f : DendriformHom D D₂)
    (hf : M ≤ LinearMap.ker f.toLinearMap) :
    (liftHom D hM f hf).comp (mkHom D hM) = f := by
  ext x; simp only [DendriformHom.comp_apply, mkHom_apply, liftHom_mk]

theorem hom_qext (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) {B : Type*} [AddCommGroup B] [Module R B]
    {D₂ : DendriformAlgebra R B} {g₁ g₂ : DendriformHom (D.quotient hM) D₂}
    (h : g₁.comp (mkHom D hM) = g₂.comp (mkHom D hM)) : g₁ = g₂ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ a => exact DFunLike.congr_fun h a

theorem liftHom_unique (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) {B : Type*} [AddCommGroup B] [Module R B]
    {D₂ : DendriformAlgebra R B} (f : DendriformHom D D₂)
    (hf : M ≤ LinearMap.ker f.toLinearMap) (g : DendriformHom (D.quotient hM) D₂)
    (hg : g.comp (mkHom D hM) = f) : g = liftHom D hM f hf :=
  hom_qext D hM (hg.trans (liftHom_comp_mkHom D hM f hf).symm)

theorem liftHom_surjective_iff (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) {B : Type*} [AddCommGroup B] [Module R B]
    {D₂ : DendriformAlgebra R B} (f : DendriformHom D D₂)
    (hf : M ≤ LinearMap.ker f.toLinearMap) :
    Function.Surjective (liftHom D hM f hf) ↔ Function.Surjective f := by
  refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
  · rcases h b with ⟨q, rfl⟩
    induction q using Submodule.Quotient.induction_on with
    | _ a => exact ⟨a, rfl⟩
  · rcases h b with ⟨a, rfl⟩; exact ⟨Submodule.Quotient.mk a, rfl⟩

end RotaBaxter.DendriformIdeal

end DendriformQuotient

/-! ### 2. Kernels, images, and the First Isomorphism Theorem -/

section DendriformHomKernelRange

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B] {D₁ : DendriformAlgebra R A} {D₂ : DendriformAlgebra R B}

namespace DendriformHom

/-- Kernel submodule of a dendriform algebra homomorphism. -/
def ker (f : DendriformHom D₁ D₂) : Submodule R A := LinearMap.ker f.toLinearMap

theorem ker_def (f : DendriformHom D₁ D₂) : f.ker = LinearMap.ker f.toLinearMap := rfl

@[simp, grind =]
theorem mem_ker (f : DendriformHom D₁ D₂) (x : A) : x ∈ f.ker ↔ f x = 0 := Iff.rfl

/-- The kernel of any dendriform homomorphism $f : D_1 \to D_2$ is a dendriform ideal of $D_1$. -/
theorem isDendriformIdeal_ker (f : DendriformHom D₁ D₂) : IsDendriformIdeal D₁ f.ker :=
  ⟨isOpIdeal_ker f.map_prec, isOpIdeal_ker f.map_succ⟩

/-- Bundled kernel dendriform ideal of a dendriform homomorphism. -/
def kerIdeal (f : DendriformHom D₁ D₂) : DendriformIdeal D₁ :=
  DendriformIdeal.ofIsDendriformIdeal f.ker f.isDendriformIdeal_ker

@[simp, grind =]
theorem toSubmodule_kerIdeal (f : DendriformHom D₁ D₂) : f.kerIdeal.toSubmodule = f.ker := rfl

/-- Image submodule of a dendriform algebra homomorphism. -/
def range (f : DendriformHom D₁ D₂) : Submodule R B := LinearMap.range f.toLinearMap

theorem range_def (f : DendriformHom D₁ D₂) : f.range = LinearMap.range f.toLinearMap := rfl

@[simp, grind =]
theorem mem_range (f : DendriformHom D₁ D₂) (y : B) : y ∈ f.range ↔ ∃ x : A, f x = y := Iff.rfl

theorem range_prec_mem (f : DendriformHom D₁ D₂) {y₁ y₂ : B}
    (hy₁ : y₁ ∈ f.range) (hy₂ : y₂ ∈ f.range) : D₂.prec y₁ y₂ ∈ f.range := by
  rcases hy₁ with ⟨x₁, rfl⟩; rcases hy₂ with ⟨x₂, rfl⟩; exact ⟨D₁.prec x₁ x₂, f.map_prec x₁ x₂⟩

theorem range_succ_mem (f : DendriformHom D₁ D₂) {y₁ y₂ : B}
    (hy₁ : y₁ ∈ f.range) (hy₂ : y₂ ∈ f.range) : D₂.succ y₁ y₂ ∈ f.range := by
  rcases hy₁ with ⟨x₁, rfl⟩; rcases hy₂ with ⟨x₂, rfl⟩; exact ⟨D₁.succ x₁ x₂, f.map_succ x₁ x₂⟩

/-- Induced dendriform algebra structure on the image submodule `f.range`. -/
def rangeDendriformAlgebra (f : DendriformHom D₁ D₂) : DendriformAlgebra R f.range :=
  let rp : f.range →ₗ[R] f.range →ₗ[R] f.range :=
    LinearMap.mk₂ R (fun x y ↦ ⟨D₂.prec x.1 y.1, f.range_prec_mem x.2 y.2⟩)
      (fun x₁ x₂ y ↦ Subtype.ext (D₂.prec.map_add₂ x₁.1 x₂.1 y.1))
      (fun r x y ↦ Subtype.ext (D₂.prec.map_smul₂ r x.1 y.1))
      (fun x y₁ y₂ ↦ Subtype.ext ((D₂.prec x.1).map_add y₁.1 y₂.1))
      (fun r x y ↦ Subtype.ext ((D₂.prec x.1).map_smul r y.1))
  let rs : f.range →ₗ[R] f.range →ₗ[R] f.range :=
    LinearMap.mk₂ R (fun x y ↦ ⟨D₂.succ x.1 y.1, f.range_succ_mem x.2 y.2⟩)
      (fun x₁ x₂ y ↦ Subtype.ext (D₂.succ.map_add₂ x₁.1 x₂.1 y.1))
      (fun r x y ↦ Subtype.ext (D₂.succ.map_smul₂ r x.1 y.1))
      (fun x y₁ y₂ ↦ Subtype.ext ((D₂.succ x.1).map_add y₁.1 y₂.1))
      (fun r x y ↦ Subtype.ext ((D₂.succ x.1).map_smul r y.1))
  DendriformAlgebra.ofIsDendriformPair rp rs <| by
    rw [isDendriformPair_iff]
    refine ⟨fun x y z ↦ Subtype.ext (D₂.prec_prec x.1 y.1 z.1),
      fun x y z ↦ Subtype.ext (D₂.prec_succ x.1 y.1 z.1),
      fun x y z ↦ Subtype.ext (D₂.succ_succ x.1 y.1 z.1)⟩

@[simp, grind =]
theorem coe_rangeDendriformAlgebra_prec (f : DendriformHom D₁ D₂) (x y : f.range) :
    (f.rangeDendriformAlgebra.prec x y : B) = D₂.prec x.1 y.1 := rfl

@[simp, grind =]
theorem coe_rangeDendriformAlgebra_succ (f : DendriformHom D₁ D₂) (x y : f.range) :
    (f.rangeDendriformAlgebra.succ x y : B) = D₂.succ x.1 y.1 := rfl

/-- Corestriction of $f : D_1 \to D_2$ to its image `f.rangeDendriformAlgebra`. -/
def rangeRestrict (f : DendriformHom D₁ D₂) : DendriformHom D₁ f.rangeDendriformAlgebra where
  toLinearMap := f.toLinearMap.rangeRestrict
  map_prec' x y := Subtype.ext (f.map_prec x y)
  map_succ' x y := Subtype.ext (f.map_succ x y)

@[simp, grind =]
theorem coe_rangeRestrict_apply (f : DendriformHom D₁ D₂) (x : A) :
    (f.rangeRestrict x : B) = f x := rfl

/-- Inclusion of `f.rangeDendriformAlgebra` into $D_2$. -/
def rangeSubtype (f : DendriformHom D₁ D₂) : DendriformHom f.rangeDendriformAlgebra D₂ where
  toLinearMap := f.range.subtype
  map_prec' _ _ := rfl
  map_succ' _ _ := rfl

@[simp, grind =]
theorem rangeSubtype_apply (f : DendriformHom D₁ D₂) (y : f.range) : f.rangeSubtype y = y.1 := rfl

@[simp, grind =]
theorem rangeSubtype_comp_rangeRestrict (f : DendriformHom D₁ D₂) :
    f.rangeSubtype.comp f.rangeRestrict = f := by
  ext x; simp only [comp_apply, rangeSubtype_apply, coe_rangeRestrict_apply]

end DendriformHom

end DendriformHomKernelRange

section DendriformFirstIso

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] {D₁ : DendriformAlgebra R A} {D₂ : DendriformAlgebra R B}

namespace RotaBaxter.DendriformIdeal

@[simp, grind =]
theorem ker_mkHom (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) : (mkHom D hM).ker = M := by
  rw [DendriformHom.ker_def, toLinearMap_mkHom, Submodule.ker_mkQ]

theorem liftHom_injective_iff (D : DendriformAlgebra R A) {M : Submodule R A}
    (hM : IsDendriformIdeal D M) (f : DendriformHom D D₂)
    (hf : M ≤ LinearMap.ker f.toLinearMap) :
    Function.Injective (liftHom D hM f hf) ↔ f.ker = M := by
  refine ⟨fun hinj ↦ le_antisymm (fun x hx ↦ ?_) hf, fun hk ↦ ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero (p := M)]
    exact hinj (by simpa [DendriformHom.mem_ker] using hx)
  · have hinj : Function.Injective (liftHom D hM f hf).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, toLinearMap_liftHom]
      exact Submodule.ker_liftQ_eq_bot M f.toLinearMap hf hk.le
    exact hinj

end RotaBaxter.DendriformIdeal

namespace DendriformHom

/-- First isomorphism theorem for dendriform algebras: linear equivalence $A / \ker(f) \simeq_R
\mathrm{im}(f)$ compatible with both dendriform operations. -/
noncomputable def quotientKerEquivRange (f : DendriformHom D₁ D₂) :
    (A ⧸ f.ker) ≃ₗ[R] f.range := LinearMap.quotKerEquivRange f.toLinearMap

theorem quotientKerEquivRange_def (f : DendriformHom D₁ D₂) :
    f.quotientKerEquivRange = LinearMap.quotKerEquivRange f.toLinearMap := rfl

@[simp, grind =]
theorem quotientKerEquivRange_apply_mk (f : DendriformHom D₁ D₂) (x : A) :
    (f.quotientKerEquivRange (Submodule.Quotient.mk x) : B) = f x := rfl

@[simp, grind =]
theorem quotientKerEquivRange_symm_apply_image (f : DendriformHom D₁ D₂) (x : A)
    (h : f x ∈ f.range) :
    f.quotientKerEquivRange.symm ⟨f x, h⟩ = Submodule.Quotient.mk x :=
  LinearMap.quotKerEquivRange_symm_apply_image f.toLinearMap x h

@[simp, grind =]
theorem quotientKerEquivRange_prec (f : DendriformHom D₁ D₂) (x y : A ⧸ f.ker) :
    f.quotientKerEquivRange ((D₁.quotient f.isDendriformIdeal_ker).prec x y) =
      f.rangeDendriformAlgebra.prec (f.quotientKerEquivRange x) (f.quotientKerEquivRange y) := by
  induction x, y using Quotient.inductionOn₂' with | _ a b =>
    apply Subtype.ext
    simp only [Submodule.Quotient.mk''_eq_mk, DendriformAlgebra.quotient_prec_mk,
      quotientKerEquivRange_apply_mk, coe_rangeDendriformAlgebra_prec, f.map_prec]

@[simp, grind =]
theorem quotientKerEquivRange_succ (f : DendriformHom D₁ D₂) (x y : A ⧸ f.ker) :
    f.quotientKerEquivRange ((D₁.quotient f.isDendriformIdeal_ker).succ x y) =
      f.rangeDendriformAlgebra.succ (f.quotientKerEquivRange x) (f.quotientKerEquivRange y) := by
  induction x, y using Quotient.inductionOn₂' with | _ a b =>
    apply Subtype.ext
    simp only [Submodule.Quotient.mk''_eq_mk, DendriformAlgebra.quotient_succ_mk,
      quotientKerEquivRange_apply_mk, coe_rangeDendriformAlgebra_succ, f.map_succ]

theorem isDendriformHom_quotientKerEquivRange (f : DendriformHom D₁ D₂) :
    IsDendriformHom (D₁.quotient f.isDendriformIdeal_ker).prec
      (D₁.quotient f.isDendriformIdeal_ker).succ
      f.rangeDendriformAlgebra.prec f.rangeDendriformAlgebra.succ
      f.quotientKerEquivRange.toLinearMap := by
  rw [isDendriformHom_iff]
  exact ⟨f.quotientKerEquivRange_prec, f.quotientKerEquivRange_succ⟩

theorem isDendriformHom_quotientKerEquivRange_symm (f : DendriformHom D₁ D₂) :
    IsDendriformHom f.rangeDendriformAlgebra.prec f.rangeDendriformAlgebra.succ
      (D₁.quotient f.isDendriformIdeal_ker).prec (D₁.quotient f.isDendriformIdeal_ker).succ
      f.quotientKerEquivRange.symm.toLinearMap := by
  rw [isDendriformHom_iff]
  refine ⟨fun x y ↦ f.quotientKerEquivRange.injective ?_,
    fun x y ↦ f.quotientKerEquivRange.injective ?_⟩
  · simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, quotientKerEquivRange_prec]
  · simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, quotientKerEquivRange_succ]

/-- Bundled dendriform homomorphism $D_1 / \ker(f) \to \mathrm{im}(f)$ via
`DendriformIdeal.liftHom`. -/
def quotientKerEquivRangeHom (f : DendriformHom D₁ D₂) :
    DendriformHom (D₁.quotient f.isDendriformIdeal_ker) f.rangeDendriformAlgebra :=
  DendriformIdeal.liftHom D₁ f.isDendriformIdeal_ker f.rangeRestrict fun x hx ↦ by
    rw [LinearMap.mem_ker]; exact Subtype.ext hx

/-- Bundled inverse dendriform homomorphism $\mathrm{im}(f) \to D_1 / \ker(f)$. -/
noncomputable def quotientKerEquivRangeSymmHom (f : DendriformHom D₁ D₂) :
    DendriformHom f.rangeDendriformAlgebra (D₁.quotient f.isDendriformIdeal_ker) :=
  ofIsDendriformHom f.quotientKerEquivRange.symm.toLinearMap
    f.isDendriformHom_quotientKerEquivRange_symm

@[simp, grind =]
theorem toLinearMap_quotientKerEquivRangeHom (f : DendriformHom D₁ D₂) :
    f.quotientKerEquivRangeHom.toLinearMap = f.quotientKerEquivRange.toLinearMap := by
  ext a; rfl

@[simp, grind =]
theorem quotientKerEquivRangeSymmHom_comp_quotientKerEquivRangeHom (f : DendriformHom D₁ D₂) :
    f.quotientKerEquivRangeSymmHom.comp f.quotientKerEquivRangeHom =
      DendriformHom.id (D₁.quotient f.isDendriformIdeal_ker) := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ a =>
    have hx : f.quotientKerEquivRangeHom (Submodule.Quotient.mk a) =
        f.quotientKerEquivRange (Submodule.Quotient.mk a) := by
      rw [← toLinearMap_apply, toLinearMap_quotientKerEquivRangeHom]; rfl
    simp only [comp_apply, id_apply, quotientKerEquivRangeSymmHom, ofIsDendriformHom_apply,
      LinearEquiv.coe_coe, hx, LinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem quotientKerEquivRangeHom_comp_quotientKerEquivRangeSymmHom (f : DendriformHom D₁ D₂) :
    f.quotientKerEquivRangeHom.comp f.quotientKerEquivRangeSymmHom =
      DendriformHom.id f.rangeDendriformAlgebra := by
  ext x
  have h1 : f.quotientKerEquivRangeHom (f.quotientKerEquivRangeSymmHom x) =
      f.quotientKerEquivRange (f.quotientKerEquivRange.symm x) := by
    rw [← toLinearMap_apply, toLinearMap_quotientKerEquivRangeHom]; rfl
  simp only [comp_apply, id_apply, h1, LinearEquiv.apply_symm_apply]

/-- First isomorphism theorem for a surjective dendriform homomorphism $f : D_1 \to D_2$. -/
noncomputable def quotientKerEquivOfSurjective (f : DendriformHom D₁ D₂)
    (hf : Function.Surjective f) : (A ⧸ f.ker) ≃ₗ[R] B :=
  LinearMap.quotKerEquivOfSurjective f.toLinearMap hf

@[simp, grind =]
theorem quotientKerEquivOfSurjective_apply_mk (f : DendriformHom D₁ D₂)
    (hf : Function.Surjective f) (x : A) :
    f.quotientKerEquivOfSurjective hf (Submodule.Quotient.mk x) = f x := rfl

theorem isDendriformHom_quotientKerEquivOfSurjective (f : DendriformHom D₁ D₂)
    (hf : Function.Surjective f) :
    IsDendriformHom (D₁.quotient f.isDendriformIdeal_ker).prec
      (D₁.quotient f.isDendriformIdeal_ker).succ D₂.prec D₂.succ
      (f.quotientKerEquivOfSurjective hf).toLinearMap := by
  rw [isDendriformHom_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · induction x, y using Quotient.inductionOn₂' with | _ a b =>
      simp only [Submodule.Quotient.mk''_eq_mk, LinearEquiv.coe_coe,
        DendriformAlgebra.quotient_prec_mk, quotientKerEquivOfSurjective_apply_mk, f.map_prec]
  · induction x, y using Quotient.inductionOn₂' with | _ a b =>
      simp only [Submodule.Quotient.mk''_eq_mk, LinearEquiv.coe_coe,
        DendriformAlgebra.quotient_succ_mk, quotientKerEquivOfSurjective_apply_mk, f.map_succ]

end DendriformHom

end DendriformFirstIso

/-! ### 3. Compatibility with `Ideal.Quotient` and `Ideal.Quotient.mkₐ` -/

section IdealQuotientCompat

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- When $A$ is a unital associative $R$-algebra with `D.totalMul = LinearMap.mul R A` and
$I \le A$ is a two-sided ideal that is a dendriform ideal of $D$, the total associative product on
`D.quotient hI` coincides with multiplication on the quotient ring `A ⧸ I`. -/
theorem DendriformAlgebra.quotient_totalMul_eq_mul {D : DendriformAlgebra R A}
    (hD : D.totalMul = LinearMap.mul R A) {I : Ideal A} [I.IsTwoSided]
    (hI : IsDendriformIdeal D (I.restrictScalars R)) :
    (D.quotient hI).totalMul = LinearMap.mul R (A ⧸ I) := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  induction x, y using Quotient.inductionOn₂' with | _ a b =>
    have h1 : (D.quotient hI).totalMul (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
        Submodule.Quotient.mk (a * b) := by
      rw [DendriformAlgebra.quotient_totalMul_mk, hD, LinearMap.mul_apply']
    have h2 : LinearMap.mul R (A ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) =
        Ideal.Quotient.mk I (a * b) := by
      rw [LinearMap.mul_apply', ← map_mul]
    exact h1.trans h2.symm

namespace RotaBaxter

/-- If `I : Ideal A` is a two-sided ideal with `IsDendriformIdeal D (I.restrictScalars R)`, then
`Ideal.Quotient.mkₐ R I` satisfies `IsDendriformHom`. -/
theorem DendriformIdeal.isDendriformHom_mkₐ {D : DendriformAlgebra R A}
    (I : Ideal A) [I.IsTwoSided] (hI : IsDendriformIdeal D (I.restrictScalars R)) :
    IsDendriformHom D.prec D.succ (D.quotient hI).prec (D.quotient hI).succ
      (Ideal.Quotient.mkₐ R I).toLinearMap :=
  (isDendriformHom_iff).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `Ideal.Quotient.mkₐ R I` bundled as a `DendriformHom D (D.quotient hI)`. -/
def DendriformIdeal.mkAlgHom (D : DendriformAlgebra R A) (I : Ideal A) [I.IsTwoSided]
    (hI : IsDendriformIdeal D (I.restrictScalars R)) : DendriformHom D (D.quotient hI) :=
  DendriformHom.ofIsDendriformHom (Ideal.Quotient.mkₐ R I).toLinearMap
    (DendriformIdeal.isDendriformHom_mkₐ I hI)

@[simp, grind =]
theorem DendriformIdeal.toLinearMap_mkAlgHom (D : DendriformAlgebra R A) (I : Ideal A)
    [I.IsTwoSided] (hI : IsDendriformIdeal D (I.restrictScalars R)) :
    (DendriformIdeal.mkAlgHom D I hI).toLinearMap = (Ideal.Quotient.mkₐ R I).toLinearMap := rfl

@[simp, grind =]
theorem DendriformIdeal.mkAlgHom_apply (D : DendriformAlgebra R A) (I : Ideal A)
    [I.IsTwoSided] (hI : IsDendriformIdeal D (I.restrictScalars R)) (x : A) :
    DendriformIdeal.mkAlgHom D I hI x = Ideal.Quotient.mk I x := rfl

theorem DendriformIdeal.mkAlgHom_eq_mkHom (D : DendriformAlgebra R A) (I : Ideal A)
    [I.IsTwoSided] (hI : IsDendriformIdeal D (I.restrictScalars R)) :
    DendriformIdeal.mkAlgHom D I hI = DendriformIdeal.mkHom D hI := by
  ext x; rfl

end RotaBaxter

end IdealQuotientCompat

/-! ### 4. `[Nontrivial]` realizations and sharpness witnesses -/

namespace RotaBaxter

section CommRing

open Prod

variable (R : Type*) [CommRing R]

/-- Kernel of the first coordinate projection on $R \times R$: $\{x \in R \times R \mid x_1 = 0\}$.
-/
def fstKerSubmodule : Submodule R (R × R) := LinearMap.ker (LinearMap.fst R R R)

@[simp, grind =]
theorem mem_fstKerSubmodule (x : R × R) : x ∈ fstKerSubmodule R ↔ x.1 = 0 := Iff.rfl

/-- Kernel of the second coordinate projection on $R \times R$: $\{x \in R \times R \mid x_2 = 0\}$.
-/
def sndKerSubmodule : Submodule R (R × R) := LinearMap.ker (LinearMap.snd R R R)

@[simp, grind =]
theorem mem_sndKerSubmodule (x : R × R) : x ∈ sndKerSubmodule R ↔ x.2 = 0 := Iff.rfl

/-- Diagonal submodule of $R \times R$: $\{x \in R \times R \mid x_1 = x_2\}$. -/
def diagSubmodule : Submodule R (R × R) :=
  LinearMap.eqLocus (LinearMap.fst R R R) (LinearMap.snd R R R)

@[simp, grind =]
theorem mem_diagSubmodule (x : R × R) : x ∈ diagSubmodule R ↔ x.1 = x.2 := Iff.rfl

/-- `RotaBaxter.fstKerSubmodule R` is a dendriform ideal of `Prod.fstProjDendriformAlgebra R`. -/
theorem isDendriformIdeal_fstKerSubmodule :
    IsDendriformIdeal (fstProjDendriformAlgebra R) (fstKerSubmodule R) := by
  rw [isDendriformIdeal_iff]
  refine ⟨fun a _ _ ↦ ?_, fun _ _ a ↦ ?_, fun a m hm ↦ ?_, fun m hm a ↦ ?_⟩
  · rw [fstProjDendriformAlgebra_prec_apply, mem_fstKerSubmodule]
  · rw [fstProjDendriformAlgebra_prec_apply, mem_fstKerSubmodule]
  · rw [mem_fstKerSubmodule] at hm; rw [fstProjDendriformAlgebra_succ_apply, mem_fstKerSubmodule,
      hm, mul_zero]
  · rw [mem_fstKerSubmodule] at hm; rw [fstProjDendriformAlgebra_succ_apply, mem_fstKerSubmodule,
      hm, zero_mul]

/-- `RotaBaxter.sndKerSubmodule R` is a dendriform ideal of `Prod.fstProjDendriformAlgebra R`. -/
theorem isDendriformIdeal_sndKerSubmodule :
    IsDendriformIdeal (fstProjDendriformAlgebra R) (sndKerSubmodule R) := by
  rw [isDendriformIdeal_iff]
  refine ⟨fun a m hm ↦ ?_, fun m hm a ↦ ?_, fun a _ _ ↦ ?_, fun _ _ a ↦ ?_⟩
  · rw [mem_sndKerSubmodule] at hm; rw [fstProjDendriformAlgebra_prec_apply, mem_sndKerSubmodule,
      hm, mul_zero, neg_zero]
  · rw [mem_sndKerSubmodule] at hm; rw [fstProjDendriformAlgebra_prec_apply, mem_sndKerSubmodule,
      hm, zero_mul, neg_zero]
  · rw [fstProjDendriformAlgebra_succ_apply, mem_sndKerSubmodule]
  · rw [fstProjDendriformAlgebra_succ_apply, mem_sndKerSubmodule]

/-- Bundled `DendriformIdeal` given by `{x | x.1 = 0}` on `Prod.fstProjDendriformAlgebra R`. -/
def fstKerDendriformIdeal : DendriformIdeal (fstProjDendriformAlgebra R) :=
  DendriformIdeal.ofIsDendriformIdeal (fstKerSubmodule R) (isDendriformIdeal_fstKerSubmodule R)

/-- Bundled `DendriformIdeal` given by `{x | x.2 = 0}` on `Prod.fstProjDendriformAlgebra R`. -/
def sndKerDendriformIdeal : DendriformIdeal (fstProjDendriformAlgebra R) :=
  DendriformIdeal.ofIsDendriformIdeal (sndKerSubmodule R) (isDendriformIdeal_sndKerSubmodule R)

/-- Orthogonal-idempotent dendriform algebra on $R \times R$ with $x \prec y = (x_1 y_1, 0)$ and
$x \succ y = (0, x_2 y_2)$, whose `totalMul` equals `LinearMap.mul R (R × R)`. -/
def idempDendriformAlgebra : DendriformAlgebra R (R × R) :=
  DendriformAlgebra.ofIsDendriformPair (fstProjSucc R) (-fstProjPrec R) <| by
    rw [isDendriformPair_iff]
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;> ext <;> simp [mul_assoc]

@[simp, grind =]
theorem idempDendriformAlgebra_prec_apply (x y : R × R) :
    (idempDendriformAlgebra R).prec x y = (x.1 * y.1, 0) := rfl

@[simp, grind =]
theorem idempDendriformAlgebra_succ_apply (x y : R × R) :
    (idempDendriformAlgebra R).succ x y = (0, x.2 * y.2) := by
  rw [idempDendriformAlgebra, DendriformAlgebra.ofIsDendriformPair_succ_apply, LinearMap.neg_apply,
    LinearMap.neg_apply, fstProjPrec_apply]
  ext <;> simp

theorem idempDendriformAlgebra_totalMul :
    (idempDendriformAlgebra R).totalMul = LinearMap.mul R (R × R) := by
  refine LinearMap.ext₂ fun x y ↦ Prod.ext ?_ ?_ <;>
    simp [DendriformAlgebra.totalMul_apply]

theorem isDendriformIdeal_fstKerIdeal :
    IsDendriformIdeal (idempDendriformAlgebra R)
      ((RingHom.ker (RingHom.fst R R)).restrictScalars R) := by
  rw [isDendriformIdeal_iff]
  refine ⟨fun a m hm ↦ ?_, fun m hm a ↦ ?_, fun a _ _ ↦ ?_, fun _ _ a ↦ ?_⟩ <;>
    simp_all [Submodule.restrictScalars_mem, RingHom.mem_ker]

theorem quotient_fstKerIdeal_totalMul_eq_mul :
    ((idempDendriformAlgebra R).quotient (isDendriformIdeal_fstKerIdeal R)).totalMul =
      LinearMap.mul R ((R × R) ⧸ RingHom.ker (RingHom.fst R R)) :=
  DendriformAlgebra.quotient_totalMul_eq_mul (idempDendriformAlgebra_totalMul R)
    (isDendriformIdeal_fstKerIdeal R)

theorem isDendriformHom_mkₐ_fstKerIdeal :
    IsDendriformHom (idempDendriformAlgebra R).prec (idempDendriformAlgebra R).succ
      ((idempDendriformAlgebra R).quotient (isDendriformIdeal_fstKerIdeal R)).prec
      ((idempDendriformAlgebra R).quotient (isDendriformIdeal_fstKerIdeal R)).succ
      (Ideal.Quotient.mkₐ R (RingHom.ker (RingHom.fst R R))).toLinearMap :=
  DendriformIdeal.isDendriformHom_mkₐ (RingHom.ker (RingHom.fst R R))
    (isDendriformIdeal_fstKerIdeal R)

section Nontrivial

variable [Nontrivial R]

theorem fstKerSubmodule_ne_bot : fstKerSubmodule R ≠ ⊥ := by
  intro h
  have hmem : ((0, 1) : R × R) ∈ fstKerSubmodule R := rfl
  rw [h, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.snd hmem)

theorem fstKerSubmodule_ne_top : fstKerSubmodule R ≠ ⊤ := fun h ↦
  one_ne_zero ((mem_fstKerSubmodule R (1, 0)).mp (h ▸ Submodule.mem_top))

theorem sndKerSubmodule_ne_bot : sndKerSubmodule R ≠ ⊥ := by
  intro h
  have hmem : ((1, 0) : R × R) ∈ sndKerSubmodule R := rfl
  rw [h, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

theorem sndKerSubmodule_ne_top : sndKerSubmodule R ≠ ⊤ := fun h ↦
  one_ne_zero ((mem_sndKerSubmodule R (0, 1)).mp (h ▸ Submodule.mem_top))

instance instNontrivialQuotientFstKerSubmodule :
    Nontrivial ((R × R) ⧸ fstKerSubmodule R) :=
  Submodule.Quotient.nontrivial_iff.mpr (fstKerSubmodule_ne_top R)

instance instNontrivialQuotientSndKerSubmodule :
    Nontrivial ((R × R) ⧸ sndKerSubmodule R) :=
  Submodule.Quotient.nontrivial_iff.mpr (sndKerSubmodule_ne_top R)

theorem diagSubmodule_ne_bot : diagSubmodule R ≠ ⊥ := by
  intro h
  have hmem : ((1, 1) : R × R) ∈ diagSubmodule R := rfl
  rw [h, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

theorem quotient_fstKerSubmodule_succ_ne_zero :
    ((fstProjDendriformAlgebra R).quotient (isDendriformIdeal_fstKerSubmodule R)).succ
      (Submodule.Quotient.mk (1, 0)) (Submodule.Quotient.mk (1, 0)) ≠ 0 := by
  intro h
  rw [DendriformAlgebra.quotient_succ_mk, fstProjDendriformAlgebra_succ_apply, mul_one,
    Submodule.Quotient.mk_eq_zero, mem_fstKerSubmodule] at h
  exact one_ne_zero h

theorem quotient_sndKerSubmodule_prec_ne_zero :
    ((fstProjDendriformAlgebra R).quotient (isDendriformIdeal_sndKerSubmodule R)).prec
      (Submodule.Quotient.mk (0, 1)) (Submodule.Quotient.mk (0, 1)) ≠ 0 := by
  intro h
  rw [DendriformAlgebra.quotient_prec_mk, fstProjDendriformAlgebra_prec_apply, mul_one,
    Submodule.Quotient.mk_eq_zero, mem_sndKerSubmodule] at h
  exact one_ne_zero (neg_eq_zero.mp h)

theorem not_isLeftOpIdeal_prec_diagSubmodule :
    ¬ IsLeftOpIdeal (fstProjDendriformAlgebra R).prec (diagSubmodule R) := by
  intro h
  have hm := (isLeftOpIdeal_iff _ _).mp h (0, 1) (1, 1) rfl
  rw [fstProjDendriformAlgebra_prec_apply, mem_diagSubmodule, mul_one] at hm
  exact one_ne_zero (neg_eq_zero.mp hm.symm)

theorem not_isRightOpIdeal_prec_diagSubmodule :
    ¬ IsRightOpIdeal (fstProjDendriformAlgebra R).prec (diagSubmodule R) := by
  intro h
  have hm := (isRightOpIdeal_iff _ _).mp h (1, 1) rfl (0, 1)
  rw [fstProjDendriformAlgebra_prec_apply, mem_diagSubmodule, mul_one] at hm
  exact one_ne_zero (neg_eq_zero.mp hm.symm)

theorem not_isLeftOpIdeal_succ_diagSubmodule :
    ¬ IsLeftOpIdeal (fstProjDendriformAlgebra R).succ (diagSubmodule R) := by
  intro h
  have hm := (isLeftOpIdeal_iff _ _).mp h (1, 0) (1, 1) rfl
  rw [fstProjDendriformAlgebra_succ_apply, mem_diagSubmodule, mul_one] at hm
  exact one_ne_zero hm

theorem not_isRightOpIdeal_succ_diagSubmodule :
    ¬ IsRightOpIdeal (fstProjDendriformAlgebra R).succ (diagSubmodule R) := by
  intro h
  have hm := (isRightOpIdeal_iff _ _).mp h (1, 1) rfl (1, 0)
  rw [fstProjDendriformAlgebra_succ_apply, mem_diagSubmodule, mul_one] at hm
  exact one_ne_zero hm

theorem not_isDendriformIdeal_diagSubmodule :
    ¬ IsDendriformIdeal (fstProjDendriformAlgebra R) (diagSubmodule R) :=
  fun h ↦ not_isLeftOpIdeal_prec_diagSubmodule R h.1.1

theorem not_isOpIdeal_totalMul_diagSubmodule :
    ¬ IsOpIdeal (fstProjDendriformAlgebra R).totalMul (diagSubmodule R) := by
  intro h
  have hm := h.left_mem (1, 0) (rfl : ((1, 1) : R × R) ∈ diagSubmodule R)
  rw [DendriformAlgebra.totalMul_apply, fstProjDendriformAlgebra_prec_apply,
    fstProjDendriformAlgebra_succ_apply, mem_diagSubmodule] at hm
  simp only [Prod.fst_add, Prod.snd_add, zero_add, mul_one, neg_zero, add_zero] at hm
  exact one_ne_zero hm

/-- Sharpness witness for `IsOpIdeal.of_add_left`: `diagSubmodule R` is an operation ideal for
`fstProjSucc R + (-fstProjSucc R) = 0`, yet fails `IsOpIdeal (fstProjSucc R) (diagSubmodule R)`. -/
theorem isOpIdeal_add_neg_fstProjSucc_diagSubmodule :
    IsOpIdeal (fstProjSucc R + (-fstProjSucc R)) (diagSubmodule R) ∧
      ¬ IsOpIdeal (fstProjSucc R) (diagSubmodule R) := by
  refine ⟨?_, fun h ↦ not_isLeftOpIdeal_succ_diagSubmodule R h.1⟩
  rw [add_neg_cancel]; exact isOpIdeal_zero (diagSubmodule R)

end Nontrivial

end CommRing

section IntCounterexamples

/-- Shift-nilpotent bilinear operation $(a_1, b_1) \ast (a_2, b_2) = (0, a_1 a_2)$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def shiftNilPrec : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ ((0 : ℤ), x.1 * y.1))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

@[simp, grind =]
theorem shiftNilPrec_apply (x y : ℤ × ℤ) : shiftNilPrec x y = (0, x.1 * y.1) := rfl

/-- Symmetric shift-nilpotent dendriform algebra on $\mathbb{Z} \times \mathbb{Z}$ with
$\prec = \succ = \mathrm{shiftNilPrec}$. -/
def shiftNilDendriformAlgebra : DendriformAlgebra ℤ (ℤ × ℤ) :=
  DendriformAlgebra.ofIsDendriformPair shiftNilPrec shiftNilPrec <| by
    rw [isDendriformPair_iff]
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;> ext <;> simp

@[simp, grind =]
theorem shiftNilDendriformAlgebra_prec_apply (x y : ℤ × ℤ) :
    shiftNilDendriformAlgebra.prec x y = (0, x.1 * y.1) := rfl

@[simp, grind =]
theorem shiftNilDendriformAlgebra_succ_apply (x y : ℤ × ℤ) :
    shiftNilDendriformAlgebra.succ x y = (0, x.1 * y.1) := rfl

/-- Submodule $\{(2a, 4b) \mid a, b \in \mathbb{Z}\} \le \mathbb{Z} \times \mathbb{Z}$. -/
def twoFourSubmodule : Submodule ℤ (ℤ × ℤ) where
  carrier := {x : ℤ × ℤ | 2 ∣ x.1 ∧ 4 ∣ x.2}
  add_mem' hx hy := ⟨dvd_add hx.1 hy.1, dvd_add hx.2 hy.2⟩
  zero_mem' := ⟨dvd_zero 2, dvd_zero 4⟩
  smul_mem' c _ hx := ⟨dvd_mul_of_dvd_right hx.1 c, dvd_mul_of_dvd_right hx.2 c⟩

@[simp, grind =]
theorem mem_twoFourSubmodule (x : ℤ × ℤ) : x ∈ twoFourSubmodule ↔ 2 ∣ x.1 ∧ 4 ∣ x.2 := Iff.rfl

/-- `RotaBaxter.twoFourSubmodule` is a two-sided ideal for
`RotaBaxter.shiftNilDendriformAlgebra.totalMul`. -/
theorem isOpIdeal_totalMul_twoFourSubmodule :
    IsOpIdeal shiftNilDendriformAlgebra.totalMul twoFourSubmodule := by
  rw [isOpIdeal_iff]
  refine ⟨fun a m hm ↦ ?_, fun m hm a ↦ ?_⟩ <;>
    rw [DendriformAlgebra.totalMul_apply, shiftNilDendriformAlgebra_prec_apply,
      shiftNilDendriformAlgebra_succ_apply, mem_twoFourSubmodule]
  · rcases hm.1 with ⟨k, hk⟩
    exact ⟨dvd_zero 2, ⟨a.1 * k, by simp only [hk, Prod.snd_add]; ring⟩⟩
  · rcases hm.1 with ⟨k, hk⟩
    exact ⟨dvd_zero 2, ⟨k * a.1, by simp only [hk, Prod.snd_add]; ring⟩⟩

/-- However, `RotaBaxter.twoFourSubmodule` is not a dendriform ideal of
`RotaBaxter.shiftNilDendriformAlgebra`, showing `RotaBaxter.IsOpIdeal D.totalMul M` does not imply
`RotaBaxter.IsDendriformIdeal D M`. -/
theorem not_isDendriformIdeal_twoFourSubmodule :
    ¬ IsDendriformIdeal shiftNilDendriformAlgebra twoFourSubmodule := by
  intro h
  have hm := h.prec_mem_left (1, 0) (m := (2, 0)) ⟨dvd_rfl, dvd_zero 4⟩
  rw [shiftNilDendriformAlgebra_prec_apply, mem_twoFourSubmodule] at hm
  omega

end IntCounterexamples

end RotaBaxter
