module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.RingTheory.Almost.Monoidal
public import TauCeti.RingTheory.Almost.Projective.Presentation

import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.RingTheory.Flat.Extensions

/-!
# Almost Flatness, Tor Vanishing, and Permanence

Relative to a basic setup `S = (V, m)` (`TauCeti.Almost.BasicSetup V`), this module develops the
exactness, homological, and permanence theory of almost flat, almost faithful, and almost
faithfully flat modules:

1. **Setup compatibility**: iterated base change `baseChange_baseChange`, zero-setup preservation
   `baseChange_zero`, and base-change invariance of `IsAlmostZero` and `IsAlmostIso` along any
   commutative `V`-algebra `W`.
2. **Core predicates and universe-polymorphic elimination**: `IsAlmostFlat`, `IsAlmostFaithful`,
   `IsAlmostFaithfullyFlat`, firmification (`S.IsAlmostFlat M ↔ Module.Flat V (S.tilde ⊗[V] M)`),
   and elimination across arbitrary module universes.
3. **Characterizations**: equivalences via firmification, monomorphism and finite-limit preservation
   of `M^a ⊗ -` on `TauCeti.Almost.Module S`, exactness up to almost zero homology, almost vanishing
   of `Tor` and `Tor'`, and ideal and finitely generated ideal criteria (`tfae_isAlmostFlat`), plus
   classical and zero setup specializations.
4. **Permanence and projectivity bridge**: flat and almost finite projective modules are almost
   flat; invariance under almost isomorphisms; closure under binary products, direct sums, linear
   retracts, tensor products, extensions, `Module.DirectLimit`, base change, and scalar towers.

Almost faithfully flat algebra descent (`IsAlmostFlat`, `IsAlmostFaithful`,
`IsAlmostFaithfullyFlat`, `AlmostFG`, `AlmostFP`) and nontrivial separation witnesses are developed
in `PaperLib.RingTheory.Almost.FaithfullyFlat`.

## Main declarations

* `TauCeti.Almost.BasicSetup.baseChange_baseChange`,
  `TauCeti.Almost.BasicSetup.baseChange_zero`,
  `LinearMap.restrictScalars_baseChange`,
  `TauCeti.Almost.BasicSetup.isAlmostZero_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_baseChange_iff`
* `TauCeti.Almost.BasicSetup.IsAlmostFlat`, `TauCeti.Almost.BasicSetup.IsAlmostFaithful`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat`
* `TauCeti.Almost.BasicSetup.isAlmostFlat_iff_flat_tilde_tensor`,
  `TauCeti.Almost.BasicSetup.isAlmostFlat_iff_forall_ideal`,
  `TauCeti.Almost.BasicSetup.isAlmostFlat_iff_forall_fg_ideal`,
  `TauCeti.Almost.BasicSetup.isAlmostFlat_iff_exact`,
  `TauCeti.Almost.BasicSetup.isAlmostFlat_iff_preservesMonomorphisms_tensorLeft`,
  `TauCeti.Almost.BasicSetup.isAlmostFlat_iff_preservesFiniteLimits_tensorLeft`,
  `TauCeti.Almost.BasicSetup.isAlmostFlat_iff_isAlmostZero_Tor_succ`,
  `TauCeti.Almost.BasicSetup.isAlmostFlat_iff_isAlmostZero_Tor_one`,
  `TauCeti.Almost.BasicSetup.tfae_isAlmostFlat`
* `TauCeti.Almost.BasicSetup.isAlmostFlat_of_flat`,
  `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.isAlmostFlat`,
  `TauCeti.Almost.BasicSetup.IsAlmostIso.isAlmostFlat_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFlat.prod`,
  `TauCeti.Almost.BasicSetup.isAlmostFlat_directSum_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFlat.of_retract`,
  `TauCeti.Almost.BasicSetup.IsAlmostFlat.tensorProduct`,
  `TauCeti.Almost.BasicSetup.IsAlmostFlat.extension`,
  `TauCeti.Almost.BasicSetup.IsAlmostFlat.directLimit`,
  `TauCeti.Almost.BasicSetup.IsAlmostFlat.baseChange`,
  `TauCeti.Almost.BasicSetup.IsAlmostFlat.trans`
-/

public section

open CategoryTheory Limits MonoidalCategory TensorProduct
open scoped Pointwise DirectSum

namespace TauCeti.Almost.BasicSetup

universe u v w w₁ w₂ w₃

/-! ### Setup compatibility under scalar base change -/

section SetupCompatibility

/-- Iterated base change of a basic setup along `V → R → R'` agrees with base change to `R'`. -/
@[simp]
theorem baseChange_baseChange {V : Type*} [CommRing V] (S : BasicSetup V)
    (R : Type*) [CommRing R] [Algebra V R] (R' : Type*) [CommRing R'] [Algebra V R']
    [Algebra R R'] [IsScalarTower V R R'] :
    (S.baseChange R).baseChange R' = S.baseChange R' := by
  ext1; rw [baseChange_ideal, baseChange_ideal, baseChange_ideal, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq]

/-- Base change preserves the zero setup `(V, 0)`. -/
@[simp]
theorem baseChange_zero {V : Type*} [CommRing V] (W : Type*) [CommRing W] [Algebra V W] :
    (zero V).baseChange W = zero W := by
  ext1; simp

/-- Restricting scalars of `f.baseChange A` back to `R` yields `f.lTensor A`. -/
theorem _root_.LinearMap.restrictScalars_baseChange {R A M N : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M]
    [_root_.Module R N] (f : M →ₗ[R] N) :
    (f.baseChange A).restrictScalars R = f.lTensor A :=
  rfl

variable {V : Type u} [CommRing V] (S : BasicSetup V) (W : Type w) [CommRing W] [Algebra V W]

/-- A `W`-module `Q` with compatible `V`-action is almost zero over `S.baseChange W` if and only if
it is almost zero over `S`. -/
@[simp, grind =]
theorem isAlmostZero_baseChange_iff (Q : Type*) [AddCommGroup Q] [_root_.Module V Q]
    [_root_.Module W Q] [IsScalarTower V W Q] :
    (S.baseChange W).IsAlmostZero Q ↔ S.IsAlmostZero Q := by
  rw [isAlmostZero_iff_le_annihilator, isAlmostZero_iff_le_annihilator, baseChange_ideal,
    Ideal.map_le_iff_le_comap]
  have h : (_root_.Module.annihilator W Q).comap (algebraMap V W) = _root_.Module.annihilator V Q :=
    Ideal.ext fun r ↦ by simp only [Ideal.mem_comap, _root_.Module.mem_annihilator, algebraMap_smul]
  rw [h]

variable {S W}

/-- Base-change compatibility of `IsAlmostZero` on kernels of `W`-linear maps. -/
theorem isAlmostZero_ker_baseChange_iff {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [_root_.Module V Q₁]
    [_root_.Module W Q₁] [IsScalarTower V W Q₁] [AddCommGroup Q₂] [_root_.Module V Q₂]
    [_root_.Module W Q₂] [IsScalarTower V W Q₂] (f : Q₁ →ₗ[W] Q₂) :
    (S.baseChange W).IsAlmostZero (LinearMap.ker f) ↔
      S.IsAlmostZero (LinearMap.ker (f.restrictScalars V)) := by
  rw [isAlmostZero_baseChange_iff (S := S) (W := W), isAlmostZero_iff, isAlmostZero_iff]
  exact ⟨fun h ε hε x ↦ Subtype.ext (congrArg Subtype.val (h ε hε ⟨x.1, x.2⟩)),
    fun h ε hε x ↦ Subtype.ext (congrArg Subtype.val (h ε hε ⟨x.1, x.2⟩))⟩

/-- Base-change compatibility of `IsAlmostZero` on cokernels of `W`-linear maps. -/
theorem isAlmostZero_quotient_range_baseChange_iff {Q₁ Q₂ : Type*} [AddCommGroup Q₁]
    [_root_.Module V Q₁] [_root_.Module W Q₁] [IsScalarTower V W Q₁] [AddCommGroup Q₂]
    [_root_.Module V Q₂] [_root_.Module W Q₂] [IsScalarTower V W Q₂] (f : Q₁ →ₗ[W] Q₂) :
    (S.baseChange W).IsAlmostZero (Q₂ ⧸ LinearMap.range f) ↔
      S.IsAlmostZero (Q₂ ⧸ LinearMap.range (f.restrictScalars V)) := by
  rw [isAlmostZero_baseChange_iff (S := S) (W := W), isAlmostZero_iff, isAlmostZero_iff]
  refine ⟨fun h ε hε y ↦ ?_, fun h ε hε y ↦ ?_⟩ <;>
    (obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
     have hq := h ε hε (Submodule.Quotient.mk q)
     rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq ⊢; exact hq)

/-- A `W`-linear map `f : Q₁ →ₗ[W] Q₂` is an almost isomorphism over `S.baseChange W` if and only
if `f.restrictScalars V` is an almost isomorphism over `S`. -/
@[simp, grind =]
theorem isAlmostIso_baseChange_iff {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [_root_.Module V Q₁]
    [_root_.Module W Q₁] [IsScalarTower V W Q₁] [AddCommGroup Q₂] [_root_.Module V Q₂]
    [_root_.Module W Q₂] [IsScalarTower V W Q₂] (f : Q₁ →ₗ[W] Q₂) :
    (S.baseChange W).IsAlmostIso f ↔ S.IsAlmostIso (f.restrictScalars V) := by
  rw [isAlmostIso_iff, isAlmostIso_iff, isAlmostZero_ker_baseChange_iff,
    isAlmostZero_quotient_range_baseChange_iff]

/-- Almost zero modules are invariant under almost isomorphisms. -/
theorem IsAlmostIso.isAlmostZero_iff {M N : Type*} [AddCommGroup M] [_root_.Module V M]
    [AddCommGroup N] [_root_.Module V N] {f : M →ₗ[V] N} (hf : S.IsAlmostIso f) :
    S.IsAlmostZero M ↔ S.IsAlmostZero N := by
  rw [S.isAlmostZero_iff_subsingleton_tilde_tensor, S.isAlmostZero_iff_subsingleton_tilde_tensor]
  exact (LinearEquiv.ofBijective _ hf.lTensor_bijective).toEquiv.subsingleton_congr

end SetupCompatibility

/-! ### Almost flat, almost faithful, and almost faithfully flat modules -/

section Definitions

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- A `V`-module `M` in universe `v` is *almost flat* over `S = (V, m)` (`V` in universe `u`) if
for all `V`-modules `N₁, N₂` in `max u v` and every injective `f : N₁ →ₗ[V] N₂`, the kernel of
`f.rTensor M` is almost zero over `S`. -/
@[expose]
def IsAlmostFlat (M : Type v) [AddCommGroup M] [_root_.Module V M] : Prop :=
  ∀ ⦃N₁ N₂ : Type (max u v)⦄ [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂]
    [_root_.Module V N₂] (f : N₁ →ₗ[V] N₂),
    Function.Injective f → S.IsAlmostZero (LinearMap.ker (f.rTensor M))

/-- A `V`-module `M` in universe `v` is *almost faithful* over `S = (V, m)` (`V` in universe `u`)
if for every `V`-module `N` in `max u v`, `S.IsAlmostZero (M ⊗[V] N)` implies `S.IsAlmostZero N`. -/
@[expose]
def IsAlmostFaithful (M : Type v) [AddCommGroup M] [_root_.Module V M] : Prop :=
  ∀ ⦃N : Type (max u v)⦄ [AddCommGroup N] [_root_.Module V N],
    S.IsAlmostZero (M ⊗[V] N) → S.IsAlmostZero N

/-- A `V`-module `M` is *almost faithfully flat* over `S` if it is both almost flat and almost
faithful over `S`. -/
@[expose]
def IsAlmostFaithfullyFlat (M : Type v) [AddCommGroup M] [_root_.Module V M] : Prop :=
  S.IsAlmostFlat M ∧ S.IsAlmostFaithful M

variable {S} {M : Type v} [AddCommGroup M] [_root_.Module V M]

/-- Unfolding equivalence for `BasicSetup.IsAlmostFlat`. -/
theorem isAlmostFlat_iff : S.IsAlmostFlat M ↔
    ∀ ⦃N₁ N₂ : Type (max u v)⦄ [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂]
      [_root_.Module V N₂] (f : N₁ →ₗ[V] N₂),
      Function.Injective f → S.IsAlmostZero (LinearMap.ker (f.rTensor M)) := Iff.rfl

/-- Unfolding equivalence for `BasicSetup.IsAlmostFaithful`. -/
theorem isAlmostFaithful_iff : S.IsAlmostFaithful M ↔
    ∀ ⦃N : Type (max u v)⦄ [AddCommGroup N] [_root_.Module V N],
      S.IsAlmostZero (M ⊗[V] N) → S.IsAlmostZero N := Iff.rfl

/-- A `V`-module `M` is almost faithfully flat over `S` if and only if it is both almost flat and
almost faithful over `S`. -/
@[simp, grind =]
theorem isAlmostFaithfullyFlat_iff :
    S.IsAlmostFaithfullyFlat M ↔ S.IsAlmostFlat M ∧ S.IsAlmostFaithful M := Iff.rfl

/-- An almost faithfully flat module is almost flat. -/
theorem IsAlmostFaithfullyFlat.isAlmostFlat (h : S.IsAlmostFaithfullyFlat M) :
    S.IsAlmostFlat M := h.1

/-- An almost faithfully flat module is almost faithful. -/
theorem IsAlmostFaithfullyFlat.isAlmostFaithful (h : S.IsAlmostFaithfullyFlat M) :
    S.IsAlmostFaithful M := h.2

end Definitions

/-! ### Firmification characterization and universe-independent elimination -/

section FirmificationAndElimination

variable {V : Type u} [CommRing V] {S : BasicSetup V}
  {M : Type v} [AddCommGroup M] [_root_.Module V M]

/-- Because `S.tilde` is flat over `V`, `u : A →ₗ[V] B` has almost zero kernel if and only if
`u.lTensor S.tilde` is injective. -/
theorem isAlmostZero_ker_iff_lTensor_tilde_injective {A : Type w₁} {B : Type w₂}
    [AddCommGroup A] [_root_.Module V A] [AddCommGroup B] [_root_.Module V B] (u : A →ₗ[V] B) :
    S.IsAlmostZero (LinearMap.ker u) ↔ Function.Injective (u.lTensor S.tilde) := by
  rw [S.isAlmostZero_iff_subsingleton_tilde_tensor]
  have hex := _root_.Module.Flat.lTensor_exact S.tilde (LinearMap.exact_subtype_ker_map u)
  have hinj := _root_.Module.Flat.lTensor_preserves_injective_linearMap (M := S.tilde)
    (LinearMap.ker u).subtype (LinearMap.ker u).injective_subtype
  refine ⟨fun h ↦ (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_,
    fun hu ↦ ⟨fun x y ↦ hinj <| hu ?_⟩⟩
  · obtain ⟨z, rfl⟩ := (hex x).mp hx; rw [Subsingleton.elim z 0, map_zero]
  · have hcomp : u.lTensor S.tilde ∘ₗ (LinearMap.ker u).subtype.lTensor S.tilde = 0 := by
      rw [← LinearMap.lTensor_comp, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero]
    simpa using (LinearMap.congr_fun hcomp x).trans (LinearMap.congr_fun hcomp y).symm

/-- Right-tensoring `f` with `M` has almost zero kernel over `S` if and only if right-tensoring
`f` with `S.tilde ⊗[V] M` is injective. -/
theorem isAlmostZero_ker_rTensor_iff {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    (f : N₁ →ₗ[V] N₂) : S.IsAlmostZero (LinearMap.ker (f.rTensor M)) ↔
      Function.Injective (f.rTensor (S.tilde ⊗[V] M)) := by
  rw [isAlmostZero_ker_iff_lTensor_tilde_injective]
  have hcomm : ⇑(TensorProduct.leftComm V S.tilde N₂ M) ∘ ⇑((f.rTensor M).lTensor S.tilde) =
      ⇑(f.rTensor (S.tilde ⊗[V] M)) ∘ ⇑(TensorProduct.leftComm V S.tilde N₁ M) := by
    change ⇑((TensorProduct.leftComm V S.tilde N₂ M).toLinearMap ∘ₗ (f.rTensor M).lTensor S.tilde) =
      ⇑(f.rTensor (S.tilde ⊗[V] M) ∘ₗ (TensorProduct.leftComm V S.tilde N₁ M).toLinearMap)
    congr 1; ext t n m; rfl
  rw [← (TensorProduct.leftComm V S.tilde N₂ M).injective.of_comp_iff, hcomm]
  exact Function.Injective.of_comp_iff' _ (TensorProduct.leftComm V S.tilde N₁ M).bijective

/-- Left-tensoring `f` with `M` has almost zero kernel over `S` if and only if left-tensoring
`f` with `S.tilde ⊗[V] M` is injective. -/
theorem isAlmostZero_ker_lTensor_iff {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    (f : N₁ →ₗ[V] N₂) : S.IsAlmostZero (LinearMap.ker (f.lTensor M)) ↔
      Function.Injective (f.lTensor (S.tilde ⊗[V] M)) := by
  rw [isAlmostZero_ker_iff_lTensor_tilde_injective]
  have hcomm : ⇑(TensorProduct.assoc V S.tilde M N₂).symm ∘ ⇑((f.lTensor M).lTensor S.tilde) =
      ⇑(f.lTensor (S.tilde ⊗[V] M)) ∘ ⇑(TensorProduct.assoc V S.tilde M N₁).symm := by
    change ⇑((TensorProduct.assoc V S.tilde M N₂).symm.toLinearMap ∘ₗ
        (f.lTensor M).lTensor S.tilde) =
      ⇑(f.lTensor (S.tilde ⊗[V] M) ∘ₗ (TensorProduct.assoc V S.tilde M N₁).symm.toLinearMap)
    congr 1; ext t m n; rfl
  rw [← (TensorProduct.assoc V S.tilde M N₂).symm.injective.of_comp_iff, hcomm]
  exact Function.Injective.of_comp_iff' _ (TensorProduct.assoc V S.tilde M N₁).symm.bijective

variable (S M) in
/-- **Firmification criterion**: `M` is almost flat over `S` if and only if `S.tilde ⊗[V] M` is
flat over `V`. -/
theorem isAlmostFlat_iff_flat_tilde_tensor :
    S.IsAlmostFlat M ↔ _root_.Module.Flat V (S.tilde ⊗[V] M) := by
  rw [isAlmostFlat_iff, _root_.Module.Flat.iff_rTensor_preserves_injective_linearMap'.{max u v}
    (R := V) (M := S.tilde ⊗[V] M)]
  exact ⟨fun h _ _ _ _ _ _ f hf ↦ (isAlmostZero_ker_rTensor_iff f).mp (h f hf),
    fun h _ _ _ _ _ _ f hf ↦ (isAlmostZero_ker_rTensor_iff f).mpr (h f hf)⟩

/-- Universe-polymorphic right-tensor elimination for almost flat modules. -/
theorem IsAlmostFlat.ker_rTensor (hM : S.IsAlmostFlat M) {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    {f : N₁ →ₗ[V] N₂} (hf : Function.Injective f) :
    S.IsAlmostZero (LinearMap.ker (f.rTensor M)) := by
  have := (isAlmostFlat_iff_flat_tilde_tensor S M).mp hM
  exact (isAlmostZero_ker_rTensor_iff f).mpr
    (_root_.Module.Flat.rTensor_preserves_injective_linearMap f hf)

/-- Universe-polymorphic left-tensor elimination for almost flat modules. -/
theorem IsAlmostFlat.ker_lTensor (hM : S.IsAlmostFlat M) {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    {f : N₁ →ₗ[V] N₂} (hf : Function.Injective f) :
    S.IsAlmostZero (LinearMap.ker (f.lTensor M)) := by
  have := (isAlmostFlat_iff_flat_tilde_tensor S M).mp hM
  exact (isAlmostZero_ker_lTensor_iff f).mpr
    (_root_.Module.Flat.lTensor_preserves_injective_linearMap f hf)

variable (S M) in
/-- Left-tensor characterization of almost flatness over `S`. -/
theorem isAlmostFlat_iff_ker_lTensor : S.IsAlmostFlat M ↔
    ∀ ⦃N₁ N₂ : Type (max u v)⦄ [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂]
      [_root_.Module V N₂] (f : N₁ →ₗ[V] N₂),
      Function.Injective f → S.IsAlmostZero (LinearMap.ker (f.lTensor M)) := by
  rw [isAlmostFlat_iff_flat_tilde_tensor,
    _root_.Module.Flat.iff_lTensor_preserves_injective_linearMap'.{max u v}
      (R := V) (M := S.tilde ⊗[V] M)]
  exact ⟨fun h _ _ _ _ _ _ f hf ↦ (isAlmostZero_ker_lTensor_iff f).mpr (h f hf),
    fun h _ _ _ _ _ _ f hf ↦ (isAlmostZero_ker_lTensor_iff f).mp (h f hf)⟩

/-- Universe-polymorphic elimination for almost faithful modules across arbitrary universes. -/
theorem IsAlmostFaithful.of_tensorProduct_isAlmostZero (hM : S.IsAlmostFaithful M)
    {N : Type w} [AddCommGroup N] [_root_.Module V N] (hMN : S.IsAlmostZero (M ⊗[V] N)) :
    S.IsAlmostZero N := by
  refine isAlmostZero_iff.mpr fun ε hε x ↦ ?_
  by_contra hne
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  let φ : N →ₗ[V] CharacterModule V :=
    { toFun n := { toFun v := c (v • n), map_zero' := by simp,
                   map_add' v₁ v₂ := by rw [add_smul, map_add] }
      map_add' n₁ n₂ := DFunLike.ext _ _ fun v ↦ by
        change c (v • (n₁ + n₂)) = c (v • n₁) + c (v • n₂); rw [smul_add, map_add]
      map_smul' r n := DFunLike.ext _ _ fun v ↦ by
        change c (v • r • n) = c ((r • v) • n); rw [smul_eq_mul, mul_comm, mul_smul] }
  let p : N →ₗ[V] ULift.{v} (LinearMap.range φ) :=
    ULift.moduleEquiv.symm.toLinearMap ∘ₗ φ.rangeRestrict
  have hp : Function.Surjective p :=
    ULift.moduleEquiv.symm.surjective.comp (LinearMap.surjective_rangeRestrict φ)
  have hQ : S.IsAlmostZero (LinearMap.range φ) := (ULift.moduleEquiv.isAlmostZero_iff S).mp
    (isAlmostFaithful_iff.mp hM (hMN.of_surjective (LinearMap.lTensor_surjective M hp)))
  have hcoe : ε • φ x = 0 :=
    congrArg Subtype.val (hQ.smul_eq_zero hε ⟨φ x, LinearMap.mem_range_self φ x⟩)
  have hval : c ((ε • (1 : V)) • x) = 0 := by change (ε • φ x) (1 : V) = 0; rw [hcoe]; rfl
  rw [smul_eq_mul, mul_one] at hval; exact hc hval

/-- Universe-polymorphic zero reflection for almost faithfully flat modules. -/
theorem IsAlmostFaithfullyFlat.of_tensorProduct_isAlmostZero (hM : S.IsAlmostFaithfullyFlat M)
    {N : Type w} [AddCommGroup N] [_root_.Module V N] (hMN : S.IsAlmostZero (M ⊗[V] N)) :
    S.IsAlmostZero N :=
  hM.isAlmostFaithful.of_tensorProduct_isAlmostZero hMN

end FirmificationAndElimination

/-! ### Characterizations via ideals, exactness, almost modules, and Tor -/

section Characterizations

variable {V : Type u} [CommRing V] (S : BasicSetup V)

section ArbitraryUniverse

variable (M : Type v) [AddCommGroup M] [_root_.Module V M]

/-- **Ideal criterion for almost flatness**: `M` is almost flat over `S` if and only if
`ker (I.subtype.rTensor M)` is almost zero for every ideal `I` of `V`. -/
theorem isAlmostFlat_iff_forall_ideal :
    S.IsAlmostFlat M ↔ ∀ I : Ideal V, S.IsAlmostZero (LinearMap.ker (I.subtype.rTensor M)) := by
  rw [isAlmostFlat_iff_flat_tilde_tensor,
    _root_.Module.Flat.iff_rTensor_injective' (R := V) (M := S.tilde ⊗[V] M)]
  exact forall_congr' fun I ↦ (isAlmostZero_ker_rTensor_iff I.subtype).symm

/-- **Finitely generated ideal criterion for almost flatness**: `M` is almost flat over `S` if and
only if `ker (I.subtype.rTensor M)` is almost zero for every finitely generated ideal `I` of `V`. -/
theorem isAlmostFlat_iff_forall_fg_ideal :
    S.IsAlmostFlat M ↔
      ∀ I : Ideal V, I.FG → S.IsAlmostZero (LinearMap.ker (I.subtype.rTensor M)) := by
  rw [isAlmostFlat_iff_flat_tilde_tensor,
    _root_.Module.Flat.iff_rTensor_injective (R := V) (M := S.tilde ⊗[V] M)]
  exact forall_congr' fun I ↦ imp_congr_right fun _ ↦ (isAlmostZero_ker_rTensor_iff I.subtype).symm

end ArbitraryUniverse

private noncomputable def tensorQuotientRangeEquiv (M : Type*) [AddCommGroup M] [_root_.Module V M]
    {A B : Type*} [AddCommGroup A] [_root_.Module V A] [AddCommGroup B] [_root_.Module V B]
    (u : A →ₗ[V] B) :
    M ⊗[V] (B ⧸ LinearMap.range u) ≃ₗ[V] (M ⊗[V] B) ⧸ LinearMap.range (u.lTensor M) :=
  TensorProduct.tensorQuotientEquiv M (LinearMap.range u) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
        (LinearMap.lTensor_surjective M (LinearMap.surjective_rangeRestrict u)))]
      congr 1; ext m a; rfl)

private theorem subsingleton_flat_tensor_homology_iff_exact (F : Type*) [AddCommGroup F]
    [_root_.Module V F] [_root_.Module.Flat V F] {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    [AddCommGroup N₃] [_root_.Module V N₃]
    (f : N₁ →ₗ[V] N₂) (g : N₂ →ₗ[V] N₃) (hgf : g ∘ₗ f = 0) :
    Subsingleton (F ⊗[V] (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype)) ↔
      Function.Exact (f.lTensor F) (g.lTensor F) := by
  let K := LinearMap.ker g
  let u : N₁ →ₗ[V] K := f.codRestrict K fun x ↦ LinearMap.congr_fun hgf x
  have hrange : (LinearMap.range f).comap K.subtype = LinearMap.range u := by
    ext ⟨y, hy⟩; simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range, u]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩⟩
  have hinj := _root_.Module.Flat.lTensor_preserves_injective_linearMap (M := F)
    K.subtype K.injective_subtype
  have hex := _root_.Module.Flat.lTensor_exact F (LinearMap.exact_subtype_ker_map g)
  have hfu : K.subtype.lTensor F ∘ₗ u.lTensor F = f.lTensor F := by
    rw [← LinearMap.lTensor_comp]; ext; rfl
  rw [hrange, (tensorQuotientRangeEquiv F u).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top, LinearMap.exact_iff]
  refine ⟨fun hsurj ↦ le_antisymm (fun w hw ↦ ?_) (LinearMap.range_le_ker_iff.mpr
      (by rw [← LinearMap.lTensor_comp, hgf, LinearMap.lTensor_zero])), fun hex' k ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (hex w).mp hw; obtain ⟨t, rfl⟩ := hsurj k
    exact ⟨t, (LinearMap.congr_fun hfu t).symm⟩
  · obtain ⟨t, ht⟩ : K.subtype.lTensor F k ∈ LinearMap.range (f.lTensor F) := by
      rw [← hex']; exact hex.apply_apply_eq_zero k
    exact ⟨t, hinj ((LinearMap.congr_fun hfu t).trans ht)⟩

private theorem exact_lTensor_tilde_iff_exact_tilde_tensor (M' : Type*)
    [AddCommGroup M'] [_root_.Module V M'] {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    [AddCommGroup N₃] [_root_.Module V N₃] (f : N₁ →ₗ[V] N₂) (g : N₂ →ₗ[V] N₃) :
    Function.Exact ((f.lTensor M').lTensor S.tilde) ((g.lTensor M').lTensor S.tilde) ↔
      Function.Exact (f.lTensor (S.tilde ⊗[V] M')) (g.lTensor (S.tilde ⊗[V] M')) :=
  Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := TensorProduct.assoc V S.tilde M' N₁) (e₂ := TensorProduct.assoc V S.tilde M' N₂)
    (e₃ := TensorProduct.assoc V S.tilde M' N₃) (by ext s m x; rfl) (by ext s m x; rfl)

section ExactnessCriterion

variable {S} {M : Type v} [AddCommGroup M] [_root_.Module V M]

/-- If `M` is almost flat over `S`, tensoring any exact sequence `N₁ →[f] N₂ →[g] N₃` on the left
with `M` produces almost zero homology. -/
theorem IsAlmostFlat.lTensor_homology_isAlmostZero (hM : S.IsAlmostFlat M)
    {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    [AddCommGroup N₃] [_root_.Module V N₃]
    {f : N₁ →ₗ[V] N₂} {g : N₂ →ₗ[V] N₃} (hfg : Function.Exact f g) :
    S.IsAlmostZero (LinearMap.ker (g.lTensor M) ⧸
      (LinearMap.range (f.lTensor M)).comap (LinearMap.ker (g.lTensor M)).subtype) := by
  have := (isAlmostFlat_iff_flat_tilde_tensor S M).mp hM
  have hgfl : g.lTensor M ∘ₗ f.lTensor M = 0 := by
    rw [← LinearMap.lTensor_comp, hfg.linearMap_comp_eq_zero, LinearMap.lTensor_zero]
  rw [S.isAlmostZero_iff_subsingleton_tilde_tensor,
    subsingleton_flat_tensor_homology_iff_exact S.tilde (f.lTensor M) (g.lTensor M) hgfl,
    exact_lTensor_tilde_iff_exact_tilde_tensor S M f g]
  exact _root_.Module.Flat.lTensor_exact (S.tilde ⊗[V] M) hfg

/-- Right-tensor homology annihilation on exact sequences for almost flat modules. -/
theorem IsAlmostFlat.rTensor_homology_isAlmostZero (hM : S.IsAlmostFlat M)
    {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    [AddCommGroup N₃] [_root_.Module V N₃]
    {f : N₁ →ₗ[V] N₂} {g : N₂ →ₗ[V] N₃} (hfg : Function.Exact f g) :
    S.IsAlmostZero (LinearMap.ker (g.rTensor M) ⧸
      (LinearMap.range (f.rTensor M)).comap (LinearMap.ker (g.rTensor M)).subtype) := by
  have hf : ∀ z, TensorProduct.comm V M N₂ (f.lTensor M z) =
      f.rTensor M (TensorProduct.comm V M N₁ z) :=
    LinearMap.congr_fun (by ext m x; rfl :
      (TensorProduct.comm V M N₂).toLinearMap ∘ₗ f.lTensor M =
        f.rTensor M ∘ₗ (TensorProduct.comm V M N₁).toLinearMap)
  have hg_comp : (TensorProduct.comm V M N₃).toLinearMap ∘ₗ g.lTensor M =
      g.rTensor M ∘ₗ (TensorProduct.comm V M N₂).toLinearMap := by ext m x; rfl
  have hg : ∀ z, TensorProduct.comm V M N₃ (g.lTensor M z) =
      g.rTensor M (TensorProduct.comm V M N₂ z) := LinearMap.congr_fun hg_comp
  let eK := LinearMap.kerEquivOfComp (TensorProduct.comm V M N₂) (TensorProduct.comm V M N₃) hg_comp
  refine ((Submodule.Quotient.equiv _ _ eK ?_).isAlmostZero_iff S).mp
    (hM.lTensor_homology_isAlmostZero hfg)
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, LinearMap.mem_range, Submodule.coe_subtype]
  refine ⟨fun ⟨x, ⟨a, ha⟩, hxy⟩ ↦ ⟨TensorProduct.comm V M N₁ a, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  · exact (hf a).symm.trans ((congrArg (TensorProduct.comm V M N₂) ha).trans
      ((LinearMap.coe_kerEquivOfComp_apply _ _ hg_comp x).symm.trans (congrArg Subtype.val hxy)))
  · refine ⟨⟨f.lTensor M ((TensorProduct.comm V M N₁).symm b), ?_⟩, ⟨_, rfl⟩, Subtype.ext ?_⟩
    · apply (TensorProduct.comm V M N₃).injective
      rw [hg, hf, LinearEquiv.apply_symm_apply, hb, LinearMap.mem_ker.mp hy, map_zero]
    · simp only [LinearEquiv.coe_coe, eK, LinearMap.coe_kerEquivOfComp_apply, hf,
        LinearEquiv.apply_symm_apply, hb]

variable (S M) in
/-- **Exactness criterion for almost flatness**: `M` is almost flat over `S` if and only if
`M ⊗[V] -` sends every exact sequence `N₁ →[f] N₂ →[g] N₃` to one with almost zero homology. -/
theorem isAlmostFlat_iff_exact :
    S.IsAlmostFlat M ↔
      ∀ ⦃N₁ N₂ N₃ : Type (max u v)⦄ [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂]
        [_root_.Module V N₂] [AddCommGroup N₃] [_root_.Module V N₃]
        ⦃f : N₁ →ₗ[V] N₂⦄ ⦃g : N₂ →ₗ[V] N₃⦄,
        Function.Exact f g →
          S.IsAlmostZero (LinearMap.ker (g.lTensor M) ⧸
            (LinearMap.range (f.lTensor M)).comap (LinearMap.ker (g.lTensor M)).subtype) := by
  refine ⟨fun hM _ _ _ _ _ _ _ _ _ _ _ hfg ↦ hM.lTensor_homology_isAlmostZero hfg, fun H ↦ ?_⟩
  rw [isAlmostFlat_iff_ker_lTensor]
  intro N₁ N₂ _ _ _ _ f hf
  have h0f : Function.Exact (0 : PUnit.{max u v + 1} →ₗ[V] N₁) f := fun x ↦ by
    simp only [Set.mem_range, LinearMap.zero_apply, exists_const]
    exact (f.map_eq_zero_iff hf).trans eq_comm
  have hbot : (LinearMap.range ((0 : PUnit.{max u v + 1} →ₗ[V] N₁).lTensor M)).comap
      (LinearMap.ker (f.lTensor M)).subtype = ⊥ := by
    rw [LinearMap.lTensor_zero, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact ((Submodule.quotEquivOfEqBot _ hbot).isAlmostZero_iff S).mp (H h0f)

end ExactnessCriterion

/-! ### Categorical and Tor characterizations in `ModuleCat V` and `TauCeti.Almost.Module S` -/

section CategoricalAndTor

private theorem almostFlat_of_preservesMonomorphisms_tensorLeft (M : ModuleCat.{u} V)
    [Functor.PreservesMonomorphisms (tensorLeft ((Almost.Module.toAlmost S).obj M))]
    (I : Ideal V) : S.IsAlmostZero (LinearMap.ker (I.subtype.rTensor M)) := by
  let L := Almost.Module.toAlmost S
  let f : ModuleCat.of V I ⟶ ModuleCat.of V V := ModuleCat.ofHom I.subtype
  have hf : Mono f := (ModuleCat.mono_iff_injective f).mpr I.injective_subtype
  have hLf : Mono (L.map f) := L.map_mono f
  have hMF : Mono ((L ⋙ tensorLeft (L.obj M)).map f) := (tensorLeft (L.obj M)).map_mono (L.map f)
  have hcomm := (Functor.Monoidal.commTensorLeft L M).hom.naturality f
  have hcomp : Mono ((Functor.Monoidal.commTensorLeft L M).hom.app (ModuleCat.of V I) ≫
      (tensorLeft M ⋙ L).map f) := by rw [← hcomm]; exact mono_comp _ _
  have hMiso : Mono (L.map ((tensorLeft M).map f)) := by
    have hInv : Mono (((Functor.Monoidal.commTensorLeft L M).app (ModuleCat.of V I)).inv ≫
        ((Functor.Monoidal.commTensorLeft L M).hom.app (ModuleCat.of V I) ≫
          (tensorLeft M ⋙ L).map f)) := mono_comp _ _
    have hid : ((Functor.Monoidal.commTensorLeft L M).app (ModuleCat.of V I)).inv ≫
        (((Functor.Monoidal.commTensorLeft L M).hom.app (ModuleCat.of V I) ≫
          (tensorLeft M ⋙ L).map f)) = L.map ((tensorLeft M).map f) :=
      Iso.inv_hom_id_assoc ((Functor.Monoidal.commTensorLeft L M).app (ModuleCat.of V I))
        ((tensorLeft M ⋙ L).map f)
    rwa [hid] at hInv
  have hl : S.IsAlmostZero (LinearMap.ker (I.subtype.lTensor M)) :=
    (Almost.Module.mono_toAlmost_map_iff S _).mp hMiso
  let eK := LinearMap.kerEquivOfComp (TensorProduct.comm V M I) (TensorProduct.comm V M V)
    (f := I.subtype.lTensor M) (g := I.subtype.rTensor M) (by ext m a; rfl)
  exact (eK.isAlmostZero_iff S).mp hl

/-- **Finite-limit criterion in `Almost.Module S`**: `M : ModuleCat.{u} V` is almost flat over `S`
if and only if `M^a ⊗ - : Almost.Module S ⥤ Almost.Module S` preserves finite limits. -/
theorem isAlmostFlat_iff_preservesFiniteLimits_tensorLeft (M : ModuleCat.{u} V) :
    S.IsAlmostFlat M ↔ PreservesFiniteLimits (tensorLeft ((Almost.Module.toAlmost S).obj M)) := by
  refine ⟨fun hM ↦ ?_, fun _ ↦ (S.isAlmostFlat_iff_forall_ideal M).mpr
    (S.almostFlat_of_preservesMonomorphisms_tensorLeft M)⟩
  have : _root_.Module.Flat V (ModuleCat.of V (S.tilde ⊗[V] M)) :=
    (isAlmostFlat_iff_flat_tilde_tensor S M).mp hM
  let L := Almost.Module.toAlmost S
  let sh := Almost.Module.shriek S
  apply (ObjectProperty.SerreClassLocalization.preservesFiniteLimits_comp_iff L S.almostZero _).mp
  have iso2 : L ≅ (L ⋙ sh) ⋙ L :=
    (Functor.rightUnitor L).symm ≪≫
      Functor.isoWhiskerLeft L (asIso (Almost.Module.adjShriek S).unit) ≪≫
      (Functor.associator L sh L).symm
  have natIso : tensorLeft M ⋙ tensorLeft (ModuleCat.of V S.tilde) ≅
      tensorLeft (ModuleCat.of V (S.tilde ⊗[V] M)) :=
    NatIso.ofComponents (fun X ↦ (TensorProduct.assoc V S.tilde M X).symm.toModuleIso) fun _ ↦
      ModuleCat.hom_ext <| TensorProduct.ext' fun t z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul m x => rfl
        | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  have totalIso : L ⋙ tensorLeft (L.obj M) ≅
      tensorLeft (ModuleCat.of V (S.tilde ⊗[V] M)) ⋙ L :=
    Functor.Monoidal.commTensorLeft L M ≪≫ Functor.isoWhiskerLeft (tensorLeft M) iso2 ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft (tensorLeft M) (Almost.Module.toAlmostCompShriekIso S) ≪≫ natIso) L
  exact preservesFiniteLimits_of_natIso totalIso.symm

/-- **Monomorphism criterion in `Almost.Module S`**: `M : ModuleCat.{u} V` is almost flat over `S`
if and only if `M^a ⊗ - : Almost.Module S ⥤ Almost.Module S` preserves monomorphisms. -/
theorem isAlmostFlat_iff_preservesMonomorphisms_tensorLeft (M : ModuleCat.{u} V) :
    S.IsAlmostFlat M ↔
      Functor.PreservesMonomorphisms (tensorLeft ((Almost.Module.toAlmost S).obj M)) := by
  refine ⟨fun hM ↦ ?_, fun _ ↦ (S.isAlmostFlat_iff_forall_ideal M).mpr
    (S.almostFlat_of_preservesMonomorphisms_tensorLeft M)⟩
  have := (S.isAlmostFlat_iff_preservesFiniteLimits_tensorLeft M).mp hM; infer_instance

private noncomputable def torIsoTor' (M N : ModuleCat.{u} V) (n : ℕ) :
    (((Tor (ModuleCat.{u} V) n).obj M).obj N) ≅ (((Tor' (ModuleCat.{u} V) n).obj N).obj M) := by
  let α := BraidedCategory.tensorLeftIsoTensorRight M
  exact
    { hom := (NatTrans.leftDerived α.hom n).app N
      inv := (NatTrans.leftDerived α.inv n).app N
      hom_inv_id := by
        change (NatTrans.leftDerived α.hom n ≫ NatTrans.leftDerived α.inv n).app N = 𝟙 _
        rw [← NatTrans.leftDerived_comp, Iso.hom_inv_id, NatTrans.leftDerived_id]; rfl
      inv_hom_id := by
        change (NatTrans.leftDerived α.inv n ≫ NatTrans.leftDerived α.hom n).app N = 𝟙 _
        rw [← NatTrans.leftDerived_comp, Iso.inv_hom_id, NatTrans.leftDerived_id]; rfl }

/-- Flatness of `S.tilde` identifies almost vanishing of `Tor_n^V(M, N)` over `S` with vanishing of
`Tor_n^V(S.tilde ⊗[V] M, N)`. -/
theorem isAlmostZero_Tor_iff_isZero_Tor_tilde_tensor (M N : ModuleCat.{u} V) (n : ℕ) :
    S.IsAlmostZero (((Tor (ModuleCat.{u} V) n).obj M).obj N) ↔
      IsZero (((Tor (ModuleCat.{u} V) n).obj (ModuleCat.of V (S.tilde ⊗[V] M))).obj N) := by
  let P := projectiveResolution N
  let G := tensorLeft (ModuleCat.of V S.tilde)
  let FM := (tensoringLeft (ModuleCat.{u} V)).obj M
  let FTM := (tensoringLeft (ModuleCat.{u} V)).obj (ModuleCat.of V (S.tilde ⊗[V] M))
  let K := (FM.mapHomologicalComplex _).obj P.complex
  let K' := (FTM.mapHomologicalComplex _).obj P.complex
  have h1 : S.IsAlmostZero (((Tor (ModuleCat.{u} V) n).obj M).obj N) ↔
      S.IsAlmostZero (K.homology n) := (P.isoLeftDerivedObj FM n).toLinearEquiv.isAlmostZero_iff S
  rw [h1, S.isAlmostZero_iff_subsingleton_tilde_tensor,
    ← ModuleCat.isZero_of_iff_subsingleton (R := V)]
  change IsZero (G.obj (K.homology n)) ↔ _
  have hG : IsZero (G.obj (K.homology n)) ↔ IsZero (((K.sc n).map G).homology) :=
    ⟨fun h ↦ h.of_iso ((K.sc n).mapHomologyIso G),
      fun h ↦ h.of_iso ((K.sc n).mapHomologyIso G).symm⟩
  have hK' : IsZero (((Tor (ModuleCat.{u} V) n).obj (ModuleCat.of V (S.tilde ⊗[V] M))).obj N) ↔
      IsZero (K'.homology n) :=
    ⟨fun h ↦ h.of_iso (P.isoLeftDerivedObj FTM n).symm,
      fun h ↦ h.of_iso (P.isoLeftDerivedObj FTM n)⟩
  rw [hG, ← ShortComplex.exact_iff_isZero_homology, hK',
    ← HomologicalComplex.exactAt_iff_isZero_homology]
  let e : (G.mapHomologicalComplex _).obj K ≅ K' :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ (TensorProduct.assoc V S.tilde M (P.complex.X k)).symm.toModuleIso)
      fun _ _ _ ↦ ModuleCat.hom_ext <| TensorProduct.ext' fun t z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul m x => rfl
        | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  change ((G.mapHomologicalComplex _).obj K).ExactAt n ↔ K'.ExactAt n
  exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- **Higher `Tor` criterion for almost flatness**: `M` is almost flat over `S` if and only if
`Tor_{n+1}^V(M, N)` is almost zero over `S` for all `N : ModuleCat.{u} V` and `n : ℕ`. -/
theorem isAlmostFlat_iff_isAlmostZero_Tor_succ (M : ModuleCat.{u} V) :
    S.IsAlmostFlat M ↔
      ∀ (N : ModuleCat.{u} V) (n : ℕ),
        S.IsAlmostZero (((Tor (ModuleCat.{u} V) (n + 1)).obj M).obj N) := by
  rw [isAlmostFlat_iff_flat_tilde_tensor]
  refine ⟨fun hflat N n ↦ ?_, fun hTor ↦ ModuleCat.flat_of_isZero_Tor'_one
    (ModuleCat.of V (S.tilde ⊗[V] M)) fun N ↦
      ((S.isAlmostZero_Tor_iff_isZero_Tor_tilde_tensor M N 1).mp (hTor N 0)).of_iso
        (torIsoTor' (ModuleCat.of V (S.tilde ⊗[V] M)) N 1).symm⟩
  have : _root_.Module.Flat V (ModuleCat.of V (S.tilde ⊗[V] M)) := hflat
  exact (S.isAlmostZero_Tor_iff_isZero_Tor_tilde_tensor M N (n + 1)).mpr
    (ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of V (S.tilde ⊗[V] M)) N n)

/-- **`Tor_1` criterion for almost flatness**: `M` is almost flat over `S` if and only if
`Tor_1^V(M, N)` is almost zero over `S` for every `N : ModuleCat.{u} V`. -/
theorem isAlmostFlat_iff_isAlmostZero_Tor_one (M : ModuleCat.{u} V) :
    S.IsAlmostFlat M ↔
      ∀ N : ModuleCat.{u} V, S.IsAlmostZero (((Tor (ModuleCat.{u} V) 1).obj M).obj N) := by
  refine ⟨fun hM N ↦ (S.isAlmostFlat_iff_isAlmostZero_Tor_succ M).mp hM N 0, fun hTor ↦ ?_⟩
  rw [isAlmostFlat_iff_flat_tilde_tensor]
  exact ModuleCat.flat_of_isZero_Tor'_one (ModuleCat.of V (S.tilde ⊗[V] M)) fun N ↦
    ((S.isAlmostZero_Tor_iff_isZero_Tor_tilde_tensor M N 1).mp (hTor N)).of_iso
      (torIsoTor' (ModuleCat.of V (S.tilde ⊗[V] M)) N 1).symm

/-- Right-variable higher `Tor'` criterion for almost flatness. -/
theorem isAlmostFlat_iff_isAlmostZero_Tor'_succ (M : ModuleCat.{u} V) :
    S.IsAlmostFlat M ↔
      ∀ (N : ModuleCat.{u} V) (n : ℕ),
        S.IsAlmostZero (((Tor' (ModuleCat.{u} V) (n + 1)).obj N).obj M) := by
  rw [S.isAlmostFlat_iff_isAlmostZero_Tor_succ]
  exact forall₂_congr fun N n ↦ (torIsoTor' M N (n + 1)).toLinearEquiv.isAlmostZero_iff S

/-- Right-variable `Tor'_1` criterion for almost flatness. -/
theorem isAlmostFlat_iff_isAlmostZero_Tor'_one (M : ModuleCat.{u} V) :
    S.IsAlmostFlat M ↔
      ∀ N : ModuleCat.{u} V, S.IsAlmostZero (((Tor' (ModuleCat.{u} V) 1).obj N).obj M) := by
  rw [S.isAlmostFlat_iff_isAlmostZero_Tor_one]
  exact forall_congr' fun N ↦ (torIsoTor' M N 1).toLinearEquiv.isAlmostZero_iff S

/-- **Eight-way characterization of almost flatness** for `M : ModuleCat.{u} V`. -/
theorem tfae_isAlmostFlat (M : ModuleCat.{u} V) :
    List.TFAE
      [ S.IsAlmostFlat M,
        _root_.Module.Flat V (S.tilde ⊗[V] M),
        Functor.PreservesMonomorphisms (tensorLeft ((Almost.Module.toAlmost S).obj M)),
        ∀ ⦃N₁ N₂ N₃ : Type u⦄ [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂]
          [_root_.Module V N₂] [AddCommGroup N₃] [_root_.Module V N₃]
          ⦃f : N₁ →ₗ[V] N₂⦄ ⦃g : N₂ →ₗ[V] N₃⦄,
          Function.Exact f g →
            S.IsAlmostZero (LinearMap.ker (g.lTensor M) ⧸
              (LinearMap.range (f.lTensor M)).comap (LinearMap.ker (g.lTensor M)).subtype),
        ∀ (N : ModuleCat.{u} V) (n : ℕ),
          S.IsAlmostZero (((Tor (ModuleCat.{u} V) (n + 1)).obj M).obj N),
        ∀ N : ModuleCat.{u} V,
          S.IsAlmostZero (((Tor (ModuleCat.{u} V) 1).obj M).obj N),
        ∀ I : Ideal V, S.IsAlmostZero (LinearMap.ker (I.subtype.rTensor M)),
        ∀ I : Ideal V, I.FG → S.IsAlmostZero (LinearMap.ker (I.subtype.rTensor M)) ] := by
  tfae_have 1 ↔ 2 := S.isAlmostFlat_iff_flat_tilde_tensor M
  tfae_have 1 ↔ 3 := S.isAlmostFlat_iff_preservesMonomorphisms_tensorLeft M
  tfae_have 1 ↔ 4 := S.isAlmostFlat_iff_exact M
  tfae_have 1 ↔ 5 := S.isAlmostFlat_iff_isAlmostZero_Tor_succ M
  tfae_have 1 ↔ 6 := S.isAlmostFlat_iff_isAlmostZero_Tor_one M
  tfae_have 1 ↔ 7 := S.isAlmostFlat_iff_forall_ideal M
  tfae_have 1 ↔ 8 := S.isAlmostFlat_iff_forall_fg_ideal M
  tfae_finish

end CategoricalAndTor

/-! ### Classical, zero, and almost-zero specializations -/

section ClassicalAndZero

variable {M : Type v} [AddCommGroup M] [_root_.Module V M]

/-- Over `classical V = (V, V)`, almost flatness coincides with flatness. -/
@[simp, grind =]
theorem isAlmostFlat_classical_iff : (classical V).IsAlmostFlat M ↔ _root_.Module.Flat V M := by
  rw [isAlmostFlat_iff_flat_tilde_tensor]
  exact _root_.Module.Flat.equiv_iff
    (LinearEquiv.ofBijective _ (isFirm_iff_bijective.mp (isFirm_classical M)))

variable {S} in
/-- Every almost zero `V`-module is almost flat over `S`. -/
theorem IsAlmostZero.isAlmostFlat (h : S.IsAlmostZero M) : S.IsAlmostFlat M :=
  isAlmostFlat_iff.mpr fun _ _ _ _ _ _ f _ ↦
    (h.tensorProduct _).of_injective (LinearMap.ker (f.rTensor M)).injective_subtype

/-- Over `zero V = (V, 0)`, every `V`-module is almost flat. -/
@[simp]
theorem isAlmostFlat_zero : (zero V).IsAlmostFlat M := isAlmostZero_zero.isAlmostFlat

/-- Over `classical V = (V, V)`, almost faithfulness means reflecting subsingleton tensor
products. -/
theorem isAlmostFaithful_classical_iff : (classical V).IsAlmostFaithful M ↔
    ∀ ⦃N : Type (max u v)⦄ [AddCommGroup N] [_root_.Module V N],
      Subsingleton (M ⊗[V] N) → Subsingleton N := by
  simp only [isAlmostFaithful_iff, isAlmostZero_classical_iff]

/-- Over `classical V = (V, V)`, almost faithful flatness coincides with `Module.FaithfullyFlat`. -/
theorem isAlmostFaithfullyFlat_classical_iff :
    (classical V).IsAlmostFaithfullyFlat M ↔ _root_.Module.FaithfullyFlat V M := by
  rw [isAlmostFaithfullyFlat_iff, isAlmostFlat_classical_iff, isAlmostFaithful_classical_iff,
    _root_.Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality]

/-- Over `zero V = (V, 0)`, every `V`-module is almost faithful. -/
@[simp]
theorem isAlmostFaithful_zero : (zero V).IsAlmostFaithful M :=
  isAlmostFaithful_iff.mpr fun _ _ _ _ ↦ isAlmostZero_zero

/-- Over `zero V = (V, 0)`, every `V`-module is almost faithfully flat. -/
theorem isAlmostFaithfullyFlat_zero : (zero V).IsAlmostFaithfullyFlat M :=
  ⟨isAlmostFlat_zero, isAlmostFaithful_zero⟩

/-- The base ring `V` is almost flat over every basic setup `S` on `V`. -/
@[simp]
theorem isAlmostFlat_self : S.IsAlmostFlat V :=
  (S.isAlmostFlat_iff_flat_tilde_tensor V).mpr
    (_root_.Module.Flat.of_linearEquiv (TensorProduct.rid V S.tilde))

/-- The base ring `V` is almost faithful over every basic setup `S` on `V`. -/
@[simp]
theorem isAlmostFaithful_self : S.IsAlmostFaithful V :=
  isAlmostFaithful_iff.mpr fun N _ _ h ↦ ((TensorProduct.lid V N).isAlmostZero_iff S).mp h

/-- The base ring `V` is almost faithfully flat over every basic setup `S` on `V`. -/
theorem isAlmostFaithfullyFlat_self : S.IsAlmostFaithfullyFlat V :=
  ⟨S.isAlmostFlat_self, S.isAlmostFaithful_self⟩

end ClassicalAndZero

end Characterizations

/-! ### Permanence of almost flatness and projectivity implication -/

section Permanence

variable {V : Type u} [CommRing V]

section FlatAndProjective

variable (S : BasicSetup V) {M : Type v} [AddCommGroup M] [_root_.Module V M]

/-- Every flat `V`-module is almost flat over `S`. -/
theorem isAlmostFlat_of_flat [_root_.Module.Flat V M] : S.IsAlmostFlat M := by
  rw [isAlmostFlat_iff_flat_tilde_tensor]; infer_instance

variable {S} in
/-- Every almost finite projective `V`-module over `S` is almost flat over `S`. -/
theorem IsAlmostFiniteProjective.isAlmostFlat (h : S.IsAlmostFiniteProjective M) :
    S.IsAlmostFlat M := by
  refine isAlmostFlat_iff.mpr fun N₁ N₂ _ _ _ _ f hf ↦ isAlmostZero_iff.mpr fun ε hε z ↦ ?_
  obtain ⟨n, u, v, huv⟩ := isAlmostFiniteProjective_iff.mp h ε hε
  have hu0 : u.lTensor N₁ z.1 = 0 :=
    _root_.Module.Flat.rTensor_preserves_injective_linearMap f hf <| by
      have hcomm : f.rTensor (Fin n → V) ∘ₗ u.lTensor N₁ = u.lTensor N₂ ∘ₗ f.rTensor M :=
        TensorProduct.ext' fun _ _ ↦ rfl
      simpa only [LinearMap.comp_apply, LinearMap.mem_ker.mp z.2, map_zero] using
        LinearMap.congr_fun hcomm z.1
  apply Subtype.ext
  calc (ε • z : LinearMap.ker (f.rTensor M)).1
      = (ε • LinearMap.id (R := V) (M := M)).lTensor N₁ z.1 := by
        rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, Submodule.coe_smul, LinearMap.smul_apply,
          LinearMap.id_apply]
    _ = v.lTensor N₁ (u.lTensor N₁ z.1) := by
        rw [← huv, LinearMap.lTensor_comp, LinearMap.comp_apply]
    _ = 0 := by rw [hu0, map_zero]

end FlatAndProjective

section Invariance

variable {S : BasicSetup V} {M : Type v} {M' : Type w}
  [AddCommGroup M] [_root_.Module V M] [AddCommGroup M'] [_root_.Module V M']

/-- Almost flatness is invariant under almost isomorphisms. -/
theorem IsAlmostIso.isAlmostFlat_iff {f : M →ₗ[V] M'} (hf : S.IsAlmostIso f) :
    S.IsAlmostFlat M ↔ S.IsAlmostFlat M' := by
  rw [isAlmostFlat_iff_flat_tilde_tensor, isAlmostFlat_iff_flat_tilde_tensor]
  exact _root_.Module.Flat.equiv_iff (LinearEquiv.ofBijective _ hf.lTensor_bijective)

variable (S) in
/-- Linearly equivalent `V`-modules have equivalent almost flatness over `S`. -/
theorem _root_.LinearEquiv.isAlmostFlat_iff (e : M ≃ₗ[V] M') :
    S.IsAlmostFlat M ↔ S.IsAlmostFlat M' :=
  (S.isAlmostIso_of_bijective e.bijective).isAlmostFlat_iff

/-- Almost faithfulness is invariant under almost isomorphisms. -/
theorem IsAlmostIso.isAlmostFaithful_iff {f : M →ₗ[V] M'} (hf : S.IsAlmostIso f) :
    S.IsAlmostFaithful M ↔ S.IsAlmostFaithful M' :=
  ⟨fun h ↦ BasicSetup.isAlmostFaithful_iff.mpr fun N _ _ h' ↦
    h.of_tensorProduct_isAlmostZero (((hf.rTensor N).isAlmostZero_iff).mpr h'),
   fun h ↦ BasicSetup.isAlmostFaithful_iff.mpr fun N _ _ h' ↦
    h.of_tensorProduct_isAlmostZero (((hf.rTensor N).isAlmostZero_iff).mp h')⟩

/-- Almost faithful flatness is invariant under almost isomorphisms. -/
theorem IsAlmostIso.isAlmostFaithfullyFlat_iff {f : M →ₗ[V] M'} (hf : S.IsAlmostIso f) :
    S.IsAlmostFaithfullyFlat M ↔ S.IsAlmostFaithfullyFlat M' := by
  rw [BasicSetup.isAlmostFaithfullyFlat_iff, BasicSetup.isAlmostFaithfullyFlat_iff,
    hf.isAlmostFlat_iff, hf.isAlmostFaithful_iff]

end Invariance

section AlgebraicClosure

variable {S : BasicSetup V}

/-- Almost flatness passes to linear retracts. -/
theorem IsAlmostFlat.of_retract {M : Type v} {N : Type w}
    [AddCommGroup M] [_root_.Module V M] [AddCommGroup N] [_root_.Module V N]
    (hM : S.IsAlmostFlat M) (i : N →ₗ[V] M) (r : M →ₗ[V] N) (hri : r ∘ₗ i = LinearMap.id) :
    S.IsAlmostFlat N := by
  have := (isAlmostFlat_iff_flat_tilde_tensor S M).mp hM
  rw [isAlmostFlat_iff_flat_tilde_tensor]
  exact _root_.Module.Flat.of_retract (i.lTensor S.tilde) (r.lTensor S.tilde)
    (by rw [← LinearMap.lTensor_comp, hri, LinearMap.lTensor_id])

variable (S) in
/-- A binary product `M₁ × M₂` is almost flat over `S` iff both `M₁` and `M₂` are almost flat. -/
@[simp, grind =]
theorem isAlmostFlat_prod_iff {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [_root_.Module V M₁] [AddCommGroup M₂] [_root_.Module V M₂] :
    S.IsAlmostFlat (M₁ × M₂) ↔ S.IsAlmostFlat M₁ ∧ S.IsAlmostFlat M₂ := by
  refine ⟨fun h ↦ ⟨h.of_retract (LinearMap.inl V M₁ M₂) (LinearMap.fst V M₁ M₂)
      (LinearMap.fst_comp_inl V M₁ M₂),
    h.of_retract (LinearMap.inr V M₁ M₂) (LinearMap.snd V M₁ M₂)
      (LinearMap.snd_comp_inr V M₁ M₂)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [isAlmostFlat_iff_forall_ideal] at h₁ h₂ ⊢
  intro I
  let eI := TensorProduct.prodRight V V I M₁ M₂
  let eV := TensorProduct.prodRight V V V M₁ M₂
  have hcomm : ∀ t : I ⊗[V] (M₁ × M₂),
      eV (I.subtype.rTensor (M₁ × M₂) t) =
        (I.subtype.rTensor M₁ (eI t).1, I.subtype.rTensor M₂ (eI t).2) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a p => rfl
    | add x y hx hy => simp only [map_add, Prod.fst_add, Prod.snd_add, hx, hy]; rfl
  refine isAlmostZero_iff.mpr fun ε hε z ↦ Subtype.ext <| eI.injective ?_
  have hz : (I.subtype.rTensor M₁ (eI z.1).1, I.subtype.rTensor M₂ (eI z.1).2) = 0 := by
    rw [← hcomm, z.2, map_zero]
  rw [Submodule.coe_smul, map_smul, Submodule.coe_zero, map_zero]
  exact Prod.ext
    (congrArg Subtype.val ((h₁ I).smul_eq_zero hε ⟨(eI z.1).1, congrArg Prod.fst hz⟩))
    (congrArg Subtype.val ((h₂ I).smul_eq_zero hε ⟨(eI z.1).2, congrArg Prod.snd hz⟩))

/-- Binary product of almost flat modules. -/
theorem IsAlmostFlat.prod {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [_root_.Module V M₁] [AddCommGroup M₂] [_root_.Module V M₂]
    (h₁ : S.IsAlmostFlat M₁) (h₂ : S.IsAlmostFlat M₂) : S.IsAlmostFlat (M₁ × M₂) :=
  (S.isAlmostFlat_prod_iff).mpr ⟨h₁, h₂⟩

variable (S) in
/-- A direct sum `⨁ i, M i` is almost flat over `S` if and only if every `M i` is almost flat. -/
@[simp]
theorem isAlmostFlat_directSum_iff {ι : Type w₁} {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, _root_.Module V (M i)] :
    S.IsAlmostFlat (⨁ i, M i) ↔ ∀ i, S.IsAlmostFlat (M i) := by
  classical
  simp_rw [isAlmostFlat_iff_flat_tilde_tensor]
  rw [_root_.Module.Flat.equiv_iff (TensorProduct.directSumRight V V S.tilde M),
    _root_.Module.Flat.directSum_iff]

/-- Arbitrary direct sum of almost flat modules. -/
theorem IsAlmostFlat.directSum {ι : Type w₁} {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, _root_.Module V (M i)]
    (h : ∀ i, S.IsAlmostFlat (M i)) : S.IsAlmostFlat (⨁ i, M i) :=
  (S.isAlmostFlat_directSum_iff).mpr h

/-- Direct sum `Π₀ i, M i` of almost flat modules is almost flat. -/
theorem IsAlmostFlat.dfinsupp {ι : Type w₁} {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, _root_.Module V (M i)]
    (h : ∀ i, S.IsAlmostFlat (M i)) : S.IsAlmostFlat (Π₀ i, M i) :=
  (S.isAlmostFlat_directSum_iff).mpr h

/-- Finitely supported functions `ι →₀ M` into an almost flat module form an almost flat module. -/
theorem IsAlmostFlat.finsupp {M : Type v} [AddCommGroup M] [_root_.Module V M]
    (hM : S.IsAlmostFlat M) (ι : Type w₁) : S.IsAlmostFlat (ι →₀ M) := by
  classical
  exact ((finsuppLEquivDirectSum V M ι).isAlmostFlat_iff S).mpr (IsAlmostFlat.directSum fun _ ↦ hM)

/-- Tensor product of two almost flat `V`-modules over `S` is almost flat over `S`. -/
theorem IsAlmostFlat.tensorProduct {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [_root_.Module V M₁] [AddCommGroup M₂] [_root_.Module V M₂]
    (h₁ : S.IsAlmostFlat M₁) (h₂ : S.IsAlmostFlat M₂) : S.IsAlmostFlat (M₁ ⊗[V] M₂) := by
  rw [isAlmostFlat_iff_flat_tilde_tensor] at h₁ h₂ ⊢
  let eTilde :=
    LinearEquiv.ofBijective (S.tildeAct S.tilde) (S.isFirm_iff_bijective.mp S.isFirm_tilde)
  exact _root_.Module.Flat.of_linearEquiv <|
    (eTilde.symm.rTensor (M₁ ⊗[V] M₂)).trans
      (TensorProduct.tensorTensorTensorComm V S.tilde S.tilde M₁ M₂)

/-- **Extension stability of almost flatness**: in a short exact sequence `0 → M₁ → M₂ → M₃ → 0`
with `M₁, M₃` almost flat over `S`, `M₂` is almost flat over `S`. -/
theorem IsAlmostFlat.extension {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
    [AddCommGroup M₁] [_root_.Module V M₁] [AddCommGroup M₂] [_root_.Module V M₂]
    [AddCommGroup M₃] [_root_.Module V M₃]
    {f : M₁ →ₗ[V] M₂} {g : M₂ →ₗ[V] M₃} (h₁ : S.IsAlmostFlat M₁) (h₃ : S.IsAlmostFlat M₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    S.IsAlmostFlat M₂ := by
  rw [isAlmostFlat_iff_flat_tilde_tensor] at h₁ h₃ ⊢
  exact Function.Exact.flat_of_injective_of_surjective
    (_root_.Module.Flat.lTensor_exact S.tilde hfg)
    (_root_.Module.Flat.lTensor_preserves_injective_linearMap f hf)
    (LinearMap.lTensor_surjective S.tilde hg)

private theorem flat_directLimit {ι : Type w₁} [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
    {G : ι → Type w₂} [∀ i, AddCommGroup (G i)] [∀ i, _root_.Module V (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[V] G j) [DirectedSystem G (f · · ·)]
    [∀ i, _root_.Module.Flat V (G i)] : _root_.Module.Flat V (_root_.Module.DirectLimit G f) := by
  refine _root_.Module.Flat.of_forall_isTrivialRelation fun {l r x} hrx ↦ ?_
  cases isEmpty_or_nonempty ι
  · exact ⟨0, 0, Fin.elim0, fun _ ↦ Subsingleton.elim _ _, fun j ↦ Fin.elim0 j⟩
  · have hex : ∀ n (v : Fin n → _root_.Module.DirectLimit G f),
        ∃ k, ∃ y : Fin n → G k, ∀ i, _root_.Module.DirectLimit.of V ι G f k (y i) = v i := by
      intro n; induction n with
      | zero => exact fun _ ↦ ⟨Classical.arbitrary ι, Fin.elim0, fun i ↦ Fin.elim0 i⟩
      | succ n ih =>
        intro v; obtain ⟨k₁, y₁, hy₁⟩ := ih (v ∘ Fin.castSucc)
        obtain ⟨k₂, y₂, hy₂⟩ := _root_.Module.DirectLimit.exists_of (v (Fin.last n))
        obtain ⟨k, hk₁, hk₂⟩ := directed_of (· ≤ ·) k₁ k₂
        exact ⟨k, Fin.snoc (fun i ↦ f k₁ k hk₁ (y₁ i)) (f k₂ k hk₂ y₂),
          Fin.lastCases (by simp [hy₂]) fun i ↦ by simp [hy₁ i]⟩
    obtain ⟨k, y, hy⟩ := hex l x
    obtain ⟨m, hkm, hm0⟩ := _root_.Module.DirectLimit.of.zero_exact
      (by simpa only [map_sum, map_smul, hy] using hrx :
        _root_.Module.DirectLimit.of V ι G f k (∑ i, r i • y i) = 0)
    obtain ⟨n, a, z, hz, ha⟩ := _root_.Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (by simpa only [map_sum, map_smul] using hm0 : ∑ i, r i • f k m hkm (y i) = 0)
    refine ⟨n, a, fun t ↦ _root_.Module.DirectLimit.of V ι G f m (z t), fun i ↦ ?_, ha⟩
    simpa only [map_sum, map_smul, _root_.Module.DirectLimit.of_f, hy] using
      congrArg (_root_.Module.DirectLimit.of V ι G f m) (hz i)

/-- **Directed colimit stability of almost flatness**: `Module.DirectLimit G f` over a directed
preorder `ι` of almost flat `V`-modules is almost flat over `S`. -/
theorem IsAlmostFlat.directLimit {ι : Type w₁} [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
    {G : ι → Type w₂} [∀ i, AddCommGroup (G i)] [∀ i, _root_.Module V (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[V] G j) [DirectedSystem G (f · · ·)]
    (hG : ∀ i, S.IsAlmostFlat (G i)) : S.IsAlmostFlat (_root_.Module.DirectLimit G f) := by
  have : ∀ i, _root_.Module.Flat V (S.tilde ⊗[V] G i) := fun i ↦
    (isAlmostFlat_iff_flat_tilde_tensor S (G i)).mp (hG i)
  have : DirectedSystem (fun i ↦ S.tilde ⊗[V] G i)
      (fun i j hij ↦ ((f i j hij).lTensor S.tilde ·)) :=
    { map_self i z := by
        have hid : f i i (le_refl i) = LinearMap.id :=
          LinearMap.ext fun x ↦ DirectedSystem.map_self (f := (f · · ·)) x
        simp [hid]
      map_map k j i hij hjk z := by
        have hc : f j k hjk ∘ₗ f i j hij = f i k (hij.trans hjk) :=
          LinearMap.ext fun x ↦ DirectedSystem.map_map (f := (f · · ·)) hij hjk x
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hc] }
  have := flat_directLimit (G := fun i ↦ S.tilde ⊗[V] G i) fun i j hij ↦ (f i j hij).lTensor S.tilde
  rw [isAlmostFlat_iff_flat_tilde_tensor]
  exact _root_.Module.Flat.of_linearEquiv (TensorProduct.directLimitRight f S.tilde)

end AlgebraicClosure

section BaseChangeAndTransitivity

variable {S : BasicSetup V}

/-- **Base change of almost flatness**: if `M` is almost flat over `S`, then `W ⊗[V] M` is almost
flat over `S.baseChange W` for any commutative `V`-algebra `W`. -/
theorem IsAlmostFlat.baseChange {M : Type v} [AddCommGroup M] [_root_.Module V M]
    (hM : S.IsAlmostFlat M) (W : Type w) [CommRing W] [Algebra V W] :
    (S.baseChange W).IsAlmostFlat (W ⊗[V] M) := by
  have := (isAlmostFlat_iff_flat_tilde_tensor S M).mp hM
  rw [isAlmostFlat_iff_flat_tilde_tensor]
  let eIdeal : S.ideal.map (algebraMap V W) ≃ₗ[W] (S.baseChange W).ideal :=
    LinearEquiv.ofEq _ _ (S.baseChange_ideal W).symm
  let e₁ : W ⊗[V] S.tilde ≃ₗ[W] (S.baseChange W).tilde :=
    (Ideal.baseChangeTensorSelfEquiv W S.isIdempotentElem).trans (TensorProduct.congr eIdeal eIdeal)
  exact _root_.Module.Flat.of_linearEquiv
    (AlgebraTensorModule.distribBaseChange V W S.tilde M ≪≫ₗ e₁.rTensor (W ⊗[V] M)).symm

/-- **Base change of almost faithfulness**: if `M` is almost faithful over `S`, then `W ⊗[V] M` is
almost faithful over `S.baseChange W`. -/
theorem IsAlmostFaithful.baseChange {M : Type v} [AddCommGroup M] [_root_.Module V M]
    (hM : S.IsAlmostFaithful M) (W : Type w) [CommRing W] [Algebra V W] :
    (S.baseChange W).IsAlmostFaithful (W ⊗[V] M) := by
  refine (isAlmostFaithful_iff (S := S.baseChange W)).mpr fun Q _ _ hQ ↦ ?_
  let instModVQ : _root_.Module V Q := _root_.Module.compHom Q (algebraMap V W)
  have instTower : IsScalarTower V W Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [isAlmostZero_baseChange_iff (S := S) (W := W)] at hQ ⊢
  let e : ((W ⊗[V] M) ⊗[W] Q) ≃ₗ[V] (M ⊗[V] Q) :=
    ((TensorProduct.comm W (W ⊗[V] M) Q).trans
      (AlgebraTensorModule.cancelBaseChange V W W Q M)).restrictScalars V ≪≫ₗ
      TensorProduct.comm V Q M
  exact hM.of_tensorProduct_isAlmostZero ((e.isAlmostZero_iff S).mp hQ)

/-- **Base change of almost faithful flatness** along any commutative `V`-algebra `W`. -/
theorem IsAlmostFaithfullyFlat.baseChange {M : Type v} [AddCommGroup M] [_root_.Module V M]
    (hM : S.IsAlmostFaithfullyFlat M) (W : Type w) [CommRing W] [Algebra V W] :
    (S.baseChange W).IsAlmostFaithfullyFlat (W ⊗[V] M) :=
  isAlmostFaithfullyFlat_iff.mpr ⟨hM.isAlmostFlat.baseChange W, hM.isAlmostFaithful.baseChange W⟩

private theorem smul_eq_zero_of_comp_rTensor_eq_zero {W : Type*} [CommRing W] {S' : BasicSetup W}
    {P Q R N : Type*} [AddCommGroup P] [_root_.Module W P] [AddCommGroup Q] [_root_.Module W Q]
    [AddCommGroup R] [_root_.Module W R] [AddCommGroup N] [_root_.Module W N]
    {π : P →ₗ[W] Q} {ι : Q →ₗ[W] R} (hπ : Function.Surjective π)
    (hker_π : S'.IsAlmostZero (LinearMap.ker π))
    (hker_ι : S'.IsAlmostZero (LinearMap.ker (ι.rTensor N)))
    {δ : W} (hδ : δ ∈ S'.ideal) {z : P ⊗[W] N} (hz : (ι ∘ₗ π).rTensor N z = 0) : δ • z = 0 := by
  refine S'.mul_induction_on hδ (fun a ha b hb ↦ ?_) fun x y hx hy ↦ by
    rw [add_smul, hx, hy, add_zero]
  have hπz : π.rTensor N z ∈ LinearMap.ker (ι.rTensor N) := by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; exact hz
  have hbz : π.rTensor N (b • z) = 0 := by
    rw [map_smul]; exact congrArg Subtype.val (hker_ι.smul_eq_zero hb ⟨π.rTensor N z, hπz⟩)
  obtain ⟨y, hy⟩ := (rTensor_exact N (LinearMap.exact_subtype_ker_map π) hπ (b • z)).mp hbz
  have hkerW : S'.IsAlmostZero (LinearMap.ker π ⊗[W] N) :=
    ((TensorProduct.comm W N (LinearMap.ker π)).isAlmostZero_iff S').mp (hker_π.tensorProduct N)
  rw [mul_smul, ← hy, ← map_smul, hkerW.smul_eq_zero ha y, map_zero]

/-- **Scalar-tower transitivity of almost flatness**: if `W` is almost flat over `S` and `N` is
almost flat over `S.baseChange W`, then `N` is almost flat over `S`. -/
theorem IsAlmostFlat.trans {W : Type w₁} [CommRing W] [Algebra V W]
    {N : Type w₂} [AddCommGroup N] [_root_.Module V N] [_root_.Module W N] [IsScalarTower V W N]
    (hW : S.IsAlmostFlat W) (hN : (S.baseChange W).IsAlmostFlat N) : S.IsAlmostFlat N := by
  rw [isAlmostFlat_iff_forall_ideal]
  intro I
  let J := I.map (algebraMap V W)
  let P_W : Type (max u w₁) := W ⊗[V] I
  let π : P_W →ₗ[W] J := (Algebra.idealMap W I).liftBaseChange W
  have hcomp_π : J.subtype ∘ₗ π =
      (AlgebraTensorModule.rid V W W).toLinearMap ∘ₗ I.subtype.baseChange W :=
    LinearMap.restrictScalars_injective V (by ext w a; simp [π, Algebra.smul_def, mul_comm])
  have hker_π : (S.baseChange W).IsAlmostZero (LinearMap.ker π) := by
    have hker_eq : LinearMap.ker π = LinearMap.ker (I.subtype.baseChange W) := by
      ext x; have h := LinearMap.congr_fun hcomp_π x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
      rw [← Subtype.coe_inj, Submodule.coe_zero]
      exact ⟨fun hx ↦ (AlgebraTensorModule.rid V W W).injective (by simpa [hx] using h.symm),
        fun hx ↦ by simpa [hx] using h⟩
    rw [hker_eq, isAlmostZero_ker_baseChange_iff, LinearMap.restrictScalars_baseChange]
    exact hW.ker_lTensor I.injective_subtype
  let eI : P_W ⊗[W] N ≃ₗ[V] I ⊗[V] N :=
    ((TensorProduct.comm W P_W N).trans
      (AlgebraTensorModule.cancelBaseChange V W W N I)).restrictScalars V ≪≫ₗ
      TensorProduct.comm V N I
  let eW : W ⊗[W] N ≃ₗ[V] V ⊗[V] N :=
    (TensorProduct.lid W N).restrictScalars V ≪≫ₗ (TensorProduct.lid V N).symm
  have hladder : ∀ x : P_W ⊗[W] N, eW ((J.subtype ∘ₗ π).rTensor N x) =
      I.subtype.rTensor N (eI x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul z n =>
      induction z using TensorProduct.inductionOn with
      | tmul w a =>
        change (1 : V) ⊗ₜ[V] ((w * algebraMap V W a.1) • n) = a.1 ⊗ₜ[V] (w • n)
        rw [mul_comm, mul_smul, algebraMap_smul, ← smul_tmul, smul_eq_mul, mul_one]
      | add x y hx hy => rw [add_tmul, map_add, map_add, map_add, map_add, hx, hy]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  refine isAlmostZero_iff.mpr fun ε hε z ↦ Subtype.ext ?_
  have hψ : (J.subtype ∘ₗ π).rTensor N (eI.symm z.1) = 0 := by
    apply eW.injective; rw [hladder, eI.apply_symm_apply, LinearMap.mem_ker.mp z.2, map_zero]
  have hz' : algebraMap V W ε • eI.symm z.1 = 0 :=
    smul_eq_zero_of_comp_rTensor_eq_zero (Ideal.liftBaseChange_idealMap_surjective W I) hker_π
      (hN.ker_rTensor J.injective_subtype)
      (S.baseChange_ideal W ▸ Ideal.mem_map_of_mem (algebraMap V W) hε) hψ
  rw [algebraMap_smul] at hz'
  simpa only [map_smul, LinearEquiv.apply_symm_apply, Submodule.coe_smul, Submodule.coe_zero]
    using (by rw [hz', map_zero] : eI (ε • eI.symm z.1) = 0)

/-- **Scalar-tower transitivity of almost faithfulness**. -/
theorem IsAlmostFaithful.trans {W : Type w₁} [CommRing W] [Algebra V W]
    {N : Type w₂} [AddCommGroup N] [_root_.Module V N] [_root_.Module W N] [IsScalarTower V W N]
    (hW : S.IsAlmostFaithful W) (hN : (S.baseChange W).IsAlmostFaithful N) :
    S.IsAlmostFaithful N := by
  refine (isAlmostFaithful_iff (S := S)).mpr fun P _ _ hNP ↦ hW.of_tensorProduct_isAlmostZero ?_
  let e := (AlgebraTensorModule.cancelBaseChange V W W N P).restrictScalars V
  exact (isAlmostZero_baseChange_iff S W _).mp <| hN.of_tensorProduct_isAlmostZero <|
    (isAlmostZero_baseChange_iff S W _).mpr ((e.isAlmostZero_iff S).mpr hNP)

/-- **Scalar-tower transitivity of almost faithful flatness**. -/
theorem IsAlmostFaithfullyFlat.trans {W : Type w₁} [CommRing W] [Algebra V W]
    {N : Type w₂} [AddCommGroup N] [_root_.Module V N] [_root_.Module W N] [IsScalarTower V W N]
    (hW : S.IsAlmostFaithfullyFlat W) (hN : (S.baseChange W).IsAlmostFaithfullyFlat N) :
    S.IsAlmostFaithfullyFlat N :=
  isAlmostFaithfullyFlat_iff.mpr
    ⟨hW.isAlmostFlat.trans hN.isAlmostFlat, hW.isAlmostFaithful.trans hN.isAlmostFaithful⟩

end BaseChangeAndTransitivity

end Permanence

section HomologyTensorBridge

variable {V : Type u} [CommRing V] {S : BasicSetup V}

/-- For an almost flat `V`-module `M` and `g ∘ₗ f = 0`, the homology of `M ⊗[V] N_•` is almost zero
over `S` if and only if `M ⊗[V] (ker g ⧸ im f)` is almost zero over `S`. -/
theorem IsAlmostFlat.isAlmostZero_homology_lTensor_iff_tensorProduct
    {M : Type w} [AddCommGroup M] [_root_.Module V M] (hM : S.IsAlmostFlat M)
    {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    [AddCommGroup N₃] [_root_.Module V N₃]
    {f : N₁ →ₗ[V] N₂} {g : N₂ →ₗ[V] N₃} (hgf : g ∘ₗ f = 0) :
    S.IsAlmostZero (LinearMap.ker (g.lTensor M) ⧸
        (LinearMap.range (f.lTensor M)).comap (LinearMap.ker (g.lTensor M)).subtype) ↔
      S.IsAlmostZero (M ⊗[V]
        (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype)) := by
  have := (isAlmostFlat_iff_flat_tilde_tensor S M).mp hM
  have hgfl : g.lTensor M ∘ₗ f.lTensor M = 0 := by
    rw [← LinearMap.lTensor_comp, hgf, LinearMap.lTensor_zero]
  rw [S.isAlmostZero_iff_subsingleton_tilde_tensor, S.isAlmostZero_iff_subsingleton_tilde_tensor,
    subsingleton_flat_tensor_homology_iff_exact S.tilde (f.lTensor M) (g.lTensor M) hgfl,
    exact_lTensor_tilde_iff_exact_tilde_tensor S M f g,
    ← subsingleton_flat_tensor_homology_iff_exact (S.tilde ⊗[V] M) f g hgf,
    (TensorProduct.assoc V S.tilde M _).toEquiv.subsingleton_congr]

/-- **Cokernel reflection (`lTensor` form)** for an almost faithful `V`-module. -/
theorem IsAlmostFaithful.isAlmostZero_quotient_range_lTensor_iff
    {M : Type w} [AddCommGroup M] [_root_.Module V M] (hM : S.IsAlmostFaithful M)
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommGroup N₁] [_root_.Module V N₁]
    [AddCommGroup N₂] [_root_.Module V N₂] (u : N₁ →ₗ[V] N₂) :
    S.IsAlmostZero ((M ⊗[V] N₂) ⧸ LinearMap.range (u.lTensor M)) ↔
      S.IsAlmostZero (N₂ ⧸ LinearMap.range u) := by
  rw [← (tensorQuotientRangeEquiv M u).isAlmostZero_iff S]
  exact ⟨hM.of_tensorProduct_isAlmostZero, fun h ↦ h.tensorProduct M⟩

end HomologyTensorBridge

end TauCeti.Almost.BasicSetup
