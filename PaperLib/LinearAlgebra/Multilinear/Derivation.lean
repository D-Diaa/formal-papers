module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import TauCeti.LinearAlgebra.Alternating.Derivation
public import TauCeti.LinearAlgebra.PiTensorProduct.SlotSum

/-!
# Slotwise Endomorphism Derivations, Coproduct Leibniz Laws, and Linear Derivatives

Over a commutative semiring `R` and a finite index set `ι`, a family of module endomorphisms
`φ : ∀ i, Module.End R (M i)` acts contravariantly on dependent multilinear maps
`f : (Π i, M i) →ₘₗ[R] N` by summing single-slot precompositions (`MultilinearMap.compSlot` and
`MultilinearMap.slotDerivation`). This module develops the linear, differential, Lie-commutator,
and domain-coproduct Leibniz calculus of slotwise derivations:

1. *Single-slot precomposition and slotwise endomorphism derivations*:
   Bundled single-slot precomposition `MultilinearMap.compSlot`, slotwise derivation
   `MultilinearMap.slotDerivation`, constant-family `LinearMap.multilinearDerivation`,
   postcomposition naturality, Euler homogeneity on the identity family, and the universal tensor
   slot-sum bridge to `TauCeti.PiTensorProduct.slotSum`.
2. *Directional linear derivatives, currying, alternating, and symmetric bridges*:
   Identification with Mathlib's directional linear derivative `MultilinearMap.linearDeriv` and the
   semiring Euler identity `MultilinearMap.linearDeriv_self`, left-currying decomposition along
   `Fin (n + 1)`, compatibility with `LinearMap.alternatingDerivation`, reindexing naturality, and
   preservation of `MultilinearMap.IsSymmetric`.
3. *Lie commutator reversal and non-commutativity witness*:
   Contravariant commutator reversal `D_φ ∘ D_ψ - D_ψ ∘ D_φ = D_{ψ ∘ φ} - D_{φ ∘ ψ}` on general
   dependent multilinear maps and an explicit `ℤ × ℤ` shear witness demonstrating non-commutativity.
4. *Domain-coproduct and bilinear cup-product Leibniz rules*:
   Exact Leibniz product law for `MultilinearMap.domCoprodDep` and `MultilinearMap.domCoprod`,
   paired domain-coproducts (`MultilinearMap.pairedDomCoprodDep`, `MultilinearMap.pairedDomCoprod`)
   along any `R`-bilinear map `μ : N₁ →ₗ[R] N₂ →ₗ[R] P`, their bundled bilinear maps, and
   cup-product Leibniz rules specialized to non-unital associative algebras via `LinearMap.mul`.

## Main declarations

* `MultilinearMap.compSlot`, `MultilinearMap.compSlot_def`, `MultilinearMap.compSlot_apply`:
  `R`-linear single-slot precomposition operator on dependent multilinear maps.
* `MultilinearMap.slotDerivation`, `MultilinearMap.slotDerivation_def`,
  `MultilinearMap.slotDerivation_apply`, `LinearMap.multilinearDerivation`,
  `LinearMap.multilinearDerivation_def`, `LinearMap.multilinearDerivation_apply`:
  slotwise endomorphism derivation on dependent and constant-family multilinear maps.
* `MultilinearMap.slotDerivation_id`, `LinearMap.multilinearDerivation_id`,
  `MultilinearMap.lift_slotDerivation`, `MultilinearMap.slotDerivation_apply_eq_linearDeriv`,
  `MultilinearMap.linearDeriv_self`: Euler homogeneity, universal `PiTensorProduct` slot-sum bridge,
  and directional linear-derivative identities.
* `MultilinearMap.curryLeft_slotDerivation`, `LinearMap.curryLeft_multilinearDerivation`,
  `LinearMap.toMultilinearMap_alternatingDerivation`,
  `MultilinearMap.domDomCongrLinearEquiv'_slotDerivation`,
  `MultilinearMap.domDomCongr_slotDerivation`, `LinearMap.domDomCongr_multilinearDerivation`,
  `MultilinearMap.IsSymmetric.multilinearDerivation`: currying, alternating, reindexing, and
  symmetry bridges.
* `MultilinearMap.slotDerivation_slotDerivation_sub`, `MultilinearMap.slotDerivation_comp_sub_comp`,
  `LinearMap.multilinearDerivation_multilinearDerivation_sub`,
  `LinearMap.multilinearDerivation_comp_sub_comp`,
  `MultilinearMap.exists_multilinearDerivation_commutator_ne_zero`: contravariant Lie commutator
  reversal and concrete `ℤ × ℤ` non-commuting witness.
* `MultilinearMap.slotDerivation_domCoprodDep`, `MultilinearMap.slotDerivation_domCoprod`,
  `LinearMap.multilinearDerivation_domCoprod`, `MultilinearMap.pairedDomCoprodDep`,
  `MultilinearMap.pairedDomCoprodDepBilin`, `MultilinearMap.pairedDomCoprod`,
  `MultilinearMap.pairedDomCoprodBilin`, `MultilinearMap.slotDerivation_pairedDomCoprodDep`,
  `MultilinearMap.slotDerivation_pairedDomCoprod`,
  `LinearMap.multilinearDerivation_pairedDomCoprod`,
  `MultilinearMap.slotDerivation_pairedDomCoprodDep_mul`,
  `LinearMap.multilinearDerivation_pairedDomCoprod_mul`: domain-coproduct and bilinear cup-product
  Leibniz derivation rules.
-/

@[expose] public section

open Function Finset
open scoped TensorProduct

namespace MultilinearMap

/-! ### Euler identity for directional linear derivatives over arbitrary semirings -/

section LinearDerivEuler

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : Type*} [AddCommMonoid N] [Module R N]

/-- **Euler homogeneity for `MultilinearMap.linearDeriv`**: evaluating the directional linear
derivative of a multilinear map `f` at `m` in the radial direction `m` multiplies `f m` by the
number of slots `Fintype.card ι`. -/
@[grind =]
theorem linearDeriv_self (f : (Π i, M i) →ₘₗ[R] N) (m : Π i, M i) :
    f.linearDeriv m m = Fintype.card ι • f m := by simp

end LinearDerivEuler

/-! ### Single-slot precomposition `compSlot` -/

section CompSlot

variable {R ι : Type*} [CommSemiring R] [DecidableEq ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : Type*} [AddCommMonoid N] [Module R N]

/-- Single-slot precomposition `slot_i(ψ)`: for an index `i : ι`, sends an `R`-module endomorphism
`ψ : Module.End R (M i)` to the `R`-linear endomorphism of `(Π j, M j) →ₘₗ[R] N` that applies `ψ`
in coordinate `i` while leaving all other coordinates unchanged. -/
def compSlot (i : ι) :
    Module.End R (M i) →ₗ[R] Module.End R ((Π j, M j) →ₘₗ[R] N) where
  toFun ψ := compLinearMapₗ (update (fun _ ↦ LinearMap.id) i ψ)
  map_add' ψ₁ ψ₂ := compLinearMapMultilinear.map_update_add (fun _ ↦ LinearMap.id) i ψ₁ ψ₂
  map_smul' c ψ := compLinearMapMultilinear.map_update_smul (fun _ ↦ LinearMap.id) i c ψ

/-- Explicit formula for `MultilinearMap.compSlot` in terms of `MultilinearMap.compLinearMapₗ`. -/
theorem compSlot_def (i : ι) (ψ : Module.End R (M i)) :
    compSlot (N := N) i ψ = compLinearMapₗ (update (fun _ ↦ LinearMap.id) i ψ) := rfl

/-- Evaluating `MultilinearMap.compSlot i ψ f` at `m` substitutes `ψ (m i)` into slot `i`. -/
@[simp, grind =]
theorem compSlot_apply (i : ι) (ψ : Module.End R (M i))
    (f : (Π j, M j) →ₘₗ[R] N) (m : Π j, M j) :
    compSlot i ψ f m = f (update m i (ψ (m i))) := by
  rw [compSlot_def, compLinearMapₗ_apply, compLinearMap_apply]
  refine congrArg f (funext fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hj <;> simp [*]

/-- Single-slot precomposition with the zero endomorphism annihilates every multilinear map. -/
theorem compSlot_zero (i : ι) :
    compSlot (N := N) i (0 : Module.End R (M i)) = 0 := LinearMap.map_zero (compSlot i)

/-- Single-slot precomposition is additive in the slot endomorphism. -/
theorem compSlot_add (i : ι) (ψ₁ ψ₂ : Module.End R (M i)) :
    compSlot (N := N) i (ψ₁ + ψ₂) = compSlot i ψ₁ + compSlot i ψ₂ := map_add (compSlot i) ψ₁ ψ₂

/-- Single-slot precomposition is `R`-linear in the slot endomorphism. -/
theorem compSlot_smul (i : ι) (c : R) (ψ : Module.End R (M i)) :
    compSlot (N := N) i (c • ψ) = c • compSlot i ψ := map_smul (compSlot i) c ψ

/-- Single-slot precomposition with `LinearMap.id` acts as the identity on multilinear maps. -/
@[simp, grind =]
theorem compSlot_id (i : ι) :
    compSlot (N := N) i (LinearMap.id : Module.End R (M i)) = LinearMap.id := by ext f m; simp

/-- Composing two single-slot precompositions at the same slot `i` reverses the endomorphism
composition order because endomorphisms act on inputs on the right. -/
theorem compSlot_comp_same (i : ι) (ψ₁ ψ₂ : Module.End R (M i))
    (f : (Π j, M j) →ₘₗ[R] N) :
    compSlot i ψ₁ (compSlot i ψ₂ f) = compSlot i (ψ₂ ∘ₗ ψ₁) f := by ext m; simp

/-- Single-slot precompositions at distinct slots `i ≠ j` commute. -/
theorem compSlot_comp_of_ne {i j : ι} (hij : i ≠ j)
    (ψ₁ : Module.End R (M i)) (ψ₂ : Module.End R (M j)) (f : (Π k, M k) →ₘₗ[R] N) :
    compSlot i ψ₁ (compSlot j ψ₂ f) = compSlot j ψ₂ (compSlot i ψ₁ f) := by
  ext m; simp [hij, hij.symm, update_comm hij]

end CompSlot

section CompSlotGroup

variable {R ι : Type*} [CommSemiring R] [DecidableEq ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- Single-slot precomposition respects subtraction of slot endomorphisms. -/
theorem compSlot_sub (i : ι) (ψ₁ ψ₂ : Module.End R (M i)) :
    compSlot (N := N) i (ψ₁ - ψ₂) = compSlot i ψ₁ - compSlot i ψ₂ := map_sub (compSlot i) ψ₁ ψ₂

end CompSlotGroup

/-! ### Slotwise endomorphism derivation `slotDerivation` -/

section SlotDerivation

variable {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N N' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']

/-- The **slotwise endomorphism derivation** `D_φ` associated to a family of endomorphisms
`φ : ∀ i, Module.End R (M i)`, bundled as an `R`-linear map into
`Module.End R ((Π i, M i) →ₘₗ[R] N)` by summing `MultilinearMap.compSlot i (φ i)` over all slots. -/
def slotDerivation : (∀ i, Module.End R (M i)) →ₗ[R] Module.End R ((Π i, M i) →ₘₗ[R] N) :=
  ∑ i : ι, (compSlot i).comp (LinearMap.proj i)

/-- Explicit sum decomposition of `MultilinearMap.slotDerivation` into `MultilinearMap.compSlot`
summands. -/
theorem slotDerivation_def (φ : ∀ i, Module.End R (M i)) :
    slotDerivation (N := N) φ = ∑ i : ι, compSlot i (φ i) := by simp [slotDerivation]

/-- Evaluating `MultilinearMap.slotDerivation φ f` at `m` sums `f` with `φ i` applied to `m i`
across all slots `i : ι`. -/
@[simp, grind =]
theorem slotDerivation_apply (φ : ∀ i, Module.End R (M i))
    (f : (Π i, M i) →ₘₗ[R] N) (m : Π i, M i) :
    slotDerivation φ f m = ∑ i : ι, f (update m i (φ i (m i))) := by simp [slotDerivation_def]

/-- The slotwise derivation of the zero endomorphism family is zero. -/
theorem slotDerivation_zero :
    slotDerivation (N := N) (0 : ∀ i, Module.End R (M i)) = 0 := LinearMap.map_zero slotDerivation

/-- The slotwise derivation is additive in the endomorphism family. -/
theorem slotDerivation_add (φ ψ : ∀ i, Module.End R (M i)) :
    slotDerivation (N := N) (φ + ψ) = slotDerivation φ + slotDerivation ψ :=
  map_add slotDerivation φ ψ

/-- The slotwise derivation commutes with `R`-scalar multiplication of the endomorphism family. -/
theorem slotDerivation_smul (c : R) (φ : ∀ i, Module.End R (M i)) :
    slotDerivation (N := N) (c • φ) = c • slotDerivation φ := map_smul slotDerivation c φ

/-- The slotwise derivation commutes with `R`-linear postcomposition on the target module. -/
theorem slotDerivation_compMultilinearMap (φ : ∀ i, Module.End R (M i))
    (h : N →ₗ[R] N') (f : (Π i, M i) →ₘₗ[R] N) :
    slotDerivation φ (h.compMultilinearMap f) = h.compMultilinearMap (slotDerivation φ f) := by
  ext m; simp

/-- **Euler homogeneity identity**: on the identity endomorphism family `fun _ ↦ LinearMap.id`,
`MultilinearMap.slotDerivation` scales every multilinear map `f` by `Fintype.card ι`. -/
@[simp, grind =]
theorem slotDerivation_id (f : (Π i, M i) →ₘₗ[R] N) :
    slotDerivation (fun _ : ι ↦ LinearMap.id) f = Fintype.card ι • f := by ext m; simp

/-- Under the universal `PiTensorProduct.lift` equivalence, `MultilinearMap.slotDerivation φ f`
corresponds to precomposing `PiTensorProduct.lift f` with `TauCeti.PiTensorProduct.slotSum ι φ`. -/
theorem lift_slotDerivation (φ : ∀ i, Module.End R (M i)) (f : (Π i, M i) →ₘₗ[R] N) :
    PiTensorProduct.lift (slotDerivation φ f) =
      PiTensorProduct.lift f ∘ₗ TauCeti.PiTensorProduct.slotSum ι φ := by
  ext m; simp [TauCeti.PiTensorProduct.slotSum_tprod]

/-- Pointwise bridge between `MultilinearMap.slotDerivation` and `MultilinearMap.linearDeriv`:
`slotDerivation φ f m` equals the directional linear derivative of `f` at `m` in the direction
`fun i ↦ φ i (m i)`. -/
theorem slotDerivation_apply_eq_linearDeriv (φ : ∀ i, Module.End R (M i))
    (f : (Π i, M i) →ₘₗ[R] N) (m : Π i, M i) :
    slotDerivation φ f m = f.linearDeriv m (fun i ↦ φ i (m i)) := by simp

/-- Dependent reindexing naturality of `MultilinearMap.slotDerivation` under
`MultilinearMap.domDomCongrLinearEquiv'`. -/
theorem domDomCongrLinearEquiv'_slotDerivation {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (σ : ι ≃ ι') (φ : ∀ i, Module.End R (M i)) (f : (Π i, M i) →ₘₗ[R] N) :
    domDomCongrLinearEquiv' R (.id R) M N σ (slotDerivation φ f) =
      slotDerivation (fun j ↦ φ (σ.symm j)) (domDomCongrLinearEquiv' R (.id R) M N σ f) := by
  ext m
  have heval (g : (Π i, M i) →ₘₗ[R] N) (v : Π j : ι', M (σ.symm j)) :
      domDomCongrLinearEquiv' R (.id R) M N σ g v = g ((Equiv.piCongrLeft' M σ).symm v) := rfl
  rw [heval, slotDerivation_apply, slotDerivation_apply]
  simp_rw [heval, Function.piCongrLeft'_symm_update M σ]
  exact σ.symm.sum_comp
    (fun i ↦ f (update ((Equiv.piCongrLeft' M σ).symm m) i
      (φ i ((Equiv.piCongrLeft' M σ).symm m i))))
    |>.symm.trans (sum_congr rfl fun j _ ↦ by rw [Equiv.piCongrLeft'_symm_apply_apply M σ])

/-- Reindexing naturality of `MultilinearMap.slotDerivation` on a constant module family under
`MultilinearMap.domDomCongr`. -/
theorem domDomCongr_slotDerivation {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {V : Type*}
    [AddCommMonoid V] [Module R V] (σ : ι ≃ ι') (φ : ι → Module.End R V)
    (f : (ι → V) →ₘₗ[R] N) :
    (slotDerivation φ f).domDomCongr σ =
      slotDerivation (fun j ↦ φ (σ.symm j)) (f.domDomCongr σ) := by
  ext m
  simp only [domDomCongr_apply, slotDerivation_apply]
  refine (σ.symm.sum_comp (fun i ↦ f (update (fun k ↦ m (σ k)) i (φ i (m (σ i)))))).symm.trans ?_
  refine sum_congr rfl fun j _ ↦ congrArg f ?_
  ext i
  by_cases hi : i = σ.symm j
  · rw [hi, update_self, σ.apply_symm_apply, update_self]
  · have hσ : σ i ≠ j := fun h ↦ hi (by rw [← h, σ.symm_apply_apply])
    simp [hi, hσ]

end SlotDerivation

section SlotDerivationGroup

variable {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- The slotwise derivation respects subtraction of endomorphism families. -/
theorem slotDerivation_sub (φ ψ : ∀ i, Module.End R (M i)) :
    slotDerivation (N := N) (φ - ψ) = slotDerivation φ - slotDerivation ψ :=
  map_sub slotDerivation φ ψ

end SlotDerivationGroup

/-! ### Left currying of `slotDerivation` -/

section CurryLeft

variable {R : Type*} [CommSemiring R] {n : ℕ}
  {M : Fin (n + 1) → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : Type*} [AddCommMonoid N] [Module R N]

/-- Left currying `(slotDerivation φ f).curryLeft x` splits off the initial slot `0`, yielding the
tail derivation on `f.curryLeft x` plus `f.curryLeft (φ 0 x)`. -/
theorem curryLeft_slotDerivation (φ : ∀ i : Fin (n + 1), Module.End R (M i))
    (f : (Π i, M i) →ₘₗ[R] N) (x : M 0) :
    (slotDerivation φ f).curryLeft x =
      slotDerivation (fun j : Fin n ↦ φ j.succ) (f.curryLeft x) + f.curryLeft (φ 0 x) := by
  ext m; simp [Fin.sum_univ_succ, ← Fin.cons_update, Fin.update_cons_zero, add_comm]

end CurryLeft

end MultilinearMap

/-! ### Constant-family `LinearMap.multilinearDerivation` and alternating/symmetric bridges -/

namespace LinearMap

section MultilinearDerivation

variable {R ι M N N' : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid N'] [Module R N']

/-- A single endomorphism `ψ : M →ₗ[R] M` acts as a derivation on multilinear maps
`(ι → M) →ₘₗ[R] N` by applying `MultilinearMap.slotDerivation` to the constant family
`fun _ ↦ ψ`. -/
def multilinearDerivation (ψ : M →ₗ[R] M) : Module.End R ((ι → M) →ₘₗ[R] N) :=
  MultilinearMap.slotDerivation (fun _ ↦ ψ)

/-- Explicit definition of `LinearMap.multilinearDerivation` via `MultilinearMap.slotDerivation`. -/
theorem multilinearDerivation_def (ψ : M →ₗ[R] M) :
    ψ.multilinearDerivation (ι := ι) (N := N) = MultilinearMap.slotDerivation (fun _ ↦ ψ) := rfl

/-- Evaluating `ψ.multilinearDerivation f` at `m` sums `f` with `ψ` applied to one coordinate at a
time. -/
@[simp, grind =]
theorem multilinearDerivation_apply (ψ : M →ₗ[R] M) (f : (ι → M) →ₘₗ[R] N) (m : ι → M) :
    ψ.multilinearDerivation f m = ∑ i : ι, f (update m i (ψ (m i))) := by
  simp [multilinearDerivation_def]

/-- The zero endomorphism induces the zero derivation on constant-family multilinear maps. -/
@[simp, grind =]
theorem multilinearDerivation_zero :
    (0 : M →ₗ[R] M).multilinearDerivation (ι := ι) (N := N) = 0 :=
  MultilinearMap.slotDerivation_zero

/-- `LinearMap.multilinearDerivation` is additive in the module endomorphism. -/
@[simp, grind =]
theorem multilinearDerivation_add (ψ₁ ψ₂ : M →ₗ[R] M) :
    (ψ₁ + ψ₂).multilinearDerivation (ι := ι) (N := N) =
      ψ₁.multilinearDerivation + ψ₂.multilinearDerivation :=
  MultilinearMap.slotDerivation_add (fun _ ↦ ψ₁) (fun _ ↦ ψ₂)

/-- `LinearMap.multilinearDerivation` commutes with `R`-scalar multiplication. -/
@[simp, grind =]
theorem multilinearDerivation_smul (c : R) (ψ : M →ₗ[R] M) :
    (c • ψ).multilinearDerivation (ι := ι) (N := N) = c • ψ.multilinearDerivation :=
  MultilinearMap.slotDerivation_smul c (fun _ ↦ ψ)

/-- `LinearMap.multilinearDerivation` commutes with `R`-linear postcomposition on coefficients. -/
theorem multilinearDerivation_compMultilinearMap (ψ : M →ₗ[R] M)
    (h : N →ₗ[R] N') (f : (ι → M) →ₘₗ[R] N) :
    ψ.multilinearDerivation (h.compMultilinearMap f) =
      h.compMultilinearMap (ψ.multilinearDerivation f) :=
  MultilinearMap.slotDerivation_compMultilinearMap (fun _ ↦ ψ) h f

/-- **Euler homogeneity** for `LinearMap.multilinearDerivation`: the identity endomorphism acts as
scalar multiplication by `Fintype.card ι`. -/
@[simp, grind =]
theorem multilinearDerivation_id (f : (ι → M) →ₘₗ[R] N) :
    (LinearMap.id : M →ₗ[R] M).multilinearDerivation f = Fintype.card ι • f :=
  MultilinearMap.slotDerivation_id f

/-- Compatibility between `LinearMap.alternatingDerivation` and `LinearMap.multilinearDerivation`:
forgetting alternation sends `ψ.alternatingDerivation ω` to
`ψ.multilinearDerivation ω.toMultilinearMap`. -/
@[simp, grind =]
theorem toMultilinearMap_alternatingDerivation (ψ : M →ₗ[R] M) (ω : M [⋀^ι]→ₗ[R] N) :
    (ψ.alternatingDerivation ω).toMultilinearMap = ψ.multilinearDerivation ω.toMultilinearMap := by
  ext m; simp

/-- `LinearMap.multilinearDerivation` commutes with reindexing coordinates along any equivalence
`σ : ι ≃ ι'`. -/
theorem domDomCongr_multilinearDerivation {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (σ : ι ≃ ι') (ψ : M →ₗ[R] M) (f : (ι → M) →ₘₗ[R] N) :
    (ψ.multilinearDerivation f).domDomCongr σ = ψ.multilinearDerivation (f.domDomCongr σ) :=
  MultilinearMap.domDomCongr_slotDerivation σ (fun _ ↦ ψ) f

end MultilinearDerivation

section MultilinearDerivationCurryAndSub

variable {R M N : Type*} [CommSemiring R]

/-- Left currying `(ψ.multilinearDerivation f).curryLeft x` on `Fin (n + 1)` splits off the first
argument as `ψ.multilinearDerivation (f.curryLeft x) + f.curryLeft (ψ x)`. -/
theorem curryLeft_multilinearDerivation [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {n : ℕ} (ψ : M →ₗ[R] M)
    (f : (Fin (n + 1) → M) →ₘₗ[R] N) (x : M) :
    (ψ.multilinearDerivation f).curryLeft x =
      ψ.multilinearDerivation (f.curryLeft x) + f.curryLeft (ψ x) :=
  MultilinearMap.curryLeft_slotDerivation (fun _ ↦ ψ) f x

/-- `LinearMap.multilinearDerivation` commutes with subtraction of module endomorphisms. -/
@[simp, grind =]
theorem multilinearDerivation_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (ψ₁ ψ₂ : M →ₗ[R] M) :
    (ψ₁ - ψ₂).multilinearDerivation (ι := ι) (N := N) =
      ψ₁.multilinearDerivation - ψ₂.multilinearDerivation :=
  MultilinearMap.slotDerivation_sub (fun _ ↦ ψ₁) (fun _ ↦ ψ₂)

end MultilinearDerivationCurryAndSub

end LinearMap

namespace MultilinearMap

section SymmetricBridge

variable {R ι M N : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- `LinearMap.multilinearDerivation` preserves symmetric multilinear maps. -/
theorem IsSymmetric.multilinearDerivation {f : (ι → M) →ₘₗ[R] N} (hf : f.IsSymmetric)
    (ψ : M →ₗ[R] M) : (ψ.multilinearDerivation f).IsSymmetric := by
  rw [isSymmetric_iff]; intro σ v
  change (ψ.multilinearDerivation f).domDomCongr σ v = ψ.multilinearDerivation f v
  rw [LinearMap.domDomCongr_multilinearDerivation]
  have hfeq : f.domDomCongr σ = f := ext fun u ↦ isSymmetric_iff.mp hf σ u
  rw [hfeq]

end SymmetricBridge

/-! ### Contravariant Lie commutator reversal and non-commutativity witness -/

section Commutator

variable {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- **Contravariant commutator reversal**: the commutator of two slotwise derivations `D_φ` and
`D_ψ` equals the difference of the slotwise derivations of the reversed compositions
`fun i ↦ ψ i ∘ₗ φ i` and `fun i ↦ φ i ∘ₗ ψ i`. -/
theorem slotDerivation_slotDerivation_sub
    (φ ψ : ∀ i, Module.End R (M i)) (f : (Π i, M i) →ₘₗ[R] N) :
    slotDerivation φ (slotDerivation ψ f) - slotDerivation ψ (slotDerivation φ f) =
      slotDerivation (fun i ↦ ψ i ∘ₗ φ i) f - slotDerivation (fun i ↦ φ i ∘ₗ ψ i) f := by
  ext m
  have hsplit (X Y : ∀ i, Module.End R (M i)) :
      ∑ i : ι, ∑ j : ι, f (update (update m i (X i (m i))) j
          (Y j (update m i (X i (m i)) j))) =
        ∑ i : ι, f (update m i (Y i (X i (m i)))) +
          ∑ i : ι, ∑ j : ι, if i = j then 0 else
            f (update (update m i (X i (m i))) j (Y j (m j))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have h (j : ι) :
        f (update (update m i (X i (m i))) j (Y j (update m i (X i (m i)) j))) =
          (if i = j then f (update m i (Y i (X i (m i)))) else 0) +
            if i = j then 0 else f (update (update m i (X i (m i))) j (Y j (m j))) := by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hij.symm]
    simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have hsymm :
      (∑ i : ι, ∑ j : ι, if i = j then (0 : N) else
          f (update (update m i (φ i (m i))) j (ψ j (m j)))) =
        ∑ i : ι, ∑ j : ι, if i = j then 0 else
          f (update (update m i (ψ i (m i))) j (φ j (m j))) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji, hji.symm, update_comm hji]
  simp only [sub_apply, slotDerivation_apply, LinearMap.comp_apply, hsplit, hsymm]
  abel

/-- Operator-level commutator reversal for `MultilinearMap.slotDerivation`. -/
theorem slotDerivation_comp_sub_comp (φ ψ : ∀ i, Module.End R (M i)) :
    slotDerivation (N := N) φ ∘ₗ slotDerivation ψ - slotDerivation ψ ∘ₗ slotDerivation φ =
      slotDerivation (fun i ↦ ψ i ∘ₗ φ i) - slotDerivation (fun i ↦ φ i ∘ₗ ψ i) := by
  ext f m; exact DFunLike.congr_fun (slotDerivation_slotDerivation_sub φ ψ f) m

end Commutator

end MultilinearMap

namespace LinearMap

section MultilinearDerivationCommutator

variable {R ι M N : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
  [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

/-- Commutator reversal for `LinearMap.multilinearDerivation` on a constant module family. -/
theorem multilinearDerivation_multilinearDerivation_sub
    (φ ψ : M →ₗ[R] M) (f : (ι → M) →ₘₗ[R] N) :
    φ.multilinearDerivation (ψ.multilinearDerivation f) -
        ψ.multilinearDerivation (φ.multilinearDerivation f) =
      (ψ ∘ₗ φ).multilinearDerivation f - (φ ∘ₗ ψ).multilinearDerivation f :=
  MultilinearMap.slotDerivation_slotDerivation_sub (fun _ ↦ φ) (fun _ ↦ ψ) f

/-- Operator-level commutator reversal for `LinearMap.multilinearDerivation`. -/
theorem multilinearDerivation_comp_sub_comp (φ ψ : M →ₗ[R] M) :
    φ.multilinearDerivation (ι := ι) (N := N) ∘ₗ ψ.multilinearDerivation -
        ψ.multilinearDerivation ∘ₗ φ.multilinearDerivation =
      (ψ ∘ₗ φ).multilinearDerivation - (φ ∘ₗ ψ).multilinearDerivation :=
  MultilinearMap.slotDerivation_comp_sub_comp (fun _ ↦ φ) (fun _ ↦ ψ)

end MultilinearDerivationCommutator

end LinearMap

namespace MultilinearMap

section CommutatorWitness

/-- Elementary matrix endomorphism `E₁₂ : Module.End ℤ (ℤ × ℤ)` sending `(x₁, x₂)` to `(x₂, 0)`. -/
def upperShearIntProd : Module.End ℤ (ℤ × ℤ) :=
  (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)

/-- Explicit composition formula for `MultilinearMap.upperShearIntProd`. -/
theorem upperShearIntProd_def :
    upperShearIntProd = (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ) := rfl

/-- Pointwise evaluation of `MultilinearMap.upperShearIntProd` on `ℤ × ℤ`. -/
@[simp, grind =]
theorem upperShearIntProd_apply (x : ℤ × ℤ) : upperShearIntProd x = (x.2, 0) := rfl

/-- Elementary matrix endomorphism `E₂₁ : Module.End ℤ (ℤ × ℤ)` sending `(x₁, x₂)` to `(0, x₁)`. -/
def lowerShearIntProd : Module.End ℤ (ℤ × ℤ) :=
  (LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)

/-- Explicit composition formula for `MultilinearMap.lowerShearIntProd`. -/
theorem lowerShearIntProd_def :
    lowerShearIntProd = (LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ) := rfl

/-- Pointwise evaluation of `MultilinearMap.lowerShearIntProd` on `ℤ × ℤ`. -/
@[simp, grind =]
theorem lowerShearIntProd_apply (x : ℤ × ℤ) : lowerShearIntProd x = (0, x.1) := rfl

/-- Rank-one symmetric two-variable multilinear form `m₁ : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ` sending `v`
to `(v 0).1 * (v 1).1`. -/
def fstProdBilinearIntProd : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ :=
  (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap (fun _ ↦ LinearMap.fst ℤ ℤ ℤ)

/-- Explicit precomposition formula for `MultilinearMap.fstProdBilinearIntProd`. -/
theorem fstProdBilinearIntProd_def :
    fstProdBilinearIntProd =
      (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap (fun _ ↦ LinearMap.fst ℤ ℤ ℤ) := rfl

/-- Pointwise evaluation of `MultilinearMap.fstProdBilinearIntProd` on `Fin 2 → ℤ × ℤ`. -/
@[simp, grind =]
theorem fstProdBilinearIntProd_apply (v : Fin 2 → ℤ × ℤ) :
    fstProdBilinearIntProd v = (v 0).1 * (v 1).1 := by
  simp [fstProdBilinearIntProd_def, Fin.prod_univ_two]

/-- On `ℤ × ℤ`, the derivations induced by `E₁₂` (`upperShearIntProd`) and `E₂₁`
(`lowerShearIntProd`) fail to commute on `fstProdBilinearIntProd` (taking values `0` and `2`
respectively at `((1, 0), (1, 0))`). -/
theorem upperShearIntProd_multilinearDerivation_commutator_ne :
    upperShearIntProd.multilinearDerivation
        (lowerShearIntProd.multilinearDerivation fstProdBilinearIntProd) ≠
      lowerShearIntProd.multilinearDerivation
        (upperShearIntProd.multilinearDerivation fstProdBilinearIntProd) := by
  intro h
  have hval := DFunLike.congr_fun h (fun _ ↦ ((1 : ℤ), (0 : ℤ)))
  simp [Fin.sum_univ_two] at hval

/-- Concrete non-vacuity witness showing that `LinearMap.multilinearDerivation` operators need not
commute on two-variable multilinear forms over `ℤ × ℤ`. -/
theorem exists_multilinearDerivation_commutator_ne_zero :
    ∃ (E₁₂ E₂₁ : Module.End ℤ (ℤ × ℤ)) (m₁ : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ),
      E₁₂.multilinearDerivation (E₂₁.multilinearDerivation m₁) ≠
        E₂₁.multilinearDerivation (E₁₂.multilinearDerivation m₁) :=
  ⟨upperShearIntProd, lowerShearIntProd, fstProdBilinearIntProd,
    upperShearIntProd_multilinearDerivation_commutator_ne⟩

end CommutatorWitness

/-! ### Paired domain-coproducts (cup products) and Leibniz derivation rules -/

section PairedDomCoprod

variable {R ι₁ ι₂ : Type*} [CommSemiring R]
  {M : ι₁ ⊕ ι₂ → Type*} [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  {V : Type*} [AddCommMonoid V] [Module R V]
  {N₁ N₂ P : Type*} [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
  [AddCommMonoid P] [Module R P]

/-- The **paired domain-coproduct** (cup product) `f₁ ⌣_μ f₂` of dependent multilinear maps
`f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁` and `f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂` along an `R`-bilinear
map `μ : N₁ →ₗ[R] N₂ →ₗ[R] P`, defined by postcomposing `f₁.domCoprodDep f₂` with
`TensorProduct.lift μ`. -/
def pairedDomCoprodDep (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    (Π k, M k) →ₘₗ[R] P :=
  (TensorProduct.lift μ).compMultilinearMap (f₁.domCoprodDep f₂)

/-- Explicit definition of `MultilinearMap.pairedDomCoprodDep` via `TensorProduct.lift` and
`MultilinearMap.domCoprodDep`. -/
theorem pairedDomCoprodDep_def (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    pairedDomCoprodDep μ f₁ f₂ = (TensorProduct.lift μ).compMultilinearMap (f₁.domCoprodDep f₂) :=
  rfl

/-- Evaluating `MultilinearMap.pairedDomCoprodDep μ f₁ f₂` at `v` pairs `f₁` on `.inl` coordinates
with `f₂` on `.inr` coordinates via `μ`. -/
@[simp, grind =]
theorem pairedDomCoprodDep_apply (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂)
    (v : Π k, M k) :
    pairedDomCoprodDep μ f₁ f₂ v =
      μ (f₁ (fun i ↦ v (.inl i))) (f₂ (fun j ↦ v (.inr j))) := rfl

/-- Left zero law for `MultilinearMap.pairedDomCoprodDep`. -/
@[simp, grind =]
theorem pairedDomCoprodDep_zero_left (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    pairedDomCoprodDep μ (0 : (Π i, M (.inl i)) →ₘₗ[R] N₁) f₂ = 0 := by ext v; simp

/-- Right zero law for `MultilinearMap.pairedDomCoprodDep`. -/
@[simp, grind =]
theorem pairedDomCoprodDep_zero_right (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) :
    pairedDomCoprodDep μ f₁ (0 : (Π j, M (.inr j)) →ₘₗ[R] N₂) = 0 := by ext v; simp

/-- Left additivity of `MultilinearMap.pairedDomCoprodDep`. -/
@[simp, grind =]
theorem pairedDomCoprodDep_add_left (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ g₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    pairedDomCoprodDep μ (f₁ + g₁) f₂ =
      pairedDomCoprodDep μ f₁ f₂ + pairedDomCoprodDep μ g₁ f₂ := by ext v; simp

/-- Right additivity of `MultilinearMap.pairedDomCoprodDep`. -/
@[simp, grind =]
theorem pairedDomCoprodDep_add_right (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ g₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    pairedDomCoprodDep μ f₁ (f₂ + g₂) =
      pairedDomCoprodDep μ f₁ f₂ + pairedDomCoprodDep μ f₁ g₂ := by ext v; simp

/-- Left `R`-homogeneity of `MultilinearMap.pairedDomCoprodDep`. -/
@[simp, grind =]
theorem pairedDomCoprodDep_smul_left (μ : N₁ →ₗ[R] N₂ →ₗ[R] P) (c : R)
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    pairedDomCoprodDep μ (c • f₁) f₂ = c • pairedDomCoprodDep μ f₁ f₂ := by ext v; simp

/-- Right `R`-homogeneity of `MultilinearMap.pairedDomCoprodDep`. -/
@[simp, grind =]
theorem pairedDomCoprodDep_smul_right (μ : N₁ →ₗ[R] N₂ →ₗ[R] P) (c : R)
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    pairedDomCoprodDep μ f₁ (c • f₂) = c • pairedDomCoprodDep μ f₁ f₂ := by ext v; simp

/-- Bundled `R`-bilinear map version of `MultilinearMap.pairedDomCoprodDep`. -/
def pairedDomCoprodDepBilin (μ : N₁ →ₗ[R] N₂ →ₗ[R] P) :
    ((Π i, M (.inl i)) →ₘₗ[R] N₁) →ₗ[R] ((Π j, M (.inr j)) →ₘₗ[R] N₂) →ₗ[R]
      (Π k, M k) →ₘₗ[R] P :=
  LinearMap.mk₂ R (pairedDomCoprodDep μ)
    (pairedDomCoprodDep_add_left μ) (fun c f₁ f₂ ↦ pairedDomCoprodDep_smul_left μ c f₁ f₂)
    (pairedDomCoprodDep_add_right μ) (fun c f₁ f₂ ↦ pairedDomCoprodDep_smul_right μ c f₁ f₂)

/-- Evaluating `MultilinearMap.pairedDomCoprodDepBilin μ` applies
`MultilinearMap.pairedDomCoprodDep μ`. -/
@[simp, grind =]
theorem pairedDomCoprodDepBilin_apply (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    pairedDomCoprodDepBilin μ f₁ f₂ = pairedDomCoprodDep μ f₁ f₂ := rfl

/-- Constant-domain **paired domain-coproduct** (cup product) of `f₁ : (ι₁ → V) →ₘₗ[R] N₁` and
`f₂ : (ι₂ → V) →ₘₗ[R] N₂` along `μ : N₁ →ₗ[R] N₂ →ₗ[R] P`. -/
def pairedDomCoprod (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    (ι₁ ⊕ ι₂ → V) →ₘₗ[R] P :=
  pairedDomCoprodDep (M := fun _ : ι₁ ⊕ ι₂ ↦ V) μ f₁ f₂

/-- Explicit definition of `MultilinearMap.pairedDomCoprod` as a specialization of
`MultilinearMap.pairedDomCoprodDep`. -/
theorem pairedDomCoprod_def (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    pairedDomCoprod μ f₁ f₂ = pairedDomCoprodDep (M := fun _ : ι₁ ⊕ ι₂ ↦ V) μ f₁ f₂ := rfl

/-- Evaluating `MultilinearMap.pairedDomCoprod μ f₁ f₂` at `v` pairs `f₁` on `.inl` inputs with
`f₂` on `.inr` inputs via `μ`. -/
@[simp, grind =]
theorem pairedDomCoprod_apply (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) (v : ι₁ ⊕ ι₂ → V) :
    pairedDomCoprod μ f₁ f₂ v =
      μ (f₁ (fun i ↦ v (.inl i))) (f₂ (fun j ↦ v (.inr j))) := rfl

/-- Left zero law for `MultilinearMap.pairedDomCoprod`. -/
@[simp, grind =]
theorem pairedDomCoprod_zero_left (μ : N₁ →ₗ[R] N₂ →ₗ[R] P) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    pairedDomCoprod μ (0 : (ι₁ → V) →ₘₗ[R] N₁) f₂ = 0 := by ext v; simp

/-- Right zero law for `MultilinearMap.pairedDomCoprod`. -/
@[simp, grind =]
theorem pairedDomCoprod_zero_right (μ : N₁ →ₗ[R] N₂ →ₗ[R] P) (f₁ : (ι₁ → V) →ₘₗ[R] N₁) :
    pairedDomCoprod μ f₁ (0 : (ι₂ → V) →ₘₗ[R] N₂) = 0 := by ext v; simp

/-- Left additivity of `MultilinearMap.pairedDomCoprod`. -/
@[simp, grind =]
theorem pairedDomCoprod_add_left (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ g₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    pairedDomCoprod μ (f₁ + g₁) f₂ = pairedDomCoprod μ f₁ f₂ + pairedDomCoprod μ g₁ f₂ := by
  ext v; simp

/-- Right additivity of `MultilinearMap.pairedDomCoprod`. -/
@[simp, grind =]
theorem pairedDomCoprod_add_right (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ g₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    pairedDomCoprod μ f₁ (f₂ + g₂) = pairedDomCoprod μ f₁ f₂ + pairedDomCoprod μ f₁ g₂ := by
  ext v; simp

/-- Left `R`-homogeneity of `MultilinearMap.pairedDomCoprod`. -/
@[simp, grind =]
theorem pairedDomCoprod_smul_left (μ : N₁ →ₗ[R] N₂ →ₗ[R] P) (c : R)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    pairedDomCoprod μ (c • f₁) f₂ = c • pairedDomCoprod μ f₁ f₂ := by ext v; simp

/-- Right `R`-homogeneity of `MultilinearMap.pairedDomCoprod`. -/
@[simp, grind =]
theorem pairedDomCoprod_smul_right (μ : N₁ →ₗ[R] N₂ →ₗ[R] P) (c : R)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    pairedDomCoprod μ f₁ (c • f₂) = c • pairedDomCoprod μ f₁ f₂ := by ext v; simp

/-- Bundled `R`-bilinear map version of `MultilinearMap.pairedDomCoprod`. -/
def pairedDomCoprodBilin (μ : N₁ →ₗ[R] N₂ →ₗ[R] P) :
    ((ι₁ → V) →ₘₗ[R] N₁) →ₗ[R] ((ι₂ → V) →ₘₗ[R] N₂) →ₗ[R] (ι₁ ⊕ ι₂ → V) →ₘₗ[R] P :=
  pairedDomCoprodDepBilin (M := fun _ : ι₁ ⊕ ι₂ ↦ V) μ

/-- Evaluating `MultilinearMap.pairedDomCoprodBilin μ` applies
`MultilinearMap.pairedDomCoprod μ`. -/
@[simp, grind =]
theorem pairedDomCoprodBilin_apply (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    pairedDomCoprodBilin μ f₁ f₂ = pairedDomCoprod μ f₁ f₂ := rfl

end PairedDomCoprod

section DomCoprodLeibniz

variable {R ι₁ ι₂ : Type*} [CommSemiring R] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂]
  {M : ι₁ ⊕ ι₂ → Type*} [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  {V : Type*} [AddCommMonoid V] [Module R V]
  {N₁ N₂ P : Type*} [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
  [AddCommMonoid P] [Module R P]

/-- **Domain-coproduct Leibniz rule**: on `ι₁ ⊕ ι₂`, `MultilinearMap.slotDerivation` acts as a
derivation with respect to `MultilinearMap.domCoprodDep`. -/
theorem slotDerivation_domCoprodDep
    (φ : ∀ k : ι₁ ⊕ ι₂, Module.End R (M k))
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    slotDerivation φ (f₁.domCoprodDep f₂) =
      (slotDerivation (fun i ↦ φ (.inl i)) f₁).domCoprodDep f₂ +
        f₁.domCoprodDep (slotDerivation (fun j ↦ φ (.inr j)) f₂) := by
  ext v
  simp only [slotDerivation_apply, add_apply, domCoprodDep_apply, Fintype.sum_sum_type,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    have hinl : (fun i' ↦ update v (.inl i) (φ (.inl i) (v (.inl i))) (.inl i')) =
        update (fun i' ↦ v (.inl i')) i (φ (.inl i) (v (.inl i))) := by
      ext i'; rcases eq_or_ne i' i with rfl | hne <;> simp [*]
    have hinr : (fun j' ↦ update v (.inl i) (φ (.inl i) (v (.inl i))) (.inr j')) =
        fun j' ↦ v (.inr j') := by ext j'; simp
    rw [hinl, hinr]
  · refine sum_congr rfl fun j _ ↦ ?_
    have hinl : (fun i' ↦ update v (.inr j) (φ (.inr j) (v (.inr j))) (.inl i')) =
        fun i' ↦ v (.inl i') := by ext i'; simp
    have hinr : (fun j' ↦ update v (.inr j) (φ (.inr j) (v (.inr j))) (.inr j')) =
        update (fun j' ↦ v (.inr j')) j (φ (.inr j) (v (.inr j))) := by
      ext j'; rcases eq_or_ne j' j with rfl | hne <;> simp [*]
    rw [hinl, hinr]

/-- Leibniz product rule for `MultilinearMap.slotDerivation` on constant-domain
`MultilinearMap.domCoprod`. -/
theorem slotDerivation_domCoprod
    (φ : ι₁ ⊕ ι₂ → Module.End R V)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    slotDerivation φ (f₁.domCoprod f₂) =
      (slotDerivation (fun i ↦ φ (.inl i)) f₁).domCoprod f₂ +
        f₁.domCoprod (slotDerivation (fun j ↦ φ (.inr j)) f₂) :=
  slotDerivation_domCoprodDep (M := fun _ : ι₁ ⊕ ι₂ ↦ V) φ f₁ f₂

/-- **Cup-product Leibniz rule**: for any `R`-bilinear pairing `μ : N₁ →ₗ[R] N₂ →ₗ[R] P`,
`MultilinearMap.slotDerivation` satisfies the Leibniz derivation law on
`MultilinearMap.pairedDomCoprodDep μ f₁ f₂`. -/
theorem slotDerivation_pairedDomCoprodDep (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (φ : ∀ k : ι₁ ⊕ ι₂, Module.End R (M k))
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] N₁) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] N₂) :
    slotDerivation φ (pairedDomCoprodDep μ f₁ f₂) =
      pairedDomCoprodDep μ (slotDerivation (fun i ↦ φ (.inl i)) f₁) f₂ +
        pairedDomCoprodDep μ f₁ (slotDerivation (fun j ↦ φ (.inr j)) f₂) := by
  rw [pairedDomCoprodDep_def, slotDerivation_compMultilinearMap, slotDerivation_domCoprodDep,
    LinearMap.compMultilinearMap_add]; rfl

/-- Cup-product Leibniz rule for `MultilinearMap.slotDerivation` on constant-domain
`MultilinearMap.pairedDomCoprod`. -/
theorem slotDerivation_pairedDomCoprod (μ : N₁ →ₗ[R] N₂ →ₗ[R] P)
    (φ : ι₁ ⊕ ι₂ → Module.End R V)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    slotDerivation φ (pairedDomCoprod μ f₁ f₂) =
      pairedDomCoprod μ (slotDerivation (fun i ↦ φ (.inl i)) f₁) f₂ +
        pairedDomCoprod μ f₁ (slotDerivation (fun j ↦ φ (.inr j)) f₂) :=
  slotDerivation_pairedDomCoprodDep (M := fun _ : ι₁ ⊕ ι₂ ↦ V) μ φ f₁ f₂

/-- Algebra cup-product Leibniz rule: for any (not necessarily unital or commutative) `R`-algebra
`B`, `MultilinearMap.slotDerivation` acts as a derivation with respect to the multiplication cup
product `MultilinearMap.pairedDomCoprodDep (LinearMap.mul R B)`. -/
theorem slotDerivation_pairedDomCoprodDep_mul {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    (φ : ∀ k : ι₁ ⊕ ι₂, Module.End R (M k))
    (f₁ : (Π i, M (.inl i)) →ₘₗ[R] B) (f₂ : (Π j, M (.inr j)) →ₘₗ[R] B) :
    slotDerivation φ (pairedDomCoprodDep (LinearMap.mul R B) f₁ f₂) =
      pairedDomCoprodDep (LinearMap.mul R B) (slotDerivation (fun i ↦ φ (.inl i)) f₁) f₂ +
        pairedDomCoprodDep (LinearMap.mul R B) f₁ (slotDerivation (fun j ↦ φ (.inr j)) f₂) :=
  slotDerivation_pairedDomCoprodDep (LinearMap.mul R B) φ f₁ f₂

end DomCoprodLeibniz

end MultilinearMap

namespace LinearMap

section MultilinearDerivationCoprod

variable {R ι₁ ι₂ V N₁ N₂ P : Type*} [CommSemiring R] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [AddCommMonoid V] [Module R V]
  [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
  [AddCommMonoid P] [Module R P]

/-- Leibniz product rule for `LinearMap.multilinearDerivation` on `MultilinearMap.domCoprod`. -/
theorem multilinearDerivation_domCoprod (ψ : V →ₗ[R] V)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    ψ.multilinearDerivation (f₁.domCoprod f₂) =
      (ψ.multilinearDerivation f₁).domCoprod f₂ + f₁.domCoprod (ψ.multilinearDerivation f₂) :=
  MultilinearMap.slotDerivation_domCoprod (fun _ ↦ ψ) f₁ f₂

/-- Leibniz derivation rule for `LinearMap.multilinearDerivation` on
`MultilinearMap.pairedDomCoprod`. -/
theorem multilinearDerivation_pairedDomCoprod (μ : N₁ →ₗ[R] N₂ →ₗ[R] P) (ψ : V →ₗ[R] V)
    (f₁ : (ι₁ → V) →ₘₗ[R] N₁) (f₂ : (ι₂ → V) →ₘₗ[R] N₂) :
    ψ.multilinearDerivation (MultilinearMap.pairedDomCoprod μ f₁ f₂) =
      MultilinearMap.pairedDomCoprod μ (ψ.multilinearDerivation f₁) f₂ +
        MultilinearMap.pairedDomCoprod μ f₁ (ψ.multilinearDerivation f₂) :=
  MultilinearMap.slotDerivation_pairedDomCoprod μ (fun _ ↦ ψ) f₁ f₂

/-- Algebra cup-product Leibniz rule for `LinearMap.multilinearDerivation` along
`LinearMap.mul R B`. -/
theorem multilinearDerivation_pairedDomCoprod_mul {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module R B] [SMulCommClass R B B] [IsScalarTower R B B] (ψ : V →ₗ[R] V)
    (f₁ : (ι₁ → V) →ₘₗ[R] B) (f₂ : (ι₂ → V) →ₘₗ[R] B) :
    ψ.multilinearDerivation (MultilinearMap.pairedDomCoprod (LinearMap.mul R B) f₁ f₂) =
      MultilinearMap.pairedDomCoprod (LinearMap.mul R B) (ψ.multilinearDerivation f₁) f₂ +
        MultilinearMap.pairedDomCoprod (LinearMap.mul R B) f₁ (ψ.multilinearDerivation f₂) :=
  MultilinearMap.slotDerivation_pairedDomCoprod (LinearMap.mul R B) (fun _ ↦ ψ) f₁ f₂

end MultilinearDerivationCoprod

end LinearMap
