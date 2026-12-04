module

public import PaperLib.GroupTheory.SemidirectProduct.RelativeHNN
public import Mathlib.GroupTheory.CoprodI

/-!
# One-Sided Iterated Free-Product Comparison Homomorphisms

This module develops the Feighn--Handel one-sided iterated free-product comparison homomorphisms
and their canonical factorizations through relative Higman--Neumann--Neumann presentations:
- One-sided factor families `iteratedPairFactor`, the comparison homomorphism
  `iteratedPairCoprodLift` $: X^\sharp * \Asterisk_{i=0}^n \psi^i(C) \to^* F$, and its ascending
  image subgroup `iteratedPairSubgroup` $= X^\sharp \sqcup \bigsqcup_{i \le n} \psi^i(C)$.
- The $n = 0$ binary coproduct isomorphism `iteratedPairZeroMulEquivCoprod`, the transition and
  retraction maps `iteratedPairTransition` and `iteratedPairRetract`, and downward propagation of
  injectivity (`iteratedPairCoprodLift_injective_of_succ`,
  `iteratedPairCoprodLift_injective_of_le`).
- The pullback homomorphism `iteratedImageToBase`, the canonical lift `iteratedPairToRelativeHNN`
  into `RelativeHNN`, its factorization `relativeHNNToFreeByCyclic_comp_iteratedPairToRelativeHNN`,
  and the injectivity equivalence `iteratedPairCoprodLift_injective_iff_toRelativeHNN_injective`.
- Concrete proper-subgroup positive and non-tautology witnesses on `FreeGroup ℤ` under
  `freeGroupShiftTwo` (`iteratedPairCoprodLift_shift_injective`,
  `iteratedPairToRelativeHNN_shift_injective`, `not_injective_iteratedPairCoprodLift_overlap`).

## Main declarations

- `iteratedPairFactor`, `iteratedPairCoprodLift`, `iteratedPairSubgroup`: the one-sided iterated
  free-product comparison homomorphism $X^\sharp * \Asterisk_{i=0}^n \psi^i(C) \to^* F$ and its
  range subgroup.
- `iteratedPairZeroMulEquivCoprod`, `iteratedPairTransition`, `iteratedPairRetract`: base-case
  binary coproduct isomorphism and stage transition/retraction homomorphisms.
- `iteratedImageToBase`, `iteratedPairToRelativeHNN`,
  `relativeHNNToFreeByCyclic_comp_iteratedPairToRelativeHNN`,
  `iteratedPairCoprodLift_injective_iff_toRelativeHNN_injective`: factorization of the one-sided
  comparison map through `RelativeHNN`.
- `shiftForwardComplement`, `shiftPairCoprodRetract`, `iteratedPairCoprodLift_shift_injective`,
  `iteratedPairToRelativeHNN_shift_injective`, `not_injective_iteratedPairCoprodLift_overlap`:
  concrete proper-subgroup positive and non-tautology witnesses on `FreeGroup ℤ`.
-/

@[expose] public section

open PaperLib.GroupTheory.SemidirectProduct

section OneSidedIteratedFreeProducts

variable {F : Type*} [Group F]

/-- The indexed family of subgroups for the one-sided iterated free-product comparison map
$X^\sharp * \Asterisk_{i=0}^n \psi^i(C)$. -/
def iteratedPairFactor (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    Unit ⊕ Fin (n + 1) → Subgroup F
  | Sum.inl () => Xsharp
  | Sum.inr i => C.map (ψ ^ (i : ℕ)).toMonoidHom

/-- Definitional unfolding of `iteratedPairFactor` via `Sum.elim`. -/
theorem iteratedPairFactor_def (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    iteratedPairFactor ψ Xsharp C n =
      Sum.elim (Function.const Unit Xsharp)
        (fun i : Fin (n + 1) ↦ C.map (ψ ^ (i : ℕ)).toMonoidHom) := by
  ext idx : 1
  rcases idx with ⟨⟩ | i <;> rfl

/-- Evaluating `iteratedPairFactor` at `Sum.inl ()` yields $X^\sharp$. -/
@[grind =]
theorem iteratedPairFactor_inl (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    iteratedPairFactor ψ Xsharp C n (Sum.inl ()) = Xsharp := rfl

/-- Evaluating `iteratedPairFactor` at `Sum.inr i` yields $\psi^i(C)$. -/
@[grind =]
theorem iteratedPairFactor_inr (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) (i : Fin (n + 1)) :
    iteratedPairFactor ψ Xsharp C n (Sum.inr i) = C.map (ψ ^ (i : ℕ)).toMonoidHom := rfl

/-- The one-sided iterated free-product comparison homomorphism
$\theta_n : X^\sharp * \Asterisk_{i=0}^n \psi^i(C) \to^* F$ induced by the subgroup inclusions. -/
def iteratedPairCoprodLift (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C n idx)) →* F :=
  Monoid.CoprodI.lift (fun idx ↦ (iteratedPairFactor ψ Xsharp C n idx).subtype)

/-- Definitional unfolding of `iteratedPairCoprodLift` via `Monoid.CoprodI.lift`. -/
theorem iteratedPairCoprodLift_def (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    iteratedPairCoprodLift ψ Xsharp C n =
      Monoid.CoprodI.lift (fun idx ↦ (iteratedPairFactor ψ Xsharp C n idx).subtype) := rfl

/-- `iteratedPairCoprodLift` evaluates on `Monoid.CoprodI.of x` as `(x : F)`. -/
@[simp, grind =]
theorem iteratedPairCoprodLift_of (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ)
    (idx : Unit ⊕ Fin (n + 1)) (x : iteratedPairFactor ψ Xsharp C n idx) :
    iteratedPairCoprodLift ψ Xsharp C n (Monoid.CoprodI.of x) = (x : F) := by
  simp [iteratedPairCoprodLift_def]

/-- The ascending subgroup $X^\sharp \sqcup \bigsqcup_{i \le n} \psi^i(C) \le F$ formed by the
range of `iteratedPairCoprodLift`. -/
def iteratedPairSubgroup (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) : Subgroup F :=
  Xsharp ⊔ ⨆ i : Fin (n + 1), C.map (ψ ^ (i : ℕ)).toMonoidHom

/-- Definitional unfolding of `iteratedPairSubgroup`. -/
theorem iteratedPairSubgroup_def (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    iteratedPairSubgroup ψ Xsharp C n =
      Xsharp ⊔ ⨆ i : Fin (n + 1), C.map (ψ ^ (i : ℕ)).toMonoidHom := rfl

/-- The range of `iteratedPairCoprodLift` equals `iteratedPairSubgroup`. -/
theorem range_iteratedPairCoprodLift_eq (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    (iteratedPairCoprodLift ψ Xsharp C n).range = iteratedPairSubgroup ψ Xsharp C n := by
  rw [iteratedPairCoprodLift_def, Monoid.CoprodI.range_eq_iSup, iteratedPairSubgroup_def]
  refine le_antisymm (iSup_le fun idx ↦ ?_) (sup_le ?_ (iSup_le fun i ↦ ?_))
  · rcases idx with ⟨⟩ | i
    · rw [iteratedPairFactor_inl, Subgroup.range_subtype]
      exact le_sup_left
    · rw [iteratedPairFactor_inr, Subgroup.range_subtype]
      exact le_sup_of_le_right
        (le_iSup (fun j : Fin (n + 1) ↦ C.map (ψ ^ (j : ℕ)).toMonoidHom) i)
  · have h := le_iSup
      (fun idx : Unit ⊕ Fin (n + 1) ↦ (iteratedPairFactor ψ Xsharp C n idx).subtype.range)
      (Sum.inl ())
    rwa [iteratedPairFactor_inl, Subgroup.range_subtype] at h
  · have h := le_iSup
      (fun idx : Unit ⊕ Fin (n + 1) ↦ (iteratedPairFactor ψ Xsharp C n idx).subtype.range)
      (Sum.inr i)
    rwa [iteratedPairFactor_inr, Subgroup.range_subtype] at h

/-- At $n = 0$, the ascending subgroup `iteratedPairSubgroup` equals $X^\sharp \sqcup C$. -/
@[simp, grind =]
theorem iteratedPairSubgroup_zero (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    iteratedPairSubgroup ψ Xsharp C 0 = Xsharp ⊔ C := by
  rw [iteratedPairSubgroup_def]
  have hC : (⨆ i : Fin 1, C.map (ψ ^ (i : ℕ)).toMonoidHom) = C := by
    rw [iSup_unique]
    exact Subgroup.map_id C
  rw [hC]

/-- At $n = 0$, the range of `iteratedPairCoprodLift` equals $X^\sharp \sqcup C$. -/
theorem range_iteratedPairCoprodLift_zero (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    (iteratedPairCoprodLift ψ Xsharp C 0).range = Xsharp ⊔ C := by
  rw [range_iteratedPairCoprodLift_eq, iteratedPairSubgroup_zero]

/-- The canonical homomorphism from the $n = 0$ one-sided iterated free product to the binary
coproduct `Monoid.Coprod ↥Xsharp ↥C`. -/
def iteratedPairZeroToCoprod (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx)) →*
      Monoid.Coprod ↥Xsharp ↥C :=
  Monoid.CoprodI.lift fun idx ↦ match idx with
    | Sum.inl () => Monoid.Coprod.inl
    | Sum.inr i => Monoid.Coprod.inr.comp ((ψ ^ (i : ℕ)).subgroupMap C).symm.toMonoidHom

/-- Definitional unfolding of `iteratedPairZeroToCoprod` via `Monoid.CoprodI.lift`. -/
theorem iteratedPairZeroToCoprod_def (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    iteratedPairZeroToCoprod ψ Xsharp C =
      Monoid.CoprodI.lift fun idx ↦ match idx with
        | Sum.inl () => Monoid.Coprod.inl
        | Sum.inr i => Monoid.Coprod.inr.comp ((ψ ^ (i : ℕ)).subgroupMap C).symm.toMonoidHom :=
  rfl

/-- `iteratedPairZeroToCoprod` sends the left factor generator to `Monoid.Coprod.inl`. -/
@[simp, grind =]
theorem iteratedPairZeroToCoprod_of_inl (ψ : F ≃* F) (Xsharp C : Subgroup F) (x : Xsharp) :
    iteratedPairZeroToCoprod ψ Xsharp C
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
        (i := Sum.inl ()) x) =
      Monoid.Coprod.inl x := rfl

/-- `iteratedPairZeroToCoprod` sends the right factor generator to `Monoid.Coprod.inr`. -/
@[simp, grind =]
theorem iteratedPairZeroToCoprod_of_inr (ψ : F ≃* F) (Xsharp C : Subgroup F)
    (i : Fin 1) (c : C.map ((ψ ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedPairZeroToCoprod ψ Xsharp C
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
        (i := Sum.inr i) c) =
      Monoid.Coprod.inr (((ψ ^ (i : ℕ)).subgroupMap C).symm c) := rfl

/-- The canonical homomorphism from the binary coproduct `Monoid.Coprod ↥Xsharp ↥C` to the $n = 0$
one-sided iterated free product. -/
def coprodToIteratedPairZero (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    Monoid.Coprod ↥Xsharp ↥C →*
      Monoid.CoprodI (fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx)) :=
  Monoid.Coprod.lift
    (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx)) (i := Sum.inl ()))
    ((Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
      (i := Sum.inr (0 : Fin 1))).comp ((ψ ^ ((0 : Fin 1) : ℕ)).subgroupMap C).toMonoidHom)

/-- Definitional unfolding of `coprodToIteratedPairZero` via `Monoid.Coprod.lift`. -/
theorem coprodToIteratedPairZero_def (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    coprodToIteratedPairZero ψ Xsharp C =
      Monoid.Coprod.lift
        (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
          (i := Sum.inl ()))
        ((Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
          (i := Sum.inr (0 : Fin 1))).comp
          ((ψ ^ ((0 : Fin 1) : ℕ)).subgroupMap C).toMonoidHom) := rfl

/-- `coprodToIteratedPairZero` sends `Monoid.Coprod.inl` to the left factor generator. -/
@[simp, grind =]
theorem coprodToIteratedPairZero_inl (ψ : F ≃* F) (Xsharp C : Subgroup F) (x : Xsharp) :
    coprodToIteratedPairZero ψ Xsharp C (Monoid.Coprod.inl x) =
      Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
        (i := Sum.inl ()) x := rfl

/-- `coprodToIteratedPairZero` sends `Monoid.Coprod.inr` to the $0$-th right factor generator. -/
@[simp, grind =]
theorem coprodToIteratedPairZero_inr (ψ : F ≃* F) (Xsharp C : Subgroup F) (c : C) :
    coprodToIteratedPairZero ψ Xsharp C (Monoid.Coprod.inr c) =
      Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
        (i := Sum.inr (0 : Fin 1)) (((ψ ^ ((0 : Fin 1) : ℕ)).subgroupMap C) c) := rfl

/-- The canonical group isomorphism between the $n = 0$ one-sided iterated free product and the
binary coproduct `Monoid.Coprod ↥Xsharp ↥C`. -/
def iteratedPairZeroMulEquivCoprod (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx)) ≃*
      Monoid.Coprod ↥Xsharp ↥C :=
  MonoidHom.toMulEquiv
    (iteratedPairZeroToCoprod ψ Xsharp C)
    (coprodToIteratedPairZero ψ Xsharp C)
    (by
      ext idx x
      rcases idx with ⟨⟩ | i
      · rfl
      · have hi : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp i.2)
        subst hi
        exact congrArg Monoid.CoprodI.of (((ψ ^ (0 : ℕ)).subgroupMap C).apply_symm_apply x))
    (Monoid.Coprod.hom_ext
      (by ext x; rfl)
      (by ext c
          exact congrArg Monoid.Coprod.inr (((ψ ^ (0 : ℕ)).subgroupMap C).symm_apply_apply c)))

/-- Definitional unfolding of `iteratedPairZeroMulEquivCoprod` via `MonoidHom.toMulEquiv`. -/
theorem iteratedPairZeroMulEquivCoprod_def (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    iteratedPairZeroMulEquivCoprod ψ Xsharp C =
      MonoidHom.toMulEquiv
        (iteratedPairZeroToCoprod ψ Xsharp C)
        (coprodToIteratedPairZero ψ Xsharp C)
        (by
          ext idx x
          rcases idx with ⟨⟩ | i
          · rfl
          · have hi : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp i.2)
            subst hi
            exact congrArg Monoid.CoprodI.of (((ψ ^ (0 : ℕ)).subgroupMap C).apply_symm_apply x))
        (Monoid.Coprod.hom_ext
          (by ext x; rfl)
          (by ext c
              exact congrArg Monoid.Coprod.inr
                (((ψ ^ (0 : ℕ)).subgroupMap C).symm_apply_apply c))) := rfl

/-- `iteratedPairZeroMulEquivCoprod` maps the left factor generator to `Monoid.Coprod.inl`. -/
@[simp, grind =]
theorem iteratedPairZeroMulEquivCoprod_of_inl (ψ : F ≃* F) (Xsharp C : Subgroup F) (x : Xsharp) :
    iteratedPairZeroMulEquivCoprod ψ Xsharp C
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
        (i := Sum.inl ()) x) =
      Monoid.Coprod.inl x := rfl

/-- `iteratedPairZeroMulEquivCoprod` maps the right factor generator to `Monoid.Coprod.inr`. -/
@[simp, grind =]
theorem iteratedPairZeroMulEquivCoprod_of_inr (ψ : F ≃* F) (Xsharp C : Subgroup F)
    (i : Fin 1) (c : C.map ((ψ ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedPairZeroMulEquivCoprod ψ Xsharp C
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
        (i := Sum.inr i) c) =
      Monoid.Coprod.inr (((ψ ^ (i : ℕ)).subgroupMap C).symm c) := rfl

/-- The inverse of `iteratedPairZeroMulEquivCoprod` maps `Monoid.Coprod.inl` to the left factor
generator. -/
@[simp, grind =]
theorem iteratedPairZeroMulEquivCoprod_symm_inl (ψ : F ≃* F) (Xsharp C : Subgroup F)
    (x : Xsharp) :
    (iteratedPairZeroMulEquivCoprod ψ Xsharp C).symm (Monoid.Coprod.inl x) =
      Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
        (i := Sum.inl ()) x := rfl

/-- The inverse of `iteratedPairZeroMulEquivCoprod` maps `Monoid.Coprod.inr` to the $0$-th right
factor generator. -/
@[simp, grind =]
theorem iteratedPairZeroMulEquivCoprod_symm_inr (ψ : F ≃* F) (Xsharp C : Subgroup F) (c : C) :
    (iteratedPairZeroMulEquivCoprod ψ Xsharp C).symm (Monoid.Coprod.inr c) =
      Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C 0 idx))
        (i := Sum.inr (0 : Fin 1)) (((ψ ^ ((0 : Fin 1) : ℕ)).subgroupMap C) c) := rfl

/-- Precomposing `iteratedPairCoprodLift` at $n = 0$ with the inverse of
`iteratedPairZeroMulEquivCoprod` recovers `Monoid.Coprod.lift Xsharp.subtype C.subtype`. -/
theorem iteratedPairCoprodLift_zero_comp_symm (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    (iteratedPairCoprodLift ψ Xsharp C 0).comp
      (iteratedPairZeroMulEquivCoprod ψ Xsharp C).symm.toMonoidHom =
      Monoid.Coprod.lift Xsharp.subtype C.subtype :=
  Monoid.Coprod.hom_ext (by ext x; rfl) (by ext c; rfl)

/-- At $n = 0$, `iteratedPairCoprodLift` is injective if and only if the binary coproduct
homomorphism `Monoid.Coprod.lift Xsharp.subtype C.subtype` is injective. -/
theorem iteratedPairCoprodLift_zero_injective_iff (ψ : F ≃* F) (Xsharp C : Subgroup F) :
    Function.Injective (iteratedPairCoprodLift ψ Xsharp C 0) ↔
      Function.Injective (Monoid.Coprod.lift Xsharp.subtype C.subtype) := by
  rw [← iteratedPairCoprodLift_zero_comp_symm ψ Xsharp C, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom]
  exact ((iteratedPairZeroMulEquivCoprod ψ Xsharp C).symm.toEquiv.injective_comp
    (iteratedPairCoprodLift ψ Xsharp C 0)).symm

/-- The canonical transition homomorphism from stage $n$ to stage $n + 1$ of the one-sided
iterated free product. -/
def iteratedPairTransition (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C n idx)) →*
      Monoid.CoprodI (fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) idx)) :=
  Monoid.CoprodI.lift fun idx ↦ match idx with
    | Sum.inl () =>
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) j))
        (i := Sum.inl ())
    | Sum.inr i =>
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) j))
        (i := Sum.inr i.castSucc)

/-- Definitional unfolding of `iteratedPairTransition` via `Monoid.CoprodI.lift`. -/
theorem iteratedPairTransition_def (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    iteratedPairTransition ψ Xsharp C n =
      Monoid.CoprodI.lift fun idx ↦ match idx with
        | Sum.inl () =>
          Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) j))
            (i := Sum.inl ())
        | Sum.inr i =>
          Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) j))
            (i := Sum.inr i.castSucc) := rfl

/-- `iteratedPairTransition` preserves the left factor generator. -/
@[simp, grind =]
theorem iteratedPairTransition_of_inl (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) (x : Xsharp) :
    iteratedPairTransition ψ Xsharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C n idx))
        (i := Sum.inl ()) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) j))
        (i := Sum.inl ()) x := rfl

/-- `iteratedPairTransition` embeds the $i$-th iterate factor at `i.castSucc`. -/
@[simp, grind =]
theorem iteratedPairTransition_of_inr (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ)
    (i : Fin (n + 1)) (x : C.map ((ψ ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedPairTransition ψ Xsharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C n idx))
        (i := Sum.inr i) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) j))
        (i := Sum.inr i.castSucc) x := rfl

/-- The retraction homomorphism from stage $n + 1$ to stage $n$ of the one-sided iterated free
product, sending the $(n + 1)$-st summand to `1`. -/
def iteratedPairRetract (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) idx)) →*
      Monoid.CoprodI (fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C n idx)) :=
  Monoid.CoprodI.lift fun idx ↦ match idx with
    | Sum.inl () =>
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C n j)) (i := Sum.inl ())
    | Sum.inr i =>
      if h : (i : ℕ) < n + 1 then
        Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedPairFactor ψ Xsharp C n k))
          (i := Sum.inr ⟨i.1, h⟩)
      else 1

/-- Definitional unfolding of `iteratedPairRetract` via `Monoid.CoprodI.lift`. -/
theorem iteratedPairRetract_def (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    iteratedPairRetract ψ Xsharp C n =
      Monoid.CoprodI.lift fun idx ↦ match idx with
        | Sum.inl () =>
          Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C n j)) (i := Sum.inl ())
        | Sum.inr i =>
          if h : (i : ℕ) < n + 1 then
            Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedPairFactor ψ Xsharp C n k))
              (i := Sum.inr ⟨i.1, h⟩)
          else 1 := rfl

/-- `iteratedPairRetract` preserves the left factor generator. -/
@[simp, grind =]
theorem iteratedPairRetract_of_inl (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) (x : Xsharp) :
    iteratedPairRetract ψ Xsharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) idx))
        (i := Sum.inl ()) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C n j))
        (i := Sum.inl ()) x := rfl

/-- `iteratedPairRetract` maps the $i$-th right factor generator at `i.castSucc` to the $i$-th
right factor generator at stage $n$. -/
@[simp, grind =]
theorem iteratedPairRetract_of_inr_castSucc (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ)
    (i : Fin (n + 1)) (x : C.map ((ψ ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedPairRetract ψ Xsharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) idx))
        (i := Sum.inr i.castSucc) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedPairFactor ψ Xsharp C n j))
        (i := Sum.inr i) x := by
  let f : ↥(iteratedPairFactor ψ Xsharp C (n + 1) (Sum.inr i.castSucc)) →*
      Monoid.CoprodI (fun k ↦ ↥(iteratedPairFactor ψ Xsharp C n k)) :=
    if h : (i.castSucc : ℕ) < n + 1 then
      Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedPairFactor ψ Xsharp C n k))
        (i := Sum.inr ⟨(i.castSucc : ℕ), h⟩)
    else 1
  exact DFunLike.congr_fun
    (dite_eq_left_of_eq_true (eq_true i.2) :
      f = Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedPairFactor ψ Xsharp C n k)) (i := Sum.inr i)) x

/-- `iteratedPairRetract` kills the $(n + 1)$-st right factor generator at `Fin.last (n + 1)`. -/
@[simp, grind =]
theorem iteratedPairRetract_of_inr_last (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ)
    (x : C.map ((ψ ^ (n + 1) : F ≃* F) : F →* F)) :
    iteratedPairRetract ψ Xsharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C (n + 1) idx))
        (i := Sum.inr (Fin.last (n + 1))) x) = 1 := by
  let f : ↥(iteratedPairFactor ψ Xsharp C (n + 1) (Sum.inr (Fin.last (n + 1)))) →*
      Monoid.CoprodI (fun k ↦ ↥(iteratedPairFactor ψ Xsharp C n k)) :=
    if h : (Fin.last (n + 1) : ℕ) < n + 1 then
      Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedPairFactor ψ Xsharp C n k))
        (i := Sum.inr ⟨(Fin.last (n + 1) : ℕ), h⟩)
    else 1
  exact DFunLike.congr_fun
    (dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl _) : f = 1) x

/-- `iteratedPairRetract` is a left inverse to `iteratedPairTransition`. -/
theorem iteratedPairRetract_comp_transition (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    (iteratedPairRetract ψ Xsharp C n).comp (iteratedPairTransition ψ Xsharp C n) =
      MonoidHom.id _ := by
  ext idx x
  rcases idx with ⟨⟩ | i
  · rfl
  · exact DFunLike.congr_fun (dite_eq_left_of_eq_true (eq_true i.2)) x

/-- `iteratedPairTransition` is injective for every $n \in \mathbb{N}$. -/
theorem iteratedPairTransition_injective (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    Function.Injective (iteratedPairTransition ψ Xsharp C n) :=
  Function.LeftInverse.injective (fun x ↦
    DFunLike.congr_fun (iteratedPairRetract_comp_transition ψ Xsharp C n) x)

/-- Composing `iteratedPairCoprodLift` at stage $n + 1$ with `iteratedPairTransition` recovers
`iteratedPairCoprodLift` at stage $n$. -/
theorem iteratedPairCoprodLift_succ_comp_transition (ψ : F ≃* F) (Xsharp C : Subgroup F) (n : ℕ) :
    (iteratedPairCoprodLift ψ Xsharp C (n + 1)).comp (iteratedPairTransition ψ Xsharp C n) =
      iteratedPairCoprodLift ψ Xsharp C n := by
  ext idx x
  rcases idx with ⟨⟩ | i <;> rfl

/-- If `iteratedPairCoprodLift` at stage $n + 1$ is injective, then it is injective at stage $n$.
-/
theorem iteratedPairCoprodLift_injective_of_succ {ψ : F ≃* F} {Xsharp C : Subgroup F} {n : ℕ}
    (h : Function.Injective (iteratedPairCoprodLift ψ Xsharp C (n + 1))) :
    Function.Injective (iteratedPairCoprodLift ψ Xsharp C n) := by
  rw [← iteratedPairCoprodLift_succ_comp_transition ψ Xsharp C n, MonoidHom.coe_comp]
  exact h.comp (iteratedPairTransition_injective ψ Xsharp C n)

/-- If `iteratedPairCoprodLift` at stage $n$ is injective and $m \le n$, then it is injective at
stage $m$. -/
theorem iteratedPairCoprodLift_injective_of_le {ψ : F ≃* F} {Xsharp C : Subgroup F}
    {m n : ℕ} (hmn : m ≤ n)
    (h : Function.Injective (iteratedPairCoprodLift ψ Xsharp C n)) :
    Function.Injective (iteratedPairCoprodLift ψ Xsharp C m) := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (iteratedPairCoprodLift_injective_of_succ h)

/-- The canonical homomorphism mapping $\psi^i(C)$ back into $Z^\sharp$ via $\psi^{-i}$ when
$C \le Z^\sharp$. -/
def iteratedImageToBase (ψ : F ≃* F) (Zsharp C : Subgroup F) (hC : C ≤ Zsharp) (i : ℕ) :
    C.map ((ψ ^ i : F ≃* F) : F →* F) →* Zsharp where
  toFun x := ⟨(ψ ^ i).symm x.1, by
    rcases x.2 with ⟨c, hc, hcx⟩
    have hc' : (ψ ^ i).symm x.1 = c := hcx ▸ (ψ ^ i).symm_apply_apply c
    exact hc' ▸ hC hc⟩
  map_one' := Subtype.ext (map_one (ψ ^ i).symm)
  map_mul' x y := Subtype.ext (map_mul (ψ ^ i).symm x.1 y.1)

/-- Definitional unfolding of `iteratedImageToBase`. -/
theorem iteratedImageToBase_def (ψ : F ≃* F) (Zsharp C : Subgroup F) (hC : C ≤ Zsharp) (i : ℕ)
    (x : C.map ((ψ ^ i : F ≃* F) : F →* F)) :
    iteratedImageToBase ψ Zsharp C hC i x = ⟨(ψ ^ i).symm x.1, by
      rcases x.2 with ⟨c, hc, hcx⟩
      have hc' : (ψ ^ i).symm x.1 = c := hcx ▸ (ψ ^ i).symm_apply_apply c
      exact hc' ▸ hC hc⟩ := rfl

/-- Coercing `iteratedImageToBase` to $F$ yields $\psi^{-i}(x)$. -/
@[simp, grind =]
theorem coe_iteratedImageToBase (ψ : F ≃* F) (Zsharp C : Subgroup F) (hC : C ≤ Zsharp) (i : ℕ)
    (x : C.map ((ψ ^ i : F ≃* F) : F →* F)) :
    (iteratedImageToBase ψ Zsharp C hC i x : F) = (ψ ^ i).symm x.1 := rfl

/-- Conjugating `RelativeHNN.inl` of `iteratedImageToBase` by $t^{-i}$ and mapping into
`FreeByCyclic` yields `SemidirectProduct.inl x.1`. -/
theorem relativeHNNToFreeByCyclic_conj_inl_pow (ψ : F ≃* F) (Zsharp Xsharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp) (hC : C ≤ Zsharp) (i : ℕ)
    (x : C.map ((ψ ^ i : F ≃* F) : F →* F)) :
    relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX
      (((MulAut.conj ((RelativeHNN.t ψ Zsharp Xsharp hX)⁻¹ ^ i)).toMonoidHom.comp
        ((RelativeHNN.inl ψ Zsharp Xsharp hX).comp
          (iteratedImageToBase ψ Zsharp C hC i))) x) =
      SemidirectProduct.inl x.1 := by
  let π := relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.comp_apply,
    π.map_mul, π.map_mul, π.map_inv, π.map_pow, π.map_inv,
    relativeHNNToFreeByCyclic_t, relativeHNNToFreeByCyclic_inl, coe_iteratedImageToBase,
    inv_pow, inv_inv]
  have h1 := FreeByCyclic.t_zpow_inv_mul_inl_mul_t_zpow ψ (i : ℤ) ((ψ ^ i).symm x.1)
  rw [zpow_neg, zpow_natCast, zpow_natCast, (ψ ^ i).apply_symm_apply] at h1
  exact h1

/-- The canonical lift from the one-sided iterated free product
$X^\sharp * \Asterisk_{i=0}^n \psi^i(C)$ into `RelativeHNN` sending $X^\sharp$ via
`RelativeHNN.inl` and $\psi^i(C)$ via $t^{-i} \mathrm{inl}(\psi^{-i}(\cdot)) t^i$. -/
def iteratedPairToRelativeHNN (ψ : F ≃* F) (Zsharp Xsharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C n idx)) →*
      RelativeHNN ψ Zsharp Xsharp hX :=
  Monoid.CoprodI.lift fun idx ↦ match idx with
    | Sum.inl () =>
      (RelativeHNN.inl ψ Zsharp Xsharp hX).comp (Subgroup.inclusion (le_sup_left.trans hX))
    | Sum.inr i =>
      (MulAut.conj ((RelativeHNN.t ψ Zsharp Xsharp hX)⁻¹ ^ (i : ℕ))).toMonoidHom.comp
        ((RelativeHNN.inl ψ Zsharp Xsharp hX).comp
          (iteratedImageToBase ψ Zsharp C hC (i : ℕ)))

/-- Definitional unfolding of `iteratedPairToRelativeHNN` via `Monoid.CoprodI.lift`. -/
theorem iteratedPairToRelativeHNN_def (ψ : F ≃* F) (Zsharp Xsharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ) :
    iteratedPairToRelativeHNN ψ Zsharp Xsharp C hX hC n =
      Monoid.CoprodI.lift fun idx ↦ match idx with
        | Sum.inl () =>
          (RelativeHNN.inl ψ Zsharp Xsharp hX).comp (Subgroup.inclusion (le_sup_left.trans hX))
        | Sum.inr i =>
          (MulAut.conj ((RelativeHNN.t ψ Zsharp Xsharp hX)⁻¹ ^ (i : ℕ))).toMonoidHom.comp
            ((RelativeHNN.inl ψ Zsharp Xsharp hX).comp
              (iteratedImageToBase ψ Zsharp C hC (i : ℕ))) := rfl

/-- `iteratedPairToRelativeHNN` embeds a left factor generator $x \in X^\sharp$ via
`RelativeHNN.inl`. -/
@[simp, grind =]
theorem iteratedPairToRelativeHNN_of_inl (ψ : F ≃* F) (Zsharp Xsharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ) (x : Xsharp) :
    iteratedPairToRelativeHNN ψ Zsharp Xsharp C hX hC n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C n idx))
        (i := Sum.inl ()) x) =
      RelativeHNN.inl ψ Zsharp Xsharp hX ⟨x.1, (le_sup_left.trans hX) x.2⟩ := rfl

/-- `iteratedPairToRelativeHNN` conjugates `RelativeHNN.inl` of `iteratedImageToBase` by $t^{-i}$
on the $i$-th iterate factor. -/
@[simp, grind =]
theorem iteratedPairToRelativeHNN_of_inr (ψ : F ≃* F) (Zsharp Xsharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ)
    (i : Fin (n + 1)) (x : C.map ((ψ ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedPairToRelativeHNN ψ Zsharp Xsharp C hX hC n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedPairFactor ψ Xsharp C n idx))
        (i := Sum.inr i) x) =
      (RelativeHNN.t ψ Zsharp Xsharp hX)⁻¹ ^ (i : ℕ) *
        RelativeHNN.inl ψ Zsharp Xsharp hX (iteratedImageToBase ψ Zsharp C hC (i : ℕ) x) *
        ((RelativeHNN.t ψ Zsharp Xsharp hX)⁻¹ ^ (i : ℕ))⁻¹ := rfl

/-- The one-sided iterated comparison map `iteratedPairCoprodLift` factors through `RelativeHNN`
via `iteratedPairToRelativeHNN` and `relativeHNNToFreeByCyclic`. -/
theorem relativeHNNToFreeByCyclic_comp_iteratedPairToRelativeHNN (ψ : F ≃* F)
    (Zsharp Xsharp C : Subgroup F) (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp)
    (hC : C ≤ Zsharp) (n : ℕ) :
    (relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX).comp
      (iteratedPairToRelativeHNN ψ Zsharp Xsharp C hX hC n) =
      SemidirectProduct.inl.comp (iteratedPairCoprodLift ψ Xsharp C n) := by
  refine Monoid.CoprodI.ext_hom _ _ fun idx ↦ ?_
  rcases idx with ⟨⟩ | i
  · refine MonoidHom.ext fun x ↦ ?_
    exact relativeHNNToFreeByCyclic_inl ψ Zsharp Xsharp hX ⟨x.1, (le_sup_left.trans hX) x.2⟩
  · refine MonoidHom.ext fun x ↦ ?_
    exact relativeHNNToFreeByCyclic_conj_inl_pow ψ Zsharp Xsharp C hX hC i x

/-- When `relativeHNNToFreeByCyclic` is injective, `iteratedPairCoprodLift` is injective if and
only if its lift `iteratedPairToRelativeHNN` into `RelativeHNN` is injective. -/
theorem iteratedPairCoprodLift_injective_iff_toRelativeHNN_injective {ψ : F ≃* F}
    {Zsharp Xsharp C : Subgroup F} (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp)
    (hC : C ≤ Zsharp) (n : ℕ)
    (hInj : Function.Injective (relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX)) :
    Function.Injective (iteratedPairCoprodLift ψ Xsharp C n) ↔
      Function.Injective (iteratedPairToRelativeHNN ψ Zsharp Xsharp C hX hC n) := by
  have hcomp := congrArg DFunLike.coe
    (relativeHNNToFreeByCyclic_comp_iteratedPairToRelativeHNN ψ Zsharp Xsharp C hX hC n)
  rw [MonoidHom.coe_comp, MonoidHom.coe_comp] at hcomp
  have h1 : Function.Injective
      ((SemidirectProduct.inl : F →* FreeByCyclic F ψ) ∘
        (iteratedPairCoprodLift ψ Xsharp C n)) ↔
      Function.Injective (iteratedPairCoprodLift ψ Xsharp C n) :=
    SemidirectProduct.inl_injective.of_comp_iff _
  have h2 : Function.Injective
      ((relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX) ∘
        (iteratedPairToRelativeHNN ψ Zsharp Xsharp C hX hC n)) ↔
      Function.Injective (iteratedPairToRelativeHNN ψ Zsharp Xsharp C hX hC n) :=
    hInj.of_comp_iff _
  rw [← h1, ← hcomp, h2]

end OneSidedIteratedFreeProducts

section ConcreteOneSidedWitnesses

/-- Concrete proper forward complement subgroup
$C = \psi(E^\sharp) = \langle e_2 \rangle \le \mathbf{F}(\mathbb{Z})$ under `freeGroupShiftTwo`. -/
def shiftForwardComplement : Subgroup (FreeGroup ℤ) :=
  shiftCoreSubgroup.map freeGroupShiftTwo.toMonoidHom

/-- Definitional unfolding of `shiftForwardComplement`. -/
lemma shiftForwardComplement_def :
    shiftForwardComplement = shiftCoreSubgroup.map freeGroupShiftTwo.toMonoidHom := rfl

/-- Simplification normal form of `shiftForwardComplement` as `Subgroup.zpowers (FreeGroup.of 2)`.
-/
@[simp, grind =]
theorem shiftForwardComplement_eq :
    shiftForwardComplement = Subgroup.zpowers (FreeGroup.of 2) := by
  rw [shiftForwardComplement_def, shiftCoreSubgroup_eq, MonoidHom.map_zpowers]
  simp

/-- `shiftForwardComplement` is strictly larger than $\bot$. -/
theorem bot_lt_shiftForwardComplement : ⊥ < shiftForwardComplement := by
  rw [bot_lt_iff_ne_bot]
  intro h
  have hmem : FreeGroup.of (2 : ℤ) ∈ (⊥ : Subgroup (FreeGroup ℤ)) :=
    h ▸ (shiftForwardComplement_eq ▸ Subgroup.mem_zpowers (FreeGroup.of 2))
  rw [Subgroup.mem_bot] at hmem
  have h1 := congrArg (Multiplicative.toAdd ∘ freeGroupCoordHom 2) hmem
  simp at h1

/-- `shiftForwardComplement` is a proper subgroup of `shiftTopSubgroup`. -/
theorem shiftForwardComplement_lt_shiftTopSubgroup :
    shiftForwardComplement < shiftTopSubgroup := by
  have hle : shiftForwardComplement ≤ shiftRightSubgroup := by
    rw [(isPsiInvariantSubgroupPair_iff _ _ _).mp isPsiBiInvariantSubgroupTriple_shift.right_eq,
      shiftForwardComplement_def]
    exact le_sup_right
  exact lt_of_le_of_lt hle shiftRightSubgroup_lt_shiftTopSubgroup

/-- `shiftCoreSubgroup` is contained in `shiftTopSubgroup`. -/
theorem shiftCoreSubgroup_le_shiftTopSubgroup :
    shiftCoreSubgroup ≤ shiftTopSubgroup := by
  rw [shiftTopSubgroup_def, shiftLeftSubgroup_def, shiftCoreSubgroup_eq]
  exact le_sup_left.trans le_sup_left

/-- Action of a natural-number iterate of `freeGroupShiftTwo` on `FreeGroup.of k`. -/
theorem freeGroupShiftTwo_pow_of (i : ℕ) (k : ℤ) :
    (freeGroupShiftTwo ^ i) (FreeGroup.of k) = FreeGroup.of (k + 2 * (i : ℤ)) := by
  simpa using freeGroupShiftTwo_zpow_of (i : ℤ) k

/-- The generator $e_0$ belongs to the left factor of `iteratedPairFactor` at stage $n$. -/
theorem mem_iteratedPairFactor_zero {n : ℕ} :
    FreeGroup.of (0 : ℤ) ∈
      iteratedPairFactor freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n
        (Sum.inl ()) := by
  rw [iteratedPairFactor_inl, shiftLeftSubgroup_def]
  exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)

/-- The generator $e_{-2}$ belongs to the left factor of `iteratedPairFactor` at stage $n$. -/
theorem mem_iteratedPairFactor_neg_two {n : ℕ} :
    FreeGroup.of (-2 : ℤ) ∈
      iteratedPairFactor freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n
        (Sum.inl ()) := by
  rw [iteratedPairFactor_inl, shiftLeftSubgroup_def]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

/-- The generator $e_k$ belongs to the $i$-th forward iterate factor when $k = 2 + 2i$. -/
theorem mem_iteratedPairFactor_forward {n : ℕ} {k : ℤ} {i : Fin (n + 1)}
    (hk : k = 2 + 2 * (i : ℤ)) :
    FreeGroup.of k ∈
      iteratedPairFactor freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n
        (Sum.inr i) := by
  rw [iteratedPairFactor_inr]
  refine ⟨FreeGroup.of 2, ?_, ?_⟩
  · rw [shiftForwardComplement_eq]
    exact Subgroup.mem_zpowers _
  · rw [MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_pow_of, hk]

private lemma coprodI_of_eq_of_idx_eq {ι : Type*} (M : ι → Subgroup (FreeGroup ℤ))
    {i₁ i₂ : ι} (hidx : i₁ = i₂) {x₁ : M i₁} {x₂ : M i₂} (hval : x₁.1 = x₂.1) :
    Monoid.CoprodI.of (M := fun j ↦ ↥(M j)) (i := i₁) x₁ =
      Monoid.CoprodI.of (M := fun j ↦ ↥(M j)) (i := i₂) x₂ := by
  subst hidx
  exact congrArg (Monoid.CoprodI.of (M := fun j ↦ ↥(M j)) (i := i₁)) (Subtype.ext hval)

private lemma eq_coprodI_of_of_le_eqLocus {ι : Type*} (M : ι → Subgroup (FreeGroup ℤ))
    (f : FreeGroup ℤ →* Monoid.CoprodI (fun j ↦ ↥(M j))) (idx : ι)
    (hle : M idx ≤
      ((f.comp (M idx).subtype).eqLocus
        (Monoid.CoprodI.of (M := fun j ↦ ↥(M j)) (i := idx))).map (M idx).subtype) :
    f.comp (M idx).subtype = Monoid.CoprodI.of (M := fun j ↦ ↥(M j)) (i := idx) := by
  ext x
  rcases hle x.2 with ⟨x', hx', hxeq⟩
  exact Subtype.ext hxeq ▸ hx'

private lemma mem_eqLocus_coprodI_of {ι : Type*} (M : ι → Subgroup (FreeGroup ℤ))
    (f : FreeGroup ℤ →* Monoid.CoprodI (fun j ↦ ↥(M j))) (idx : ι)
    (x : FreeGroup ℤ) (hx : x ∈ M idx)
    (hfx : f x = Monoid.CoprodI.of (M := fun j ↦ ↥(M j)) (i := idx) ⟨x, hx⟩) :
    x ∈ ((f.comp (M idx).subtype).eqLocus
      (Monoid.CoprodI.of (M := fun j ↦ ↥(M j)) (i := idx))).map (M idx).subtype :=
  ⟨⟨x, hx⟩, hfx, rfl⟩

/-- Generator assignment for the retraction from `FreeGroup ℤ` onto the $n$-th one-sided iterated
free product. -/
def shiftPairGenMap (n : ℕ) (k : ℤ) :
    Monoid.CoprodI
      (fun idx ↦
        ↥(iteratedPairFactor freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n idx)) :=
  if k = 0 then
    Monoid.CoprodI.of (i := Sum.inl ()) ⟨FreeGroup.of 0, mem_iteratedPairFactor_zero⟩
  else if k = -2 then
    Monoid.CoprodI.of (i := Sum.inl ()) ⟨FreeGroup.of (-2), mem_iteratedPairFactor_neg_two⟩
  else if hpos : k % 2 = 0 ∧ 2 ≤ k ∧ (k / 2 - 1).toNat < n + 1 then
    Monoid.CoprodI.of (i := Sum.inr ⟨(k / 2 - 1).toNat, hpos.2.2⟩)
      ⟨FreeGroup.of k,
        mem_iteratedPairFactor_forward (i := ⟨(k / 2 - 1).toNat, hpos.2.2⟩) (by dsimp only; omega)⟩
  else 1

/-- Definitional unfolding of `shiftPairGenMap`. -/
theorem shiftPairGenMap_def (n : ℕ) (k : ℤ) :
    shiftPairGenMap n k =
      if k = 0 then
        Monoid.CoprodI.of (i := Sum.inl ()) ⟨FreeGroup.of 0, mem_iteratedPairFactor_zero⟩
      else if k = -2 then
        Monoid.CoprodI.of (i := Sum.inl ()) ⟨FreeGroup.of (-2), mem_iteratedPairFactor_neg_two⟩
      else if hpos : k % 2 = 0 ∧ 2 ≤ k ∧ (k / 2 - 1).toNat < n + 1 then
        Monoid.CoprodI.of (i := Sum.inr ⟨(k / 2 - 1).toNat, hpos.2.2⟩)
          ⟨FreeGroup.of k,
            mem_iteratedPairFactor_forward (i := ⟨(k / 2 - 1).toNat, hpos.2.2⟩)
              (by dsimp only; omega)⟩
      else 1 := rfl

/-- Retraction homomorphism from `FreeGroup ℤ` onto the $n$-th one-sided iterated free product for
(`freeGroupShiftTwo`, `shiftLeftSubgroup`, `shiftForwardComplement`). -/
def shiftPairCoprodRetract (n : ℕ) :
    FreeGroup ℤ →*
      Monoid.CoprodI
        (fun idx ↦
          ↥(iteratedPairFactor freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n idx)) :=
  FreeGroup.lift (shiftPairGenMap n)

/-- Definitional unfolding of `shiftPairCoprodRetract` via `FreeGroup.lift`. -/
theorem shiftPairCoprodRetract_def (n : ℕ) :
    shiftPairCoprodRetract n = FreeGroup.lift (shiftPairGenMap n) := rfl

/-- Value of `shiftPairCoprodRetract` on free group generators. -/
@[simp, grind =]
theorem shiftPairCoprodRetract_of (n : ℕ) (k : ℤ) :
    shiftPairCoprodRetract n (FreeGroup.of k) = shiftPairGenMap n k := by
  rw [shiftPairCoprodRetract_def, FreeGroup.lift_apply_of]

/-- Evaluating `shiftPairCoprodRetract` on $e_{2 + 2i}$ returns the $i$-th right factor generator.
-/
theorem shiftPairCoprodRetract_of_forward (n : ℕ) (i : Fin (n + 1)) :
    shiftPairCoprodRetract n (FreeGroup.of (2 + 2 * (i : ℤ))) =
      Monoid.CoprodI.of (i := Sum.inr i)
        ⟨FreeGroup.of (2 + 2 * (i : ℤ)), mem_iteratedPairFactor_forward rfl⟩ := by
  rw [shiftPairCoprodRetract_of, shiftPairGenMap_def]
  split_ifs with h0 hm2 hpos
  · omega
  · omega
  · refine coprodI_of_eq_of_idx_eq _ ?_ rfl
    congr 1
    ext
    dsimp
    omega
  · exfalso
    refine hpos ⟨by omega, by omega, ?_⟩
    have hidx : ((2 + 2 * (i : ℤ)) / 2 - 1).toNat = (i : ℕ) := by omega
    rw [hidx]
    exact i.2

/-- `shiftPairCoprodRetract` is a left inverse to `iteratedPairCoprodLift` for every stage $n$. -/
theorem shiftPairCoprodRetract_comp_lift (n : ℕ) :
    (shiftPairCoprodRetract n).comp
      (iteratedPairCoprodLift freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n) =
      MonoidHom.id _ := by
  refine Monoid.CoprodI.ext_hom _ _ fun idx ↦ ?_
  rcases idx with ⟨⟩ | i
  · refine eq_coprodI_of_of_le_eqLocus
      (iteratedPairFactor freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n)
      (shiftPairCoprodRetract n) (Sum.inl ()) ?_
    have hsub : iteratedPairFactor freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n
        (Sum.inl ()) =
        Subgroup.zpowers (FreeGroup.of 0) ⊔ Subgroup.zpowers (FreeGroup.of (-2)) := by
      rw [iteratedPairFactor_inl, shiftLeftSubgroup_def]
    refine le_of_eq_of_le hsub (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    · refine mem_eqLocus_coprodI_of _ _ _ _ mem_iteratedPairFactor_zero ?_
      rw [shiftPairCoprodRetract_of, shiftPairGenMap_def]
      simp
    · refine mem_eqLocus_coprodI_of _ _ _ _ mem_iteratedPairFactor_neg_two ?_
      rw [shiftPairCoprodRetract_of, shiftPairGenMap_def]
      simp
  · refine eq_coprodI_of_of_le_eqLocus
      (iteratedPairFactor freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n)
      (shiftPairCoprodRetract n) (Sum.inr i) ?_
    have hsub : iteratedPairFactor freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n
        (Sum.inr i) = Subgroup.zpowers (FreeGroup.of (2 + 2 * (i : ℤ))) := by
      rw [iteratedPairFactor_inr, shiftForwardComplement_eq, MonoidHom.map_zpowers]
      simp [freeGroupShiftTwo_pow_of]
    refine le_of_eq_of_le hsub (Subgroup.zpowers_le.mpr ?_)
    exact mem_eqLocus_coprodI_of _ _ _ _ (mem_iteratedPairFactor_forward rfl)
      (shiftPairCoprodRetract_of_forward n i)

/-- Positive proper-subgroup witness: `iteratedPairCoprodLift` is injective at every stage
$n \in \mathbb{N}$ for (`freeGroupShiftTwo`, `shiftLeftSubgroup`, `shiftForwardComplement`). -/
theorem iteratedPairCoprodLift_shift_injective (n : ℕ) :
    Function.Injective
      (iteratedPairCoprodLift freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n) :=
  Function.LeftInverse.injective fun w ↦ by
    change ((shiftPairCoprodRetract n).comp
      (iteratedPairCoprodLift freeGroupShiftTwo shiftLeftSubgroup shiftForwardComplement n)) w = w
    rw [shiftPairCoprodRetract_comp_lift, MonoidHom.id_apply]

/-- Positive proper-subgroup witness: `iteratedPairToRelativeHNN` is injective at every stage
$n \in \mathbb{N}$ into `ShiftRelativeHNN`. -/
theorem iteratedPairToRelativeHNN_shift_injective (n : ℕ) :
    Function.Injective
      (iteratedPairToRelativeHNN freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        shiftForwardComplement isPsiInvariantSubgroupPair_shift.symm.le
        shiftForwardComplement_lt_shiftTopSubgroup.le n) :=
  (iteratedPairCoprodLift_injective_iff_toRelativeHNN_injective
    isPsiInvariantSubgroupPair_shift.symm.le shiftForwardComplement_lt_shiftTopSubgroup.le n
    relativeHNNToFreeByCyclic_shift_injective).mp (iteratedPairCoprodLift_shift_injective n)

private lemma not_injective_of_coprodI_separate_coordZero {ι : Type*}
    (M : ι → Subgroup (FreeGroup ℤ))
    (f : Monoid.CoprodI (fun idx ↦ ↥(M idx)) →* FreeGroup ℤ)
    (hf : ∀ idx (x : M idx), f (Monoid.CoprodI.of x) = x.1)
    (i₁ i₂ : ι) (hm₁ : FreeGroup.of (0 : ℤ) ∈ M i₁) (hm₂ : FreeGroup.of (0 : ℤ) ∈ M i₂)
    (sepFactor : (idx : ι) → (M idx) →* Multiplicative ℤ)
    (hsep₁ : Multiplicative.toAdd (sepFactor i₁ ⟨FreeGroup.of 0, hm₁⟩) = 1)
    (hsep₂ : Multiplicative.toAdd (sepFactor i₂ ⟨FreeGroup.of 0, hm₂⟩) = 0) :
    ¬ Function.Injective f := by
  intro hf_inj
  let u₁ := Monoid.CoprodI.of (M := fun idx ↦ ↥(M idx)) (i := i₁) ⟨FreeGroup.of 0, hm₁⟩
  let u₂ := Monoid.CoprodI.of (M := fun idx ↦ ↥(M idx)) (i := i₂) ⟨FreeGroup.of 0, hm₂⟩
  have heq : u₁ = u₂ := hf_inj (by simp [u₁, u₂, hf])
  let sep : Monoid.CoprodI (fun idx ↦ ↥(M idx)) →* Multiplicative ℤ :=
    Monoid.CoprodI.lift sepFactor
  have hadd := congrArg (Multiplicative.toAdd ∘ sep) heq
  have h₁ : (Multiplicative.toAdd ∘ sep) u₁ = 1 := by simp [sep, u₁, hsep₁]
  have h₂ : (Multiplicative.toAdd ∘ sep) u₂ = 0 := by simp [sep, u₂, hsep₂]
  rw [h₁, h₂] at hadd
  exact one_ne_zero hadd

/-- Non-tautology witness on proper nontrivial subgroups: `iteratedPairCoprodLift` is not injective
when $X^\sharp = C = \langle e_0 \rangle$. -/
theorem not_injective_iteratedPairCoprodLift_overlap (n : ℕ) :
    ¬ Function.Injective
      (iteratedPairCoprodLift freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup n) := by
  intro hn
  have h0 := iteratedPairCoprodLift_injective_of_le (Nat.zero_le n) hn
  have hmL : FreeGroup.of (0 : ℤ) ∈
      iteratedPairFactor freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup 0
        (Sum.inl ()) := by
    rw [iteratedPairFactor_inl, shiftCoreSubgroup_eq]
    exact Subgroup.mem_zpowers _
  have hmR : FreeGroup.of (0 : ℤ) ∈
      iteratedPairFactor freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup 0
        (Sum.inr (0 : Fin 1)) := by
    rw [iteratedPairFactor_inr]
    refine ⟨FreeGroup.of 0, ?_, by simp⟩
    rw [shiftCoreSubgroup_eq]
    exact Subgroup.mem_zpowers _
  let M := iteratedPairFactor freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup 0
  let sepFactor : (idx : Unit ⊕ Fin 1) → (M idx) →* Multiplicative ℤ
    | Sum.inl () => (freeGroupCoordHom 0).comp (M (Sum.inl ())).subtype
    | Sum.inr j => Function.const (Fin 1) 1 j
  refine not_injective_of_coprodI_separate_coordZero M
    (iteratedPairCoprodLift freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup 0)
    (fun idx x ↦ iteratedPairCoprodLift_of freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup 0
      idx x)
    (Sum.inl ()) (Sum.inr (0 : Fin 1)) hmL hmR sepFactor (by simp [sepFactor]) rfl h0

end ConcreteOneSidedWitnesses
