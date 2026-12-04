module

public import Mathlib.RepresentationTheory.Invariants

/-!
# Reductive Complement Splittings, Vanishing Submodules, and Orbit Multiplicities

This module formalizes $G$-equivariant complement splittings $A \simeq_k I \times (A / I)$,
product and equivalence identifications on `Representation.IntertwiningMap`, vanishing submodules
$I(Z) \le A$, coordinate-ring restriction maps $A / I(Z) \to_k (O \to k)$ to dense orbits
$O \subseteq Z$, multiplicity additivity and lower bounds in vanishing submodules, submonoid
invariant submodules $W^S \le W$, and stabilizer-characterization separation of stabilizer
invariants.

## Main declarations

- `Representation.isComplSplittingEquiv`, `Representation.isComplSplittingRepEquiv`,
  `Representation.intertwiningMapProdEquiv`, `Representation.intertwiningMapEquivOfEquiv`,
  `Representation.intertwiningMapIsComplEquiv`: $G$-equivariant complement splitting equivalences
  and induced isomorphisms on `Representation.IntertwiningMap`.
- `Representation.finrank_intertwiningMap_eq_add_of_isCompl`,
  `Representation.finrank_intertwiningMap_pos_of_gt_quotient`,
  `Representation.finrank_intertwiningMap_pos_of_ne_zero_of_eq_zero`: multiplicity additivity and
  reductive ideal occurrence criteria over a field.
- `Representation.vanishingSubmodule`, `Representation.coordRingRestrictLinearMap`,
  `Representation.coordRingRestrictLinearMap_injective_of_dense`: vanishing submodules on subsets
  and injectivity of coordinate restriction to dense orbits.
- `Representation.intertwiningMapCompLeft`, `Representation.intertwiningMapCompLeft_injective`,
  `Representation.finrank_intertwiningMap_le_of_injective`,
  `Representation.finrank_intertwiningMap_pos_of_gt_orbit_of_isCompl`,
  `Representation.finrank_intertwiningMap_pos_of_ne_zero_of_orbit_eq_zero_of_isCompl`:
  post-composition on intertwining maps and dense-orbit multiplicity positivity in vanishing
  submodules.
- `Representation.submonoidInvariants`, `Representation.submonoidInvariants_toSubmonoid`,
  `MulAction.IsCharacterizedByStabilizer`,
  `Representation.exists_eq_smul_of_submonoidInvariants_stabilizer_le`,
  `Representation.not_submonoidInvariants_stabilizer_le_of_forall_ne_smul`: submonoid invariant
  submodules and stabilizer-characterization orbit uniqueness and non-containment, together with
  concrete `[Nontrivial]` witnesses on `Fin 2 → ℚ`.
-/

@[expose] public section

namespace MulAction

section StabilizerCharacterization

variable (k G : Type*) {V : Type*} [SMul k V] [Group G] [MulAction G V]

/-- A vector `P : V` is *characterized by its stabilizer* $\mathrm{Stab}_G(P)$ over scalars `k` if
every `Q : V` fixed pointwise by $\mathrm{Stab}_G(P)$ ($\mathrm{Stab}_G(P) \le \mathrm{Stab}_G(Q)$)
is a `k`-scalar multiple of `P`. -/
def IsCharacterizedByStabilizer (P : V) : Prop :=
  ∀ Q : V, stabilizer G P ≤ stabilizer G Q → ∃ c : k, Q = c • P

/-- Definitional unfolding of `MulAction.IsCharacterizedByStabilizer`. -/
lemma isCharacterizedByStabilizer_def (P : V) :
    IsCharacterizedByStabilizer k G P =
      (∀ Q : V, stabilizer G P ≤ stabilizer G Q → ∃ c : k, Q = c • P) :=
  rfl

variable {k G} in
/-- Unfolding equivalence for `MulAction.IsCharacterizedByStabilizer`. -/
@[simp, grind =]
lemma isCharacterizedByStabilizer_iff {P : V} :
    IsCharacterizedByStabilizer k G P ↔
      ∀ Q : V, stabilizer G P ≤ stabilizer G Q → ∃ c : k, Q = c • P :=
  Iff.rfl

end StabilizerCharacterization

end MulAction

namespace Representation

section ReductiveComplementSplitting

variable {k G V A W₁ W₂ B : Type*} [CommRing k] [Monoid G]
variable [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
variable [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
variable [AddCommGroup B] [Module k B]

/-- Canonical $k$-linear isomorphism $A \simeq_k I \times (A / I)$ induced by complementary
submodules $I, C \le A$ (`IsCompl I C`). -/
noncomputable def isComplSplittingEquiv (I C : Submodule k A) (hIC : IsCompl I C) :
    A ≃ₗ[k] ↥I × (A ⧸ I) :=
  (I.prodEquivOfIsCompl C hIC).symm.trans
    ((LinearEquiv.refl k ↥I).prodCongr (I.quotientEquivOfIsCompl C hIC).symm)

/-- Definitional unfolding of `Representation.isComplSplittingEquiv`. -/
lemma isComplSplittingEquiv_def (I C : Submodule k A) (hIC : IsCompl I C) :
    isComplSplittingEquiv I C hIC =
      (I.prodEquivOfIsCompl C hIC).symm.trans
        ((LinearEquiv.refl k ↥I).prodCongr (I.quotientEquivOfIsCompl C hIC).symm) :=
  rfl

/-- On an element $x \in I$, `Representation.isComplSplittingEquiv` evaluates to $(x, 0)$. -/
@[simp, grind =]
lemma isComplSplittingEquiv_apply_left (I C : Submodule k A) (hIC : IsCompl I C) (x : ↥I) :
    isComplSplittingEquiv I C hIC (x : A) = (x, 0) := by
  simp [isComplSplittingEquiv_def]

/-- On an element $c \in C$, `Representation.isComplSplittingEquiv` evaluates to $(0, c + I)$ via
`Submodule.Quotient.mk`. -/
@[simp, grind =]
lemma isComplSplittingEquiv_apply_right (I C : Submodule k A) (hIC : IsCompl I C) (c : ↥C) :
    isComplSplittingEquiv I C hIC (c : A) = (0, Submodule.Quotient.mk (c : A)) := by
  simp [isComplSplittingEquiv_def]

/-- Composing `Representation.isComplSplittingEquiv` with `Submodule.prodEquivOfIsCompl` maps
$(x, c)$ to $(x, c + I)$ via `Submodule.Quotient.mk`. -/
lemma isComplSplittingEquiv_prodEquivOfIsCompl (I C : Submodule k A) (hIC : IsCompl I C)
    (x : ↥I) (c : ↥C) :
    isComplSplittingEquiv I C hIC ((I.prodEquivOfIsCompl C hIC) (x, c)) =
      (x, Submodule.Quotient.mk (c : A)) := by
  simp [isComplSplittingEquiv_def]

/-- The inverse of `Representation.isComplSplittingEquiv` maps $(x, q)$ to $x + c$, where $c \in C$
is the unique representative of $q \in A / I$. -/
@[simp, grind =]
lemma isComplSplittingEquiv_symm_apply (I C : Submodule k A) (hIC : IsCompl I C)
    (p : ↥I × (A ⧸ I)) :
    (isComplSplittingEquiv I C hIC).symm p =
      (p.1 : A) + ((I.quotientEquivOfIsCompl C hIC p.2 : ↥C) : A) :=
  rfl

/-- When $I, C \le A$ are complementary $G$-invariant submodules (`IsCompl I C`), the splitting
isomorphism $A \simeq_k I \times (A / I)$ is $G$-equivariant. -/
theorem isComplSplittingEquiv_equivariant (ρA : Representation k G A)
    (I C : Submodule k A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C) (g : G) :
    (isComplSplittingEquiv I C hIC).toLinearMap ∘ₗ ρA g =
      ((ρA.subrepresentation I hI).prod (ρA.quotient I hI)) g ∘ₗ
        (isComplSplittingEquiv I C hIC).toLinearMap := by
  apply LinearMap.ext
  intro a
  obtain ⟨⟨x, c⟩, rfl⟩ := (I.prodEquivOfIsCompl C hIC).surjective a
  have h2 : ρA g ((I.prodEquivOfIsCompl C hIC) (x, c)) =
      (I.prodEquivOfIsCompl C hIC) ((ρA.subrepresentation I hI) g x,
        (ρA.subrepresentation C hC) g c) := by
    simp [subrepresentation_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h2,
    isComplSplittingEquiv_prodEquivOfIsCompl]
  ext
  · rfl
  · simp [quotient_apply, subrepresentation_apply]

/-- Bundled representation equivalence
$\rho_A \simeq_G \rho_A|_I \times (\rho_A / I)$ induced by complementary $G$-invariant submodules
$I, C \le A$. -/
noncomputable def isComplSplittingRepEquiv (ρA : Representation k G A)
    (I C : Submodule k A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C) :
    ρA.Equiv ((ρA.subrepresentation I hI).prod (ρA.quotient I hI)) :=
  Equiv.mk (isComplSplittingEquiv I C hIC) (isComplSplittingEquiv_equivariant ρA I C hIC hI hC)

/-- Definitional unfolding of `Representation.isComplSplittingRepEquiv`. -/
lemma isComplSplittingRepEquiv_def (ρA : Representation k G A)
    (I C : Submodule k A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C) :
    isComplSplittingRepEquiv ρA I C hIC hI hC =
      Equiv.mk (isComplSplittingEquiv I C hIC)
        (isComplSplittingEquiv_equivariant ρA I C hIC hI hC) :=
  rfl

/-- Forward evaluation of `Representation.isComplSplittingRepEquiv`. -/
@[simp, grind =]
lemma isComplSplittingRepEquiv_apply (ρA : Representation k G A)
    (I C : Submodule k A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C) (a : A) :
    isComplSplittingRepEquiv ρA I C hIC hI hC a = isComplSplittingEquiv I C hIC a :=
  rfl

/-- Inverse evaluation of `Representation.isComplSplittingRepEquiv`. -/
@[simp, grind =]
lemma isComplSplittingRepEquiv_symm_apply (ρA : Representation k G A)
    (I C : Submodule k A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C) (p : ↥I × (A ⧸ I)) :
    (isComplSplittingRepEquiv ρA I C hIC hI hC).symm p =
      (isComplSplittingEquiv I C hIC).symm p :=
  rfl

/-- Canonical $k$-linear isomorphism
$\mathrm{Hom}_G(V, W_1 \times W_2) \simeq_k \mathrm{Hom}_G(V, W_1) \times \mathrm{Hom}_G(V, W_2)$
decomposing intertwining maps into a product representation into pairs of intertwining maps. -/
noncomputable def intertwiningMapProdEquiv (ρV : Representation k G V)
    (ρ₁ : Representation k G W₁) (ρ₂ : Representation k G W₂) :
    IntertwiningMap ρV (ρ₁.prod ρ₂) ≃ₗ[k]
      IntertwiningMap ρV ρ₁ × IntertwiningMap ρV ρ₂ where
  toFun f := ((IntertwiningMap.fst k ρ₁ ρ₂).comp f, (IntertwiningMap.snd k ρ₁ ρ₂).comp f)
  invFun p := p.1.prod p.2
  left_inv f := by
    ext v <;> rfl
  right_inv p := by
    ext v <;> rfl
  map_add' f₁ f₂ := by
    ext v <;> rfl
  map_smul' c f := by
    ext v <;> rfl

/-- Definitional unfolding of `Representation.intertwiningMapProdEquiv`. -/
lemma intertwiningMapProdEquiv_def (ρV : Representation k G V)
    (ρ₁ : Representation k G W₁) (ρ₂ : Representation k G W₂) :
    intertwiningMapProdEquiv ρV ρ₁ ρ₂ =
      { toFun := fun f ↦
          ((IntertwiningMap.fst k ρ₁ ρ₂).comp f, (IntertwiningMap.snd k ρ₁ ρ₂).comp f)
        invFun := fun p ↦ p.1.prod p.2
        left_inv := fun _ ↦ by ext v <;> rfl
        right_inv := fun _ ↦ by ext v <;> rfl
        map_add' := fun _ _ ↦ by ext v <;> rfl
        map_smul' := fun _ _ ↦ by ext v <;> rfl } :=
  rfl

/-- Forward evaluation of `Representation.intertwiningMapProdEquiv`. -/
@[simp, grind =]
lemma intertwiningMapProdEquiv_apply (ρV : Representation k G V)
    (ρ₁ : Representation k G W₁) (ρ₂ : Representation k G W₂)
    (f : IntertwiningMap ρV (ρ₁.prod ρ₂)) :
    intertwiningMapProdEquiv ρV ρ₁ ρ₂ f =
      ((IntertwiningMap.fst k ρ₁ ρ₂).comp f, (IntertwiningMap.snd k ρ₁ ρ₂).comp f) :=
  rfl

/-- Inverse evaluation of `Representation.intertwiningMapProdEquiv`. -/
@[simp, grind =]
lemma intertwiningMapProdEquiv_symm_apply (ρV : Representation k G V)
    (ρ₁ : Representation k G W₁) (ρ₂ : Representation k G W₂)
    (p : IntertwiningMap ρV ρ₁ × IntertwiningMap ρV ρ₂) :
    (intertwiningMapProdEquiv ρV ρ₁ ρ₂).symm p = p.1.prod p.2 :=
  rfl

/-- Post-composing intertwining maps with a representation equivalence `e : ρA.Equiv ρB` defines a
canonical $k$-linear isomorphism `IntertwiningMap ρV ρA ≃ₗ[k] IntertwiningMap ρV ρB`. -/
def intertwiningMapEquivOfEquiv (ρV : Representation k G V)
    {ρA : Representation k G A} {ρB : Representation k G B} (e : ρA.Equiv ρB) :
    IntertwiningMap ρV ρA ≃ₗ[k] IntertwiningMap ρV ρB where
  toFun f := e.toIntertwiningMap.comp f
  invFun g := e.symm.toIntertwiningMap.comp g
  left_inv f := by
    ext v
    exact e.symm_apply_apply (f v)
  right_inv g := by
    ext v
    exact e.apply_symm_apply (g v)
  map_add' f₁ f₂ := IntertwiningMap.comp_add _ _ _ _ f₁ f₂
  map_smul' c f := IntertwiningMap.comp_smul _ _ _ c _ f

/-- Definitional unfolding of `Representation.intertwiningMapEquivOfEquiv`. -/
lemma intertwiningMapEquivOfEquiv_def (ρV : Representation k G V)
    {ρA : Representation k G A} {ρB : Representation k G B} (e : ρA.Equiv ρB) :
    intertwiningMapEquivOfEquiv ρV e =
      { toFun := fun f ↦ e.toIntertwiningMap.comp f
        invFun := fun g ↦ e.symm.toIntertwiningMap.comp g
        left_inv := fun f ↦ by ext v; exact e.symm_apply_apply (f v)
        right_inv := fun g ↦ by ext v; exact e.apply_symm_apply (g v)
        map_add' := fun f₁ f₂ ↦ IntertwiningMap.comp_add _ _ _ _ f₁ f₂
        map_smul' := fun c f ↦ IntertwiningMap.comp_smul _ _ _ c _ f } :=
  rfl

/-- Forward evaluation of `Representation.intertwiningMapEquivOfEquiv`. -/
@[simp, grind =]
lemma intertwiningMapEquivOfEquiv_apply (ρV : Representation k G V)
    {ρA : Representation k G A} {ρB : Representation k G B} (e : ρA.Equiv ρB)
    (f : IntertwiningMap ρV ρA) :
    intertwiningMapEquivOfEquiv ρV e f = e.toIntertwiningMap.comp f :=
  rfl

/-- Inverse evaluation of `Representation.intertwiningMapEquivOfEquiv`. -/
@[simp, grind =]
lemma intertwiningMapEquivOfEquiv_symm_apply (ρV : Representation k G V)
    {ρA : Representation k G A} {ρB : Representation k G B} (e : ρA.Equiv ρB)
    (g : IntertwiningMap ρV ρB) :
    (intertwiningMapEquivOfEquiv ρV e).symm g = e.symm.toIntertwiningMap.comp g :=
  rfl

/-- Canonical $k$-linear isomorphism
$\mathrm{Hom}_G(V, A) \simeq_k \mathrm{Hom}_G(V, I) \times \mathrm{Hom}_G(V, A / I)$ for
complementary $G$-invariant submodules $I, C \le A$. -/
noncomputable def intertwiningMapIsComplEquiv (ρV : Representation k G V)
    (ρA : Representation k G A) (I C : Submodule k A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C) :
    IntertwiningMap ρV ρA ≃ₗ[k]
      IntertwiningMap ρV (ρA.subrepresentation I hI) × IntertwiningMap ρV (ρA.quotient I hI) :=
  (intertwiningMapEquivOfEquiv ρV (isComplSplittingRepEquiv ρA I C hIC hI hC)).trans
    (intertwiningMapProdEquiv ρV (ρA.subrepresentation I hI) (ρA.quotient I hI))

/-- Definitional unfolding of `Representation.intertwiningMapIsComplEquiv`. -/
lemma intertwiningMapIsComplEquiv_def (ρV : Representation k G V)
    (ρA : Representation k G A) (I C : Submodule k A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C) :
    intertwiningMapIsComplEquiv ρV ρA I C hIC hI hC =
      (intertwiningMapEquivOfEquiv ρV (isComplSplittingRepEquiv ρA I C hIC hI hC)).trans
        (intertwiningMapProdEquiv ρV (ρA.subrepresentation I hI) (ρA.quotient I hI)) :=
  rfl

/-- Forward evaluation of `Representation.intertwiningMapIsComplEquiv`. -/
@[simp, grind =]
lemma intertwiningMapIsComplEquiv_apply (ρV : Representation k G V)
    (ρA : Representation k G A) (I C : Submodule k A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C) (f : IntertwiningMap ρV ρA) :
    intertwiningMapIsComplEquiv ρV ρA I C hIC hI hC f =
      ((IntertwiningMap.fst k (ρA.subrepresentation I hI) (ρA.quotient I hI)).comp
          ((isComplSplittingRepEquiv ρA I C hIC hI hC).toIntertwiningMap.comp f),
        (IntertwiningMap.snd k (ρA.subrepresentation I hI) (ρA.quotient I hI)).comp
          ((isComplSplittingRepEquiv ρA I C hIC hI hC).toIntertwiningMap.comp f)) :=
  rfl

/-- Inverse evaluation of `Representation.intertwiningMapIsComplEquiv`. -/
@[simp, grind =]
lemma intertwiningMapIsComplEquiv_symm_apply (ρV : Representation k G V)
    (ρA : Representation k G A) (I C : Submodule k A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C)
    (p : IntertwiningMap ρV (ρA.subrepresentation I hI) × IntertwiningMap ρV (ρA.quotient I hI)) :
    (intertwiningMapIsComplEquiv ρV ρA I C hIC hI hC).symm p =
      (isComplSplittingRepEquiv ρA I C hIC hI hC).symm.toIntertwiningMap.comp (p.1.prod p.2) :=
  rfl

end ReductiveComplementSplitting

section ReductiveComplementMultiplicity

variable {K G V A I Q : Type*} [Field K] [Monoid G]
variable [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A]
variable [AddCommGroup I] [Module K I] [AddCommGroup Q] [Module K Q]

/-- Additivity of intertwining-map dimensions along any representation equivalence
`e : ρA.Equiv (ρI.prod ρQ)` over a field `K` when the summand Hom-spaces are finite-dimensional. -/
theorem finrank_intertwiningMap_eq_add_of_equiv
    (ρV : Representation K G V) {ρA : Representation K G A}
    {ρI : Representation K G I} {ρQ : Representation K G Q}
    [Module.Finite K (IntertwiningMap ρV ρI)] [Module.Finite K (IntertwiningMap ρV ρQ)]
    (e : ρA.Equiv (ρI.prod ρQ)) :
    Module.finrank K (IntertwiningMap ρV ρA) =
      Module.finrank K (IntertwiningMap ρV ρI) + Module.finrank K (IntertwiningMap ρV ρQ) := by
  rw [((intertwiningMapEquivOfEquiv ρV e).trans (intertwiningMapProdEquiv ρV ρI ρQ)).finrank_eq,
    Module.finrank_prod]

/-- Additivity of multiplicities for complementary $G$-invariant subspaces $I, C \le A$ over a
field `K`: $\dim_K \mathrm{Hom}_G(V, A) = \dim_K \mathrm{Hom}_G(V, I) +
\dim_K \mathrm{Hom}_G(V, A / I)$. -/
theorem finrank_intertwiningMap_eq_add_of_isCompl
    (ρV : Representation K G V) (ρA : Representation K G A)
    (I C : Submodule K A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C)
    [Module.Finite K (IntertwiningMap ρV (ρA.subrepresentation I hI))]
    [Module.Finite K (IntertwiningMap ρV (ρA.quotient I hI))] :
    Module.finrank K (IntertwiningMap ρV ρA) =
      Module.finrank K (IntertwiningMap ρV (ρA.subrepresentation I hI)) +
        Module.finrank K (IntertwiningMap ρV (ρA.quotient I hI)) :=
  finrank_intertwiningMap_eq_add_of_equiv ρV (isComplSplittingRepEquiv ρA I C hIC hI hC)

/-- Reductive ideal multiplicity criterion: for any $G$-equivariant splitting
`e : ρA.Equiv (ρI.prod ρQ)` over a field `K` with finite-dimensional summand Hom-spaces, if
$\dim_K \mathrm{Hom}_G(V, Q) < \dim_K \mathrm{Hom}_G(V, A)$, then
$\dim_K \mathrm{Hom}_G(V, I) > 0$. -/
theorem finrank_intertwiningMap_pos_of_gt_quotient
    (ρV : Representation K G V) {ρA : Representation K G A}
    {ρI : Representation K G I} {ρQ : Representation K G Q}
    [Module.Finite K (IntertwiningMap ρV ρI)] [Module.Finite K (IntertwiningMap ρV ρQ)]
    (e : ρA.Equiv (ρI.prod ρQ))
    (hgt : Module.finrank K (IntertwiningMap ρV ρQ) <
      Module.finrank K (IntertwiningMap ρV ρA)) :
    0 < Module.finrank K (IntertwiningMap ρV ρI) := by
  have hadd := finrank_intertwiningMap_eq_add_of_equiv ρV e
  omega

/-- Reductive ideal occurrence criterion: for any $G$-equivariant splitting
`e : ρA.Equiv (ρI.prod ρQ)` over a field `K` with finite-dimensional summand Hom-spaces, if
$\dim_K \mathrm{Hom}_G(V, A) \ne 0$ and $\dim_K \mathrm{Hom}_G(V, Q) = 0$, then
$\dim_K \mathrm{Hom}_G(V, I) > 0$. -/
theorem finrank_intertwiningMap_pos_of_ne_zero_of_eq_zero
    (ρV : Representation K G V) {ρA : Representation K G A}
    {ρI : Representation K G I} {ρQ : Representation K G Q}
    [Module.Finite K (IntertwiningMap ρV ρI)] [Module.Finite K (IntertwiningMap ρV ρQ)]
    (e : ρA.Equiv (ρI.prod ρQ))
    (hA : Module.finrank K (IntertwiningMap ρV ρA) ≠ 0)
    (hQ : Module.finrank K (IntertwiningMap ρV ρQ) = 0) :
    0 < Module.finrank K (IntertwiningMap ρV ρI) :=
  finrank_intertwiningMap_pos_of_gt_quotient ρV e (by omega)

end ReductiveComplementMultiplicity

section VanishingSubmoduleAndRestriction

variable {k G V A B Q X : Type*} [CommRing k] [Monoid G]
variable [AddCommGroup V] [Module k V]
variable [AddCommGroup A] [Module k A]
variable [AddCommGroup B] [Module k B]
variable [AddCommGroup Q] [Module k Q]

/-- Given a $k$-linear evaluation map $\mathrm{ev} : A \to_k (X \to k)$ viewing elements of $A$ as
functions on an ambient space $X$, `Representation.vanishingSubmodule` is the submodule
$I(S) = \{f \in A \mid \forall x \in S,\, \mathrm{ev}(f)(x) = 0\} \le A$ of elements vanishing
identically on $S \subseteq X$. -/
def vanishingSubmodule (ev : A →ₗ[k] (X → k)) (S : Set X) : Submodule k A where
  carrier := {f : A | ∀ x ∈ S, ev f x = 0}
  add_mem' {f₁ f₂} hf₁ hf₂ x hx := by
    rw [map_add, Pi.add_apply, hf₁ x hx, hf₂ x hx, add_zero]
  zero_mem' x _ := by
    rw [map_zero, Pi.zero_apply]
  smul_mem' c {f} hf x hx := by
    rw [map_smul, Pi.smul_apply, hf x hx, smul_zero]

/-- Carrier unfolding of `Representation.vanishingSubmodule`. -/
lemma vanishingSubmodule_def (ev : A →ₗ[k] (X → k)) (S : Set X) :
    (vanishingSubmodule ev S : Set A) = {f : A | ∀ x ∈ S, ev f x = 0} :=
  rfl

/-- Membership characterization for `Representation.vanishingSubmodule`. -/
@[simp, grind =]
lemma mem_vanishingSubmodule_iff {ev : A →ₗ[k] (X → k)} {S : Set X} {f : A} :
    f ∈ vanishingSubmodule ev S ↔ ∀ x ∈ S, ev f x = 0 :=
  Iff.rfl

/-- Inclusion of subsets $O \subseteq Z$ reverses inclusion of vanishing submodules:
$I(Z) \le I(O)$. -/
theorem vanishingSubmodule_antitone (ev : A →ₗ[k] (X → k)) {O Z : Set X} (hOZ : O ⊆ Z) :
    vanishingSubmodule ev Z ≤ vanishingSubmodule ev O :=
  fun _ hf x hx ↦ hf x (hOZ hx)

/-- If $O \subseteq Z$ is dense in $Z$ with respect to $A$ (every function in $A$ vanishing
identically on $O$ vanishes identically on $Z$), then $I(Z) = I(O)$. -/
theorem vanishingSubmodule_eq_of_dense (ev : A →ₗ[k] (X → k)) {O Z : Set X} (hOZ : O ⊆ Z)
    (hdense : ∀ f : A, (∀ x ∈ O, ev f x = 0) → ∀ x ∈ Z, ev f x = 0) :
    vanishingSubmodule ev Z = vanishingSubmodule ev O :=
  le_antisymm (vanishingSubmodule_antitone ev hOZ) hdense

/-- Canonical coordinate-ring restriction $k$-linear map $A / I(Z) \to_k (O \to k)$ sending the
class $[f]$ to the restriction $\mathrm{ev}(f)|_O$ for $O \subseteq Z \subseteq X$. -/
def coordRingRestrictLinearMap (ev : A →ₗ[k] (X → k)) {O Z : Set X} (hOZ : O ⊆ Z) :
    (A ⧸ vanishingSubmodule ev Z) →ₗ[k] (O → k) :=
  Submodule.liftQ (vanishingSubmodule ev Z)
    (LinearMap.pi fun x : O ↦ LinearMap.proj x.1 ∘ₗ ev)
    fun f hf ↦ by
      rw [LinearMap.mem_ker]
      ext x
      exact hf x.1 (hOZ x.2)

/-- Definitional unfolding of `Representation.coordRingRestrictLinearMap`. -/
lemma coordRingRestrictLinearMap_def (ev : A →ₗ[k] (X → k)) {O Z : Set X} (hOZ : O ⊆ Z) :
    coordRingRestrictLinearMap ev hOZ =
      Submodule.liftQ (vanishingSubmodule ev Z)
        (LinearMap.pi fun x : O ↦ LinearMap.proj x.1 ∘ₗ ev)
        (fun f hf ↦ by
          rw [LinearMap.mem_ker]
          ext x
          exact hf x.1 (hOZ x.2)) :=
  rfl

/-- Evaluation of `Representation.coordRingRestrictLinearMap` on a quotient class `[f]`. -/
@[simp, grind =]
lemma coordRingRestrictLinearMap_mk_apply (ev : A →ₗ[k] (X → k)) {O Z : Set X} (hOZ : O ⊆ Z)
    (f : A) (x : O) :
    coordRingRestrictLinearMap ev hOZ (Submodule.Quotient.mk f) x = ev f x.1 :=
  rfl

/-- **Injectivity of coordinate restriction to a dense subset**: when $O \subseteq Z$ is dense in
$Z$ with respect to $A$ (every element of $A$ vanishing identically on $O$ vanishes identically on
$Z$), `Representation.coordRingRestrictLinearMap` is injective. -/
theorem coordRingRestrictLinearMap_injective_of_dense (ev : A →ₗ[k] (X → k)) {O Z : Set X}
    (hOZ : O ⊆ Z) (hdense : ∀ f : A, (∀ x ∈ O, ev f x = 0) → ∀ x ∈ Z, ev f x = 0) :
    Function.Injective (coordRingRestrictLinearMap ev hOZ) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero, mem_vanishingSubmodule_iff]
  exact hdense f fun x hx ↦ by simpa using congr_fun hq ⟨x, hx⟩

/-- Post-composition with an intertwining map `ι : IntertwiningMap ρQ ρB` as a $k$-linear map
`IntertwiningMap ρV ρQ →ₗ[k] IntertwiningMap ρV ρB`. -/
def intertwiningMapCompLeft (ρV : Representation k G V)
    {ρQ : Representation k G Q} {ρB : Representation k G B} (ι : IntertwiningMap ρQ ρB) :
    IntertwiningMap ρV ρQ →ₗ[k] IntertwiningMap ρV ρB :=
  IntertwiningMap.llcomp ρV ρQ ρB ι

/-- Definitional unfolding of `Representation.intertwiningMapCompLeft`. -/
lemma intertwiningMapCompLeft_def (ρV : Representation k G V)
    {ρQ : Representation k G Q} {ρB : Representation k G B} (ι : IntertwiningMap ρQ ρB) :
    intertwiningMapCompLeft ρV ι = IntertwiningMap.llcomp ρV ρQ ρB ι :=
  rfl

/-- Evaluation of `Representation.intertwiningMapCompLeft` on an intertwining map `f`. -/
@[simp, grind =]
lemma intertwiningMapCompLeft_apply (ρV : Representation k G V)
    {ρQ : Representation k G Q} {ρB : Representation k G B}
    (ι : IntertwiningMap ρQ ρB) (f : IntertwiningMap ρV ρQ) :
    intertwiningMapCompLeft ρV ι f = ι.comp f :=
  rfl

/-- If `ι : IntertwiningMap ρQ ρB` is injective, then post-composition
`intertwiningMapCompLeft ρV ι` is injective on `IntertwiningMap ρV ρQ`. -/
theorem intertwiningMapCompLeft_injective (ρV : Representation k G V)
    {ρQ : Representation k G Q} {ρB : Representation k G B}
    (ι : IntertwiningMap ρQ ρB) (hinj : Function.Injective ι) :
    Function.Injective (intertwiningMapCompLeft ρV ι) := by
  intro f₁ f₂ h
  ext v
  exact hinj (DFunLike.congr_fun h v)

end VanishingSubmoduleAndRestriction

section ReductiveOrbitMultiplicity

variable {K G V A B Q : Type*} [Field K] [Monoid G]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B]
variable [AddCommGroup Q] [Module K Q]

/-- **Restriction multiplicity inequality**: over a field `K`, an injective intertwining map
`ι : IntertwiningMap ρQ ρB` induces $\dim_K \mathrm{Hom}_G(V, Q) \le \dim_K \mathrm{Hom}_G(V, B)$
whenever `IntertwiningMap ρV ρB` is finite-dimensional. -/
theorem finrank_intertwiningMap_le_of_injective
    (ρV : Representation K G V)
    {ρQ : Representation K G Q} {ρB : Representation K G B}
    (ι : IntertwiningMap ρQ ρB) (hinj : Function.Injective ι)
    [Module.Finite K (IntertwiningMap ρV ρB)] :
    Module.finrank K (IntertwiningMap ρV ρQ) ≤ Module.finrank K (IntertwiningMap ρV ρB) :=
  LinearMap.finrank_le_finrank_of_injective (intertwiningMapCompLeft_injective ρV ι hinj)

/-- **Orbit Multiplicity Criterion**: over a field `K`, if $A = I \oplus C$ is a $G$-invariant
complementary splitting, `ι : IntertwiningMap (ρA.quotient I hI) ρB` is an injective intertwining
map into the orbit coordinate representation `ρB` with
`IntertwiningMap ρV (ρA.subrepresentation I hI)` and `IntertwiningMap ρV ρB` finite-dimensional,
and $\dim_K \mathrm{Hom}_G(V, B) < \dim_K \mathrm{Hom}_G(V, A)$, then $V$ occurs with positive
multiplicity in the vanishing submodule $I$. -/
theorem finrank_intertwiningMap_pos_of_gt_orbit_of_isCompl
    (ρV : Representation K G V) (ρA : Representation K G A) (ρB : Representation K G B)
    (I C : Submodule K A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C)
    (ι : IntertwiningMap (ρA.quotient I hI) ρB) (hinj : Function.Injective ι)
    [Module.Finite K (IntertwiningMap ρV (ρA.subrepresentation I hI))]
    [Module.Finite K (IntertwiningMap ρV ρB)]
    (hgt : Module.finrank K (IntertwiningMap ρV ρB) <
      Module.finrank K (IntertwiningMap ρV ρA)) :
    0 < Module.finrank K (IntertwiningMap ρV (ρA.subrepresentation I hI)) := by
  have : Module.Finite K (IntertwiningMap ρV (ρA.quotient I hI)) :=
    Module.Finite.of_injective (intertwiningMapCompLeft ρV ι)
      (intertwiningMapCompLeft_injective ρV ι hinj)
  have hle := finrank_intertwiningMap_le_of_injective ρV ι hinj
  exact finrank_intertwiningMap_pos_of_gt_quotient ρV
    (isComplSplittingRepEquiv ρA I C hIC hI hC) (lt_of_le_of_lt hle hgt)

/-- **Orbit Vanishing Criterion**: over a field `K`, if $V$ occurs in $A$
($\dim_K \mathrm{Hom}_G(V, A) \ne 0$) and does not occur in the orbit coordinate representation
$B$ ($\dim_K \mathrm{Hom}_G(V, B) = 0$), then along any $G$-invariant complementary splitting
$A = I \oplus C$ and injective intertwining restriction
`ι : IntertwiningMap (ρA.quotient I hI) ρB`, $V$ occurs with positive multiplicity in $I$. -/
theorem finrank_intertwiningMap_pos_of_ne_zero_of_orbit_eq_zero_of_isCompl
    (ρV : Representation K G V) (ρA : Representation K G A) (ρB : Representation K G B)
    (I C : Submodule K A) (hIC : IsCompl I C)
    (hI : ∀ g : G, I ≤ Submodule.comap (ρA g) I)
    (hC : ∀ g : G, C ≤ Submodule.comap (ρA g) C)
    (ι : IntertwiningMap (ρA.quotient I hI) ρB) (hinj : Function.Injective ι)
    [Module.Finite K (IntertwiningMap ρV (ρA.subrepresentation I hI))]
    [Module.Finite K (IntertwiningMap ρV ρB)]
    (hA : Module.finrank K (IntertwiningMap ρV ρA) ≠ 0)
    (hB : Module.finrank K (IntertwiningMap ρV ρB) = 0) :
    0 < Module.finrank K (IntertwiningMap ρV (ρA.subrepresentation I hI)) :=
  finrank_intertwiningMap_pos_of_gt_orbit_of_isCompl ρV ρA ρB I C hIC hI hC ι hinj (by omega)

end ReductiveOrbitMultiplicity

section SubmonoidInvariantsAndStabilizer

section Monoid

variable {k G V W : Type*} [Semiring k] [Monoid G]
variable [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- For a representation $\rho_W : G \to \mathrm{End}_k(W)$ of a monoid $G$ and a submonoid
$S \le G$, the $S$-invariant submodule $W^S = \{w \in W \mid \forall s \in S,\, \rho_W(s) w = w\}
\le W$. -/
def submonoidInvariants (ρW : Representation k G W) (S : Submonoid G) : Submodule k W where
  carrier := {w : W | ∀ s ∈ S, ρW s w = w}
  add_mem' {w₁ w₂} hw₁ hw₂ s hs := by
    rw [map_add, hw₁ s hs, hw₂ s hs]
  zero_mem' s _ := map_zero (ρW s)
  smul_mem' c {w} hw s hs := by
    rw [map_smul, hw s hs]

/-- Carrier unfolding of `Representation.submonoidInvariants`. -/
lemma submonoidInvariants_def (ρW : Representation k G W) (S : Submonoid G) :
    (ρW.submonoidInvariants S : Set W) = {w : W | ∀ s ∈ S, ρW s w = w} :=
  rfl

/-- Membership characterization for `Representation.submonoidInvariants`. -/
@[simp, grind =]
lemma mem_submonoidInvariants_iff {ρW : Representation k G W} {S : Submonoid G} {w : W} :
    w ∈ ρW.submonoidInvariants S ↔ ∀ s ∈ S, ρW s w = w :=
  Iff.rfl

/-- The invariants of the trivial submonoid `⊥` equal the entire representation `⊤`. -/
@[simp, grind =]
lemma submonoidInvariants_bot (ρW : Representation k G W) :
    ρW.submonoidInvariants ⊥ = ⊤ := by
  ext w
  simp [Submonoid.mem_bot]

/-- Inclusion of submonoids $S_1 \le S_2$ reverses inclusion of invariant submodules:
$W^{S_2} \le W^{S_1}$. -/
theorem submonoidInvariants_antitone (ρW : Representation k G W) {S₁ S₂ : Submonoid G}
    (hle : S₁ ≤ S₂) :
    ρW.submonoidInvariants S₂ ≤ ρW.submonoidInvariants S₁ :=
  fun _ hw s hs ↦ hw s (hle hs)

/-- Every vector $Q \in V$ lies in the invariant submodule $V^{\mathrm{Stab}_G(Q)}$ of its own
stabilizer submonoid. -/
theorem mem_submonoidInvariants_stabilizer_self [DistribMulAction G V] [SMulCommClass G k V]
    (Q : V) :
    Q ∈ (ofDistribMulAction k G V).submonoidInvariants (MulAction.stabilizerSubmonoid G Q) :=
  fun _ hg ↦ hg

/-- **Orbit coordinate-ring uniqueness via stabilizer invariants**: if $P \in V$ is characterized by
its stabilizer over `k`, then any $Q \in V$ whose stabilizer-invariant submodule satisfies
$V^{\mathrm{Stab}_G(Q)} \le V^{\mathrm{Stab}_G(P)}$ is a scalar multiple $Q = c \cdot P$. -/
theorem exists_eq_smul_of_submonoidInvariants_stabilizerSubmonoid_le
    [DistribMulAction G V] [SMulCommClass G k V] {P Q : V}
    (hP : ∀ R : V, MulAction.stabilizerSubmonoid G P ≤ MulAction.stabilizerSubmonoid G R →
      ∃ c : k, R = c • P)
    (hle : (ofDistribMulAction k G V).submonoidInvariants (MulAction.stabilizerSubmonoid G Q) ≤
      (ofDistribMulAction k G V).submonoidInvariants (MulAction.stabilizerSubmonoid G P)) :
    ∃ c : k, Q = c • P :=
  hP Q fun g hg ↦ hle (mem_submonoidInvariants_stabilizer_self Q) g hg

end Monoid

section Group

variable {k G V W : Type*} [CommRing k] [Group G]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The invariants of the full submonoid `⊤` coincide with `Representation.invariants`. -/
@[simp, grind =]
lemma submonoidInvariants_top (ρW : Representation k G W) :
    ρW.submonoidInvariants ⊤ = ρW.invariants := by
  ext w
  simp [mem_invariants]

/-- For a subgroup $H \le G$ and a $G$-representation $\rho_W$, the submonoid invariants
`ρW.submonoidInvariants H.toSubmonoid` coincide with the invariants
`invariants (ρW.comp H.subtype)` of the restricted $H$-representation. -/
@[grind =]
theorem submonoidInvariants_toSubmonoid (ρW : Representation k G W) (H : Subgroup G) :
    ρW.submonoidInvariants H.toSubmonoid = invariants (ρW.comp H.subtype) := by
  ext w
  simp

/-- Every vector $Q \in V$ lies in $V^{G_Q}$ for its group stabilizer $G_Q = \mathrm{Stab}_G(Q)$. -/
theorem mem_submonoidInvariants_stabilizer_toSubmonoid_self
    [DistribMulAction G V] [SMulCommClass G k V] (Q : V) :
    Q ∈ (ofDistribMulAction k G V).submonoidInvariants (MulAction.stabilizer G Q).toSubmonoid :=
  fun _ hg ↦ hg

/-- **Orbit coordinate-ring uniqueness via stabilizer invariants**: if $P \in V$ is characterized by
its stabilizer $G_P = \mathrm{Stab}_G(P)$, then any $Q \in V$ whose stabilizer-invariant submodule
satisfies $V^{G_Q} \le V^{G_P}$ is a scalar multiple $Q = c \cdot P$. -/
theorem exists_eq_smul_of_submonoidInvariants_stabilizer_le
    [DistribMulAction G V] [SMulCommClass G k V] {P Q : V}
    (hP : MulAction.IsCharacterizedByStabilizer k G P)
    (hle : (ofDistribMulAction k G V).submonoidInvariants
        (MulAction.stabilizer G Q).toSubmonoid ≤
      (ofDistribMulAction k G V).submonoidInvariants
        (MulAction.stabilizer G P).toSubmonoid) :
    ∃ c : k, Q = c • P :=
  hP Q fun g hg ↦ hle (mem_submonoidInvariants_stabilizer_toSubmonoid_self Q) g hg

/-- **Stabilizer-invariant separation**: if $P \in V$ is characterized by its stabilizer $G_P$ and
$Q \notin k \cdot P$, then $V^{G_Q} \not\le V^{G_P}$. -/
theorem not_submonoidInvariants_stabilizer_le_of_forall_ne_smul
    [DistribMulAction G V] [SMulCommClass G k V] {P Q : V}
    (hP : MulAction.IsCharacterizedByStabilizer k G P)
    (hQ : ∀ c : k, Q ≠ c • P) :
    ¬ ((ofDistribMulAction k G V).submonoidInvariants
        (MulAction.stabilizer G Q).toSubmonoid ≤
      (ofDistribMulAction k G V).submonoidInvariants
        (MulAction.stabilizer G P).toSubmonoid) := by
  intro hle
  obtain ⟨c, hc⟩ := exists_eq_smul_of_submonoidInvariants_stabilizer_le hP hle
  exact hQ c hc

end Group

section Witnesses

/-- Positive `[Nontrivial]` witness on `Fin 2 → ℚ` under the coordinate-scaling torus action of
`Fin 2 → ℚˣ`: the basis vector `![1, 0]` is characterized by its stabilizer, and the non-collinear
vector `![0, 1]` satisfies $V^{G_Q} \not\le V^{G_P}$. -/
theorem isCharacterizedByStabilizer_fin_two_rat :
    ∃ P Q : Fin 2 → ℚ,
      MulAction.IsCharacterizedByStabilizer ℚ (Fin 2 → ℚˣ) P ∧
      (∀ c : ℚ, Q ≠ c • P) ∧
      ¬ ((ofDistribMulAction ℚ (Fin 2 → ℚˣ) (Fin 2 → ℚ)).submonoidInvariants
          (MulAction.stabilizer (Fin 2 → ℚˣ) Q).toSubmonoid ≤
        (ofDistribMulAction ℚ (Fin 2 → ℚˣ) (Fin 2 → ℚ)).submonoidInvariants
          (MulAction.stabilizer (Fin 2 → ℚˣ) P).toSubmonoid) := by
  have hP : MulAction.IsCharacterizedByStabilizer ℚ (Fin 2 → ℚˣ) (![1, 0] : Fin 2 → ℚ) := by
    intro R hR
    refine ⟨R 0, ?_⟩
    have hstab : (fun i : Fin 2 ↦ if i = 0 then (1 : ℚˣ) else Units.mk0 2 (by norm_num)) ∈
        MulAction.stabilizer (Fin 2 → ℚˣ) (![1, 0] : Fin 2 → ℚ) := by
      ext i
      fin_cases i <;> simp
    have hfix := congr_fun (hR hstab) 1
    simp only [Pi.smul_apply', Fin.isValue, one_ne_zero, ↓reduceIte, Units.smul_def,
      Units.val_mk0, smul_eq_mul] at hfix
    have hR1 : R 1 = 0 := by linarith
    ext i
    fin_cases i <;> simp [hR1]
  have hQ : ∀ c : ℚ, (![0, 1] : Fin 2 → ℚ) ≠ c • ![1, 0] := by
    intro c hc
    have h1 := congr_fun hc 1
    simp at h1
  exact ⟨![1, 0], ![0, 1], hP, hQ,
    not_submonoidInvariants_stabilizer_le_of_forall_ne_smul hP hQ⟩

/-- Non-tautology `[Nontrivial]` witness on `Fin 2 → ℚ` under `Fin 2 → ℚˣ`: the vector `![1, 1]`
has trivial stabilizer and therefore is *not* characterized by its stabilizer. -/
theorem not_isCharacterizedByStabilizer_fin_two_rat :
    ∃ P : Fin 2 → ℚ, ¬ MulAction.IsCharacterizedByStabilizer ℚ (Fin 2 → ℚˣ) P := by
  refine ⟨![1, 1], fun h ↦ ?_⟩
  have hle : MulAction.stabilizer (Fin 2 → ℚˣ) (![1, 1] : Fin 2 → ℚ) ≤
      MulAction.stabilizer (Fin 2 → ℚˣ) (![1, 0] : Fin 2 → ℚ) := by
    intro g hg
    have hg0 : g 0 = 1 := by simpa [Units.smul_def] using congr_fun hg 0
    ext i
    fin_cases i
    · simp [hg0]
    · simp
  obtain ⟨c, hc⟩ := h ![1, 0] hle
  have hc0 := congr_fun hc 0
  have hc1 := congr_fun hc 1
  simp at hc0 hc1
  linarith

end Witnesses

end SubmonoidInvariantsAndStabilizer

end Representation
