module

public import PaperLib.CategoryTheory.ModularTensorExtension.ModularPartialTrace
public import TauCeti.CategoryTheory.Semisimple.DualBasis
public import TauCeti.CategoryTheory.Simple.Rigid
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import TauCeti.Algebra.Category.FGModuleCat.Pivotal
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic

/-!
# Trivalent Fusion Bases, $F$- and $R$-Matrices, and Defect Sweeping

Develops trivalent dual fusion and splitting bases in split finite semisimple $k$-linear monoidal
categories over an algebraically closed field $k$, together with bubble orthogonality, tensor
completeness, braiding ($R$-) and fusing ($F$- and $G$-) matrices, associator and braiding basis
expansions, mutual invertibility of $F$ and $G$, and the categorical defect-sweeping identity
expressing vacuum defect-sweep amplitudes in terms of the categorical Hopf link and quantum
dimensions.

## Main declarations

- `splittingBasis`: dual splitting basis of `S.repr ⊗ T.repr ⟶ U.repr` attached to a trivalent
  fusion basis `b` of `U.repr ⟶ S.repr ⊗ T.repr`.
- `bubble_orthogonality_same`, `bubble_orthogonality`, `bubble_orthogonality_ite`,
  `tensor_completeness`, `exists_trivalentBasis`: bubble orthogonality, completeness of trivalent
  bases, and unconditional existence of trivalent bases.
- `rMatrix`, `fMatrix`, `gMatrix`: braiding ($R$-), fusing ($F$-), and inverse fusing ($G$-)
  matrices.
- `braiding_homDual_eq_sum`, `basis_comp_braiding_eq_sum`, `associator_hom_comp_eq_sum`,
  `associator_inv_comp_eq_sum`, `sum_fMatrix_mul_gMatrix`, `sum_gMatrix_mul_fMatrix`: braiding and
  associator basis expansions and mutual invertibility of $F$ and $G$.
- `defectSweepEnd`, `defectSweepCoeff`, `defectSweepEnd_eq_smul`,
  `defectSweepCoeff_vacuum_mul_dim`, `defectSweepCoeff_vacuum_isModularRealization`: categorical
  defect-sweep endomorphism, amplitude formula, and modular $S$-matrix formula.
- `exists_defectSweep_witness_fgModuleCat`: concrete non-vacuity witness on `FGModuleCat ℂ`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing Module TauCeti

/-! ### Trivalent Dual Bases, Bubble Orthogonality, and Completeness -/

section TrivalentBasis

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
variable {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
  [∀ S T U, Finite (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
  (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr))

/-- The dual splitting basis of `S.repr ⊗ T.repr ⟶ U.repr` paired with a trivalent fusion basis
`b` of `U.repr ⟶ S.repr ⊗ T.repr` under `homPairing`. -/
def splittingBasis (S T U : SimpleClasses C) :
    Module.Basis (ι S T U) k (S.repr ⊗ T.repr ⟶ U.repr) :=
  (b S T U).homDual

/-- Definitional unfolding of `splittingBasis`. -/
lemma splittingBasis_def (S T U : SimpleClasses C) :
    splittingBasis b S T U = (b S T U).homDual := rfl

/-- Evaluation of `splittingBasis` at a multiplicity index. -/
@[simp, grind =]
lemma splittingBasis_apply (S T U : SimpleClasses C) (α : ι S T U) :
    splittingBasis b S T U α = (b S T U).homDual α := rfl

/-- Bubble orthogonality for matching intermediate simple classes. -/
theorem bubble_orthogonality_same (S T U : SimpleClasses C) (α β : ι S T U) :
    b S T U α ≫ (b S T U).homDual β = if α = β then 𝟙 U.repr else 0 :=
  Module.Basis.apply_comp_homDual (b S T U) α β

/-- Bubble orthogonality for distinct intermediate simple classes. -/
theorem bubble_orthogonality {S T U M : SimpleClasses C} (hUM : U ≠ M)
    (α : ι S T U) (β : ι S T M) :
    b S T U α ≫ (b S T M).homDual β = 0 := by
  have hsub : Subsingleton (U.repr ⟶ M.repr) := SimpleClasses.homOrthogonal_repr hUM
  exact Subsingleton.elim _ 0

/-- Combined bubble orthogonality with Kronecker deltas on both simple classes and indices. -/
theorem bubble_orthogonality_ite [DecidableEq (SimpleClasses C)]
    (S T U M : SimpleClasses C) (α : ι S T U) (β : ι S T M) :
    b S T U α ≫ (b S T M).homDual β =
      if h : U = M then
        if (h ▸ α) = β then eqToHom (congrArg SimpleClasses.repr h) else 0
      else 0 := by
  by_cases h : U = M
  · subst h
    simp only [↓reduceDIte]
    exact bubble_orthogonality_same b S T U α β
  · simp only [h, ↓reduceDIte]
    exact bubble_orthogonality b h α β

end TrivalentBasis

section CompletenessAndExistence

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

/-- Completeness of trivalent fusion and splitting bases for `S.repr ⊗ T.repr`. -/
theorem tensor_completeness
    {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
    [∀ S T U, Fintype (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
    (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr))
    [Fintype (SimpleClasses C)] (S T : SimpleClasses C) :
    ∑ U : SimpleClasses C, ∑ γ : ι S T U, (b S T U).homDual γ ≫ b S T U γ =
      𝟙 (S.repr ⊗ T.repr) :=
  TauCeti.sum_sum_homDual_comp_eq_id (S.repr ⊗ T.repr) (b S T)

omit [IsAlgClosed k] [MonoidalCategory C] in
private lemma finiteDimensional_hom_simple_left (S Z : C) [Simple S] :
    FiniteDimensional k (S ⟶ Z) := by
  have hSS : FiniteDimensional k (S ⟶ S) := by
    let eS := SimpleClasses.classOfReprIso S
    exact (Linear.homCongr k eS eS).finiteDimensional
  have hST : ∀ (T : C) [Simple T], FiniteDimensional k (S ⟶ T) := by
    intro T _
    by_cases h : Nonempty (S ≅ T)
    · rcases h with ⟨e⟩
      exact (Linear.homCongr k (Iso.refl S) e).finiteDimensional
    · have hsub : Subsingleton (S ⟶ T) := ⟨fun f g ↦ by
        have hzero : ∀ u : S ⟶ T, u = 0 := fun u ↦ by
          by_contra hu
          have hI : IsIso u := isIso_of_hom_simple hu
          exact h ⟨asIso u⟩
        rw [hzero f, hzero g]⟩
      infer_instance
  obtain ⟨κ, hκ, f, hf, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Z
  let _ := hκ
  let _ := hf
  let _ := hbf
  let _ : ∀ j, FiniteDimensional k (S ⟶ f j) := fun j ↦ hST (f j)
  exact ((Linear.homCongr k (Iso.refl S) e).trans
    (homToBiproductLinearEquiv k f S)).symm.finiteDimensional

omit [IsAlgClosed k] in
/-- Unconditional existence of trivalent fusion bases in any split finite semisimple $k$-linear
monoidal category. -/
theorem exists_trivalentBasis :
    ∃ (ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type)
      (_ : ∀ S T U, Fintype (ι S T U)) (_ : ∀ S T U, DecidableEq (ι S T U)),
      Nonempty (∀ S T U : SimpleClasses C,
        Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr)) := by
  let ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type :=
    fun S T U ↦ Fin (Module.finrank k (U.repr ⟶ S.repr ⊗ T.repr))
  refine ⟨ι, inferInstance, inferInstance, ⟨fun S T U ↦ ?_⟩⟩
  let _ : FiniteDimensional k (U.repr ⟶ S.repr ⊗ T.repr) :=
    finiteDimensional_hom_simple_left U.repr (S.repr ⊗ T.repr)
  exact Module.finBasis k (U.repr ⟶ S.repr ⊗ T.repr)

end CompletenessAndExistence

/-! ### Braiding ($R$-) and Fusing ($F$- and $G$-) Matrices -/

section Matrices

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
variable {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
  [∀ S T U, Finite (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
  (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr))

/-- The braiding matrix ($R$-matrix) entry `R^{(S T)U}_{α β}` for `α : ι T S U` and
`β : ι S T U`. -/
def rMatrix [BraidedCategory C] (S T U : SimpleClasses C) (α : ι T S U) (β : ι S T U) : k :=
  homPairing k U.repr (S.repr ⊗ T.repr) (b S T U β)
    ((β_ S.repr T.repr).hom ≫ (b T S U).homDual α)

/-- Definitional unfolding of `rMatrix`. -/
lemma rMatrix_def [BraidedCategory C] (S T U : SimpleClasses C)
    (α : ι T S U) (β : ι S T U) :
    rMatrix b S T U α β =
      homPairing k U.repr (S.repr ⊗ T.repr) (b S T U β)
        ((β_ S.repr T.repr).hom ≫ (b T S U).homDual α) := rfl

/-- Evaluation of `rMatrix` as a composition pairing. -/
@[simp, grind =]
lemma rMatrix_apply [BraidedCategory C] (S T U : SimpleClasses C)
    (α : ι T S U) (β : ι S T U) :
    rMatrix b S T U α β =
      homPairing k U.repr (S.repr ⊗ T.repr) (b S T U β)
        ((β_ S.repr T.repr).hom ≫ (b T S U).homDual α) := rfl

/-- The fusing matrix ($F$-matrix) entry `F^{(S T U)V}_{α P β, γ Q δ}` for `α : ι S P V`,
`β : ι T U P`, `γ : ι S T Q`, and `δ : ι Q U V`. -/
def fMatrix (S T U V : SimpleClasses C) {P Q : SimpleClasses C}
    (α : ι S P V) (β : ι T U P) (γ : ι S T Q) (δ : ι Q U V) : k :=
  homPairing k V.repr (S.repr ⊗ (T.repr ⊗ U.repr))
    (b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫ (α_ S.repr T.repr U.repr).hom)
    ((S.repr ◁ (b T U P).homDual β) ≫ (b S P V).homDual α)

/-- Definitional unfolding of `fMatrix`. -/
lemma fMatrix_def (S T U V : SimpleClasses C) {P Q : SimpleClasses C}
    (α : ι S P V) (β : ι T U P) (γ : ι S T Q) (δ : ι Q U V) :
    fMatrix b S T U V α β γ δ =
      homPairing k V.repr (S.repr ⊗ (T.repr ⊗ U.repr))
        (b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫ (α_ S.repr T.repr U.repr).hom)
        ((S.repr ◁ (b T U P).homDual β) ≫ (b S P V).homDual α) := rfl

/-- Evaluation of `fMatrix` as a composition pairing. -/
@[simp, grind =]
lemma fMatrix_apply (S T U V : SimpleClasses C) {P Q : SimpleClasses C}
    (α : ι S P V) (β : ι T U P) (γ : ι S T Q) (δ : ι Q U V) :
    fMatrix b S T U V α β γ δ =
      homPairing k V.repr (S.repr ⊗ (T.repr ⊗ U.repr))
        (b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫ (α_ S.repr T.repr U.repr).hom)
        ((S.repr ◁ (b T U P).homDual β) ≫ (b S P V).homDual α) := rfl

/-- The inverse fusing matrix ($G$-matrix) entry `G^{(S T U)V}_{γ P δ, α Q β}` for `γ : ι P U V`,
`δ : ι S T P`, `α : ι T U Q`, and `β : ι S Q V`. -/
def gMatrix (S T U V : SimpleClasses C) {P Q : SimpleClasses C}
    (γ : ι P U V) (δ : ι S T P) (α : ι T U Q) (β : ι S Q V) : k :=
  homPairing k V.repr ((S.repr ⊗ T.repr) ⊗ U.repr)
    (b S Q V β ≫ (S.repr ◁ b T U Q α) ≫ (α_ S.repr T.repr U.repr).inv)
    (((b S T P).homDual δ ▷ U.repr) ≫ (b P U V).homDual γ)

/-- Definitional unfolding of `gMatrix`. -/
lemma gMatrix_def (S T U V : SimpleClasses C) {P Q : SimpleClasses C}
    (γ : ι P U V) (δ : ι S T P) (α : ι T U Q) (β : ι S Q V) :
    gMatrix b S T U V γ δ α β =
      homPairing k V.repr ((S.repr ⊗ T.repr) ⊗ U.repr)
        (b S Q V β ≫ (S.repr ◁ b T U Q α) ≫ (α_ S.repr T.repr U.repr).inv)
        (((b S T P).homDual δ ▷ U.repr) ≫ (b P U V).homDual γ) := rfl

/-- Evaluation of `gMatrix` as a composition pairing. -/
@[simp, grind =]
lemma gMatrix_apply (S T U V : SimpleClasses C) {P Q : SimpleClasses C}
    (γ : ι P U V) (δ : ι S T P) (α : ι T U Q) (β : ι S Q V) :
    gMatrix b S T U V γ δ α β =
      homPairing k V.repr ((S.repr ⊗ T.repr) ⊗ U.repr)
        (b S Q V β ≫ (S.repr ◁ b T U Q α) ≫ (α_ S.repr T.repr U.repr).inv)
        (((b S T P).homDual δ ▷ U.repr) ≫ (b P U V).homDual γ) := rfl

end Matrices

/-! ### Braiding and Associator Expansions and $F$-$G$ Invertibility -/

section Expansions

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
variable {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
  [∀ S T U, Fintype (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
  (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr))

omit [IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
private lemma eq_of_smul_id_eq {V : SimpleClasses C} {c₁ c₂ : k}
    (h : c₁ • 𝟙 V.repr = c₂ • 𝟙 V.repr) : c₁ = c₂ := by
  have h1 : homPairing k V.repr V.repr (𝟙 V.repr) (c₁ • 𝟙 V.repr) = c₁ :=
    (homPairing_eq_iff (k := k) (𝟙 V.repr) (c₁ • 𝟙 V.repr) c₁).2 (Category.id_comp _)
  have h2 : homPairing k V.repr V.repr (𝟙 V.repr) (c₂ • 𝟙 V.repr) = c₂ :=
    (homPairing_eq_iff (k := k) (𝟙 V.repr) (c₂ • 𝟙 V.repr) c₂).2 (Category.id_comp _)
  rw [← h1, h, h2]

omit [IsAlgClosed k] in
private lemma sum_triple_eq_single {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    {ι₂ : ι₁ → Type*} {ι₃ : ι₁ → Type*}
    [∀ i, Fintype (ι₂ i)] [∀ i, DecidableEq (ι₂ i)]
    [∀ i, Fintype (ι₃ i)] [∀ i, DecidableEq (ι₃ i)]
    {M : Type*} [AddCommMonoid M] [Module k M]
    {f : ∀ i, ι₂ i → ι₃ i → k} {m : M}
    (i₀ : ι₁) (j₀ : ι₂ i₀) (l₀ : ι₃ i₀) :
    (∑ i : ι₁, ∑ j : ι₂ i, ∑ l : ι₃ i,
      f i j l • (if h : i = i₀ then
        if (h ▸ j) = j₀ ∧ (h ▸ l) = l₀ then m else 0
      else 0)) =
      f i₀ j₀ l₀ • m := by
  rw [Finset.sum_eq_single i₀]
  · simp only [↓reduceDIte]
    rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single l₀]
      · simp
      · intro l _ hl
        simp [hl]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [hj]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hi]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Expansion of a braided splitting basis morphism in the unbraided splitting basis via `rMatrix`.
-/
theorem braiding_homDual_eq_sum [BraidedCategory C] (S T U : SimpleClasses C) (α : ι T S U) :
    (β_ S.repr T.repr).hom ≫ (b T S U).homDual α =
      ∑ β : ι S T U, rMatrix b S T U α β • (b S T U).homDual β := by
  conv_lhs =>
    rw [← (b S T U).homDual.sum_repr ((β_ S.repr T.repr).hom ≫ (b T S U).homDual α)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Module.Basis.homDual_repr, rMatrix_apply]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Expansion of a fusion basis morphism composed with the braiding via `rMatrix`. -/
theorem basis_comp_braiding_eq_sum [BraidedCategory C] (S T U : SimpleClasses C) (ρ : ι T S U) :
    b T S U ρ ≫ (β_ T.repr S.repr).hom =
      ∑ μ : ι S T U, rMatrix b T S U μ ρ • b S T U μ := by
  conv_lhs => rw [← (b S T U).sum_repr (b T S U ρ ≫ (β_ T.repr S.repr).hom)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Module.Basis.homPairing_homDual, homPairing_comp, rMatrix_apply]

end Expansions

section AssociatorExpansions

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
variable {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
  [∀ S T U, Fintype (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
  (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr))

/-- Expansion of the forward associator composed with left-associated fusion basis morphisms via
`fMatrix`. -/
theorem associator_hom_comp_eq_sum [Fintype (SimpleClasses C)]
    (S T U V Q : SimpleClasses C) (γ : ι S T Q) (δ : ι Q U V) :
    b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫ (α_ S.repr T.repr U.repr).hom =
      ∑ P : SimpleClasses C, ∑ α : ι S P V, ∑ β : ι T U P,
        fMatrix b S T U V α β γ δ • (b S P V α ≫ (S.repr ◁ b T U P β)) := by
  let lhs : V.repr ⟶ S.repr ⊗ (T.repr ⊗ U.repr) :=
    b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫ (α_ S.repr T.repr U.repr).hom
  calc lhs
      = lhs ≫ S.repr ◁ 𝟙 (T.repr ⊗ U.repr) := by
          rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = lhs ≫ S.repr ◁ (∑ P : SimpleClasses C, ∑ β : ι T U P,
          (b T U P).homDual β ≫ b T U P β) := by
          rw [tensor_completeness b T U]
    _ = ∑ P : SimpleClasses C, ∑ β : ι T U P,
          (lhs ≫ S.repr ◁ (b T U P).homDual β) ≫ (S.repr ◁ b T U P β) := by
          simp_rw [whiskerLeft_sum, Preadditive.comp_sum,
            MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ∑ P : SimpleClasses C, ∑ β : ι T U P, ∑ α : ι S P V,
          fMatrix b S T U V α β γ δ • (b S P V α ≫ (S.repr ◁ b T U P β)) := by
          refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          conv_lhs =>
            arg 1
            rw [← (b S P V).sum_repr (lhs ≫ S.repr ◁ (b T U P).homDual β)]
          simp only [Preadditive.sum_comp, Linear.smul_comp,
            ← Module.Basis.homPairing_homDual, homPairing_comp, lhs, fMatrix_apply]
    _ = ∑ P : SimpleClasses C, ∑ α : ι S P V, ∑ β : ι T U P,
          fMatrix b S T U V α β γ δ • (b S P V α ≫ (S.repr ◁ b T U P β)) := by
          refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_comm

/-- Expansion of the inverse associator composed with right-associated fusion basis morphisms via
`gMatrix`. -/
theorem associator_inv_comp_eq_sum [Fintype (SimpleClasses C)]
    (S T U V Q : SimpleClasses C) (α : ι T U Q) (β : ι S Q V) :
    b S Q V β ≫ (S.repr ◁ b T U Q α) ≫ (α_ S.repr T.repr U.repr).inv =
      ∑ P : SimpleClasses C, ∑ γ : ι P U V, ∑ δ : ι S T P,
        gMatrix b S T U V γ δ α β • (b P U V γ ≫ (b S T P δ ▷ U.repr)) := by
  let lhs : V.repr ⟶ (S.repr ⊗ T.repr) ⊗ U.repr :=
    b S Q V β ≫ (S.repr ◁ b T U Q α) ≫ (α_ S.repr T.repr U.repr).inv
  calc lhs
      = lhs ≫ 𝟙 (S.repr ⊗ T.repr) ▷ U.repr := by
          rw [MonoidalCategory.id_whiskerRight, Category.comp_id]
    _ = lhs ≫ (∑ P : SimpleClasses C, ∑ δ : ι S T P,
          (b S T P).homDual δ ≫ b S T P δ) ▷ U.repr := by
          rw [tensor_completeness b S T]
    _ = ∑ P : SimpleClasses C, ∑ δ : ι S T P,
          (lhs ≫ ((b S T P).homDual δ ▷ U.repr)) ≫ (b S T P δ ▷ U.repr) := by
          simp_rw [sum_whiskerRight, Preadditive.comp_sum,
            MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = ∑ P : SimpleClasses C, ∑ δ : ι S T P, ∑ γ : ι P U V,
          gMatrix b S T U V γ δ α β • (b P U V γ ≫ (b S T P δ ▷ U.repr)) := by
          refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
          conv_lhs =>
            arg 1
            rw [← (b P U V).sum_repr (lhs ≫ ((b S T P).homDual δ ▷ U.repr))]
          simp only [Preadditive.sum_comp, Linear.smul_comp,
            ← Module.Basis.homPairing_homDual, homPairing_comp, lhs, gMatrix_apply]
    _ = ∑ P : SimpleClasses C, ∑ γ : ι P U V, ∑ δ : ι S T P,
          gMatrix b S T U V γ δ α β • (b P U V γ ≫ (b S T P δ ▷ U.repr)) := by
          refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_comm

end AssociatorExpansions

section BubbleComp

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
variable {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
  [∀ S T U, Finite (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
  (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr))

private lemma assocLeft_bubble_comp [DecidableEq (SimpleClasses C)]
    (S T U V Q Q' : SimpleClasses C)
    (γ : ι S T Q) (δ : ι Q U V) (γ' : ι Q' U V) (δ' : ι S T Q') :
    b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫
        ((b S T Q').homDual δ' ▷ U.repr) ≫ (b Q' U V).homDual γ' =
      if h : Q = Q' then
        if (h ▸ δ) = γ' ∧ (h ▸ γ) = δ' then 𝟙 V.repr else 0
      else 0 := by
  by_cases h : Q = Q'
  · subst h
    simp only [↓reduceDIte]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, bubble_orthogonality_same]
    by_cases hγ : γ = δ'
    · subst hγ
      simp only [↓reduceIte, MonoidalCategory.id_whiskerRight, Category.id_comp, and_true]
      exact bubble_orthogonality_same b Q U V δ γ'
    · simp only [hγ, ↓reduceIte, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero,
        and_false]
  · simp only [h, ↓reduceDIte]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, bubble_orthogonality b h,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

private lemma assocRight_bubble_comp [DecidableEq (SimpleClasses C)]
    (S T U V Q Q' : SimpleClasses C)
    (α : ι T U Q) (β : ι S Q V) (α' : ι S Q' V) (β' : ι T U Q') :
    b S Q V β ≫ (S.repr ◁ b T U Q α) ≫
        (S.repr ◁ (b T U Q').homDual β') ≫ (b S Q' V).homDual α' =
      if h : Q = Q' then
        if (h ▸ β) = α' ∧ (h ▸ α) = β' then 𝟙 V.repr else 0
      else 0 := by
  by_cases h : Q = Q'
  · subst h
    simp only [↓reduceDIte]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, bubble_orthogonality_same]
    by_cases hα : α = β'
    · subst hα
      simp only [↓reduceIte, MonoidalCategory.whiskerLeft_id, Category.id_comp, and_true]
      exact bubble_orthogonality_same b S Q V β α'
    · simp only [hα, ↓reduceIte, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero,
        and_false]
  · simp only [h, ↓reduceDIte]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, bubble_orthogonality b h,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

end BubbleComp

section FGInvertibility

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
variable {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
  [∀ S T U, Fintype (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
  (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr))

/-- Mutual invertibility of $F$ and $G$: `F * G = 1` (combined form with class equality check). -/
theorem sum_fMatrix_mul_gMatrix_ite [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
    (S T U V Q Q' : SimpleClasses C)
    (γ : ι S T Q) (δ : ι Q U V) (γ' : ι Q' U V) (δ' : ι S T Q') :
    ∑ P : SimpleClasses C, ∑ α : ι S P V, ∑ β : ι T U P,
      fMatrix b S T U V α β γ δ * gMatrix b S T U V γ' δ' β α =
      if h : Q = Q' then
        if (h ▸ γ) = δ' ∧ (h ▸ δ) = γ' then 1 else 0
      else 0 := by
  let g₀ : (S.repr ⊗ T.repr) ⊗ U.repr ⟶ V.repr :=
    ((b S T Q').homDual δ' ▷ U.repr) ≫ (b Q' U V).homDual γ'
  have h1 : b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫ g₀ =
      (if h : Q = Q' then if (h ▸ γ) = δ' ∧ (h ▸ δ) = γ' then (1 : k) else 0 else 0) •
        𝟙 V.repr := by
    rw [assocLeft_bubble_comp b]
    split_ifs <;> simp_all [and_comm]
  have hstep (P : SimpleClasses C) (α : ι S P V) (β : ι T U P) :
      b S P V α ≫ (S.repr ◁ b T U P β) ≫ (α_ S.repr T.repr U.repr).inv ≫ g₀ =
        gMatrix b S T U V γ' δ' β α • 𝟙 V.repr := by
    rw [← Category.assoc _ _ g₀, ← Category.assoc (b S P V α), associator_inv_comp_eq_sum]
    dsimp only [g₀]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, assocLeft_bubble_comp b]
    rw [sum_triple_eq_single]
  have h2 : b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫ g₀ =
      (∑ P : SimpleClasses C, ∑ α : ι S P V, ∑ β : ι T U P,
        fMatrix b S T U V α β γ δ * gMatrix b S T U V γ' δ' β α) • 𝟙 V.repr := by
    calc b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫ g₀
        = (b Q U V δ ≫ (b S T Q γ ▷ U.repr) ≫ (α_ S.repr T.repr U.repr).hom) ≫
            ((α_ S.repr T.repr U.repr).inv ≫ g₀) := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = ∑ P : SimpleClasses C, ∑ α : ι S P V, ∑ β : ι T U P,
            fMatrix b S T U V α β γ δ •
              (b S P V α ≫ (S.repr ◁ b T U P β) ≫ (α_ S.repr T.repr U.repr).inv ≫ g₀) := by
            rw [associator_hom_comp_eq_sum]
            simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
      _ = (∑ P : SimpleClasses C, ∑ α : ι S P V, ∑ β : ι T U P,
            fMatrix b S T U V α β γ δ * gMatrix b S T U V γ' δ' β α) • 𝟙 V.repr := by
            simp_rw [hstep, smul_smul, ← Finset.sum_smul]
  exact eq_of_smul_id_eq (h2.symm.trans h1)

/-- Mutual invertibility of $F$ and $G$: `F * G = 1` for matching intermediate simple class
`Q`. -/
theorem sum_fMatrix_mul_gMatrix [Fintype (SimpleClasses C)]
    (S T U V Q : SimpleClasses C)
    (γ : ι S T Q) (δ : ι Q U V) (γ' : ι Q U V) (δ' : ι S T Q) :
    ∑ P : SimpleClasses C, ∑ α : ι S P V, ∑ β : ι T U P,
      fMatrix b S T U V α β γ δ * gMatrix b S T U V γ' δ' β α =
      if γ = δ' ∧ δ = γ' then 1 else 0 := by
  let _ := Classical.decEq (SimpleClasses C)
  simpa using sum_fMatrix_mul_gMatrix_ite b S T U V Q Q γ δ γ' δ'

/-- Mutual invertibility of $F$ and $G$: `F * G = 0` for distinct intermediate simple classes
`Q ≠ Q'`. -/
theorem sum_fMatrix_mul_gMatrix_of_ne [Fintype (SimpleClasses C)]
    {S T U V Q Q' : SimpleClasses C} (hQ : Q ≠ Q')
    (γ : ι S T Q) (δ : ι Q U V) (γ' : ι Q' U V) (δ' : ι S T Q') :
    ∑ P : SimpleClasses C, ∑ α : ι S P V, ∑ β : ι T U P,
      fMatrix b S T U V α β γ δ * gMatrix b S T U V γ' δ' β α = 0 := by
  let _ := Classical.decEq (SimpleClasses C)
  simpa [hQ] using sum_fMatrix_mul_gMatrix_ite b S T U V Q Q' γ δ γ' δ'

/-- Mutual invertibility of $F$ and $G$: `G * F = 1` (combined form with class equality check). -/
theorem sum_gMatrix_mul_fMatrix_ite [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
    (S T U V Q Q' : SimpleClasses C)
    (α : ι T U Q) (β : ι S Q V) (α' : ι S Q' V) (β' : ι T U Q') :
    ∑ P : SimpleClasses C, ∑ γ : ι P U V, ∑ δ : ι S T P,
      fMatrix b S T U V α' β' δ γ * gMatrix b S T U V γ δ α β =
      if h : Q = Q' then
        if (h ▸ α) = β' ∧ (h ▸ β) = α' then 1 else 0
      else 0 := by
  let g₀ : S.repr ⊗ (T.repr ⊗ U.repr) ⟶ V.repr :=
    (S.repr ◁ (b T U Q').homDual β') ≫ (b S Q' V).homDual α'
  have h1 : b S Q V β ≫ (S.repr ◁ b T U Q α) ≫ g₀ =
      (if h : Q = Q' then if (h ▸ α) = β' ∧ (h ▸ β) = α' then (1 : k) else 0 else 0) •
        𝟙 V.repr := by
    rw [assocRight_bubble_comp b]
    split_ifs <;> simp_all [and_comm]
  have hstep (P : SimpleClasses C) (γ : ι P U V) (δ : ι S T P) :
      b P U V γ ≫ (b S T P δ ▷ U.repr) ≫ (α_ S.repr T.repr U.repr).hom ≫ g₀ =
        fMatrix b S T U V α' β' δ γ • 𝟙 V.repr := by
    rw [← Category.assoc _ _ g₀, ← Category.assoc (b P U V γ), associator_hom_comp_eq_sum]
    dsimp only [g₀]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, assocRight_bubble_comp b]
    rw [sum_triple_eq_single]
  have h2 : b S Q V β ≫ (S.repr ◁ b T U Q α) ≫ g₀ =
      (∑ P : SimpleClasses C, ∑ γ : ι P U V, ∑ δ : ι S T P,
        fMatrix b S T U V α' β' δ γ * gMatrix b S T U V γ δ α β) • 𝟙 V.repr := by
    calc b S Q V β ≫ (S.repr ◁ b T U Q α) ≫ g₀
        = (b S Q V β ≫ (S.repr ◁ b T U Q α) ≫ (α_ S.repr T.repr U.repr).inv) ≫
            ((α_ S.repr T.repr U.repr).hom ≫ g₀) := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = ∑ P : SimpleClasses C, ∑ γ : ι P U V, ∑ δ : ι S T P,
            gMatrix b S T U V γ δ α β •
              (b P U V γ ≫ (b S T P δ ▷ U.repr) ≫ (α_ S.repr T.repr U.repr).hom ≫ g₀) := by
            rw [associator_inv_comp_eq_sum]
            simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
      _ = (∑ P : SimpleClasses C, ∑ γ : ι P U V, ∑ δ : ι S T P,
            fMatrix b S T U V α' β' δ γ * gMatrix b S T U V γ δ α β) • 𝟙 V.repr := by
            simp_rw [hstep, smul_smul, mul_comm (gMatrix b S T U V _ _ _ _), ← Finset.sum_smul]
  exact eq_of_smul_id_eq (h2.symm.trans h1)

/-- Mutual invertibility of $F$ and $G$: `G * F = 1` for matching intermediate simple class
`Q`. -/
theorem sum_gMatrix_mul_fMatrix [Fintype (SimpleClasses C)]
    (S T U V Q : SimpleClasses C)
    (α : ι T U Q) (β : ι S Q V) (α' : ι S Q V) (β' : ι T U Q) :
    ∑ P : SimpleClasses C, ∑ γ : ι P U V, ∑ δ : ι S T P,
      fMatrix b S T U V α' β' δ γ * gMatrix b S T U V γ δ α β =
      if α = β' ∧ β = α' then 1 else 0 := by
  let _ := Classical.decEq (SimpleClasses C)
  simpa using sum_gMatrix_mul_fMatrix_ite b S T U V Q Q α β α' β'

/-- Mutual invertibility of $F$ and $G$: `G * F = 0` for distinct intermediate simple classes
`Q ≠ Q'`. -/
theorem sum_gMatrix_mul_fMatrix_of_ne [Fintype (SimpleClasses C)]
    {S T U V Q Q' : SimpleClasses C} (hQ : Q ≠ Q')
    (α : ι T U Q) (β : ι S Q V) (α' : ι S Q' V) (β' : ι T U Q') :
    ∑ P : SimpleClasses C, ∑ γ : ι P U V, ∑ δ : ι S T P,
      fMatrix b S T U V α' β' δ γ * gMatrix b S T U V γ δ α β = 0 := by
  let _ := Classical.decEq (SimpleClasses C)
  simpa [hQ] using sum_gMatrix_mul_fMatrix_ite b S T U V Q Q' α β α' β'

end FGInvertibility

/-! ### Defect-Sweep Endomorphism and Categorical $S$-Matrix Formula -/

section DefectSweep

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
variable {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
  [∀ S T U, Finite (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
  (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr))

/-- The categorical defect-sweep endomorphism `Φ^{α E β}_{I D} : D.repr ⟶ D.repr` associated to a
vacuum simple class `U₀` (`e₀ : U₀.repr ≅ 𝟙_ C`), vacuum splitting index `i₀ : ι I I' U₀`, and
defect-creation indices `α : ι D E D`, `β : ι I I' E`. -/
def defectSweepEnd {I I' D E U₀ : SimpleClasses C} (e₀ : U₀.repr ≅ 𝟙_ C)
    (i₀ : ι I I' U₀) (α : ι D E D) (β : ι I I' E) : D.repr ⟶ D.repr :=
  b D E D α ≫ (D.repr ◁ b I I' E β) ≫ (α_ D.repr I.repr I'.repr).inv ≫
    (((β_ D.repr I.repr).hom ≫ (β_ I.repr D.repr).hom) ▷ I'.repr) ≫
    (α_ D.repr I.repr I'.repr).hom ≫ (D.repr ◁ ((b I I' U₀).homDual i₀ ≫ e₀.hom)) ≫
    (ρ_ D.repr).hom

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Definitional unfolding of `defectSweepEnd`. -/
lemma defectSweepEnd_def {I I' D E U₀ : SimpleClasses C} (e₀ : U₀.repr ≅ 𝟙_ C)
    (i₀ : ι I I' U₀) (α : ι D E D) (β : ι I I' E) :
    defectSweepEnd b e₀ i₀ α β =
      b D E D α ≫ (D.repr ◁ b I I' E β) ≫ (α_ D.repr I.repr I'.repr).inv ≫
        (((β_ D.repr I.repr).hom ≫ (β_ I.repr D.repr).hom) ▷ I'.repr) ≫
        (α_ D.repr I.repr I'.repr).hom ≫ (D.repr ◁ ((b I I' U₀).homDual i₀ ≫ e₀.hom)) ≫
        (ρ_ D.repr).hom := rfl

omit [IsFiniteSemisimpleCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [∀ S T U, Finite (ι S T U)] [∀ S T U, DecidableEq (ι S T U)] in
private lemma eq_vacuum_index_of_normalized {D U₀ : SimpleClasses C} (e₀ : U₀.repr ≅ 𝟙_ C)
    (u₀ : ι D U₀ D) (hu₀ : b D U₀ D u₀ = (ρ_ D.repr).inv ≫ D.repr ◁ e₀.inv)
    (α' : ι D U₀ D) : α' = u₀ := by
  classical
  let φ : D.repr ⊗ U₀.repr ≅ D.repr := whiskerLeftIso D.repr e₀ ≪≫ ρ_ D.repr
  have hφ : b D U₀ D u₀ = φ.inv := by
    simpa [φ, Category.assoc] using hu₀
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (b D U₀ D α' ≫ φ.hom)
  have hb_eq : b D U₀ D α' = c • b D U₀ D u₀ := by
    rw [← cancel_mono φ.hom, Linear.smul_comp, hφ, φ.inv_hom_id, hc]
  have hrepr := DFunLike.congr_fun (congrArg (b D U₀ D).repr hb_eq) α'
  rw [(b D U₀ D).repr_self, map_smul, (b D U₀ D).repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl, smul_eq_mul] at hrepr
  by_contra hne
  rw [ite_eq_right (Ne.symm hne), mul_zero] at hrepr
  exact one_ne_zero hrepr

end DefectSweep

section DefectSweepAmplitude

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
variable {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
  [∀ S T U, Fintype (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
  (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) k (U.repr ⟶ S.repr ⊗ T.repr))

/-- The scalar defect-sweep amplitude `Q^{α E β}_{I D} : k` expressed in terms of the $R$-, $G$-,
and $F$-matrices. -/
def defectSweepCoeff [Fintype (SimpleClasses C)] {I I' D E U₀ : SimpleClasses C}
    (i₀ : ι I I' U₀) (u₀ : ι D U₀ D) (α : ι D E D) (β : ι I I' E) : k :=
  ∑ J : SimpleClasses C, ∑ ρ : ι I D J, ∑ μ : ι D I J, ∑ ν : ι D I J, ∑ γ : ι J I' D,
    rMatrix b I D J μ ρ * rMatrix b D I J ρ ν *
      gMatrix b D I I' D γ ν β α * fMatrix b D I I' D u₀ i₀ μ γ

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Definitional unfolding of `defectSweepCoeff`. -/
lemma defectSweepCoeff_def [Fintype (SimpleClasses C)] {I I' D E U₀ : SimpleClasses C}
    (i₀ : ι I I' U₀) (u₀ : ι D U₀ D) (α : ι D E D) (β : ι I I' E) :
    defectSweepCoeff b i₀ u₀ α β =
      ∑ J : SimpleClasses C, ∑ ρ : ι I D J, ∑ μ : ι D I J, ∑ ν : ι D I J, ∑ γ : ι J I' D,
        rMatrix b I D J μ ρ * rMatrix b D I J ρ ν *
          gMatrix b D I I' D γ ν β α * fMatrix b D I I' D u₀ i₀ μ γ := rfl

/-- **Defect-sweeping amplitude identity**: when `u₀ : ι D U₀ D` is normalized against `e₀`, the
defect-sweep endomorphism equals `defectSweepCoeff b i₀ u₀ α β • 𝟙 D.repr`. -/
theorem defectSweepEnd_eq_smul [Fintype (SimpleClasses C)]
    {I I' D E U₀ : SimpleClasses C} (e₀ : U₀.repr ≅ 𝟙_ C)
    (i₀ : ι I I' U₀) (u₀ : ι D U₀ D) (α : ι D E D) (β : ι I I' E)
    (hu₀ : b D U₀ D u₀ = (ρ_ D.repr).inv ≫ D.repr ◁ e₀.inv) :
    defectSweepEnd b e₀ i₀ α β = defectSweepCoeff b i₀ u₀ α β • 𝟙 D.repr := by
  let _ := Classical.decEq (SimpleClasses C)
  let tail : D.repr ⊗ (I.repr ⊗ I'.repr) ⟶ D.repr :=
    (D.repr ◁ ((b I I' U₀).homDual i₀ ≫ e₀.hom)) ≫ (ρ_ D.repr).hom
  have htail_bubble (P : SimpleClasses C) (α' : ι D P D) (β' : ι I I' P) :
      (b D P D α' ≫ (D.repr ◁ b I I' P β')) ≫ tail =
        if h : P = U₀ then
          if (h ▸ α') = u₀ ∧ (h ▸ β') = i₀ then 𝟙 D.repr else 0
        else 0 := by
    by_cases hP : P = U₀
    · subst hP
      simp only [↓reduceDIte, tail]
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← Category.assoc (b I I' P β'), bubble_orthogonality_same]
      by_cases hβ : β' = i₀
      · subst hβ
        simp only [↓reduceIte, Category.id_comp]
        have hα : α' = u₀ := eq_vacuum_index_of_normalized b e₀ u₀ hu₀ α'
        subst hα
        simp only [hu₀, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          e₀.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id,
          and_self, ↓reduceIte]
      · simp only [hβ, ↓reduceIte, zero_comp, MonoidalPreadditive.whiskerLeft_zero, zero_comp,
          comp_zero, and_false]
    · simp only [hP, ↓reduceDIte, tail]
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← Category.assoc (b I I' P β'), bubble_orthogonality b hP, zero_comp,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  have hstep3 (J : SimpleClasses C) (μ : ι D I J) (γ : ι J I' D) :
      b J I' D γ ≫ (b D I J μ ▷ I'.repr) ≫ (α_ D.repr I.repr I'.repr).hom ≫ tail =
        fMatrix b D I I' D u₀ i₀ μ γ • 𝟙 D.repr := by
    rw [← Category.assoc _ _ tail, ← Category.assoc (b J I' D γ), associator_hom_comp_eq_sum]
    simp only [Preadditive.sum_comp, Linear.smul_comp, htail_bubble]
    rw [sum_triple_eq_single]
  have hstep2 (J : SimpleClasses C) (ν : ι D I J) (γ : ι J I' D) :
      b J I' D γ ≫ (b D I J ν ▷ I'.repr) ≫
          (((β_ D.repr I.repr).hom ≫ (β_ I.repr D.repr).hom) ▷ I'.repr) ≫
          (α_ D.repr I.repr I'.repr).hom ≫ tail =
        ∑ ρ : ι I D J, ∑ μ : ι D I J,
          (rMatrix b I D J μ ρ * rMatrix b D I J ρ ν * fMatrix b D I I' D u₀ i₀ μ γ) •
            𝟙 D.repr := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, ← Category.assoc (b D I J ν),
      basis_comp_braiding_eq_sum]
    simp only [Preadditive.sum_comp, Linear.smul_comp, basis_comp_braiding_eq_sum,
      sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
      Linear.comp_smul, hstep3, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    ring
  calc defectSweepEnd b e₀ i₀ α β
      = (b D E D α ≫ (D.repr ◁ b I I' E β) ≫ (α_ D.repr I.repr I'.repr).inv) ≫
          (((β_ D.repr I.repr).hom ≫ (β_ I.repr D.repr).hom) ▷ I'.repr) ≫
          (α_ D.repr I.repr I'.repr).hom ≫ tail := by
          simp only [defectSweepEnd_def, tail, Category.assoc]
    _ = ∑ J : SimpleClasses C, ∑ γ : ι J I' D, ∑ ν : ι D I J,
          gMatrix b D I I' D γ ν β α •
            (b J I' D γ ≫ (b D I J ν ▷ I'.repr) ≫
              (((β_ D.repr I.repr).hom ≫ (β_ I.repr D.repr).hom) ▷ I'.repr) ≫
              (α_ D.repr I.repr I'.repr).hom ≫ tail) := by
          rw [associator_inv_comp_eq_sum]
          simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
    _ = ∑ J : SimpleClasses C, ∑ γ : ι J I' D, ∑ ν : ι D I J, ∑ ρ : ι I D J, ∑ μ : ι D I J,
          (rMatrix b I D J μ ρ * rMatrix b D I J ρ ν *
            gMatrix b D I I' D γ ν β α * fMatrix b D I I' D u₀ i₀ μ γ) • 𝟙 D.repr := by
          refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun γ _ ↦
            Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [hstep2, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [smul_smul]
          congr 1
          ring
    _ = defectSweepCoeff b i₀ u₀ α β • 𝟙 D.repr := by
          rw [defectSweepCoeff_def]
          simp_rw [← Finset.sum_smul]
          congr 1
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          conv_lhs =>
            rw [Finset.sum_comm]
            arg 2; ext ν; rw [Finset.sum_comm]
            arg 2; ext ρ; rw [Finset.sum_comm]
          conv_lhs =>
            rw [Finset.sum_comm]
            arg 2; ext ρ; rw [Finset.sum_comm]

end DefectSweepAmplitude

section VacuumTrace

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  [RigidCategory C] [PivotalCategory C] [SphericalCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]
  [∀ S : SimpleClasses C, FiniteDimensional ℂ (S.repr ⟶ S.repr)]

/-- **Vacuum defect-sweeping trace formula**: in a spherical ribbon/pivotal category over `ℂ`,
multiplying the vacuum defect-sweep amplitude `Q^{u₀ U₀ i₀}_{I D}` by the quantum dimension of `D`
equals the categorical Hopf link `s_{I, D}` divided by the quantum dimension of `I`. -/
theorem defectSweepCoeff_vacuum_mul_dim
    {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
    [∀ S T U, Fintype (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
    (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) ℂ (U.repr ⟶ S.repr ⊗ T.repr))
    [Fintype (SimpleClasses C)] {I D U₀ : SimpleClasses C} (e₀ : U₀.repr ≅ 𝟙_ C)
    (i₀ : ι I I.dual U₀) (u₀ : ι D U₀ D)
    (hu₀ : b D U₀ D u₀ = (ρ_ D.repr).inv ≫ D.repr ◁ e₀.inv) :
    defectSweepCoeff b i₀ u₀ u₀ i₀ *
        endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim D.repr)) =
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink I.repr D.repr)) /
        endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim I.repr)) := by
  let X : C := I.repr
  let dIso : I.dual.repr ≅ Xᘁ := SimpleClasses.dualReprIso I
  let _ : FiniteDimensional ℂ (Xᘁ ⟶ Xᘁ) := (Linear.homCongr ℂ dIso dIso).finiteDimensional
  let coev₀ : 𝟙_ C ⟶ X ⊗ I.dual.repr := e₀.inv ≫ b I I.dual U₀ i₀
  let eval₀ : X ⊗ I.dual.repr ⟶ 𝟙_ C := (b I I.dual U₀).homDual i₀ ≫ e₀.hom
  let coev₁ : 𝟙_ C ⟶ X ⊗ Xᘁ := coev₀ ≫ X ◁ dIso.hom
  let eval₁ : X ⊗ Xᘁ ⟶ 𝟙_ C := X ◁ dIso.inv ≫ eval₀
  have hce : coev₁ ≫ eval₁ = 𝟙 (𝟙_ C) := by
    dsimp only [coev₁, eval₁, coev₀, eval₀]
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, dIso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc,
      ← Category.assoc (b I I.dual U₀ i₀), bubble_orthogonality_same, ite_eq_left rfl,
      Category.id_comp, e₀.inv_hom_id]
  let eUnit : (Xᘁ ⟶ Xᘁ) ≃ₗ[ℂ] (𝟙_ C ⟶ X ⊗ Xᘁ) :=
    (Linear.homCongr ℂ (ρ_ Xᘁ).symm (Iso.refl Xᘁ)).trans
      (tensorLeftHomLinearEquiv ℂ (𝟙_ C) X Xᘁ Xᘁ)
  have heUnit_id : eUnit (𝟙 Xᘁ) = η_ X Xᘁ := by
    simp only [eUnit, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_hom,
      Iso.symm_inv, Category.comp_id, tensorLeftHomLinearEquiv_apply,
      tensorLeftHomEquiv, Equiv.coe_fn_mk]
    monoidal
  obtain ⟨cCoev, hcCoev⟩ : ∃ cCoev : ℂ, coev₁ = cCoev • η_ X Xᘁ := by
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (eUnit.symm coev₁)
    refine ⟨c, ?_⟩
    calc coev₁ = eUnit (eUnit.symm coev₁) := (eUnit.apply_symm_apply coev₁).symm
      _ = eUnit (c • 𝟙 Xᘁ) := by rw [hc]
      _ = c • eUnit (𝟙 Xᘁ) := eUnit.map_smul c (𝟙 Xᘁ)
      _ = c • η_ X Xᘁ := by rw [heUnit_id]
  obtain ⟨cEval, hcEval⟩ : ∃ cEval : ℂ, eval₁ = cEval • pivEval X :=
    let _ : ExactPairing Xᘁ X := pivotalExactPairing X
    hom_tensorUnit_eq_smul_evaluation_of_simple_left ℂ (X := Xᘁ) (Y := X) eval₁
  have hprod_id : (cCoev * cEval) • TauCeti.quantumDim X = 𝟙 (𝟙_ C) := by
    rw [TauCeti.quantumDim_eq_rightDim, ← coev_comp_pivEval, mul_smul,
      ← Linear.comp_smul, ← Linear.smul_comp, ← hcCoev, ← hcEval, hce]
  have hprod : cCoev * cEval *
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim X)) = 1 := by
    have h1 := congrArg
      (fun f : 𝟙_ C ⟶ 𝟙_ C ↦ endAlgEquivOfSimple ℂ (𝟙_ C) (End.of f)) hprod_id
    simpa [End.of_smul, map_smul, smul_eq_mul] using h1
  have hcoev0 : coev₀ = cCoev • (η_ X Xᘁ ≫ X ◁ dIso.inv) := by
    calc coev₀ = coev₀ ≫ X ◁ (dIso.hom ≫ dIso.inv) := by
          rw [dIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = coev₁ ≫ X ◁ dIso.inv := by
          simp only [coev₁, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = cCoev • (η_ X Xᘁ ≫ X ◁ dIso.inv) := by
          rw [hcCoev, Linear.smul_comp]
  have heval0 : eval₀ = cEval • (X ◁ dIso.hom ≫ pivEval X) := by
    calc eval₀ = X ◁ (dIso.hom ≫ dIso.inv) ≫ eval₀ := by
          rw [dIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      _ = X ◁ dIso.hom ≫ eval₁ := by
          simp only [eval₁, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = cEval • (X ◁ dIso.hom ≫ pivEval X) := by
          rw [hcEval, Linear.comp_smul]
  let hDB : D.repr ⊗ X ⟶ D.repr ⊗ X := (β_ D.repr X).hom ≫ (β_ X D.repr).hom
  have hend_eq : defectSweepEnd b e₀ i₀ u₀ i₀ =
      (cCoev * cEval) • ((ρ_ D.repr).inv ≫ D.repr ◁ (η_ X Xᘁ ≫ X ◁ dIso.inv) ≫
        (α_ D.repr X I.dual.repr).inv ≫ hDB ▷ I.dual.repr ≫
        (α_ D.repr X I.dual.repr).hom ≫ D.repr ◁ (X ◁ dIso.hom ≫ pivEval X) ≫
        (ρ_ D.repr).hom) := by
    rw [defectSweepEnd_def]
    have h1 : b D U₀ D u₀ ≫ (D.repr ◁ b I I.dual U₀ i₀) =
        (ρ_ D.repr).inv ≫ D.repr ◁ coev₀ := by
      rw [hu₀, Category.assoc]
      simp only [coev₀, MonoidalCategory.whiskerLeft_comp]
    have h2 : (D.repr ◁ ((b I I.dual U₀).homDual i₀ ≫ e₀.hom)) = D.repr ◁ eval₀ := rfl
    rw [← Category.assoc (b D U₀ D u₀), h1, h2, hcoev0, heval0]
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      Category.assoc, smul_smul, mul_comm cEval cCoev]
    rfl
  have hinner :
      (ρ_ D.repr).inv ≫ D.repr ◁ (η_ X Xᘁ ≫ X ◁ dIso.inv) ≫
          (α_ D.repr X I.dual.repr).inv ≫ hDB ▷ I.dual.repr ≫
          (α_ D.repr X I.dual.repr).hom ≫ D.repr ◁ (X ◁ dIso.hom ≫ pivEval X) ≫
          (ρ_ D.repr).hom =
        (ρ_ D.repr).inv ≫ D.repr ◁ η_ X Xᘁ ≫ (α_ D.repr X Xᘁ).inv ≫ hDB ▷ Xᘁ ≫
          (α_ D.repr X Xᘁ).hom ≫ D.repr ◁ pivEval X ≫ (ρ_ D.repr).hom := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc D.repr (X ◁ dIso.inv),
      ← MonoidalCategory.whiskerLeft_comp X dIso.inv dIso.hom,
      dIso.inv_hom_id, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have htr_end : TauCeti.trace (defectSweepEnd b e₀ i₀ u₀ i₀) =
      defectSweepCoeff b i₀ u₀ u₀ i₀ • TauCeti.quantumDim D.repr := by
    rw [defectSweepEnd_eq_smul b e₀ i₀ u₀ u₀ i₀ hu₀, TauCeti.trace_smul, TauCeti.trace_id]
  have htr_hopf : TauCeti.trace (defectSweepEnd b e₀ i₀ u₀ i₀) =
      (cCoev * cEval) • hopfLink I.repr D.repr := by
    rw [hend_eq, hinner, TauCeti.trace_smul, TauCeti.trace_eq_rightTrace,
      ← TauCeti.rightTrace_tensorObj hDB, ← TauCeti.trace_eq_rightTrace, ← hopfLink_def,
      hopfLink_symm]
  have hscalar := congrArg
    (fun f : 𝟙_ C ⟶ 𝟙_ C ↦ endAlgEquivOfSimple ℂ (𝟙_ C) (End.of f))
    (htr_end.symm.trans htr_hopf)
  simp only [End.of_smul, map_smul, smul_eq_mul] at hscalar
  rw [hscalar, eq_inv_of_mul_eq_one_left hprod, inv_mul_eq_div]

/-- **Modular $S$-matrix formula for the vacuum defect-sweep amplitude** (unnormalized form):
`Q^{u₀ U₀ i₀}_{I D} = M.sMatrix i d / (d_i * d_d)` in any modular realization `(M, e)`. -/
theorem defectSweepCoeff_vacuum_isModularRealization_div
    [BalancedCategory C] [RibbonCategory C]
    {IIdx : Type*} [Fintype IIdx] [DecidableEq IIdx]
    {M : ModularFusionRing IIdx} {e : IIdx ≃ SimpleClasses C}
    (hM : IsModularRealization M C e) [Fintype (SimpleClasses C)]
    {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
    [∀ S T U, Fintype (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
    (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) ℂ (U.repr ⟶ S.repr ⊗ T.repr))
    (i d : IIdx) (e₀ : (e M.unit).repr ≅ 𝟙_ C)
    (i₀ : ι (e i) (e i).dual (e M.unit)) (u₀ : ι (e d) (e M.unit) (e d))
    (hu₀ : b (e d) (e M.unit) (e d) u₀ = (ρ_ (e d).repr).inv ≫ (e d).repr ◁ e₀.inv) :
    defectSweepCoeff b i₀ u₀ u₀ i₀ =
      M.sMatrix i d / ((M.qdim i : ℂ) * (M.qdim d : ℂ)) := by
  have hmul := defectSweepCoeff_vacuum_mul_dim b e₀ i₀ u₀ hu₀
  rw [hM.map_qdim d, hM.map_qdim i, hM.map_sMatrix i d] at hmul
  have hqi : (M.qdim i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero i)
  have hqd : (M.qdim d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero d)
  calc defectSweepCoeff b i₀ u₀ u₀ i₀
      = (defectSweepCoeff b i₀ u₀ u₀ i₀ * (M.qdim d : ℂ)) / (M.qdim d : ℂ) := by
          field_simp [hqd]
    _ = (M.sMatrix i d / (M.qdim i : ℂ)) / (M.qdim d : ℂ) := by rw [hmul]
    _ = M.sMatrix i d / ((M.qdim i : ℂ) * (M.qdim d : ℂ)) := by field_simp [hqi, hqd]

/-- **Modular $S$-matrix formula for the vacuum defect-sweep amplitude**:
`Q^{u₀ U₀ i₀}_{I D} = S_{I, D} / (S_{0, 0} * d_I * d_D)` in any modular realization `(M, e)`
with normalized $S$-matrix `S_{I, D} = S_{0, 0} * M.sMatrix i d` (`S_{0, 0} ≠ 0`). -/
theorem defectSweepCoeff_vacuum_isModularRealization
    [BalancedCategory C] [RibbonCategory C]
    {IIdx : Type*} [Fintype IIdx] [DecidableEq IIdx]
    {M : ModularFusionRing IIdx} {e : IIdx ≃ SimpleClasses C}
    (hM : IsModularRealization M C e) [Fintype (SimpleClasses C)]
    {ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type*}
    [∀ S T U, Fintype (ι S T U)] [∀ S T U, DecidableEq (ι S T U)]
    (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) ℂ (U.repr ⟶ S.repr ⊗ T.repr))
    (i d : IIdx) (e₀ : (e M.unit).repr ≅ 𝟙_ C)
    (i₀ : ι (e i) (e i).dual (e M.unit)) (u₀ : ι (e d) (e M.unit) (e d))
    (hu₀ : b (e d) (e M.unit) (e d) u₀ = (ρ_ (e d).repr).inv ≫ (e d).repr ◁ e₀.inv)
    (S00 : ℂ) (hS00 : S00 ≠ 0) :
    defectSweepCoeff b i₀ u₀ u₀ i₀ =
      (S00 * M.sMatrix i d) / (S00 * (M.qdim i : ℂ) * (M.qdim d : ℂ)) := by
  rw [defectSweepCoeff_vacuum_isModularRealization_div hM b i d e₀ i₀ u₀ hu₀]
  have hqi : (M.qdim i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero i)
  have hqd : (M.qdim d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero d)
  field_simp [hS00, hqi, hqd]

end VacuumTrace

/-! ### Concrete Non-Vacuity Witness on `FGModuleCat ℂ` -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on `FGModuleCat ℂ`: constructs an explicit trivalent basis `b`,
normalized vacuum morphism `u₀`, and modular realization of `ModularFusionRing.trivial`, and
evaluates the vacuum defect-sweep amplitude to `1`. -/
theorem exists_defectSweep_witness_fgModuleCat :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
      (_ : IsFiniteSemisimpleCategory C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : RigidCategory C) (_ : PivotalCategory C) (_ : SphericalCategory C)
      (_ : BalancedCategory C) (_ : RibbonCategory C)
      (_ : Simple (𝟙_ C)) (_ : FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C))
      (_ : ∀ S : SimpleClasses C, FiniteDimensional ℂ (S.repr ⟶ S.repr))
      (_ : Fintype (SimpleClasses C))
      (ι : SimpleClasses C → SimpleClasses C → SimpleClasses C → Type)
      (_ : ∀ S T U, Fintype (ι S T U)) (_ : ∀ S T U, DecidableEq (ι S T U))
      (b : ∀ S T U : SimpleClasses C, Module.Basis (ι S T U) ℂ (U.repr ⟶ S.repr ⊗ T.repr))
      (e : Unit ≃ SimpleClasses C) (e₀ : (e ()).repr ≅ 𝟙_ C)
      (i₀ : ι (e ()) (e ()).dual (e ())) (u₀ : ι (e ()) (e ()) (e ())),
      IsModularRealization ModularFusionRing.trivial C e ∧
        b (e ()) (e ()) (e ()) u₀ = (ρ_ (e ()).repr).inv ≫ (e ()).repr ◁ e₀.inv ∧
        defectSweepCoeff b i₀ u₀ u₀ i₀ = 1 := by
  let FG := FGModuleCat.{0} ℂ
  let _ : BalancedCategory FG := balancedOfBraidedPivotal FG
  let _ : RibbonCategory FG := ribbonCategory_balancedOfBraidedPivotal
  let F := forget₂ FG (ModuleCat.{0} ℂ)
  have hunitSimple : Simple (𝟙_ FG) := by
    let _ : Simple (F.obj (𝟙_ FG)) := simple_of_isSimpleModule (R := ℂ) (M := ℂ)
    exact F.simple_of_simple_obj (𝟙_ FG)
  have hfinUnit : FiniteDimensional ℂ (𝟙_ FG ⟶ 𝟙_ FG) :=
    (LinearEquiv.mk ⟨⟨fun f : 𝟙_ FG ⟶ 𝟙_ FG ↦ f.hom.hom, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      (fun g ↦ ObjectProperty.homMk (ModuleCat.ofHom g))
      (fun _ ↦ rfl) (fun _ ↦ rfl)).symm.finiteDimensional
  let U₀ : SimpleClasses FG := SimpleClasses.classOf (𝟙_ FG)
  have hisoUnit (S : SimpleClasses FG) : S = U₀ := by
    obtain ⟨v, hv⟩ : ∃ v : S.repr, v ≠ 0 := by
      by_contra! hall
      apply Simple.not_isZero S.repr
      rw [IsZero.iff_id_eq_zero]
      ext x
      exact hall x
    let f : 𝟙_ FG ⟶ S.repr :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ S.repr v))
    have hf : f ≠ 0 := fun h0 ↦ hv (by
      have h1 := congrArg (fun g : 𝟙_ FG ⟶ S.repr ↦ g.hom.hom (1 : ℂ)) h0
      change (1 : ℂ) • v = 0 at h1
      simpa using h1)
    exact (SimpleClasses.classOf_repr S).symm.trans
      (SimpleClasses.classOf_eq_iff_exists_ne_zero.mpr ⟨f, hf⟩).symm
  let e : Unit ≃ SimpleClasses FG :=
    ⟨fun _ ↦ U₀, fun _ ↦ (), fun _ ↦ rfl, fun S ↦ (hisoUnit S).symm⟩
  let e₀ : U₀.repr ≅ 𝟙_ FG := SimpleClasses.classOfReprIso (𝟙_ FG)
  have hfinRep (S : SimpleClasses FG) : FiniteDimensional ℂ (S.repr ⟶ S.repr) :=
    (Linear.homCongr ℂ (eqToIso (congrArg SimpleClasses.repr (hisoUnit S)) ≪≫ e₀)
      (eqToIso (congrArg SimpleClasses.repr (hisoUnit S)) ≪≫ e₀)).symm.finiteDimensional
  let _ : Fintype (SimpleClasses FG) := ⟨{U₀}, fun S ↦ by simp [hisoUnit S]⟩
  let ι : SimpleClasses FG → SimpleClasses FG → SimpleClasses FG → Type := fun _ _ _ ↦ Unit
  let φ₀ : U₀.repr ⊗ U₀.repr ≅ U₀.repr := whiskerLeftIso U₀.repr e₀ ≪≫ ρ_ U₀.repr
  let isoU₀ (S : SimpleClasses FG) : S.repr ≅ U₀.repr :=
    eqToIso (congrArg SimpleClasses.repr (hisoUnit S))
  let v (S T U : SimpleClasses FG) : U.repr ⟶ S.repr ⊗ T.repr :=
    (isoU₀ U).hom ≫ φ₀.inv ≫ ((isoU₀ S).inv ⊗ₘ (isoU₀ T).inv)
  let b : ∀ S T U : SimpleClasses FG, Module.Basis (ι S T U) ℂ (U.repr ⟶ S.repr ⊗ T.repr) :=
    fun S T U ↦
      let ψ : (U.repr ⟶ S.repr ⊗ T.repr) ≃ₗ[ℂ] (U₀.repr ⟶ U₀.repr) :=
        { toFun := fun f ↦ (isoU₀ U).inv ≫ f ≫ ((isoU₀ S).hom ⊗ₘ (isoU₀ T).hom) ≫ φ₀.hom
          invFun := fun g ↦ (isoU₀ U).hom ≫ g ≫ φ₀.inv ≫ ((isoU₀ S).inv ⊗ₘ (isoU₀ T).inv)
          left_inv := fun f ↦ by
            dsimp only [isoU₀]
            simp
          right_inv := fun g ↦ by
            dsimp only [isoU₀]
            simp
          map_add' := fun f₁ f₂ ↦ by
            simp only [Preadditive.add_comp, Preadditive.comp_add]
          map_smul' := fun r f ↦ by
            simp only [Linear.smul_comp, Linear.comp_smul, RingHom.id_apply] }
      Module.Basis.mk (v := fun _ : Unit ↦ v S T U)
        (Fintype.linearIndependent_iff.2 fun c hc _ ↦ by
          have h0 := congrArg ψ hc
          rw [map_sum] at h0
          simp only [map_smul, Fintype.sum_unique] at h0
          have hψv : ψ (v S T U) = 𝟙 U₀.repr := by
            dsimp only [ψ, v, isoU₀]
            simp
          rw [hψv, map_zero] at h0
          exact (smul_eq_zero.mp h0).resolve_right (CategoryTheory.id_ne_zero U₀.repr))
        (fun f _ ↦ by
          obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (ψ f)
          have h2 := congrArg ψ.symm hc
          have hψv : ψ.symm (𝟙 U₀.repr) = v S T U := by
            simp only [ψ, LinearEquiv.coe_symm_mk, Category.id_comp, v]
          rw [map_smul, ψ.symm_apply_apply, hψv] at h2
          rw [← h2]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(), rfl⟩))
  have hM : IsModularRealization ModularFusionRing.trivial FG e := by
    refine ⟨rfl, fun x y z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rcases x with ⟨⟩; rcases y with ⟨⟩; rcases z with ⟨⟩
      change (simpleMultiplicities (U₀.repr ⊗ U₀.repr)) U₀ =
        ModularFusionRing.trivial.fusion ModularFusionRing.trivial.unit
          ModularFusionRing.trivial.unit ModularFusionRing.trivial.unit
      rw [TauCeti.simpleMultiplicities_eq_of_iso (tensorIso e₀ e₀ ≪≫ λ_ (𝟙_ FG)),
        ModularFusionRing.trivial.fusion_unit_left]
      simp [U₀]
    · rcases x with ⟨⟩
      change endAlgEquivOfSimple ℂ (𝟙_ FG) (End.of (TauCeti.quantumDim U₀.repr)) =
        (ModularFusionRing.trivial.qdim ModularFusionRing.trivial.unit : ℂ)
      rw [TauCeti.quantumDim_congr e₀, TauCeti.quantumDim_unit,
        ModularFusionRing.trivial.qdim_unit]
      simp
    · rcases x with ⟨⟩
      simp only [TauCeti.balancedOfBraidedPivotal_twist_eq_refl]
      change 𝟙 (e ()).repr =
        ModularFusionRing.trivial.twist ModularFusionRing.trivial.unit • 𝟙 (e ()).repr
      rw [ModularFusionRing.trivial.twist_unit, one_smul]
    · rcases x with ⟨⟩; rcases y with ⟨⟩
      change endAlgEquivOfSimple ℂ (𝟙_ FG) (End.of (hopfLink U₀.repr U₀.repr)) =
        ModularFusionRing.trivial.sMatrix ModularFusionRing.trivial.unit
          ModularFusionRing.trivial.unit
      rw [hopfLink_eq_of_iso e₀ e₀, hopfLink_unit_left, TauCeti.quantumDim_unit,
        ModularFusionRing.trivial.sMatrix_unit_left, ModularFusionRing.trivial.qdim_unit]
      simp
  have hu₀ : b (e ()) (e ()) (e ()) () = (ρ_ (e ()).repr).inv ≫ (e ()).repr ◁ e₀.inv := by
    dsimp only [e]
    simp [b, v, isoU₀, φ₀, Category.assoc]
  refine ⟨FG, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hunitSimple, hfinUnit, hfinRep, inferInstance,
    ι, inferInstance, inferInstance, b, e, e₀, (), (), hM, hu₀, ?_⟩
  rw [defectSweepCoeff_vacuum_isModularRealization_div hM b () () e₀ () () hu₀]
  change ModularFusionRing.trivial.sMatrix ModularFusionRing.trivial.unit
      ModularFusionRing.trivial.unit /
    ((ModularFusionRing.trivial.qdim ModularFusionRing.trivial.unit : ℂ) *
      (ModularFusionRing.trivial.qdim ModularFusionRing.trivial.unit : ℂ)) = 1
  rw [ModularFusionRing.trivial.sMatrix_unit_left, ModularFusionRing.trivial.qdim_unit]
  norm_num

end NonVacuityWitness

end CategoryTheory
