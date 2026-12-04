module

public import PaperLib.AlgebraicGeometry.Moduli.FenchelNielsenTwist
public import PaperLib.Geometry.Hyperbolic.GeodesicReflection
public import PaperLib.Topology.SurfaceMappingClass.SurfaceGroupSymplectic
public import PaperLib.Topology.SurfaceMappingClass.SurfaceGroupTorelli

import PaperLib.Analysis.Complex.Fuchsian.Sanov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Pure Mapping Class Groups and Bordered Fuchsian Character Spaces

Algebraic, representation-theoretic, and low-genus rigidity foundations for pure mapping class
groups and bordered Fuchsian character spaces under standard Lean axioms (`namespace Fuchsian`):

1. **Pure orientation-preserving mapping class group**: `Fuchsian.pureMappingClassSubgroup`,
   `Fuchsian.PureMappingClassGroup`, `Fuchsian.instCountablePureMappingClassGroup`, and
   `Fuchsian.exists_conj_peripheral_of_mem_pureMappingClassSubgroup`.
2. **Bordered Fuchsian character space**: `Fuchsian.IsBorderedFuchsianRep`,
   `Fuchsian.isBorderedFuchsianRep_def`, `Fuchsian.IsBorderedFuchsianRep.conj`,
   `Fuchsian.IsBorderedFuchsianRep.comp_inv_of_mem_pureMappingClassSubgroup`,
   `Fuchsian.psl2ConjSetoid`, `Fuchsian.psl2ConjSetoid_rel_iff`, `Fuchsian.PSL2ConjClass`,
   `Fuchsian.instMulActionOutAutPSL2ConjClass`,
   `Fuchsian.instMulActionPureMappingClassPSL2ConjClass`,
   `Fuchsian.borderedCharacterSubMulAction`, and `Fuchsian.BorderedCharacterSpace`.
3. **Sanov three-cusped pants witness, Nielsen `(0, 3)` triviality, and `(1, 1)` involution**:
   `Fuchsian.cuspedPantsMatRep`, `Fuchsian.cuspedPantsMatRep_peripheral_zero`,
   `Fuchsian.cuspedPantsMatRep_peripheral_one`, `Fuchsian.cuspedPantsRep`,
   `Fuchsian.pslProj_comp_cuspedPantsMatRep`, `Fuchsian.isBorderedFuchsianRep_cuspedPantsRep`,
   `Fuchsian.nonempty_borderedCharacterSpace_zero_three`,
   `Fuchsian.instSubsingletonPureMappingClassGroupZeroThree`,
   `Fuchsian.puncturedTorusInvolutionHom`, `Fuchsian.puncturedTorusInvolutionAut`,
   `Fuchsian.puncturedTorusInvolution`, `Fuchsian.orderOf_puncturedTorusInvolution`, and
   cuff-length scaling rigidity `Fuchsian.eq_one_of_cuffLength_rescale`.

## Main declarations

- `Fuchsian.pureMappingClassSubgroup`, `Fuchsian.PureMappingClassGroup`,
  `Fuchsian.instCountablePureMappingClassGroup`,
  `Fuchsian.exists_conj_peripheral_of_mem_pureMappingClassSubgroup`
- `Fuchsian.IsBorderedFuchsianRep`, `Fuchsian.isBorderedFuchsianRep_def`,
  `Fuchsian.IsBorderedFuchsianRep.conj`,
  `Fuchsian.IsBorderedFuchsianRep.comp_inv_of_mem_pureMappingClassSubgroup`
- `Fuchsian.psl2ConjSetoid`, `Fuchsian.psl2ConjSetoid_rel_iff`, `Fuchsian.PSL2ConjClass`,
  `Fuchsian.instMulActionOutAutPSL2ConjClass`,
  `Fuchsian.instMulActionPureMappingClassPSL2ConjClass`,
  `Fuchsian.borderedCharacterSubMulAction`, `Fuchsian.BorderedCharacterSpace`
- `Fuchsian.cuspedPantsMatRep`, `Fuchsian.cuspedPantsMatRep_peripheral_zero`,
  `Fuchsian.cuspedPantsMatRep_peripheral_one`, `Fuchsian.cuspedPantsRep`,
  `Fuchsian.pslProj_comp_cuspedPantsMatRep`, `Fuchsian.isBorderedFuchsianRep_cuspedPantsRep`,
  `Fuchsian.nonempty_borderedCharacterSpace_zero_three`
- `Fuchsian.puncturedTorusInvolutionHom`, `Fuchsian.puncturedTorusInvolutionAut`,
  `Fuchsian.puncturedTorusInvolution`, `Fuchsian.orderOf_puncturedTorusInvolution`,
  `Fuchsian.instSubsingletonPureMappingClassGroupZeroThree`,
  `Fuchsian.eq_one_of_cuffLength_rescale`
-/

public section

noncomputable section

open scoped MatrixGroups

namespace Fuchsian

open TauCeti.SurfaceGroup
open TauCeti.SurfaceGroup.Orientable

section MappingClassAndCharacters

private def genEquivSum (g m : ℕ) :
    OrientableGenerator g m ≃ (Fin g ⊕ Fin g) ⊕ Fin m where
  toFun
    | .a i => .inl (.inl i)
    | .b i => .inl (.inr i)
    | .peripheral j => .inr j
  invFun
    | .inl (.inl i) => .a i
    | .inl (.inr i) => .b i
    | .inr j => .peripheral j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (i | i) | j <;> rfl

local instance instFiniteOrientableGeneratorBCS (g m : ℕ) : Finite (OrientableGenerator g m) :=
  Finite.of_equiv _ (genEquivSum g m).symm

local instance instCountableOrientableBCS (g m : ℕ) : Countable (Orientable g m) := by
  have : Countable (OrientableGenerator g m) := Finite.to_countable
  have : Countable (FreeGroup (OrientableGenerator g m)) :=
    Function.Surjective.countable (Quot.exists_rep (r := FreeGroup.Red.Step))
  exact Quotient.countable

local instance instCountableMulAutOrientableBCS (g m : ℕ) :
    Countable (MulAut (Orientable g m)) := by
  let f : MulAut (Orientable g m) →
      (Fin g → Orientable g m) × (Fin g → Orientable g m) × (Fin m → Orientable g m) :=
    fun φ ↦ (fun i ↦ φ (a g m i), fun i ↦ φ (b g m i), fun j ↦ φ (peripheral g m j))
  have hf : Function.Injective f := by
    intro φ₁ φ₂ h
    have h1 : (fun i ↦ φ₁.toMonoidHom (a g m i)) = fun i ↦ φ₂.toMonoidHom (a g m i) :=
      congrArg Prod.fst h
    have h2 : (fun i ↦ φ₁.toMonoidHom (b g m i)) = fun i ↦ φ₂.toMonoidHom (b g m i) :=
      congrArg (Prod.fst ∘ Prod.snd) h
    have h3 : (fun j ↦ φ₁.toMonoidHom (peripheral g m j)) =
        fun j ↦ φ₂.toMonoidHom (peripheral g m j) :=
      congrArg (Prod.snd ∘ Prod.snd) h
    ext x
    exact DFunLike.congr_fun
      (Orientable.hom_ext (congrFun h1) (congrFun h2) (congrFun h3)) x
  exact hf.countable

local instance instCountableOutAutOrientableBCS (g m : ℕ) :
    Countable (MulAut.OutAut (Orientable g m)) :=
  Quotient.countable

/-- The **pure orientation-preserving mapping class subgroup** of `MulAut.OutAut (Orientable g n)`:
at `n = 0, g ≥ 1` it is `surfaceGroupOrientedOutSubgroup g hg` (preserving the symplectic
orientation on `H₁`), at `(0, 0)` it is `⊤`, and at `n ≥ 1` it is the kernel of `boundaryPermHom`
inside `orientedPeripheralOuterSubgroup g n`. -/
@[expose] def pureMappingClassSubgroup (g : ℕ) :
    (n : ℕ) → Subgroup (MulAut.OutAut (Orientable g n))
  | 0 => if hg : 1 ≤ g then surfaceGroupOrientedOutSubgroup g hg else ⊤
  | n' + 1 =>
    (boundaryPermHom g (n' + 1)).ker.map (orientedPeripheralOuterSubgroup g (n' + 1)).subtype

/-- The **pure orientation-preserving mapping class group** `PMod_{g,n}` as a type. -/
abbrev PureMappingClassGroup (g n : ℕ) : Type :=
  ↥(pureMappingClassSubgroup g n)

/-- Countability of `PureMappingClassGroup g n`. -/
instance instCountablePureMappingClassGroup (g n : ℕ) :
    Countable (PureMappingClassGroup g n) :=
  Subtype.countable

/-- Every element of `pureMappingClassSubgroup g n` (`n ≥ 1`) fixes each peripheral generator
`peripheral g n j` up to conjugacy with positive exponent. -/
theorem exists_conj_peripheral_of_mem_pureMappingClassSubgroup {g n : ℕ}
    {x : MulAut.OutAut (Orientable g n)} (hx : x ∈ pureMappingClassSubgroup g n)
    {φ : MulAut (Orientable g n)} (hφ : MulAut.outAutMk (Orientable g n) φ = x) (j : Fin n) :
    ∃ c : Orientable g n, φ (peripheral g n j) = c * peripheral g n j * c⁻¹ := by
  cases n with
  | zero => exact j.elim0
  | succ n' =>
    rcases hx with ⟨y, hy_ker, rfl⟩
    obtain ⟨c, hc⟩ := boundaryPermHom_spec y hφ
    rw [MonoidHom.mem_ker.mp hy_ker] at hc
    exact ⟨c j, hc j⟩

/-- A homomorphism `ρ : Orientable g n →* PSL(2, ℝ)` is a **bordered Fuchsian representation** of
perimeter `L : Fin n → ℝ` if `ρ` is injective, `ρ.range` is discrete in `PSL(2, ℝ)`, and each
peripheral image `ρ (peripheral g n j)` has translation length `L j`, being parabolic when
`L j = 0` and hyperbolic when `0 < L j`. -/
@[expose] def IsBorderedFuchsianRep (g n : ℕ) (L : Fin n → ℝ) (ρ : Orientable g n →* PSL(2, ℝ)) :
    Prop :=
  Function.Injective ρ ∧
  DiscreteTopology ρ.range ∧
  ∀ j : Fin n,
    Matrix.ProjectiveSpecialLinearGroup.translationLength (ρ (peripheral g n j)) = L j ∧
    (L j = 0 → Matrix.ProjectiveSpecialLinearGroup.IsParabolic (ρ (peripheral g n j))) ∧
    (0 < L j → Matrix.ProjectiveSpecialLinearGroup.IsHyperbolic (ρ (peripheral g n j)))

theorem isBorderedFuchsianRep_def (g n : ℕ) (L : Fin n → ℝ)
    (ρ : Orientable g n →* PSL(2, ℝ)) :
    IsBorderedFuchsianRep g n L ρ =
      (Function.Injective ρ ∧ DiscreteTopology ρ.range ∧
        ∀ j : Fin n,
          Matrix.ProjectiveSpecialLinearGroup.translationLength
            (ρ (peripheral g n j)) = L j ∧
          (L j = 0 →
            Matrix.ProjectiveSpecialLinearGroup.IsParabolic (ρ (peripheral g n j))) ∧
          (0 < L j →
            Matrix.ProjectiveSpecialLinearGroup.IsHyperbolic (ρ (peripheral g n j)))) := by
  rfl

/-- Conjugating a bordered Fuchsian representation by `γ : PSL(2, ℝ)` preserves
`IsBorderedFuchsianRep g n L`. -/
theorem IsBorderedFuchsianRep.conj {g n : ℕ} {L : Fin n → ℝ}
    {ρ : Orientable g n →* PSL(2, ℝ)} (hρ : IsBorderedFuchsianRep g n L ρ) (γ : PSL(2, ℝ)) :
    IsBorderedFuchsianRep g n L ((MulAut.conj γ).toMonoidHom.comp ρ) := by
  rcases hρ with ⟨hinj, hdisc, hper⟩
  let _ := hdisc
  refine ⟨(MulAut.conj γ).injective.comp hinj, ?_, fun j ↦ ?_⟩
  · let gMap : ((MulAut.conj γ).toMonoidHom.comp ρ).range → ρ.range := fun z ↦
      ⟨γ⁻¹ * z.1 * γ, by
        rcases z.2 with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        calc ρ w = γ⁻¹ * (γ * ρ w * γ⁻¹) * γ := by group
          _ = γ⁻¹ * z.1 * γ := by rw [← hw]; rfl⟩
    have hg_cont : Continuous gMap := Continuous.subtype_mk (by fun_prop) _
    have hg_inj : Function.Injective gMap := by
      intro z₁ z₂ hz
      apply Subtype.ext
      have h1 : γ⁻¹ * z₁.1 * γ = γ⁻¹ * z₂.1 * γ := congrArg Subtype.val hz
      calc z₁.1 = γ * (γ⁻¹ * z₁.1 * γ) * γ⁻¹ := by group
        _ = γ * (γ⁻¹ * z₂.1 * γ) * γ⁻¹ := by rw [h1]
        _ = z₂.1 := by group
    refine discreteTopology_iff_forall_isOpen.mpr fun U ↦ ?_
    rw [← Set.preimage_image_eq U hg_inj]
    exact hg_cont.isOpen_preimage _ (isOpen_discrete _)
  · rcases hper j with ⟨htl, hpar, hhyp⟩
    have happ : ((MulAut.conj γ).toMonoidHom.comp ρ) (peripheral g n j) =
        γ * ρ (peripheral g n j) * γ⁻¹ := rfl
    rw [happ]
    exact ⟨(Matrix.ProjectiveSpecialLinearGroup.translationLength_conj γ _).trans htl,
      fun h0 ↦ (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff γ _).mpr (hpar h0),
      fun hpos ↦ (Matrix.ProjectiveSpecialLinearGroup.isHyperbolic_conj_iff γ _).mpr (hhyp hpos)⟩

/-- Precomposing `ρ` with `φ⁻¹` for `[φ] ∈ pureMappingClassSubgroup g n` preserves
`IsBorderedFuchsianRep g n L`. -/
theorem IsBorderedFuchsianRep.comp_inv_of_mem_pureMappingClassSubgroup {g n : ℕ} {L : Fin n → ℝ}
    {ρ : Orientable g n →* PSL(2, ℝ)} (hρ : IsBorderedFuchsianRep g n L ρ)
    {φ : MulAut (Orientable g n)}
    (hφ : MulAut.outAutMk (Orientable g n) φ ∈ pureMappingClassSubgroup g n) :
    IsBorderedFuchsianRep g n L (ρ.comp φ⁻¹.toMonoidHom) := by
  have hφ_inv : MulAut.outAutMk (Orientable g n) φ⁻¹ ∈ pureMappingClassSubgroup g n := by
    rw [map_inv]; exact (pureMappingClassSubgroup g n).inv_mem hφ
  rcases hρ with ⟨hinj, hdisc, hper⟩
  have hrng : (ρ.comp φ⁻¹.toMonoidHom).range = ρ.range := by
    ext z; simp only [MonoidHom.mem_range, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨φ⁻¹ w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨φ w, by simpa using hw⟩⟩
  refine ⟨hinj.comp φ⁻¹.injective, hrng ▸ hdisc, fun j ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_conj_peripheral_of_mem_pureMappingClassSubgroup hφ_inv rfl j
  rcases hper j with ⟨htl, hpar, hhyp⟩
  have himg : (ρ.comp φ⁻¹.toMonoidHom) (peripheral g n j) =
      ρ c * ρ (peripheral g n j) * (ρ c)⁻¹ := by
    change ρ (φ⁻¹ (peripheral g n j)) = _
    rw [hc, map_mul, map_mul, map_inv]
  rw [himg]
  exact ⟨(Matrix.ProjectiveSpecialLinearGroup.translationLength_conj _ _).trans htl,
    fun h0 ↦ (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff _ _).mpr (hpar h0),
    fun hpos ↦ (Matrix.ProjectiveSpecialLinearGroup.isHyperbolic_conj_iff _ _).mpr (hhyp hpos)⟩

/-- `PSL(2, ℝ)`-conjugacy setoid on homomorphisms `Γ →* PSL(2, ℝ)`. -/
@[expose] def psl2ConjSetoid (Γ : Type*) [Group Γ] : Setoid (Γ →* PSL(2, ℝ)) where
  r ρ₁ ρ₂ := ∃ γ : PSL(2, ℝ), ρ₂ = (MulAut.conj γ).toMonoidHom.comp ρ₁
  iseqv :=
    { refl := fun ρ ↦ ⟨1, DFunLike.ext _ _ fun x ↦ by simp⟩
      symm := fun {ρ₁ ρ₂} ⟨γ, hγ⟩ ↦
        ⟨γ⁻¹, DFunLike.ext _ _ fun x ↦ by simp [hγ, MulAut.conj_apply]; group⟩
      trans := fun {ρ₁ ρ₂ ρ₃} ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦
        ⟨γ₂ * γ₁, DFunLike.ext _ _ fun x ↦ by simp [h₁, h₂, MulAut.conj_apply, mul_assoc]⟩ }

@[simp, grind =]
theorem psl2ConjSetoid_rel_iff {Γ : Type*} [Group Γ] {ρ₁ ρ₂ : Γ →* PSL(2, ℝ)} :
    (psl2ConjSetoid Γ).r ρ₁ ρ₂ ↔ ∃ γ : PSL(2, ℝ), ρ₂ = (MulAut.conj γ).toMonoidHom.comp ρ₁ := by
  rfl

/-- `PSL(2, ℝ)`-conjugacy classes of homomorphisms `Γ →* PSL(2, ℝ)`. -/
abbrev PSL2ConjClass (Γ : Type*) [Group Γ] : Type _ :=
  Quotient (psl2ConjSetoid Γ)

/-- Canonical left `MulAut.OutAut Γ`-action `[φ] • [ρ] = [ρ ∘ φ⁻¹]` on `PSL2ConjClass Γ`. -/
instance instMulActionOutAutPSL2ConjClass (Γ : Type*) [Group Γ] :
    MulAction (MulAut.OutAut Γ) (PSL2ConjClass Γ) where
  smul x q :=
    Quotient.liftOn₂ x q
      (fun φ ρ ↦ Quotient.mk (psl2ConjSetoid Γ) (ρ.comp φ⁻¹.toMonoidHom)) (by
      intro φ₁ ρ₁ φ₂ ρ₂ hφ hρ
      apply Quotient.sound
      rcases hρ with ⟨γ, hγ⟩
      have heq : MulAut.outAutMk Γ φ₁ = MulAut.outAutMk Γ φ₂ := Quotient.sound hφ
      obtain ⟨u, hu⟩ := MulAut.outAutMk_eq_iff.mp heq.symm
      refine ⟨γ * ρ₁ (φ₁⁻¹ u), DFunLike.ext _ _ fun w ↦ ?_⟩
      have hinv : φ₂⁻¹ w = φ₁⁻¹ (u * w * u⁻¹) := by
        apply φ₁.injective
        rw [MulAut.apply_inv_self, hu, MulAut.apply_inv_self]
      have hw : φ₂⁻¹ w = φ₁⁻¹ u * φ₁⁻¹ w * (φ₁⁻¹ u)⁻¹ := by
        rw [hinv, map_mul, map_mul, map_inv]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hγ, MulAut.conj_apply]
      change γ * ρ₁ (φ₂⁻¹ w) * γ⁻¹ = _
      calc γ * ρ₁ (φ₂⁻¹ w) * γ⁻¹
          = γ * (ρ₁ (φ₁⁻¹ u * φ₁⁻¹ w * (φ₁⁻¹ u)⁻¹)) * γ⁻¹ := by rw [hw]
        _ = (γ * ρ₁ (φ₁⁻¹ u)) * ρ₁ (φ₁⁻¹ w) * (γ * ρ₁ (φ₁⁻¹ u))⁻¹ := by
          simp only [map_mul, map_inv]; group)
  one_smul q := by
    induction q using Quotient.inductionOn with | _ ρ =>
    exact Quotient.sound ⟨1, DFunLike.ext _ _ fun w ↦ by simp⟩
  mul_smul x y q := by
    induction x using Quotient.inductionOn with | _ φ =>
    induction y using Quotient.inductionOn with | _ ψ =>
    induction q using Quotient.inductionOn with | _ ρ =>
    exact Quotient.sound ⟨1, DFunLike.ext _ _ fun w ↦ by simp [mul_inv_rev]⟩

/-- Induced left action of `PureMappingClassGroup g n` on `PSL2ConjClass (Orientable g n)`. -/
instance instMulActionPureMappingClassPSL2ConjClass (g n : ℕ) :
    MulAction (PureMappingClassGroup g n) (PSL2ConjClass (Orientable g n)) :=
  MulAction.compHom _ (pureMappingClassSubgroup g n).subtype

/-- `PureMappingClassGroup g n`-invariant subset of `PSL2ConjClass (Orientable g n)` cut out by
`IsBorderedFuchsianRep g n L`. -/
@[expose] def borderedCharacterSubMulAction (g n : ℕ) (L : Fin n → ℝ) :
    SubMulAction (PureMappingClassGroup g n) (PSL2ConjClass (Orientable g n)) where
  carrier := {q | Quotient.liftOn q (IsBorderedFuchsianRep g n L) fun _ _ ⟨γ, hγ⟩ ↦
    propext ⟨fun h ↦ hγ ▸ h.conj γ, fun h ↦ by
      have h' := h.conj γ⁻¹
      convert h' using 1
      exact DFunLike.ext _ _ fun w ↦ by simp [hγ, MulAut.conj_apply]; group⟩}
  smul_mem' x q hq := by
    rcases x with ⟨xval, hx⟩
    obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective (Orientable g n) xval
    induction q using Quotient.inductionOn with | _ ρ =>
    exact hq.comp_inv_of_mem_pureMappingClassSubgroup hx

/-- The **bordered Fuchsian character space** `ℱ_{g,n}(L)` of `PSL(2, ℝ)`-conjugacy classes of
bordered Fuchsian representations of perimeter `L`, equipped with its canonical
`PureMappingClassGroup g n` action. -/
abbrev BorderedCharacterSpace (g n : ℕ) (L : Fin n → ℝ) : Type :=
  ↥(borderedCharacterSubMulAction g n L)

end MappingClassAndCharacters

section ConcreteWitnesses

private def genusZeroEquivFreeGroup (m : ℕ) : Orientable 0 (m + 1) ≃* FreeGroup (Fin m) :=
  (genusZeroBasis m).repr

private lemma genusZeroEquivFreeGroup_peripheral_castSucc {m : ℕ} (j : Fin m) :
    genusZeroEquivFreeGroup m (peripheral 0 (m + 1) j.castSucc) = FreeGroup.of j := by
  rw [genusZeroEquivFreeGroup, ← genusZeroBasis_apply, FreeGroupBasis.repr_apply_coe]

private lemma genusZeroEquivFreeGroup_peripheral_last {m : ℕ} :
    genusZeroEquivFreeGroup m (peripheral 0 (m + 1) (Fin.last m)) =
      (List.ofFn fun j : Fin m ↦ FreeGroup.of j).prod⁻¹ := by
  rw [peripheral_last, List.ofFn_zero, List.prod_nil, one_mul, map_inv, map_list_prod,
    List.map_ofFn]
  simp [Function.comp_def, genusZeroEquivFreeGroup_peripheral_castSucc]

private def sanovSignEquiv : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹])
    (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹])
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

/-- The concrete Sanov representation `Orientable 0 3 →* PSL(2, ℝ)` sending `p₀ ↦ sanovA`,
`p₁ ↦ sanovB⁻¹`, and `p₂ ↦ sanovB * sanovA⁻¹`, uniformizing the three-cusped pair of pants
`ℍ / Γ(2)`. -/
def cuspedPantsRep : Orientable 0 3 →* PSL(2, ℝ) :=
  (FreeGroup.lift Fuchsian.sanovGens).comp
    (sanovSignEquiv.toMonoidHom.comp (genusZeroEquivFreeGroup 2).toMonoidHom)

private lemma isParabolic_sl2z_of_trace_sq_eq_four {M : SL(2, ℤ)}
    (htr : ((M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ^ 2 = 4)
    (hne1 : M ≠ 1) (hne_neg1 : M ≠ -1) :
    Matrix.ProjectiveSpecialLinearGroup.IsParabolic (sl2zToPSL2R M) := by
  let MR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M
  have htrR : (MR : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
    have ht : (MR : Matrix (Fin 2) (Fin 2) ℝ).trace =
        (((M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
          (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) := by
      simp [MR, Matrix.trace, Fin.sum_univ_two]
    rw [ht]; exact_mod_cast htr
  rw [sl2zToPSL2R_apply]
  rcases Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four htrR with
    h1 | hpar
  · rw [← QuotientGroup.mk_one, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h1
    rcases h1 with hm1 | hm_neg1
    · exfalso; apply hne1; ext i j
      have hij := congrArg (fun S : SL(2, ℝ) ↦ (S : Matrix (Fin 2) (Fin 2) ℝ) i j) hm1.symm
      have hR : ((M : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) =
          (((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
        fin_cases i <;> fin_cases j <;> simpa [MR] using hij
      exact_mod_cast hR
    · exfalso; apply hne_neg1; ext i j
      have hij := congrArg (fun S : SL(2, ℝ) ↦ (S : Matrix (Fin 2) (Fin 2) ℝ) i j) hm_neg1.symm
      have hR : ((M : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) =
          (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
        fin_cases i <;> fin_cases j <;> { simp [MR] at hij ⊢; linarith }
      exact_mod_cast hR
  · exact hpar

/-- `cuspedPantsRep` is a genuine bordered Fuchsian representation of `Orientable 0 3` with
perimeter `![0, 0, 0]`. -/
theorem isBorderedFuchsianRep_cuspedPantsRep :
    IsBorderedFuchsianRep 0 3 ![0, 0, 0] cuspedPantsRep := by
  have hinj : Function.Injective cuspedPantsRep := by
    change Function.Injective
      (⇑(FreeGroup.lift Fuchsian.sanovGens) ∘ ⇑sanovSignEquiv ∘ ⇑(genusZeroEquivFreeGroup 2))
    exact Fuchsian.sanov_free.comp
      (sanovSignEquiv.injective.comp (genusZeroEquivFreeGroup 2).injective)
  have hrng : cuspedPantsRep.range = Fuchsian.sanovSubgroup := by
    rw [Fuchsian.sanovSubgroup_def]
    ext z; simp only [cuspedPantsRep, MonoidHom.mem_range]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨sanovSignEquiv (genusZeroEquivFreeGroup 2 w), hw⟩,
      fun ⟨u, hu⟩ ↦ ⟨(genusZeroEquivFreeGroup 2).symm (sanovSignEquiv.symm u), by simpa using hu⟩⟩
  have hp0 : cuspedPantsRep (peripheral 0 3 0) = sl2zToPSL2R Fuchsian.sanovMatA := by
    change (FreeGroup.lift Fuchsian.sanovGens)
      (sanovSignEquiv (genusZeroEquivFreeGroup 2 (peripheral 0 3 (0 : Fin 2).castSucc))) = _
    rw [genusZeroEquivFreeGroup_peripheral_castSucc]
    simp [sanovSignEquiv, Fuchsian.sanovA_def]
  have hp1 : cuspedPantsRep (peripheral 0 3 1) = sl2zToPSL2R Fuchsian.sanovMatB⁻¹ := by
    change (FreeGroup.lift Fuchsian.sanovGens)
      (sanovSignEquiv (genusZeroEquivFreeGroup 2 (peripheral 0 3 (1 : Fin 2).castSucc))) = _
    rw [genusZeroEquivFreeGroup_peripheral_castSucc]
    simp [sanovSignEquiv, Fuchsian.sanovB_def]
  have hp2 : cuspedPantsRep (peripheral 0 3 2) =
      sl2zToPSL2R (Fuchsian.sanovMatB * Fuchsian.sanovMatA⁻¹) := by
    change (FreeGroup.lift Fuchsian.sanovGens)
      (sanovSignEquiv (genusZeroEquivFreeGroup 2 (peripheral 0 3 (Fin.last 2)))) = _
    rw [genusZeroEquivFreeGroup_peripheral_last, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp [sanovSignEquiv, Fuchsian.sanovA_def, Fuchsian.sanovB_def]
  have hpar0 : Matrix.ProjectiveSpecialLinearGroup.IsParabolic
      (cuspedPantsRep (peripheral 0 3 0)) := by
    rw [hp0]
    refine isParabolic_sl2z_of_trace_sq_eq_four ?_ ?_ ?_
    · simp [Fuchsian.sanovMatA_coe]
    · intro h; have := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
      simp [Fuchsian.sanovMatA_coe] at this
    · intro h; have := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
      simp [Fuchsian.sanovMatA_coe] at this
  have hpar1 : Matrix.ProjectiveSpecialLinearGroup.IsParabolic
      (cuspedPantsRep (peripheral 0 3 1)) := by
    rw [hp1]
    refine isParabolic_sl2z_of_trace_sq_eq_four ?_ ?_ ?_
    · rw [Fuchsian.sanovMatB_inv_coe]; norm_num
    · intro h
      have h10 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0) h
      rw [Fuchsian.sanovMatB_inv_coe] at h10; simp at h10
    · intro h
      have h00 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
      rw [Fuchsian.sanovMatB_inv_coe] at h00; simp at h00
  have hpar2 : Matrix.ProjectiveSpecialLinearGroup.IsParabolic
      (cuspedPantsRep (peripheral 0 3 2)) := by
    rw [hp2]
    refine isParabolic_sl2z_of_trace_sq_eq_four ?_ ?_ ?_
    · rw [Matrix.SpecialLinearGroup.coe_mul, Fuchsian.sanovMatB_coe, Fuchsian.sanovMatA_inv_coe]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro h
      have h01 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
      rw [Matrix.SpecialLinearGroup.coe_mul, Fuchsian.sanovMatB_coe, Fuchsian.sanovMatA_inv_coe]
        at h01
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    · intro h
      have h01 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
      rw [Matrix.SpecialLinearGroup.coe_mul, Fuchsian.sanovMatB_coe, Fuchsian.sanovMatA_inv_coe]
        at h01
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  refine ⟨hinj, hrng ▸ Fuchsian.sanovSubgroup_discreteTopology, fun j ↦ ?_⟩
  have hparj : Matrix.ProjectiveSpecialLinearGroup.IsParabolic
      (cuspedPantsRep (peripheral 0 3 j)) :=
    match j with
    | ⟨0, _⟩ => hpar0
    | ⟨1, _⟩ => hpar1
    | ⟨2, _⟩ => hpar2
    | ⟨n + 3, h⟩ => (by omega : False).elim
  have hnhyp : ¬ TauCeti.UpperHalfPlane.IsHyperbolic (cuspedPantsRep (peripheral 0 3 j)) := by
    rw [TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic]
    exact hparj.not_isHyperbolic
  have htl : Matrix.ProjectiveSpecialLinearGroup.translationLength
      (cuspedPantsRep (peripheral 0 3 j)) = 0 :=
    TauCeti.UpperHalfPlane.translationLength_eq_zero_of_not_isHyperbolic hnhyp
  have hLj : (![0, 0, 0] : Fin 3 → ℝ) j = 0 :=
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨n + 3, h⟩ => (by omega : False).elim
  rw [hLj]
  exact ⟨htl, fun _ ↦ hparj, fun hpos ↦ (lt_irrefl (0 : ℝ) hpos).elim⟩

/-- The bordered Fuchsian character space `BorderedCharacterSpace 0 3 ![0, 0, 0]` is nonempty. -/
theorem nonempty_borderedCharacterSpace_zero_three :
    Nonempty (BorderedCharacterSpace 0 3 ![0, 0, 0]) :=
  ⟨⟨Quotient.mk _ cuspedPantsRep, isBorderedFuchsianRep_cuspedPantsRep⟩⟩

/-- Endomorphism of `Orientable 1 1` realizing the elliptic hyperelliptic involution `a₀ ↦ a₀⁻¹`,
`b₀ ↦ b₀⁻¹`, `p₀ ↦ (a₀ * b₀) * p₀ * (a₀ * b₀)⁻¹`. -/
def puncturedTorusInvolutionHom : Orientable 1 1 →* Orientable 1 1 :=
  lift (fun _ ↦ (a 1 1 0)⁻¹) (fun _ ↦ (b 1 1 0)⁻¹)
    (fun _ ↦ (a 1 1 0 * b 1 1 0) * peripheral 1 1 0 * (a 1 1 0 * b 1 1 0)⁻¹) (by
      have hrel := orientableWord_a_b_peripheral 1 1
      simp only [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one] at hrel ⊢
      calc ((a 1 1 0)⁻¹⁻¹ * (b 1 1 0)⁻¹⁻¹ * (a 1 1 0)⁻¹ * (b 1 1 0)⁻¹) *
            (a 1 1 0 * b 1 1 0 * peripheral 1 1 0 * (a 1 1 0 * b 1 1 0)⁻¹)
          = a 1 1 0 * b 1 1 0 *
              ((a 1 1 0)⁻¹ * (b 1 1 0)⁻¹ * a 1 1 0 * b 1 1 0 * peripheral 1 1 0) *
              (a 1 1 0 * b 1 1 0)⁻¹ := by group
        _ = 1 := by rw [hrel]; group)

private lemma puncturedTorusInvolutionHom_comp_self :
    puncturedTorusInvolutionHom.comp puncturedTorusInvolutionHom = MonoidHom.id _ := by
  have hrel := orientableWord_a_b_peripheral 1 1
  simp only [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one] at hrel
  have hp : (a 1 1 0)⁻¹ * (b 1 1 0)⁻¹ * a 1 1 0 * b 1 1 0 = (peripheral 1 1 0)⁻¹ :=
    eq_inv_of_mul_eq_one_left hrel
  refine Orientable.hom_ext (fun i ↦ by fin_cases i; simp [puncturedTorusInvolutionHom])
    (fun i ↦ by fin_cases i; simp [puncturedTorusInvolutionHom]) (fun j ↦ ?_)
  fin_cases j
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, puncturedTorusInvolutionHom,
    lift_peripheral, map_mul, map_inv, lift_a, lift_b]
  calc (a 1 1 0)⁻¹ * (b 1 1 0)⁻¹ *
        (a 1 1 0 * b 1 1 0 * peripheral 1 1 0 * (a 1 1 0 * b 1 1 0)⁻¹) *
        ((a 1 1 0)⁻¹ * (b 1 1 0)⁻¹)⁻¹
      = ((a 1 1 0)⁻¹ * (b 1 1 0)⁻¹ * a 1 1 0 * b 1 1 0) * peripheral 1 1 0 *
          ((a 1 1 0)⁻¹ * (b 1 1 0)⁻¹ * a 1 1 0 * b 1 1 0)⁻¹ := by group
    _ = peripheral 1 1 0 := by rw [hp]; group

/-- Involutive automorphism of `Orientable 1 1` lifting the punctured-torus elliptic involution. -/
def puncturedTorusInvolutionAut : MulAut (Orientable 1 1) :=
  MonoidHom.toMulEquiv puncturedTorusInvolutionHom puncturedTorusInvolutionHom
    puncturedTorusInvolutionHom_comp_self puncturedTorusInvolutionHom_comp_self

/-- The central order-`2` elliptic involution class in `PureMappingClassGroup 1 1`. -/
def puncturedTorusInvolution : PureMappingClassGroup 1 1 :=
  ⟨MulAut.outAutMk (Orientable 1 1) puncturedTorusInvolutionAut, by
    let xOut : orientedPeripheralOuterSubgroup 1 1 :=
      ⟨MulAut.outAutMk (Orientable 1 1) puncturedTorusInvolutionAut,
        ⟨puncturedTorusInvolutionAut, ⟨1, fun _ ↦ a 1 1 0 * b 1 1 0, fun j ↦ by
          fin_cases j; simp [puncturedTorusInvolutionAut, puncturedTorusInvolutionHom]⟩, rfl⟩⟩
    exact ⟨xOut, Subsingleton.elim (boundaryPermHom 1 1 xOut) 1, rfl⟩⟩

/-- `puncturedTorusInvolution` has exact multiplicative order `2` in
`PureMappingClassGroup 1 1`. -/
theorem orderOf_puncturedTorusInvolution :
    orderOf puncturedTorusInvolution = 2 := by
  refine orderOf_eq_prime ?_ ?_
  · apply Subtype.ext
    change (MulAut.outAutMk (Orientable 1 1) puncturedTorusInvolutionAut) ^ 2 = 1
    rw [← map_pow]
    have hsq : puncturedTorusInvolutionAut ^ 2 = 1 :=
      DFunLike.ext _ _ fun x ↦ by
        simpa [sq, puncturedTorusInvolutionAut] using
          DFunLike.congr_fun puncturedTorusInvolutionHom_comp_self x
    rw [hsq, map_one]
  · intro h1
    have hout : MulAut.outAutMk (Orientable 1 1) puncturedTorusInvolutionAut = 1 :=
      congrArg Subtype.val h1
    obtain ⟨u, hu⟩ := MulAut.outAutMk_eq_iff.mp (hout.trans (map_one _).symm)
    have ha := congrArg (cappedHomologyHom 1 1) (hu (a 1 1 0))
    simp only [MulAut.one_apply, cappedHomologyHom_conj, puncturedTorusInvolutionAut,
      MonoidHom.toMulEquiv_apply, puncturedTorusInvolutionHom,
      lift_a, map_inv, cappedHomologyHom_a] at ha
    have hadd := congrArg
      (fun v : Multiplicative (Fin 1 ⊕ Fin 1 → ℤ) ↦ Multiplicative.toAdd v (.inl 0)) ha
    simp at hadd

/-- Integral Sanov lift `Orientable 0 3 →* SL(2, ℤ)` of `cuspedPantsRep`. -/
def cuspedPantsMatRep : Orientable 0 3 →* SL(2, ℤ) :=
  (FreeGroup.lift ![Fuchsian.sanovMatA, Fuchsian.sanovMatB]).comp
    (sanovSignEquiv.toMonoidHom.comp (genusZeroEquivFreeGroup 2).toMonoidHom)

/-- Peripheral evaluation `cuspedPantsMatRep (peripheral 0 3 0) = Matrix.of ![![1, 2], ![0, 1]]`. -/
theorem cuspedPantsMatRep_peripheral_zero :
    (cuspedPantsMatRep (peripheral 0 3 0) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, 2], ![0, 1]] := by
  have h : cuspedPantsMatRep (peripheral 0 3 0) = Fuchsian.sanovMatA := by
    change (FreeGroup.lift ![Fuchsian.sanovMatA, Fuchsian.sanovMatB])
      (sanovSignEquiv (genusZeroEquivFreeGroup 2 (peripheral 0 3 (0 : Fin 2).castSucc))) = _
    rw [genusZeroEquivFreeGroup_peripheral_castSucc]; simp [sanovSignEquiv]
  rw [h, Fuchsian.sanovMatA_coe]

/-- Peripheral evaluation
`cuspedPantsMatRep (peripheral 0 3 1) = Matrix.of ![![1, 0], ![-2, 1]]`. -/
theorem cuspedPantsMatRep_peripheral_one :
    (cuspedPantsMatRep (peripheral 0 3 1) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, 0], ![-2, 1]] := by
  have h : cuspedPantsMatRep (peripheral 0 3 1) = Fuchsian.sanovMatB⁻¹ := by
    change (FreeGroup.lift ![Fuchsian.sanovMatA, Fuchsian.sanovMatB])
      (sanovSignEquiv (genusZeroEquivFreeGroup 2 (peripheral 0 3 (1 : Fin 2).castSucc))) = _
    rw [genusZeroEquivFreeGroup_peripheral_castSucc]; simp [sanovSignEquiv]
  rw [h, Fuchsian.sanovMatB_inv_coe]

/-- Projecting `cuspedPantsMatRep` to `PSL(2, ℝ)` recovers `cuspedPantsRep`. -/
theorem pslProj_comp_cuspedPantsMatRep :
    (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).comp cuspedPantsMatRep) =
      cuspedPantsRep := by
  have hfg : (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).comp
        (FreeGroup.lift ![Fuchsian.sanovMatA, Fuchsian.sanovMatB])) =
      FreeGroup.lift Fuchsian.sanovGens := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i
    · simp [Fuchsian.sanovGens_def, Fuchsian.sanovA_def, sl2zToPSL2R_apply]
    · simp [Fuchsian.sanovGens_def, Fuchsian.sanovB_def, sl2zToPSL2R_apply]
  refine DFunLike.ext _ _ fun x ↦ ?_
  exact DFunLike.congr_fun hfg (sanovSignEquiv (genusZeroEquivFreeGroup 2 x))

private lemma sl2z_det_fin_two (C : SL(2, ℤ)) :
    C.1 0 0 * C.1 1 1 - C.1 0 1 * C.1 1 0 = 1 := by
  have h := C.det_coe
  rwa [Matrix.det_fin_two] at h

private lemma sl2z_inv_coe (C : SL(2, ℤ)) :
    ((C⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![C.1 1 1, -C.1 0 1], ![-C.1 1 0, C.1 0 0]] := by
  have hdet := sl2z_det_fin_two C
  let Cinv : SL(2, ℤ) := ⟨Matrix.of ![![C.1 1 1, -C.1 0 1], ![-C.1 1 0, C.1 0 0]], by
    rw [Matrix.det_fin_two]; simp; linarith⟩
  have hmul : C * Cinv = 1 := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    fin_cases i <;> fin_cases j <;>
      { simp [Cinv, Matrix.mul_apply, Fin.sum_univ_two]; linarith }
  rw [inv_eq_of_mul_eq_one_right hmul]

private lemma dvd_two_cuspedPantsMatRep_zero_one (x : Orientable 0 3) :
    2 ∣ (cuspedPantsMatRep x : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
  let Γ2 : Subgroup SL(2, ℤ) :=
    { carrier := { M | ∀ i j, 2 ∣ (M.1 - 1) i j }
      one_mem' := fun i j ↦ by simp
      mul_mem' := fun {M N} hM hN i j ↦ by
        have key : M.1 * N.1 - 1 = (M.1 - 1) * N.1 + (N.1 - 1) := by
          rw [sub_mul, one_mul, sub_add_sub_cancel]
        rw [Matrix.SpecialLinearGroup.coe_mul, key, Matrix.add_apply, Matrix.mul_apply]
        exact dvd_add (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hM i k) _) (hN i j)
      inv_mem' := fun {M} hM i j ↦ by
        have h00 := hM 0 0; have h01 := hM 0 1; have h10 := hM 1 0; have h11 := hM 1 1
        rw [sl2z_inv_coe]
        fin_cases i <;> fin_cases j <;> simp at h00 h01 h10 h11 ⊢ <;> omega }
  have hmem : ∀ w : FreeGroup (Fin 2),
      FreeGroup.lift ![Fuchsian.sanovMatA, Fuchsian.sanovMatB] w ∈ Γ2 := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact Γ2.one_mem
    | of i =>
      rw [FreeGroup.lift_apply_of]
      fin_cases i <;> intro a₀ b₀ <;> fin_cases a₀ <;> fin_cases b₀ <;>
        simp [Fuchsian.sanovMatA_coe, Fuchsian.sanovMatB_coe]
    | inv_of i _ =>
      rw [map_inv, FreeGroup.lift_apply_of]
      apply Γ2.inv_mem
      fin_cases i <;> intro a₀ b₀ <;> fin_cases a₀ <;> fin_cases b₀ <;>
        simp [Fuchsian.sanovMatA_coe, Fuchsian.sanovMatB_coe]
    | mul _ _ hu hv =>
      rw [map_mul]
      exact Γ2.mul_mem hu hv
  have hx := hmem (sanovSignEquiv (genusZeroEquivFreeGroup 2 x)) 0 1
  simpa [cuspedPantsMatRep] using hx

/-- **Nielsen's theorem on the pair of pants**: the pure orientation-preserving mapping class
group `PureMappingClassGroup 0 3` of a three-holed sphere is trivial. -/
instance instSubsingletonPureMappingClassGroupZeroThree :
    Subsingleton (PureMappingClassGroup 0 3) := by
  refine subsingleton_of_forall_eq 1 fun γ ↦ ?_
  rcases γ with ⟨xOut, hx⟩
  obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective (Orientable 0 3) xOut
  obtain ⟨c₀, hc₀⟩ := exists_conj_peripheral_of_mem_pureMappingClassSubgroup hx rfl 0
  obtain ⟨c₁, hc₁⟩ := exists_conj_peripheral_of_mem_pureMappingClassSubgroup hx rfl 1
  obtain ⟨c₂, hc₂⟩ := exists_conj_peripheral_of_mem_pureMappingClassSubgroup hx rfl 2
  have hinj : Function.Injective cuspedPantsMatRep := by
    intro u v huv
    apply isBorderedFuchsianRep_cuspedPantsRep.1
    rw [← pslProj_comp_cuspedPantsMatRep]
    simp [huv]
  have hp0 : cuspedPantsMatRep (peripheral 0 3 0) = Fuchsian.sanovMatA :=
    Subtype.ext (cuspedPantsMatRep_peripheral_zero.trans Fuchsian.sanovMatA_coe.symm)
  have hp1 : cuspedPantsMatRep (peripheral 0 3 1) = Fuchsian.sanovMatB⁻¹ :=
    Subtype.ext (cuspedPantsMatRep_peripheral_one.trans Fuchsian.sanovMatB_inv_coe.symm)
  have hp2_rel : peripheral 0 3 0 * peripheral 0 3 1 * peripheral 0 3 2 = 1 := by
    have hrel := orientableWord_a_b_peripheral 0 3
    simpa [orientableWord_def, List.ofFn_succ, List.ofFn_zero, mul_assoc] using hrel
  have hp2_inv : (peripheral 0 3 2)⁻¹ = peripheral 0 3 0 * peripheral 0 3 1 := by
    calc (peripheral 0 3 2)⁻¹
        = (peripheral 0 3 0 * peripheral 0 3 1 * peripheral 0 3 2) * (peripheral 0 3 2)⁻¹ := by
          rw [hp2_rel, one_mul]
      _ = peripheral 0 3 0 * peripheral 0 3 1 := by group
  let ψ₁ : MulAut (Orientable 0 3) := MulAut.conj c₀⁻¹ * φ
  have hψ₁0 : ψ₁ (peripheral 0 3 0) = peripheral 0 3 0 := by
    change c₀⁻¹ * φ (peripheral 0 3 0) * c₀⁻¹⁻¹ = _; rw [hc₀]; group
  have hψ₁1 : ψ₁ (peripheral 0 3 1) = (c₀⁻¹ * c₁) * peripheral 0 3 1 * (c₀⁻¹ * c₁)⁻¹ := by
    change c₀⁻¹ * φ (peripheral 0 3 1) * c₀⁻¹⁻¹ = _; rw [hc₁]; group
  have hψ₁2_inv : ψ₁ (peripheral 0 3 2)⁻¹ =
      (c₀⁻¹ * c₂) * (peripheral 0 3 2)⁻¹ * (c₀⁻¹ * c₂)⁻¹ := by
    rw [map_inv]; change (c₀⁻¹ * φ (peripheral 0 3 2) * c₀⁻¹⁻¹)⁻¹ = _; rw [hc₂]; group
  let C₁ : SL(2, ℤ) := cuspedPantsMatRep (c₀⁻¹ * c₁)
  let D₁ : SL(2, ℤ) := cuspedPantsMatRep (c₀⁻¹ * c₂)
  have hmat_eq :
      D₁ * (Fuchsian.sanovMatA * Fuchsian.sanovMatB⁻¹) * D₁⁻¹ =
        Fuchsian.sanovMatA * (C₁ * Fuchsian.sanovMatB⁻¹ * C₁⁻¹) := by
    have h1 : ψ₁ (peripheral 0 3 2)⁻¹ = ψ₁ (peripheral 0 3 0) * ψ₁ (peripheral 0 3 1) := by
      rw [hp2_inv, map_mul]
    rw [hψ₁2_inv, hψ₁0, hψ₁1] at h1
    have h2 := congrArg cuspedPantsMatRep h1
    simpa only [map_mul, map_inv, hp2_inv, hp0, hp1, C₁, D₁, mul_assoc] using h2
  have hz_sq : C₁.1 1 1 ^ 2 = 1 := by
    have htr := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ).trace) hmat_eq
    have hdetD := sl2z_det_fin_two D₁
    have hdetC := sl2z_det_fin_two C₁
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, sl2z_inv_coe D₁,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, sl2z_inv_coe C₁,
      Fuchsian.sanovMatA_coe, Fuchsian.sanovMatB_inv_coe] at htr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at htr
    nlinarith
  obtain ⟨k, hk⟩ := dvd_two_cuspedPantsMatRep_zero_one (c₀⁻¹ * c₁)
  have hk' : C₁.1 0 1 = 2 * k := hk
  let m : ℤ := -(k * C₁.1 1 1)
  let ψ₂ : MulAut (Orientable 0 3) := MulAut.conj (peripheral 0 3 0 ^ m) * ψ₁
  have hψ₂0 : ψ₂ (peripheral 0 3 0) = peripheral 0 3 0 := by
    change peripheral 0 3 0 ^ m * ψ₁ (peripheral 0 3 0) * (peripheral 0 3 0 ^ m)⁻¹ = _
    rw [hψ₁0]
    have hcomm : Commute (peripheral 0 3 0 ^ m) (peripheral 0 3 0) :=
      (Commute.refl (peripheral 0 3 0)).zpow_left m
    rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
  let c' : Orientable 0 3 := peripheral 0 3 0 ^ m * (c₀⁻¹ * c₁)
  have hψ₂1 : ψ₂ (peripheral 0 3 1) = c' * peripheral 0 3 1 * c'⁻¹ := by
    change peripheral 0 3 0 ^ m * ψ₁ (peripheral 0 3 1) * (peripheral 0 3 0 ^ m)⁻¹ = _
    rw [hψ₁1]; simp only [c']; group
  let C₂ : SL(2, ℤ) := cuspedPantsMatRep c'
  have hC₂_eq : C₂ = Fuchsian.sanovMatA ^ m * C₁ := by
    simp [C₂, c', map_mul, map_zpow, hp0, C₁]
  have hC₂_01 : C₂.1 0 1 = 0 := by
    rw [hC₂_eq, Matrix.SpecialLinearGroup.coe_mul, Fuchsian.sanovMatA_zpow_coe]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    dsimp [m]
    calc 1 * C₁.1 0 1 + 2 * -(k * C₁.1 1 1) * C₁.1 1 1
        = 2 * k * (1 - C₁.1 1 1 ^ 2) := by rw [hk']; ring
      _ = 0 := by rw [hz_sq]; ring
  have hC₂_11 : C₂.1 1 1 = C₁.1 1 1 := by
    rw [hC₂_eq, Matrix.SpecialLinearGroup.coe_mul, Fuchsian.sanovMatA_zpow_coe]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hC₂_00 : C₂.1 0 0 = C₁.1 1 1 := by
    have hdet := sl2z_det_fin_two C₂
    rw [hC₂_01, hC₂_11, zero_mul, sub_zero] at hdet
    calc C₂.1 0 0 = (C₂.1 0 0 * C₁.1 1 1) * C₁.1 1 1 := by
          rw [mul_assoc, ← sq, hz_sq, mul_one]
      _ = C₁.1 1 1 := by rw [hdet, one_mul]
  have hconjB : C₂ * Fuchsian.sanovMatB⁻¹ * C₂⁻¹ = Fuchsian.sanovMatB⁻¹ := by
    have hz_mul : C₁.1 1 1 * C₁.1 1 1 = 1 := by simpa [sq] using hz_sq
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      sl2z_inv_coe C₂, Fuchsian.sanovMatB_inv_coe]
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hC₂_00, hC₂_01, hC₂_11, hz_mul]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hC₂_00, hC₂_01, hC₂_11]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hC₂_00, hC₂_01, hC₂_11]; nlinarith [hz_sq]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hC₂_00, hC₂_01, hC₂_11, hz_mul]
  have hψ₂_p1 : cuspedPantsMatRep (ψ₂ (peripheral 0 3 1)) =
      cuspedPantsMatRep (peripheral 0 3 1) := by
    rw [hψ₂1, map_mul, map_mul, map_inv, hp1]; exact hconjB
  have hψ₂_p2 : cuspedPantsMatRep (ψ₂ (peripheral 0 3 2)) =
      cuspedPantsMatRep (peripheral 0 3 2) := by
    apply inv_injective
    rw [← map_inv cuspedPantsMatRep, ← map_inv ψ₂, hp2_inv, map_mul, map_mul, hψ₂0, hψ₂_p1,
      ← map_mul, ← hp2_inv, map_inv]
  have hhom : cuspedPantsMatRep.comp ψ₂.toMonoidHom = cuspedPantsMatRep :=
    Orientable.hom_ext (fun i ↦ i.elim0) (fun i ↦ i.elim0) fun j ↦ by
      fin_cases j
      · simp [hψ₂0]
      · exact hψ₂_p1
      · exact hψ₂_p2
  have hψ₂_id : ψ₂ = 1 := by
    ext x; exact hinj (DFunLike.congr_fun hhom x)
  have hout_eq : MulAut.outAutMk (Orientable 0 3) φ = MulAut.outAutMk (Orientable 0 3) ψ₂ := by
    have hrel_φ : ∀ x, ψ₂ x = (peripheral 0 3 0 ^ m * c₀⁻¹) * φ x *
        (peripheral 0 3 0 ^ m * c₀⁻¹)⁻¹ := by
      intro x
      change peripheral 0 3 0 ^ m * (c₀⁻¹ * φ x * c₀⁻¹⁻¹) * (peripheral 0 3 0 ^ m)⁻¹ = _
      group
    exact MulAut.outAutMk_eq_iff.mpr ⟨peripheral 0 3 0 ^ m * c₀⁻¹, hrel_φ⟩
  apply Subtype.ext
  change MulAut.outAutMk (Orientable 0 3) φ = 1
  rw [hout_eq, hψ₂_id, map_one]

/-- **Length-coordinate scaling rigidity**: if rescaling the `i`-th Fenchel--Nielsen length
coordinate by `a : ℝ` preserves cuff hyperbolic translation lengths for the same cuff and
holonomy point, then `a = 1`. -/
theorem eq_one_of_cuffLength_rescale {g n : ℕ} {L : Fin n → ℝ}
    {x y : PaperLib.Teichmuller.FenchelNielsenSpace (PaperLib.Teichmuller.moduliComplexDim g n)}
    {cuffs : Fin (PaperLib.Teichmuller.moduliComplexDim g n) → Orientable g n}
    {hol₁ hol₂ : PaperLib.Teichmuller.FenchelNielsenSpace
        (PaperLib.Teichmuller.moduliComplexDim g n) →
      BorderedCharacterSpace g n L}
    {i : Fin (PaperLib.Teichmuller.moduliComplexDim g n)} {a : ℝ}
    (hx : ∀ ρ : Orientable g n →* PSL(2, ℝ),
      Quotient.mk (psl2ConjSetoid _) ρ = (hol₁ x).1 →
      Matrix.ProjectiveSpecialLinearGroup.translationLength (ρ (cuffs i)) = x.1.1 i)
    (hy : ∀ ρ : Orientable g n →* PSL(2, ℝ),
      Quotient.mk (psl2ConjSetoid _) ρ = (hol₂ y).1 →
      Matrix.ProjectiveSpecialLinearGroup.translationLength (ρ (cuffs i)) = y.1.1 i)
    (hhol : hol₁ x = hol₂ y) (hscale : y.1.1 i = a * x.1.1 i) :
    a = 1 := by
  obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (hol₁ x).1
  have h1 := hx ρ hρ
  have h2 := hy ρ (hρ.trans (congrArg Subtype.val hhol))
  have hxpos : 0 < x.1.1 i := x.2 i
  have heq : a * x.1.1 i = 1 * x.1.1 i := by linarith
  exact mul_right_cancel₀ hxpos.ne' heq

end ConcreteWitnesses

end Fuchsian

end
