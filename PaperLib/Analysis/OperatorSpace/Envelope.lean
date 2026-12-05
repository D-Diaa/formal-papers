module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# $C^*$-Covers, Minimal $C^*$-Covers ($C^*$-Envelopes), and Boundary Representations

This module develops $C^*$-covers, minimal $C^*$-covers ($C^*$-envelopes), boundary
representations, boundary characters, and the Shilov boundary ideal for concrete operator systems
`S ≤ A` under standard Lean axioms, together with `[Nontrivial]` positive and negative witnesses.
For commuting selfadjoint tuples and spectral/polynomial function systems, see
`PaperLib.Analysis.OperatorSpace.CommutingTupleEnvelope`.

## Main declarations

- `Submodule.toCStarGen`, `Submodule.IsCStarCover`, `Submodule.IsMinimalCStarCover`,
  `Submodule.IsMinimalCStarCover.unique_starAlgEquiv`, `Submodule.IsMinimalCStarCover.of_isUCOIso`.
- `WeakDual.CharacterSpace.toRep`, `Submodule.IsBoundaryRep`, `Submodule.IsBoundaryCharacter`,
  `Submodule.isBoundaryCharacter_iff_isBoundaryRep`,
  `Submodule.isBoundaryRep_iff_exists_isBoundaryCharacter_of_comm`,
  `Submodule.shilovBoundaryIdeal`, `Submodule.shilovBoundaryIdeal_eq_iInf_character_of_comm`.
- `Submodule.isMinimalCStarCover_top_complex`,
  `Submodule.exists_isUCOEmbedding_not_isCStarCover_fin_two`,
  `Submodule.isBoundaryRep_id_clm_fin_two`.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open StarSubalgebra (cstarGen cstarGen_def isClosed_cstarGen subset_cstarGen cstarGen_le_iff)
open TauCeti (stateSpace)
open WeakDual (characterSpace)

/-! ### Private Helpers -/

private def cstarMatrixMapStarHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (k : ℕ)
    (f : A →⋆ₐ[ℂ] B) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) B where
  toFun M := M.map f
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_mul' _ _ := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply, map_star]

private lemma cstarMatrixMapStarHom_inj {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {k : ℕ}
    {f : A →⋆ₐ[ℂ] B} (hf : Function.Injective f) :
    Function.Injective (cstarMatrixMapStarHom k f) := fun _ _ h ↦ by
  ext i j; exact hf (congrArg (fun Z : CStarMatrix (Fin k) (Fin k) B ↦ Z i j) h)

private def charToStarAlgHom {B : Type*} [CStarAlgebra B] (χ : characterSpace ℂ B) :
    B →⋆ₐ[ℂ] ℂ where
  toFun := χ
  map_one' := map_one χ
  map_mul' := map_mul χ
  map_zero' := map_zero χ
  map_add' := map_add χ
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' := map_star χ

private def starAlgHomToChar {B : Type*} [CStarAlgebra B] (f : B →⋆ₐ[ℂ] ℂ) :
    characterSpace ℂ B := WeakDual.CharacterSpace.equivAlgHom.symm f.toAlgHom

private lemma starAlgHom_ext_of_cstarGen_eq_top {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    {s : Set B} (hs : cstarGen s = ⊤) {f g : B →⋆ₐ[ℂ] C}
    (h : ∀ x ∈ s, f x = g x) : f = g := by
  let E : StarSubalgebra ℂ B :=
    { carrier := {b : B | f b = g b}
      mul_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_mul] at *; rw [hx, hy]
      add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_add] at *; rw [hx, hy]
      algebraMap_mem' := fun _ ↦ by simp only [Set.mem_ofPred_eq, AlgHomClass.commutes]
      star_mem' := fun hx ↦ by simp only [Set.mem_ofPred_eq, map_star] at *; rw [hx] }
  have hle : (⊤ : StarSubalgebra ℂ B) ≤ E :=
    hs ▸ (cstarGen_le_iff (T := E) (isClosed_eq (map_continuous f) (map_continuous g))).mpr h
  exact StarAlgHom.ext fun b ↦ hle StarSubalgebra.mem_top

private lemma cstarGen_eq_top_of_closed_subalgebra {B : Type*} [CStarAlgebra B] {s : Set B}
    (h : ∀ T : StarSubalgebra ℂ B, IsClosed (T : Set B) → s ⊆ (T : Set B) → T = ⊤) :
    cstarGen s = ⊤ :=
  eq_top_iff.mpr (le_of_eq (h (cstarGen s) (isClosed_cstarGen s) (subset_cstarGen s)).symm)

private lemma nonneg_map_cstarMatrix_of_pos_complex {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (ψ : B →ₗ[ℂ] ℂ) (hψ : ∀ b : B, 0 ≤ b → 0 ≤ ψ b)
    {k : ℕ} {M : CStarMatrix (Fin k) (Fin k) B} (hM : 0 ≤ M) : 0 ≤ M.map ψ := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
  have heq : (∑ i : Fin k, ∑ j : Fin k, star (v i) * (M.map ψ) i j * v j) =
      ψ (∑ i : Fin k, ∑ j : Fin k, star (v i • (1 : B)) * M i j * (v j • (1 : B))) := by
    simp only [map_sum, star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, map_smul, smul_eq_mul, CStarMatrix.map_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact heq ▸ hψ _ (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (fun i ↦ v i • (1 : B)))

private def vectorPLM {B H : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : B →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun c ↦ ⟪ξ, π c ξ⟫_ℂ
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun c a ↦ by
        rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    fun c hc ↦ by
      obtain ⟨d, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc
      change 0 ≤ ⟪ξ, π (star d * d) ξ⟫_ℂ
      rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp

/-! ### Section 1: $C^*$-Covers, Minimal $C^*$-Covers, Boundary Representations, Shilov Ideal -/

namespace Submodule

section ToCStarGen
variable {A : Type*} [CStarAlgebra A]
/-- Canonical inclusion of `S ≤ A` into `StarSubalgebra.cstarGen (S : Set A)`. -/
def toCStarGen (S : Submodule ℂ A) : S →ₗ[ℂ] cstarGen (S : Set A) where
  toFun x := ⟨x.1, subset_cstarGen (S : Set A) x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem coe_toCStarGen (S : Submodule ℂ A) (x : S) :
    ((S.toCStarGen x : cstarGen (S : Set A)) : A) = x := rfl

theorem toCStarGen_injective (S : Submodule ℂ A) : Function.Injective S.toCStarGen :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : cstarGen (S : Set A) ↦ (z : A)) h)
end ToCStarGen

section CStarCover
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A unital $\mathbb{C}$-linear map `κ : S →ₗ[ℂ] B` is a **$C^*$-cover** if `κ` is a UCO
embedding whose image generates `B` as a $C^*$-algebra. -/
def IsCStarCover (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S) {B : Type*}
    [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (κ : S →ₗ[ℂ] B) : Prop :=
  S.IsUCOEmbedding hS κ ∧ cstarGen (Set.range κ) = ⊤

@[simp, grind =] theorem isCStarCover_def (S : Submodule ℂ A)
  (hS : PaperLib.Submodule.IsOperatorSystem S)
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (κ : S →ₗ[ℂ] B) :
    S.IsCStarCover hS κ ↔ S.IsUCOEmbedding hS κ ∧ cstarGen (Set.range κ) = ⊤ := Iff.rfl

theorem IsCStarCover.isUCOEmbedding {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {κ : S →ₗ[ℂ] B}
    (hκ : S.IsCStarCover hS κ) : S.IsUCOEmbedding hS κ := hκ.1

theorem IsCStarCover.cstarGen_eq_top {S : Submodule ℂ A}
    {hS : PaperLib.Submodule.IsOperatorSystem S} {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {κ : S →ₗ[ℂ] B}
    (hκ : S.IsCStarCover hS κ) : cstarGen (Set.range κ) = ⊤ := hκ.2

theorem IsCStarCover.map_one {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {κ : S →ₗ[ℂ] B}
    (hκ : S.IsCStarCover hS κ) : κ ⟨1, hS.one_mem⟩ = 1 := hκ.1.1

theorem IsCStarCover.map_cstarMatrix_nonneg_iff {S : Submodule ℂ A}
    {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {κ : S →ₗ[ℂ] B}
    (hκ : S.IsCStarCover hS κ) (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) S) :
    0 ≤ M.map S.subtype ↔ 0 ≤ M.map κ := hκ.1.2 k M

theorem IsCStarCover.isUCPOn {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {κ : S →ₗ[ℂ] B}
    (hκ : S.IsCStarCover hS κ) : S.IsUCPOn hS κ := hκ.1.isUCPOn

theorem IsCStarCover.injective {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {κ : S →ₗ[ℂ] B}
    (hκ : S.IsCStarCover hS κ) : Function.Injective κ := hκ.1.injective

theorem IsCStarCover.hom_ext {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B C : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C] {κ : S →ₗ[ℂ] B}
    (hκ : S.IsCStarCover hS κ) {f g : B →⋆ₐ[ℂ] C} (h : ∀ x : S, f (κ x) = g (κ x)) : f = g :=
  starAlgHom_ext_of_cstarGen_eq_top hκ.2 fun _ ⟨x, hx⟩ ↦ hx ▸ h x

theorem isCStarCover_toCStarGen (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S) :
    S.IsCStarCover hS S.toCStarGen := by
  let B := cstarGen (S : Set A)
  refine ⟨⟨Subtype.ext rfl, fun k M ↦ ?_⟩,
    cstarGen_eq_top_of_closed_subalgebra fun T hT hs ↦ eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_⟩
  · have hiff := NonUnitalStarAlgHom.map_le_map_iff (cstarMatrixMapStarHom k B.subtype)
      (cstarMatrixMapStarHom_inj Subtype.coe_injective) (x := 0) (y := M.map S.toCStarGen)
    rw [map_zero] at hiff; exact hiff
  · have hcl := (Topology.IsClosedEmbedding.subtypeVal (isClosed_cstarGen _)).isClosedMap _ hT
    obtain ⟨⟨z, hzB⟩, hzT, hzx⟩ := ((cstarGen_le_iff hcl).mpr
      fun y hy ↦ ⟨S.toCStarGen ⟨y, hy⟩, hs ⟨⟨y, hy⟩, rfl⟩, rfl⟩ : B ≤ T.map B.subtype) hx
    exact (show (⟨z, hzB⟩ : B) = ⟨x, hx⟩ from Subtype.ext hzx) ▸ hzT

theorem IsCStarCover.of_isUCOIso {B C : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {S : Submodule ℂ A} {T : Submodule ℂ B} {hS : PaperLib.Submodule.IsOperatorSystem S}
      {hT : PaperLib.Submodule.IsOperatorSystem T}
    {e : S ≃ₗ[ℂ] T} (he : IsUCOIso S T hS hT e) {κ : T →ₗ[ℂ] C}
    (hκ : T.IsCStarCover hT κ) : S.IsCStarCover hS (κ.comp e.toLinearMap) := by
  refine ⟨⟨by simp [he.1, hκ.1.1], fun k M ↦ ?_⟩, ?_⟩
  · rw [show M.map (κ.comp e.toLinearMap) = (M.map e).map κ from by ext i j; rfl,
      ← hκ.1.2 k (M.map e)]
    exact ⟨fun hM ↦ he.2.1 k M hM, fun hM ↦
      (show (M.map e).map (S.subtype.comp e.symm.toLinearMap) = M.map S.subtype from by
        ext i j; simp) ▸ he.2.2 k (M.map e) hM⟩
  · rw [show Set.range (κ.comp e.toLinearMap) = Set.range κ from
      Set.ext fun c ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using hy⟩⟩,
      hκ.2]
end CStarCover

section MinimalCStarCover

/-- A $C^*$-cover `ι : S →ₗ[ℂ] B` is a **minimal $C^*$-cover** ($C^*$-envelope) if every
$C^*$-cover `κ : S →ₗ[ℂ] C` (`C : Type w`) admits `π : C →⋆ₐ[ℂ] B` intertwining `κ` and `ι`. -/
def IsMinimalCStarCover.{u₁, v, w} {A : Type u₁} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
      {B : Type v}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (ι : S →ₗ[ℂ] B) : Prop :=
  S.IsCStarCover hS ι ∧ ∀ (C : Type w) [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (κ : S →ₗ[ℂ] C), S.IsCStarCover hS κ → ∃ π : C →⋆ₐ[ℂ] B, ∀ x : S, π (κ x) = ι x

@[simp, grind =] theorem isMinimalCStarCover_def.{u₁, v, w} {A : Type u₁} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (S : Submodule ℂ A)
      (hS : PaperLib.Submodule.IsOperatorSystem S)
    {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (ι : S →ₗ[ℂ] B) :
    S.IsMinimalCStarCover.{u₁, v, w} hS ι ↔ S.IsCStarCover hS ι ∧
      ∀ (C : Type w) [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (κ : S →ₗ[ℂ] C),
        S.IsCStarCover hS κ → ∃ π : C →⋆ₐ[ℂ] B, ∀ x : S, π (κ x) = ι x := Iff.rfl

theorem IsMinimalCStarCover.isCStarCover.{u₁, v, w} {A : Type u₁} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {S : Submodule ℂ A}
      {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : S →ₗ[ℂ] B}
    (hι : S.IsMinimalCStarCover.{u₁, v, w} hS ι) : S.IsCStarCover hS ι := hι.1

theorem IsMinimalCStarCover.exists_starAlgHom.{u₁, v, w} {A : Type u₁} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {S : Submodule ℂ A}
      {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : S →ₗ[ℂ] B}
    (hι : S.IsMinimalCStarCover.{u₁, v, w} hS ι) (C : Type w) [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (κ : S →ₗ[ℂ] C) (hκ : S.IsCStarCover hS κ) :
    ∃ π : C →⋆ₐ[ℂ] B, ∀ x : S, π (κ x) = ι x := hι.2 C κ hκ

theorem IsMinimalCStarCover.surjective_starAlgHom {A B C : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] {S : Submodule ℂ A}
    {hS : PaperLib.Submodule.IsOperatorSystem S} {ι : S →ₗ[ℂ] B} (hι : S.IsCStarCover hS ι)
      {κ : S →ₗ[ℂ] C}
    (π : C →⋆ₐ[ℂ] B) (hπ : ∀ x : S, π (κ x) = ι x) : Function.Surjective π := by
  have hle : cstarGen (Set.range ι) ≤ π.range :=
    (cstarGen_le_iff (StarAlgHom.isClosed_range π)).mpr fun _ ⟨x, hx⟩ ↦ ⟨κ x, hx ▸ hπ x⟩
  rw [hι.2, top_le_iff] at hle; intro b; have hb : b ∈ π.range := hle ▸ StarSubalgebra.mem_top
  exact hb

/-- **Uniqueness of the $C^*$-envelope**: any two minimal $C^*$-covers of `S ≤ A` are
intertwined by a unique unital $\star$-isomorphism `B₁ ≃⋆ₐ[ℂ] B₂`. -/
theorem IsMinimalCStarCover.unique_starAlgEquiv.{u₁, v₁, v₂} {A : Type u₁} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {S : Submodule ℂ A}
      {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B₁ : Type v₁} [CStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁] {ι₁ : S →ₗ[ℂ] B₁}
    {B₂ : Type v₂} [CStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂] {ι₂ : S →ₗ[ℂ] B₂}
    (h₁ : S.IsMinimalCStarCover.{u₁, v₁, v₂} hS ι₁)
    (h₂ : S.IsMinimalCStarCover.{u₁, v₂, v₁} hS ι₂) :
    ∃! e : B₁ ≃⋆ₐ[ℂ] B₂, ∀ x : S, e (ι₁ x) = ι₂ x := by
  obtain ⟨π₁₂, hπ₁₂⟩ := h₁.2 B₂ ι₂ h₂.1; obtain ⟨π₂₁, hπ₂₁⟩ := h₂.2 B₁ ι₁ h₁.1
  let e : B₁ ≃⋆ₐ[ℂ] B₂ :=
    { toFun := π₂₁
      invFun := π₁₂
      map_mul' := map_mul π₂₁
      map_add' := map_add π₂₁
      map_smul' := map_smul π₂₁
      map_star' := map_star π₂₁
      left_inv := fun b ↦ DFunLike.congr_fun
        (h₁.1.hom_ext (f := π₁₂.comp π₂₁) (g := StarAlgHom.id ℂ B₁) fun x ↦ by
          simp [hπ₂₁ x, hπ₁₂ x]) b
      right_inv := fun b ↦ DFunLike.congr_fun
        (h₂.1.hom_ext (f := π₂₁.comp π₁₂) (g := StarAlgHom.id ℂ B₂) fun x ↦ by
          simp [hπ₁₂ x, hπ₂₁ x]) b }
  exact ⟨e, hπ₂₁, fun e' he' ↦ StarAlgEquiv.ext fun b ↦ DFunLike.congr_fun
    (h₁.1.hom_ext (f := e'.toStarAlgHom) (g := e.toStarAlgHom)
      fun x ↦ (he' x).trans (hπ₂₁ x).symm) b⟩

theorem IsMinimalCStarCover.of_isUCOIso.{u₁, u₂, v, w} {A : Type u₁} {B : Type u₂}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {S : Submodule ℂ A} {T : Submodule ℂ B}
      {hS : PaperLib.Submodule.IsOperatorSystem S}
    {hT : PaperLib.Submodule.IsOperatorSystem T} {e : S ≃ₗ[ℂ] T} (he : IsUCOIso S T hS hT e)
      {C : Type v}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] {ι : T →ₗ[ℂ] C}
    (hι : T.IsMinimalCStarCover.{u₂, v, w} hT ι) :
    S.IsMinimalCStarCover.{u₁, v, w} hS (ι.comp e.toLinearMap) := by
  refine ⟨hι.1.of_isUCOIso he, fun D _ _ _ κ hκ ↦ ?_⟩
  obtain ⟨π, hπ⟩ := hι.2 D (κ.comp e.symm.toLinearMap) (hκ.of_isUCOIso he.symm)
  exact ⟨π, fun x ↦ by simpa using hπ (e x)⟩

theorem IsUCOIso.isMinimalCStarCover_iff.{u₁, u₂, v, w} {A : Type u₁} {B : Type u₂}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {S : Submodule ℂ A} {T : Submodule ℂ B}
      {hS : PaperLib.Submodule.IsOperatorSystem S}
    {hT : PaperLib.Submodule.IsOperatorSystem T} {e : S ≃ₗ[ℂ] T} (he : IsUCOIso S T hS hT e)
      {C : Type v}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] {ι : T →ₗ[ℂ] C} :
    S.IsMinimalCStarCover.{u₁, v, w} hS (ι.comp e.toLinearMap) ↔
      T.IsMinimalCStarCover.{u₂, v, w} hT ι :=
  ⟨fun h ↦ (show (ι.comp e.toLinearMap).comp e.symm.toLinearMap = ι from by ext x; simp) ▸
    h.of_isUCOIso he.symm, fun h ↦ h.of_isUCOIso he⟩
end MinimalCStarCover

end Submodule

namespace WeakDual.CharacterSpace
section CharacterRep
variable {B : Type*} [CStarAlgebra B]

/-- The canonical 1-dimensional unital $\star$-representation on `ℂ` associated to `χ`. -/
def toRep (χ : characterSpace ℂ B) : B →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun b := (χ b) • ContinuousLinearMap.id ℂ ℂ
  map_one' := ContinuousLinearMap.ext fun z ↦ by simp
  map_mul' b₁ b₂ := ContinuousLinearMap.ext fun z ↦ by simp [map_mul]; ring
  map_zero' := ContinuousLinearMap.ext fun z ↦ by simp
  map_add' b₁ b₂ := ContinuousLinearMap.ext fun z ↦ by simp [map_add, add_mul]
  commutes' c := ContinuousLinearMap.ext fun z ↦ by simp [Algebra.algebraMap_eq_smul_one]
  map_star' b := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]; intro w z
    simp [RCLike.inner_apply, map_star]; ring

@[simp, grind =] theorem toRep_apply (χ : characterSpace ℂ B) (b : B) (z : ℂ) :
    toRep χ b z = χ b * z := rfl

theorem isIrreducible_toRep (χ : characterSpace ℂ B) : (toRep χ).IsIrreducible := by
  rw [StarAlgHom.isIrreducible_iff, NonUnitalStarAlgHom.isIrreducible_iff]
  refine ⟨fun h0 ↦ one_ne_zero (α := ℂ) (by
    simpa using congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T (1 : ℂ)) (DFunLike.congr_fun h0 (1 : B))),
    fun K _ _ ↦ ?_⟩
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · right; obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact eq_top_iff.mpr fun z _ ↦ by
      simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0] using K.smul_mem (z * w⁻¹) hwK
end CharacterRep
end WeakDual.CharacterSpace

namespace Submodule

section BoundaryRep
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- An irreducible unital $\star$-representation `ρ : cstarGen S →⋆ₐ[ℂ] (H →L[ℂ] H)` is a
**boundary representation** for `S ≤ A` if `ρ` is the unique UCP extension of `ρ|_{S}`. -/
def IsBoundaryRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Submodule ℂ A) (_hS : PaperLib.Submodule.IsOperatorSystem S)
    (ρ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ρ.IsIrreducible ∧
    ∀ Ψ : cstarGen (S : Set A) →ₗ[ℂ] (H →L[ℂ] H), Ψ 1 = 1 →
      (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (cstarGen (S : Set A))),
        0 ≤ M → 0 ≤ M.map Ψ) →
      (∀ x : S, Ψ (S.toCStarGen x) = ρ (S.toCStarGen x)) →
      ∀ b : cstarGen (S : Set A), Ψ b = ρ b

@[simp, grind =] theorem isBoundaryRep_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Submodule ℂ A)
      (hS : PaperLib.Submodule.IsOperatorSystem S)
    (ρ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    S.IsBoundaryRep hS ρ ↔ ρ.IsIrreducible ∧
      ∀ Ψ : cstarGen (S : Set A) →ₗ[ℂ] (H →L[ℂ] H), Ψ 1 = 1 →
        (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (cstarGen (S : Set A))),
          0 ≤ M → 0 ≤ M.map Ψ) →
        (∀ x : S, Ψ (S.toCStarGen x) = ρ (S.toCStarGen x)) →
        ∀ b : cstarGen (S : Set A), Ψ b = ρ b := Iff.rfl

private def clmConjStarAlgEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) : (H₁ →L[ℂ] H₁) ≃⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun T := (U.toContinuousLinearEquiv : H₁ →L[ℂ] H₂).comp
    (T.comp (U.symm.toContinuousLinearEquiv : H₂ →L[ℂ] H₁))
  invFun T := (U.symm.toContinuousLinearEquiv : H₂ →L[ℂ] H₁).comp
    (T.comp (U.toContinuousLinearEquiv : H₁ →L[ℂ] H₂))
  left_inv T := by ext v; simp
  right_inv T := by ext v; simp
  map_mul' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
  map_add' _ _ := by ext v; simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.eq_adjoint_iff]; intro x y
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe]
    nth_rw 1 [← U.apply_symm_apply y]
    rw [U.inner_map_map, ContinuousLinearMap.adjoint_inner_left, ← U.inner_map_map,
      U.apply_symm_apply]

private lemma isBoundaryRep_unitary_congr_mp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {σ₁ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {σ₂ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (hV : ∀ b v, V (σ₁ b v) = σ₂ b (V v))
    (hσ₁ : S.IsBoundaryRep hS σ₁) : S.IsBoundaryRep hS σ₂ := by
  let e := clmConjStarAlgEquiv V
  have heσ : e.toStarAlgHom.comp σ₁ = σ₂ := by
    ext b v; change V (σ₁ b (V.symm v)) = σ₂ b v; rw [hV, V.apply_symm_apply]
  have hirr₁ := (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot).mp
    (StarAlgHom.isIrreducible_iff.mp hσ₁.1)
  refine ⟨(StarAlgHom.isIrreducible_iff (π := σ₂)).mpr
    (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mpr
      ⟨fun h0 ↦ hirr₁.1 ?_, ?_⟩), fun Ψ h1 hcp hS_eq b ↦ ?_⟩
  · refine NonUnitalStarAlgHom.ext fun b ↦ ContinuousLinearMap.ext fun v ↦ V.injective ?_
    simpa [hV] using congrArg (fun T : H₂ →L[ℂ] H₂ ↦ T (V v)) (DFunLike.congr_fun h0 b)
  · rw [eq_bot_iff]; intro T hT
    have hT' : e.symm T ∈ σ₁.toNonUnitalStarAlgHom.commutant :=
      NonUnitalStarAlgHom.mem_commutant_iff.mpr fun b ↦ by
        simpa [map_mul, ← heσ] using
          congrArg e.symm (NonUnitalStarAlgHom.mem_commutant_iff.mp hT b)
    rw [hirr₁.2, VonNeumannAlgebra.mem_bot] at hT'; obtain ⟨c, hc⟩ := hT'
    rw [VonNeumannAlgebra.mem_bot]
    refine ⟨c, ?_⟩
    have hc' := congrArg e hc
    rw [AlgHomClass.commutes, e.apply_symm_apply] at hc'
    exact hc'
  · let Φ := e.symm.toAlgEquiv.toLinearMap.comp Ψ
    have hΦ := hσ₁.2 Φ (by simp [Φ, h1])
      (fun k M hM ↦
        (show M.map Φ = cstarMatrixMapStarHom k e.symm.toStarAlgHom (M.map Ψ) from by
          ext i j; rfl) ▸ map_nonneg (cstarMatrixMapStarHom k e.symm.toStarAlgHom) (hcp k M hM))
      (fun x ↦ by
        change e.symm (Ψ (S.toCStarGen x)) = σ₁ (S.toCStarGen x)
        rw [hS_eq x, ← heσ]; simp) b
    simpa [Φ, ← heσ] using congrArg e hΦ

theorem IsBoundaryRep.unitary_congr {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {ρ₁ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {ρ₂ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hU : ∀ b v, U (ρ₁ b v) = ρ₂ b (U v)) :
    S.IsBoundaryRep hS ρ₁ ↔ S.IsBoundaryRep hS ρ₂ :=
  ⟨isBoundaryRep_unitary_congr_mp U hU,
    isBoundaryRep_unitary_congr_mp U.symm fun b v ↦ U.injective (by rw [U.apply_symm_apply, hU,
      U.apply_symm_apply])⟩
end BoundaryRep

section BoundaryCharacter
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
/-- A character `χ` on `cstarGen S` is a **boundary character** for `S ≤ A` if `χ` is the unique
state of `cstarGen S` agreeing with `χ` on `S`. -/
def IsBoundaryCharacter (S : Submodule ℂ A) (_hS : PaperLib.Submodule.IsOperatorSystem S)
    (χ : characterSpace ℂ (cstarGen (S : Set A))) : Prop :=
  ∀ ψ ∈ stateSpace (cstarGen (S : Set A)),
    (∀ x : S, ψ (S.toCStarGen x) = (χ : WeakDual ℂ _) (S.toCStarGen x)) → ψ = (χ : WeakDual ℂ _)

omit [StarOrderedRing A] in
@[simp, grind =] theorem isBoundaryCharacter_def (S : Submodule ℂ A)
  (hS : PaperLib.Submodule.IsOperatorSystem S)
    (χ : characterSpace ℂ (cstarGen (S : Set A))) :
    S.IsBoundaryCharacter hS χ ↔ ∀ ψ ∈ stateSpace (cstarGen (S : Set A)),
      (∀ x : S, ψ (S.toCStarGen x) = (χ : WeakDual ℂ _) (S.toCStarGen x)) →
        ψ = (χ : WeakDual ℂ _) := Iff.rfl

private def clmComplexEquiv : (ℂ →L[ℂ] ℂ) ≃⋆ₐ[ℂ] ℂ where
  toFun T := T 1
  invFun z := z • ContinuousLinearMap.id ℂ ℂ
  left_inv T := ContinuousLinearMap.ext fun z ↦ by
    change T 1 * z = T z
    conv_rhs => rw [show z = z • (1 : ℂ) from by simp, map_smul]
    rw [smul_eq_mul, mul_comm]
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' T₁ T₂ := by
    change T₁ (T₂ 1) = T₁ 1 * T₂ 1
    conv_lhs => rw [show T₂ 1 = (T₂ 1) • (1 : ℂ) from by simp, map_smul, smul_eq_mul]
    rw [mul_comm]
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    simpa [RCLike.star_def] using ContinuousLinearMap.adjoint_inner_right T 1 1

/-- A character `χ` on `cstarGen S` is a boundary character iff `toRep χ` on `ℂ` is a boundary
representation. -/
theorem isBoundaryCharacter_iff_isBoundaryRep (S : Submodule ℂ A)
    (hS : PaperLib.Submodule.IsOperatorSystem S)
    (χ : characterSpace ℂ (cstarGen (S : Set A))) :
    S.IsBoundaryCharacter hS χ ↔ S.IsBoundaryRep hS (WeakDual.CharacterSpace.toRep χ) := by
  let B := cstarGen (S : Set A)
  refine ⟨fun hχ ↦ ⟨WeakDual.CharacterSpace.isIrreducible_toRep χ, fun Ψ h1 hcp hS_eq b ↦ ?_⟩,
    fun hrep ψ hψ hS_eq ↦ ?_⟩
  · let cp : B →CP (ℂ →L[ℂ] ℂ) := ⟨Ψ, hcp⟩
    let ψL : B →L[ℂ] ℂ :=
      { toFun := fun c ↦ Ψ c 1
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        cont := ((ContinuousLinearMap.apply ℂ ℂ 1).continuous).comp cp.continuous }
    have hψ_state : StrongDual.toWeakDual ψL ∈ stateSpace B := by
      rw [TauCeti.mem_stateSpace_iff_map_one]
      refine ⟨fun c hc ↦ ?_, by change Ψ 1 1 = 1; rw [h1]; rfl⟩
      have hpos := CStarMatrix.nonneg_diag_of_nonneg (cp.map_cstarMatrix_nonneg
        (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ c))
        (CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun v ↦ by
          simpa [Fin.sum_univ_one] using star_left_conjugate_nonneg hc (v 0))) 0
      have hin := ((ContinuousLinearMap.isPositive_iff_complex _).mp
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos)) 1
      change 0 ≤ Ψ c 1
      rw [CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        RCLike.inner_apply, one_mul] at hin
      change ((Ψ c 1).re : ℂ) = starRingEnd ℂ (Ψ c 1) ∧ 0 ≤ (Ψ c 1).re at hin
      exact Complex.le_def.mpr ⟨hin.2,
        (neg_eq_zero.mp (by simpa [Complex.conj_im] using (congrArg Complex.im hin.1).symm)).symm⟩
    have hψ_eq := hχ (StrongDual.toWeakDual ψL) hψ_state fun x ↦ by
      change Ψ (S.toCStarGen x) 1 = χ (S.toCStarGen x)
      rw [hS_eq x, WeakDual.CharacterSpace.toRep_apply, mul_one]
    have hb_eq : Ψ b 1 = χ b := DFunLike.congr_fun hψ_eq b
    refine ContinuousLinearMap.ext fun z ↦ ?_
    conv_lhs => rw [show z = z • (1 : ℂ) from by simp, map_smul, smul_eq_mul, mul_comm]
    rw [hb_eq, WeakDual.CharacterSpace.toRep_apply, mul_comm]
  · let Ψ : B →ₗ[ℂ] (ℂ →L[ℂ] ℂ) :=
      { toFun := fun b ↦ (ψ b) • ContinuousLinearMap.id ℂ ℂ
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun z ↦ by simp [add_mul]
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun z ↦ by simp [mul_assoc] }
    have hΨ_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) B), 0 ≤ M → 0 ≤ M.map Ψ :=
      fun k M hM ↦
        (show M.map Ψ = cstarMatrixMapStarHom k clmComplexEquiv.symm.toStarAlgHom
          (M.map (WeakDual.toStrongDual ψ).toLinearMap) from by
            ext i j; simp [Ψ, clmComplexEquiv, cstarMatrixMapStarHom]) ▸
          map_nonneg (cstarMatrixMapStarHom k clmComplexEquiv.symm.toStarAlgHom)
            (nonneg_map_cstarMatrix_of_pos_complex _
              (fun _ hb ↦ TauCeti.map_nonneg_of_mem_stateSpace hψ hb) hM)
    have hΨ_eq := hrep.2 Ψ
      (ContinuousLinearMap.ext fun z ↦ by simp [Ψ, TauCeti.map_one_of_mem_stateSpace hψ])
      hΨ_cp (fun x ↦ ContinuousLinearMap.ext fun z ↦ by simp [Ψ, hS_eq x])
    exact DFunLike.ext _ _ fun b ↦ by
      simpa [Ψ] using congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) (hΨ_eq b)

private lemma character_gns_unitary {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (χ : characterSpace ℂ B) (hχ : (χ : WeakDual ℂ B) ∈ stateSpace B) :
    let ω := TauCeti.stateToPositiveLinearMap (χ : WeakDual ℂ B) hχ
    ∃ U : ℂ ≃ₗᵢ[ℂ] ω.GNS,
      (∀ b z, U (WeakDual.CharacterSpace.toRep χ b z) = ω.gnsStarAlgHom b (U z)) ∧
        ∀ b, ω.gnsStarAlgHom b ω.gnsVector = χ b • ω.gnsVector := by
  let ω := TauCeti.stateToPositiveLinearMap (χ : WeakDual ℂ B) hχ
  have hclass (c : B) : ω.toGNS c = χ c • ω.gnsVector := by
    have hsq : (‖ω.toGNS (c - χ c • 1)‖ ^ 2 : ℂ) = 0 := by
      rw [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe, ω.preGNS_norm_sq,
        ω.ofPreGNS_toPreGNS]
      change χ (star (c - χ c • 1) * (c - χ c • 1)) = 0
      rw [map_mul, map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self, mul_zero]
    have h0 : ω.toGNS (c - χ c • 1) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp (by simpa using hsq)))
    rw [map_sub, map_smul, (ω.toGNS_apply 1).trans ω.gnsVector_def.symm] at h0
    exact sub_eq_zero.mp h0
  have hspan (v : ω.GNS) : ∃ c : ℂ, v = c • ω.gnsVector := by
    have hv_mem : v ∈ Submodule.span ℂ {ω.gnsVector} :=
      ω.denseRange_toGNS.induction_on v
        (Submodule.span ℂ {ω.gnsVector}).isClosed_of_finiteDimensional fun c ↦ by
          rw [hclass c]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
    exact ⟨c, hc.symm⟩
  have hξ1 : ‖ω.gnsVector‖ = 1 := ω.norm_gnsVector (map_one χ)
  let U : ℂ ≃ₗᵢ[ℂ] ω.GNS :=
    { toFun := fun z ↦ z • ω.gnsVector
      invFun := fun v ↦ ⟪ω.gnsVector, v⟫_ℂ
      left_inv := fun z ↦ by simp [inner_self_eq_norm_sq_to_K, hξ1]
      right_inv := fun v ↦ by
        obtain ⟨c, rfl⟩ := hspan v; simp [inner_self_eq_norm_sq_to_K, hξ1]
      map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ by simp [smul_smul]
      norm_map' := fun z ↦ by simp [norm_smul, hξ1] }
  have hact (b : B) : ω.gnsStarAlgHom b ω.gnsVector = χ b • ω.gnsVector := by
    simpa [PositiveLinearMap.gnsVector_def] using hclass b
  refine ⟨U, fun b z ↦ ?_, hact⟩
  change (χ b * z) • ω.gnsVector = ω.gnsStarAlgHom b (z • ω.gnsVector)
  rw [map_smul, hact, smul_smul, mul_comm]

theorem isBoundaryRep_iff_exists_isBoundaryCharacter_of_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Submodule ℂ A)
      (hS : PaperLib.Submodule.IsOperatorSystem S)
    [IsMulCommutative (cstarGen (S : Set A))]
    (ρ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    S.IsBoundaryRep hS ρ ↔
      ∃ (χ : characterSpace ℂ (cstarGen (S : Set A))) (U : ℂ ≃ₗᵢ[ℂ] H),
        (∀ b z, U (WeakDual.CharacterSpace.toRep χ b z) = ρ b (U z)) ∧
          S.IsBoundaryCharacter hS χ := by
  open scoped IsMulCommutative in
  refine ⟨fun hρ ↦ ?_, fun ⟨χ, U, hU, hχ⟩ ↦
    (IsBoundaryRep.unitary_congr U hU).mp ((isBoundaryCharacter_iff_isBoundaryRep S hS χ).mp hχ)⟩
  have hirr :=
    NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_isNondegenerate_and_commutant_eq_bot.mp
      hρ.1
  have hnt : Nontrivial H := hirr.1; obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H)
  let ξ : H := (‖ξ₀‖⁻¹ : ℝ) • ξ₀
  have hξ1 : ‖ξ‖ = 1 := by simp [ξ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ₀)]
  have hscal (b : cstarGen (S : Set A)) : ∃ z : ℂ, ρ b = z • (1 : H →L[ℂ] H) := by
    have hmem : ρ b ∈ ρ.toNonUnitalStarAlgHom.commutant :=
      NonUnitalStarAlgHom.mem_commutant_iff.mpr fun c ↦ by
        change ρ b * ρ c = ρ c * ρ b; rw [← map_mul, ← map_mul, mul_comm]
    rw [hirr.2.2, VonNeumannAlgebra.mem_bot] at hmem; obtain ⟨z, hz⟩ := hmem
    exact ⟨z, by rw [← Algebra.algebraMap_eq_smul_one, hz]⟩
  let χ := starAlgHomToChar
    { toFun := fun b ↦ ⟪ξ, ρ b ξ⟫_ℂ
      map_one' := by simp [inner_self_eq_norm_sq_to_K, hξ1]
      map_mul' := fun b₁ b₂ ↦ by
        obtain ⟨z₁, hz₁⟩ := hscal b₁; obtain ⟨z₂, hz₂⟩ := hscal b₂
        simp [map_mul, hz₁, hz₂, inner_self_eq_norm_sq_to_K, hξ1, mul_comm]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [map_add]
      commutes' := fun _ ↦ by
        simp [Algebra.algebraMap_eq_smul_one, inner_self_eq_norm_sq_to_K, hξ1]
      map_star' := fun b ↦ by
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← inner_conj_symm]; rfl }
  have hρχ (b : cstarGen (S : Set A)) : ρ b = (χ b) • (1 : H →L[ℂ] H) := by
    obtain ⟨z, hz⟩ := hscal b
    have hval : χ b = z := by
      change ⟪ξ, ρ b ξ⟫_ℂ = z
      rw [hz, smul_apply, one_apply_eq_self, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hξ1]; simp
    rw [hval, hz]
  let U : ℂ ≃ₗᵢ[ℂ] H :=
    { toFun := fun c ↦ c • ξ
      invFun := fun w ↦ ⟪ξ, w⟫_ℂ
      left_inv := fun c ↦ by simp [inner_self_eq_norm_sq_to_K, hξ1]
      right_inv := fun w ↦ by
        have hbot (v : H) : ∃ c : ℂ, v = c • ξ := by
          rcases hρ.1.2 (Submodule.span ℂ {ξ})
              (Submodule.span ℂ {ξ}).isClosed_of_finiteDimensional (fun b w hw ↦ by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
            obtain ⟨z, hz⟩ := hscal b
            change ρ b (c • ξ) ∈ _
            rw [hz, smul_apply, one_apply_eq_self, smul_smul, mul_comm, ← smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_singleton ξ)))) with hK0 | hKT
          · exfalso
            have h0 : ξ = 0 := (Submodule.mem_bot ℂ).mp
              (hK0 ▸ Submodule.subset_span (Set.mem_singleton ξ))
            simp [h0] at hξ1
          · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hKT ▸ Submodule.mem_top (x := v))
            exact ⟨c, hc.symm⟩
        obtain ⟨c, rfl⟩ := hbot w; simp [inner_self_eq_norm_sq_to_K, hξ1]
      map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ by simp [smul_smul]
      norm_map' := fun c ↦ by simp [norm_smul, hξ1] }
  have hU : ∀ b z, U (WeakDual.CharacterSpace.toRep χ b z) = ρ b (U z) := fun b z ↦ by
    dsimp [U]; rw [hρχ b, smul_apply, one_apply_eq_self, smul_smul]
  exact ⟨χ, U, hU, (isBoundaryCharacter_iff_isBoundaryRep S hS χ).mpr
    ((IsBoundaryRep.unitary_congr U hU).mpr hρ)⟩
end BoundaryCharacter
end Submodule

section ShilovBoundary
universe u₁
variable {A : Type u₁} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The **Shilov boundary ideal** of `S ≤ A`: intersection of kernels of boundary
representations. -/
def Submodule.shilovBoundaryIdeal (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S) :
    TwoSidedIdeal (cstarGen (S : Set A)) :=
  sInf {I | ∃ (H : Type u₁) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (ρ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H →L[ℂ] H)),
    S.IsBoundaryRep hS ρ ∧ I = TwoSidedIdeal.ker ρ}

theorem Submodule.mem_shilovBoundaryIdeal_iff (S : Submodule ℂ A)
    (hS : PaperLib.Submodule.IsOperatorSystem S)
    (b : cstarGen (S : Set A)) :
    b ∈ S.shilovBoundaryIdeal hS ↔
      ∀ (H : Type u₁) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H →L[ℂ] H)), S.IsBoundaryRep hS ρ → ρ b = 0 := by
  rw [Submodule.shilovBoundaryIdeal, TwoSidedIdeal.mem_sInf]
  exact ⟨fun h H _ _ _ ρ hρ ↦ (TwoSidedIdeal.mem_ker ρ).mp (h _ ⟨H, _, _, _, ρ, hρ, rfl⟩),
    fun h I ⟨H, _, _, _, ρ, hρ, heq⟩ ↦ heq ▸ (TwoSidedIdeal.mem_ker ρ).mpr (h H ρ hρ)⟩

instance Submodule.isClosed_shilovBoundaryIdeal (S : Submodule ℂ A)
    (hS : PaperLib.Submodule.IsOperatorSystem S) :
    IsClosed (S.shilovBoundaryIdeal hS : Set (cstarGen (S : Set A))) := by
  have heq : (S.shilovBoundaryIdeal hS : Set (cstarGen (S : Set A))) =
      ⋂ I ∈ {I | ∃ (H : Type u₁) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (ρ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H →L[ℂ] H)),
        S.IsBoundaryRep hS ρ ∧ I = TwoSidedIdeal.ker ρ}, (I : Set _) := by
    ext b; rw [Set.mem_iInter₂, SetLike.mem_coe, Submodule.shilovBoundaryIdeal,
      TwoSidedIdeal.mem_sInf]; rfl
  rw [heq]
  exact isClosed_biInter fun I ⟨H, _, _, _, ρ, _, hI⟩ ↦ hI ▸ NonUnitalStarAlgHom.isClosed_ker ρ

private lemma gns_rep_isBoundaryRep_of_rep {S : Submodule ℂ A}
    {hS : PaperLib.Submodule.IsOperatorSystem S}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : S.IsBoundaryRep hS ρ)
    (ξ : H) (hcyc : DenseRange (fun c ↦ ρ c ξ)) (f : cstarGen (S : Set A) →ₚ[ℂ] ℂ)
    (hf : ∀ c, ⟪ξ, ρ c ξ⟫_ℂ = f c) :
    S.IsBoundaryRep hS f.gnsStarAlgHom ∧ ∀ b, f.gnsStarAlgHom b = 0 → ρ b = 0 := by
  let U := f.gnsEquiv ρ.toNonUnitalStarAlgHom ξ hcyc hf
  have hU : ∀ c v, U (f.gnsStarAlgHom c v) = ρ c (U v) := f.gnsEquiv_intertwines_unital ρ ξ hcyc hf
  exact ⟨(Submodule.IsBoundaryRep.unitary_congr U hU).mpr hρ, fun b hb0 ↦
    ContinuousLinearMap.ext fun v ↦ by
      simpa [U, hU, U.apply_symm_apply] using
        congrArg U (congrArg (fun T : f.GNS →L[ℂ] f.GNS ↦ T (U.symm v)) hb0)⟩

theorem Submodule.shilovBoundaryIdeal_le_ker_of_isBoundaryRep.{w} {S : Submodule ℂ A}
    {hS : PaperLib.Submodule.IsOperatorSystem S} {H : Type w} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : cstarGen (S : Set A) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hρ : S.IsBoundaryRep hS ρ) : S.shilovBoundaryIdeal hS ≤ TwoSidedIdeal.ker ρ := by
  intro b hb; rw [TwoSidedIdeal.mem_ker]
  have hirr := NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange.mp hρ.1
  have hnt : Nontrivial H := hirr.1; obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  obtain ⟨hgns, h0⟩ := gns_rep_isBoundaryRep_of_rep ρ hρ ξ (hirr.2 ξ hξ) (vectorPLM ρ ξ)
    fun _ ↦ rfl
  exact h0 b ((S.mem_shilovBoundaryIdeal_iff hS b).mp hb (vectorPLM ρ ξ).GNS
    (vectorPLM ρ ξ).gnsStarAlgHom hgns)

theorem Submodule.shilovBoundaryIdeal_eq_iInf_character_of_comm (S : Submodule ℂ A)
    (hS : PaperLib.Submodule.IsOperatorSystem S) [IsMulCommutative (cstarGen (S : Set A))] :
    S.shilovBoundaryIdeal hS =
      ⨅ (χ : characterSpace ℂ (cstarGen (S : Set A)))
        (_ : S.IsBoundaryCharacter hS χ), TwoSidedIdeal.ker χ := by
  open scoped IsMulCommutative in
  refine le_antisymm ?_ fun b hb ↦ (S.mem_shilovBoundaryIdeal_iff hS b).mpr fun H _ _ _ ρ hρ ↦ ?_
  · rw [le_iInf_iff]; intro χ; rw [le_iInf_iff]; intro hχ
    have hχ_st : (χ : WeakDual ℂ (cstarGen (S : Set A))) ∈ stateSpace (cstarGen (S : Set A)) :=
      TauCeti.characterSpace_subset_stateSpace χ.2
    let ω := TauCeti.stateToPositiveLinearMap (χ : WeakDual ℂ (cstarGen (S : Set A))) hχ_st
    obtain ⟨U, hU, hact⟩ := Submodule.character_gns_unitary χ hχ_st
    have hrep := (Submodule.IsBoundaryRep.unitary_congr U hU).mp
      ((S.isBoundaryCharacter_iff_isBoundaryRep hS χ).mp hχ)
    intro b hb
    have hb0 : ω.gnsStarAlgHom b = 0 := (TwoSidedIdeal.mem_ker ω.gnsStarAlgHom).mp
      (Submodule.shilovBoundaryIdeal_le_ker_of_isBoundaryRep ω.gnsStarAlgHom hrep hb)
    have hb0v : ω.gnsStarAlgHom b ω.gnsVector = 0 :=
      congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T ω.gnsVector) hb0
    rw [hact b] at hb0v
    have hξ1 : ‖ω.gnsVector‖ = 1 := ω.norm_gnsVector (map_one χ)
    rw [TwoSidedIdeal.mem_ker]
    exact smul_left_injective ℂ
      (fun h0 : ω.gnsVector = 0 ↦ by rw [h0, norm_zero] at hξ1; exact zero_ne_one hξ1)
      (hb0v.trans (zero_smul ℂ ω.gnsVector).symm)
  · obtain ⟨χ, U, hU, hχ⟩ := (S.isBoundaryRep_iff_exists_isBoundaryCharacter_of_comm hS ρ).mp hρ
    rw [TwoSidedIdeal.mem_iInf] at hb
    have hbχ : χ b = 0 := (TwoSidedIdeal.mem_ker χ).mp
      (iInf_le (fun _ : S.IsBoundaryCharacter hS χ ↦ TwoSidedIdeal.ker χ) hχ (hb χ))
    ext v; have h0 := (hU b (U.symm v)).symm
    have hrep0 : WeakDual.CharacterSpace.toRep χ b (U.symm v) = 0 := by
      simp [WeakDual.CharacterSpace.toRep_apply, hbχ]
    change ρ b v = 0
    rw [U.apply_symm_apply, hrep0, map_zero] at h0
    exact h0
end ShilovBoundary


/-! ### Section 2: `[Nontrivial]` Positive and Negative Witnesses -/

namespace Submodule
section Witnesses

theorem isMinimalCStarCover_top_complex.{w} :
    (⊤ : Submodule ℂ ℂ).IsMinimalCStarCover.{0, 0, w} PaperLib.Submodule.isOperatorSystem_top
      (⊤ : Submodule ℂ ℂ).subtype := by
  refine (isMinimalCStarCover_def _ _ _).mpr ⟨⟨⟨rfl, fun _ _ ↦ Iff.rfl⟩, eq_top_iff.mpr fun z _ ↦
    subset_cstarGen _ ⟨⟨z, mem_top⟩, rfl⟩⟩, fun C _ _ _ κ hκ ↦ ?_⟩
  have hnt : Nontrivial C := ⟨1, 0, fun h10 ↦ one_ne_zero (congrArg Subtype.val
    (hκ.injective (hκ.map_one.trans (h10.trans (map_zero κ).symm))))⟩
  have hκz (z : ℂ) : κ ⟨z, mem_top⟩ = z • (1 : C) := by
    rw [show (⟨z, mem_top⟩ : (⊤ : Submodule ℂ ℂ)) = z • ⟨1, mem_top⟩ from Subtype.ext (by simp),
      map_smul, hκ.map_one]
  have hcomm : IsMulCommutative (cstarGen (Set.range κ)) := by
    rw [cstarGen_def]
    have : IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range κ)) :=
      StarAlgebra.isMulCommutative_adjoin ℂ
        (by
          rintro _ ⟨⟨z, _⟩, rfl⟩
          rw [hκz z]; refine ⟨?_⟩
          simp [Commute, SemiconjBy, smul_smul, mul_comm])
        (by
          rintro _ ⟨⟨z, _⟩, rfl⟩ _ ⟨⟨w, _⟩, rfl⟩ _
          rw [hκz z, hκz w]; simp [Commute, SemiconjBy, smul_smul, mul_comm])
        (by
          rintro _ ⟨⟨z, _⟩, rfl⟩ _ ⟨⟨w, _⟩, rfl⟩ _
          rw [hκz z, hκz w, star_smul, star_one]; simp [Commute, SemiconjBy, smul_smul, mul_comm])
    exact StarSubalgebra.isMulCommutative_topologicalClosure _
  have : IsMulCommutative C := ⟨⟨fun c₁ c₂ ↦
    congrArg Subtype.val (hcomm.is_comm.comm
      (⟨c₁, hκ.cstarGen_eq_top ▸ StarSubalgebra.mem_top⟩ : cstarGen (Set.range κ))
      ⟨c₂, hκ.cstarGen_eq_top ▸ StarSubalgebra.mem_top⟩)⟩⟩
  open scoped IsMulCommutative in
  let χ : characterSpace ℂ C := Classical.arbitrary _
  exact ⟨charToStarAlgHom χ, fun ⟨z, _⟩ ↦ by simp [hκz z, charToStarAlgHom]⟩

theorem exists_isUCOEmbedding_not_isCStarCover_fin_two :
    ∃ κ : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
      (⊤ : Submodule ℂ ℂ).IsUCOEmbedding PaperLib.Submodule.isOperatorSystem_top κ ∧
        ¬ (⊤ : Submodule ℂ ℂ).IsCStarCover PaperLib.Submodule.isOperatorSystem_top κ := by
  let alg : ℂ →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun z ↦ z • 1
      map_one' := one_smul ℂ 1
      map_mul' := fun z w ↦ by simp [smul_smul, mul_comm]
      map_zero' := zero_smul ℂ 1
      map_add' := fun z w ↦ add_smul z w 1
      commutes' := fun z ↦ (Algebra.algebraMap_eq_smul_one z).symm
      map_star' := fun z ↦ by simp }
  let κ := alg.toLinearMap.comp (⊤ : Submodule ℂ ℂ).subtype
  refine ⟨κ, ⟨by simp [κ, alg], fun k M ↦ ?_⟩, fun hcov ↦ ?_⟩
  · rw [show M.map κ = cstarMatrixMapStarHom k alg (M.map (⊤ : Submodule ℂ ℂ).subtype) from by
        ext i j; rfl,
      ← map_zero (cstarMatrixMapStarHom k alg)]
    exact (NonUnitalStarAlgHom.map_le_map_iff (cstarMatrixMapStarHom k alg)
      (cstarMatrixMapStarHom_inj fun z₁ z₂ h ↦ by
        simpa [alg] using congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) h)).symm
  · let D : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      { carrier := {X | X 0 1 = 0 ∧ X 1 0 = 0}
        mul_mem' := fun {X Y} hX hY ↦ by
          simp only [Set.mem_ofPred_eq, CStarMatrix.mul_apply, Fin.sum_univ_two] at *
          exact ⟨by simp [hX.1, hY.1], by simp [hX.2, hY.2]⟩
        add_mem' := fun {X Y} hX hY ↦ by simp_all
        algebraMap_mem' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one]
        star_mem' := fun {X} hX ↦ by simp_all [CStarMatrix.star_apply] }
    have hD_closed : IsClosed (D : Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
      (isClosed_eq (continuous_apply_apply 0 1) continuous_const).inter
        (isClosed_eq (continuous_apply_apply 1 0) continuous_const)
    have hle : cstarGen (Set.range κ) ≤ D :=
      (cstarGen_le_iff hD_closed).mpr fun _ ⟨z, hz⟩ ↦ by
        rw [← hz]; change (z.1 • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) ∈ D
        rw [← Algebra.algebraMap_eq_smul_one]; exact D.algebraMap_mem z.1
    rw [hcov.cstarGen_eq_top, top_le_iff] at hle
    let E01 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0)
    have hmem : E01 ∈ D := hle ▸ StarSubalgebra.mem_top
    have h10 : (1 : ℂ) = 0 := by simpa [E01] using hmem.1
    exact one_ne_zero h10

theorem isBoundaryRep_id_clm_fin_two :
    let H := EuclideanSpace ℂ (Fin 2); let B := H →L[ℂ] H
    ∃ ρ : cstarGen ((⊤ : Submodule ℂ B) : Set B) →⋆ₐ[ℂ] B,
      (⊤ : Submodule ℂ B).IsBoundaryRep PaperLib.Submodule.isOperatorSystem_top ρ := by
  let H := EuclideanSpace ℂ (Fin 2); let B := H →L[ℂ] H
  let ρ : cstarGen ((⊤ : Submodule ℂ B) : Set B) →⋆ₐ[ℂ] B :=
    (cstarGen ((⊤ : Submodule ℂ B) : Set B)).subtype
  have hnt : Nontrivial H := ⟨PiLp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    have h10 : (1 : ℂ) = 0 := by simpa using congrArg (fun w : H ↦ w 0) h
    exact one_ne_zero h10⟩
  refine ⟨ρ, (isBoundaryRep_def _ _ _).mpr ⟨(StarAlgHom.isIrreducible_iff (π := ρ)).mpr
    ⟨fun h0 ↦ ?_, fun K hK hinv ↦ ?_⟩, fun Ψ _ _ hS b ↦ hS ⟨b.1, mem_top⟩⟩⟩
  · have h1 := DFunLike.congr_fun h0 1; simp [ρ] at h1
  · exact (NonUnitalStarAlgHom.isIrreducible_iff.mp
      (NonUnitalStarAlgHom.isIrreducible_id (H := H))).2 K hK fun b v hv ↦
        hinv ⟨b, subset_cstarGen _ mem_top⟩ v hv

end Witnesses
end Submodule
