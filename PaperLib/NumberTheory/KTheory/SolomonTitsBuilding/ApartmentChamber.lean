module

public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear Actions, Coordinate Apartments, and Flag Transitivity

Following Quillen (1973, §2), Borel–Serre (1973, §8), and Weibel (*The K-Book*, Ch. IV.8–9 & V.8),
this module develops the functorial `GL(V)` and `GL_n(F)` actions on the spherical Tits building,
the coordinate apartment order embeddings `ProperFinset n ↪o ProperSubspace F V`, complete flags
attached to ordered bases, and adapted-basis existence with `GL` transitivity on complete flags:

* **Linear & `GL_n(F)` Actions**:
  - `ProperSubspace.mapLinearEquiv`: order isomorphism `ProperSubspace F V ≃o ProperSubspace F W`
    induced by `e : V ≃ₗ[F] W`, preserving `subspaceRank`, with `refl`, `trans`, and `symm` laws.
  - `titsBuildingMap` and `CompleteFlag.mapLinearEquiv`: induced simplicial maps on `titsBuilding`
    and bijections on `CompleteFlag`.
  - `glLinearEquiv`, `glPosetOrderIso`, `titsBuildingStdGLMap`, `glCompleteFlagEquiv`, and
    `instMulActionGLCompleteFlag`: specialization to `Matrix.GeneralLinearGroup (Fin n) F`.
* **Coordinate Apartments & Flag Transitivity**:
  - `apartmentEmbedding`: strict order embedding `ProperFinset n ↪o ProperSubspace F V` sending
    `I ↦ basisSpanSubspace b I.1` of `finrank = I.1.card`, and `apartmentSimplicialMap`.
  - `prefixProperFinset`, `basisCompleteFlag`, `finrank_standardSubspace`, and
    `standardCompleteFlag`: complete flags attached to ordered bases and permutations.
  - `restrictCompleteFlagToLast`, `exists_adapted_basis_of_completeFlag`,
    `exists_linearEquiv_map_completeFlag`, and `exists_gl_smul_completeFlag`: every complete flag
    admits an adapted basis, so `V ≃ₗ[F] V` and `GL_n(F)` act transitively on complete flags.
* **Concrete Witnesses & Rank-Two Non-Adjacency**:
  - Unconditional witnesses over `ℚ` and `ZMod 2` for every definition, plus the non-adjacency
    counterexample `pair_ratStd_ratOpp_not_mem_titsBuildingStd2`.
-/

@[expose] public section

namespace NumberTheory.KTheory.SolomonTitsBuilding

universe u v w z

/-! ### 0. Equation bridges and finite-carrier instances -/

namespace ProperSubspace

/-- Underlying submodule projection equation (`\label{def:stb-linear-gl-action}`). -/
theorem toSubmodule_eq {F : Type u} [DivisionRing F] {V : Type v}
    [AddCommGroup V] [Module F V] (U : ProperSubspace F V) :
    U.toSubmodule = U.1 :=
  rfl

/-- Over a finite ambient vector space, `ProperSubspace F V` is finite
(`\label{def:stb-linear-gl-action}`). -/
noncomputable instance instFintype {F : Type u} [DivisionRing F] {V : Type v}
    [AddCommGroup V] [Module F V] [Fintype V] : Fintype (ProperSubspace F V) := by
  have hfinSub : Finite (Submodule F V) :=
    Finite.of_injective (fun S : Submodule F V ↦ (S : Set V)) SetLike.coe_injective
  have hfinProp : Finite (ProperSubspace F V) := Subtype.finite
  exact Fintype.ofFinite (ProperSubspace F V)

end ProperSubspace

/-- Defining span equation for `basisSpanSubspace` (`\label{thm:stb-apartment-embedding}`). -/
theorem basisSpanSubspace_eq {F : Type u} [DivisionRing F] {V : Type v}
    [AddCommGroup V] [Module F V] {n : ℕ} (b : Module.Basis (Fin n) F V)
    (I : Finset (Fin n)) :
    basisSpanSubspace b I = Submodule.span F (b '' (I : Set (Fin n))) :=
  rfl

/-- Defining span equation for `standardSubspace` (`\label{thm:stb-apartment-embedding}`). -/
theorem standardSubspace_eq (F : Type u) [DivisionRing F] (n k : ℕ) :
    standardSubspace F n k =
      Submodule.span F {v : Fin n → F | ∃ i : Fin n, i.val < k ∧ v = Pi.single i (1 : F)} :=
  rfl

namespace CompleteFlag

/-- Over a finite ambient vector space, `CompleteFlag F V n` is finite
(`\label{def:stb-linear-gl-action}`). -/
noncomputable instance instFintype {F : Type u} [DivisionRing F] {V : Type v}
    [AddCommGroup V] [Module F V] [Fintype V] (n : ℕ) : Fintype (CompleteFlag F V n) := by
  have hinj : Function.Injective (CompleteFlag.flag (F := F) (V := V) (n := n)) := by
    intro C₁ C₂ h
    exact CompleteFlag.ext h
  have hfin : Finite (CompleteFlag F V n) := Finite.of_injective _ hinj
  exact Fintype.ofFinite (CompleteFlag F V n)

end CompleteFlag

/-! ### 1. Linear and `GL_n(F)` actions on `ProperSubspace`, `titsBuilding`, and `CompleteFlag` -/

namespace ProperSubspace

variable {F : Type u} [DivisionRing F]
variable {V : Type v} [AddCommGroup V] [Module F V]
variable {W : Type w} [AddCommGroup W] [Module F W]
variable {U_sp : Type z} [AddCommGroup U_sp] [Module F U_sp]

/-- Pushforward of a proper nonzero subspace along a linear equivalence preserves `≠ ⊥` and `≠ ⊤`
(`\label{prop:stb-map-linear-equiv}`). -/
theorem map_ne_bot_and_ne_top (e : V ≃ₗ[F] W) (S : ProperSubspace F V) :
    S.toSubmodule.map e.toLinearMap ≠ ⊥ ∧ S.toSubmodule.map e.toLinearMap ≠ ⊤ := by
  rw [toSubmodule_eq]
  constructor
  · intro hbot
    apply S.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have hmem : e x ∈ S.1.map e.toLinearMap := Submodule.mem_map_of_mem hx
    rw [hbot, Submodule.mem_bot] at hmem
    have hx0 : x = 0 := e.map_eq_zero_iff.mp hmem
    rw [hx0]
    exact Submodule.zero_mem ⊥
  · intro htop
    apply S.ne_top
    rw [eq_top_iff]
    intro x _
    have hmem : e x ∈ (⊤ : Submodule F W) := trivial
    rw [← htop, Submodule.mem_map] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    have hy_eq : y = x := e.injective hyx
    rw [← hy_eq]
    exact hy

/-- Order isomorphism `ProperSubspace F V ≃o ProperSubspace F W` induced by `e : V ≃ₗ[F] W`
(`\label{def:stb-linear-gl-action}`). -/
def mapLinearEquiv (e : V ≃ₗ[F] W) : ProperSubspace F V ≃o ProperSubspace F W where
  toFun S := ⟨S.toSubmodule.map e.toLinearMap, map_ne_bot_and_ne_top e S⟩
  invFun T := ⟨T.toSubmodule.map e.symm.toLinearMap, map_ne_bot_and_ne_top e.symm T⟩
  left_inv S := by
    apply ext
    ext x
    simp only [toSubmodule_eq, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, hwx⟩
      have hvx : v = x := by simpa using hwx
      rw [← hvx]
      exact hv
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  right_inv T := by
    apply ext
    ext y
    simp only [toSubmodule_eq, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨v, ⟨w, hw, rfl⟩, hvy⟩
      have hwy : w = y := by simpa using hvy
      rw [← hwy]
      exact hw
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  map_rel_iff' := by
    intro S₁ S₂
    change S₁.toSubmodule.map e.toLinearMap ≤ S₂.toSubmodule.map e.toLinearMap ↔ S₁.1 ≤ S₂.1
    rw [toSubmodule_eq, toSubmodule_eq]
    constructor
    · intro h x hx
      have hmem : e x ∈ S₂.1.map e.toLinearMap := h (Submodule.mem_map_of_mem hx)
      rw [Submodule.mem_map] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      have hy_eq : y = x := e.injective (by simpa using hyx)
      rw [← hy_eq]
      exact hy
    · exact Submodule.map_mono

@[simp]
theorem toSubmodule_mapLinearEquiv (e : V ≃ₗ[F] W) (S : ProperSubspace F V) :
    (mapLinearEquiv e S).toSubmodule = S.toSubmodule.map e.toLinearMap :=
  rfl

theorem mem_mapLinearEquiv_iff (e : V ≃ₗ[F] W) (S : ProperSubspace F V) (w : W) :
    w ∈ (mapLinearEquiv e S).toSubmodule ↔ e.symm w ∈ S.toSubmodule := by
  rw [toSubmodule_mapLinearEquiv, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hv
  · intro hw
    exact ⟨e.symm w, hw, by simp⟩

/-- `mapLinearEquiv` preserves `subspaceRank` (`\label{prop:stb-map-linear-equiv}`). -/
theorem subspaceRank_mapLinearEquiv (e : V ≃ₗ[F] W) (S : ProperSubspace F V) :
    (mapLinearEquiv e S).subspaceRank = S.subspaceRank := by
  rw [subspaceRank_def, subspaceRank_def, ← toSubmodule_eq, ← toSubmodule_eq,
    toSubmodule_mapLinearEquiv]
  exact (e.submoduleMap S.toSubmodule).finrank_eq.symm

@[simp]
theorem mapLinearEquiv_refl :
    mapLinearEquiv (LinearEquiv.refl F V) = OrderIso.refl (ProperSubspace F V) := by
  apply OrderIso.ext
  funext S
  apply ext
  ext x
  change x ∈ (mapLinearEquiv (LinearEquiv.refl F V) S).toSubmodule ↔ x ∈ S.toSubmodule
  simp

theorem mapLinearEquiv_trans (e₁ : V ≃ₗ[F] W) (e₂ : W ≃ₗ[F] U_sp) :
    mapLinearEquiv (e₁.trans e₂) = (mapLinearEquiv e₁).trans (mapLinearEquiv e₂) := by
  apply OrderIso.ext
  funext S
  apply ext
  ext u
  change u ∈ (mapLinearEquiv (e₁.trans e₂) S).toSubmodule ↔
    u ∈ (mapLinearEquiv e₂ (mapLinearEquiv e₁ S)).toSubmodule
  simp

@[simp]
theorem mapLinearEquiv_symm (e : V ≃ₗ[F] W) :
    (mapLinearEquiv e).symm = mapLinearEquiv e.symm :=
  rfl

end ProperSubspace

/-- Simplicial map between spherical Tits buildings induced by a linear equivalence
`e : V ≃ₗ[F] W` (`\label{def:stb-linear-gl-action}`). -/
noncomputable def titsBuildingMap {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W] [DecidableEq (ProperSubspace F W)]
    (e : V ≃ₗ[F] W) :
    PreAbstractSimplicialComplex.SimplicialMap
      (titsBuilding F V).toPreAbstractSimplicialComplex
      (titsBuilding F W).toPreAbstractSimplicialComplex :=
  TauCeti.AbstractSimplicialComplex.orderComplexMap
    (ProperSubspace.mapLinearEquiv e).toOrderEmbedding.toOrderHom

@[simp]
theorem titsBuildingMap_apply {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W]
    [DecidableEq (ProperSubspace F W)] (e : V ≃ₗ[F] W) (S : ProperSubspace F V) :
    titsBuildingMap e S = ProperSubspace.mapLinearEquiv e S := by
  change TauCeti.AbstractSimplicialComplex.orderComplexMap
      (ProperSubspace.mapLinearEquiv e).toOrderEmbedding.toOrderHom S =
    ProperSubspace.mapLinearEquiv e S
  rw [TauCeti.AbstractSimplicialComplex.orderComplexMap_apply]
  rfl

@[simp]
theorem titsBuildingMap_refl {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [DecidableEq (ProperSubspace F V)] :
    titsBuildingMap (LinearEquiv.refl F V) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (titsBuilding F V).toPreAbstractSimplicialComplex := by
  apply DFunLike.coe_injective
  funext S
  rw [titsBuildingMap_apply, ProperSubspace.mapLinearEquiv_refl,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply]
  rfl

theorem titsBuildingMap_trans {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W]
    {U_sp : Type z} [AddCommGroup U_sp] [Module F U_sp]
    [DecidableEq (ProperSubspace F W)] [DecidableEq (ProperSubspace F U_sp)]
    (e₁ : V ≃ₗ[F] W) (e₂ : W ≃ₗ[F] U_sp) :
    titsBuildingMap (e₁.trans e₂) =
      (titsBuildingMap e₂).comp (titsBuildingMap e₁) := by
  apply DFunLike.coe_injective
  funext S
  rw [titsBuildingMap_apply, ProperSubspace.mapLinearEquiv_trans,
    PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    titsBuildingMap_apply, titsBuildingMap_apply]
  rfl

namespace CompleteFlag

/-- Pushforward equivalence `CompleteFlag F V n ≃ CompleteFlag F W n` along a linear isomorphism
`e : V ≃ₗ[F] W` (`\label{def:stb-linear-gl-action}`). -/
noncomputable def mapLinearEquiv {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W] {n : ℕ}
    (e : V ≃ₗ[F] W) : CompleteFlag F V n ≃ CompleteFlag F W n where
  toFun C :=
    { flag := fun j ↦ ProperSubspace.mapLinearEquiv e (C.flag j)
      strictMono_flag := (ProperSubspace.mapLinearEquiv e).strictMono.comp C.strictMono_flag
      finrank_flag := fun j ↦ by
        have hrk := ProperSubspace.subspaceRank_mapLinearEquiv e (C.flag j)
        rw [ProperSubspace.subspaceRank_def, ProperSubspace.subspaceRank_def,
          ← ProperSubspace.toSubmodule_eq, ← ProperSubspace.toSubmodule_eq] at hrk
        rw [hrk]
        exact C.finrank_flag j }
  invFun C :=
    { flag := fun j ↦ ProperSubspace.mapLinearEquiv e.symm (C.flag j)
      strictMono_flag := (ProperSubspace.mapLinearEquiv e.symm).strictMono.comp C.strictMono_flag
      finrank_flag := fun j ↦ by
        have hrk := ProperSubspace.subspaceRank_mapLinearEquiv e.symm (C.flag j)
        rw [ProperSubspace.subspaceRank_def, ProperSubspace.subspaceRank_def,
          ← ProperSubspace.toSubmodule_eq, ← ProperSubspace.toSubmodule_eq] at hrk
        rw [hrk]
        exact C.finrank_flag j }
  left_inv C := by
    ext j : 2
    change ProperSubspace.mapLinearEquiv e.symm (ProperSubspace.mapLinearEquiv e (C.flag j)) =
      C.flag j
    rw [← ProperSubspace.mapLinearEquiv_symm]
    exact (ProperSubspace.mapLinearEquiv e).symm_apply_apply (C.flag j)
  right_inv C := by
    ext j : 2
    change ProperSubspace.mapLinearEquiv e (ProperSubspace.mapLinearEquiv e.symm (C.flag j)) =
      C.flag j
    exact (ProperSubspace.mapLinearEquiv e).apply_symm_apply (C.flag j)

@[simp]
theorem mapLinearEquiv_flag {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W] {n : ℕ}
    (e : V ≃ₗ[F] W) (C : CompleteFlag F V n) (j : Fin (n - 1)) :
    (mapLinearEquiv e C).flag j = ProperSubspace.mapLinearEquiv e (C.flag j) :=
  rfl

@[simp]
theorem mapLinearEquiv_refl {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] {n : ℕ} :
    mapLinearEquiv (n := n) (LinearEquiv.refl F V) =
      Equiv.refl (CompleteFlag F V n) := by
  ext C j : 3
  simp

theorem mapLinearEquiv_trans {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W]
    {U_sp : Type z} [AddCommGroup U_sp] [Module F U_sp] {n : ℕ}
    (e₁ : V ≃ₗ[F] W) (e₂ : W ≃ₗ[F] U_sp) :
    mapLinearEquiv (n := n) (e₁.trans e₂) =
      (mapLinearEquiv e₁).trans (mapLinearEquiv e₂) := by
  ext C j : 3
  simp [ProperSubspace.mapLinearEquiv_trans]

@[simp]
theorem mapLinearEquiv_symm {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W] {n : ℕ}
    (e : V ≃ₗ[F] W) :
    (mapLinearEquiv (n := n) e).symm = mapLinearEquiv e.symm :=
  rfl

end CompleteFlag

section GeneralLinearAction

variable {F : Type u} [Field F]

/-- Linear automorphism `(Fin n → F) ≃ₗ[F] (Fin n → F)` given by `Matrix.mulVecLin` of
`g : GL (Fin n) F` (`\label{def:stb-linear-gl-action}`). -/
def glLinearEquiv (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv

@[simp]
theorem glLinearEquiv_apply (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) (v : Fin n → F) :
    glLinearEquiv n g v = Matrix.mulVecLin g.val v :=
  rfl

@[simp]
theorem glLinearEquiv_one (n : ℕ) :
    glLinearEquiv n (1 : Matrix.GeneralLinearGroup (Fin n) F) =
      LinearEquiv.refl F (Fin n → F) := by
  ext v i
  simp

theorem glLinearEquiv_mul (n : ℕ) (g h : Matrix.GeneralLinearGroup (Fin n) F) :
    glLinearEquiv n (g * h) = (glLinearEquiv n h).trans (glLinearEquiv n g) := by
  ext v i
  simp [Matrix.mulVec_mulVec]

@[simp]
theorem glLinearEquiv_inv (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    glLinearEquiv n g⁻¹ = (glLinearEquiv n g).symm := by
  ext v i
  have hcomp : glLinearEquiv n (g * g⁻¹) v = v := by
    simp
  rw [glLinearEquiv_mul, LinearEquiv.trans_apply] at hcomp
  have hv :
      glLinearEquiv n g (glLinearEquiv n g⁻¹ v) =
        glLinearEquiv n g ((glLinearEquiv n g).symm v) := by
    rw [hcomp, LinearEquiv.apply_symm_apply]
  exact congrFun ((glLinearEquiv n g).injective hv) i

/-- Order automorphism of `ProperSubspacePoset F n` induced by `g ∈ GL_n(F)`
(`\label{def:stb-linear-gl-action}`). -/
def glPosetOrderIso (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ProperSubspacePoset F n ≃o ProperSubspacePoset F n :=
  ProperSubspace.mapLinearEquiv (glLinearEquiv n g)

@[simp]
theorem toSubmodule_glPosetOrderIso (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F)
    (S : ProperSubspacePoset F n) :
    (glPosetOrderIso n g S).toSubmodule = S.toSubmodule.map (Matrix.mulVecLin g.val) :=
  rfl

theorem subspaceRank_glPosetOrderIso (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F)
    (S : ProperSubspacePoset F n) :
    (glPosetOrderIso n g S).subspaceRank = S.subspaceRank :=
  ProperSubspace.subspaceRank_mapLinearEquiv (glLinearEquiv n g) S

@[simp]
theorem glPosetOrderIso_one (n : ℕ) :
    glPosetOrderIso n (1 : Matrix.GeneralLinearGroup (Fin n) F) =
      OrderIso.refl (ProperSubspacePoset F n) := by
  rw [glPosetOrderIso, glLinearEquiv_one, ProperSubspace.mapLinearEquiv_refl]

theorem glPosetOrderIso_mul (n : ℕ) (g h : Matrix.GeneralLinearGroup (Fin n) F) :
    glPosetOrderIso n (g * h) = (glPosetOrderIso n h).trans (glPosetOrderIso n g) := by
  rw [glPosetOrderIso, glLinearEquiv_mul, ProperSubspace.mapLinearEquiv_trans]
  rfl

@[simp]
theorem glPosetOrderIso_inv (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    glPosetOrderIso n g⁻¹ = (glPosetOrderIso n g).symm := by
  rw [glPosetOrderIso, glLinearEquiv_inv, ← ProperSubspace.mapLinearEquiv_symm]
  rfl

/-- Simplicial automorphism of the standard Tits building `titsBuildingStd F n` induced by
`g ∈ GL_n(F)` (`\label{def:stb-linear-gl-action}`). -/
noncomputable def titsBuildingStdGLMap (n : ℕ) [DecidableEq (ProperSubspacePoset F n)]
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    PreAbstractSimplicialComplex.SimplicialMap
      (titsBuildingStd F n).toPreAbstractSimplicialComplex
      (titsBuildingStd F n).toPreAbstractSimplicialComplex :=
  titsBuildingMap (glLinearEquiv n g)

@[simp]
theorem titsBuildingStdGLMap_apply (n : ℕ) [DecidableEq (ProperSubspacePoset F n)]
    (g : Matrix.GeneralLinearGroup (Fin n) F) (S : ProperSubspacePoset F n) :
    titsBuildingStdGLMap n g S = glPosetOrderIso n g S := by
  rw [titsBuildingStdGLMap, titsBuildingMap_apply]
  rfl

@[simp]
theorem titsBuildingStdGLMap_one (n : ℕ) [DecidableEq (ProperSubspacePoset F n)] :
    titsBuildingStdGLMap n (1 : Matrix.GeneralLinearGroup (Fin n) F) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (titsBuildingStd F n).toPreAbstractSimplicialComplex := by
  rw [titsBuildingStdGLMap, glLinearEquiv_one, titsBuildingMap_refl]

theorem titsBuildingStdGLMap_mul (n : ℕ) [DecidableEq (ProperSubspacePoset F n)]
    (g h : Matrix.GeneralLinearGroup (Fin n) F) :
    titsBuildingStdGLMap n (g * h) =
      (titsBuildingStdGLMap n g).comp (titsBuildingStdGLMap n h) := by
  rw [titsBuildingStdGLMap, glLinearEquiv_mul, titsBuildingMap_trans]
  rfl

/-- Permutation of standard complete flags induced by `g ∈ GL_n(F)`
(`\label{def:stb-linear-gl-action}`). -/
noncomputable def glCompleteFlagEquiv (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    CompleteFlag F (Fin n → F) n ≃ CompleteFlag F (Fin n → F) n :=
  CompleteFlag.mapLinearEquiv (glLinearEquiv n g)

@[simp]
theorem glCompleteFlagEquiv_flag (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F)
    (C : CompleteFlag F (Fin n → F) n) (j : Fin (n - 1)) :
    (glCompleteFlagEquiv n g C).flag j = glPosetOrderIso n g (C.flag j) :=
  rfl

/-- Left `GL_n(F)` group action on `CompleteFlag F (Fin n → F) n`
(`\label{def:stb-linear-gl-action}`). -/
noncomputable instance instMulActionGLCompleteFlag (n : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin n) F) (CompleteFlag F (Fin n → F) n) where
  smul g C := glCompleteFlagEquiv n g C
  one_smul C := by
    change CompleteFlag.mapLinearEquiv (glLinearEquiv n 1) C = C
    rw [glLinearEquiv_one, CompleteFlag.mapLinearEquiv_refl]
    rfl
  mul_smul g h C := by
    change CompleteFlag.mapLinearEquiv (glLinearEquiv n (g * h)) C =
      CompleteFlag.mapLinearEquiv (glLinearEquiv n g)
        (CompleteFlag.mapLinearEquiv (glLinearEquiv n h) C)
    rw [glLinearEquiv_mul, CompleteFlag.mapLinearEquiv_trans]
    rfl

@[simp]
theorem gl_smul_completeFlag_flag (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F)
    (C : CompleteFlag F (Fin n → F) n) (j : Fin (n - 1)) :
    (g • C).flag j = glPosetOrderIso n g (C.flag j) :=
  rfl

end GeneralLinearAction

/-! ### 2. Coordinate apartments, complete flags, adapted bases, and flag transitivity -/

section ApartmentsAndFlags

variable {F : Type u} [DivisionRing F]
variable {V : Type v} [AddCommGroup V] [Module F V]
variable {W : Type w} [AddCommGroup W] [Module F W]

/-- Coordinate characterization of membership in `basisSpanSubspace b I`
(`\label{thm:stb-apartment-embedding}`). -/
theorem mem_basisSpanSubspace_iff {n : ℕ} (b : Module.Basis (Fin n) F V)
    {I : Finset (Fin n)} {v : V} :
    v ∈ basisSpanSubspace b I ↔ ∀ i : Fin n, i ∉ I → b.repr v i = 0 := by
  rw [basisSpanSubspace_eq, Module.Basis.mem_span_image, Finsupp.support_subset_iff]
  constructor
  · intro h i hi
    exact h i (fun hc ↦ hi (Finset.mem_coe.mp hc))
  · intro h i hi
    exact h i (fun hc ↦ hi (Finset.mem_coe.mpr hc))

@[simp]
theorem self_mem_basisSpanSubspace_iff {n : ℕ} (b : Module.Basis (Fin n) F V)
    {I : Finset (Fin n)} {i : Fin n} :
    b i ∈ basisSpanSubspace b I ↔ i ∈ I := by
  rw [basisSpanSubspace_eq, b.self_mem_span_image]
  exact Finset.mem_coe

@[simp]
theorem basisSpanSubspace_univ {n : ℕ} (b : Module.Basis (Fin n) F V) :
    basisSpanSubspace b Finset.univ = ⊤ := by
  rw [basisSpanSubspace_eq, Finset.coe_univ, Set.image_univ, b.span_eq]

/-- `basisSpanSubspace b` reflects and preserves subset inclusion
(`\label{thm:stb-apartment-embedding}`). -/
@[simp]
theorem basisSpanSubspace_le_iff {n : ℕ} (b : Module.Basis (Fin n) F V)
    {I J : Finset (Fin n)} :
    basisSpanSubspace b I ≤ basisSpanSubspace b J ↔ I ⊆ J := by
  constructor
  · intro hle i hi
    have hmem : b i ∈ basisSpanSubspace b J := hle ((self_mem_basisSpanSubspace_iff b).mpr hi)
    exact (self_mem_basisSpanSubspace_iff b).mp hmem
  · exact basisSpanSubspace_mono b

theorem basisSpanSubspace_injective {n : ℕ} (b : Module.Basis (Fin n) F V) :
    Function.Injective (basisSpanSubspace b) := by
  intro I J hIJ
  apply Finset.Subset.antisymm
  · exact (basisSpanSubspace_le_iff b).mp hIJ.le
  · exact (basisSpanSubspace_le_iff b).mp hIJ.ge

/-- The dimension of `basisSpanSubspace b I` equals `I.card`
(`\label{thm:stb-apartment-embedding}`). -/
@[simp]
theorem finrank_basisSpanSubspace {n : ℕ} (b : Module.Basis (Fin n) F V)
    (I : Finset (Fin n)) :
    Module.finrank F (basisSpanSubspace b I) = I.card := by
  classical
  rw [basisSpanSubspace_eq, ← Finset.coe_image]
  have hli : LinearIndepOn F id ((I.image b : Finset V) : Set V) := by
    rw [Finset.coe_image]
    exact (b.linearIndepOn (I : Set (Fin n))).id_image
  rw [finrank_span_finset_eq_card hli, Finset.card_image_of_injective I b.injective]

theorem basisSpanSubspace_ne_bot {n : ℕ} (b : Module.Basis (Fin n) F V)
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    basisSpanSubspace b I ≠ ⊥ := by
  rcases hI with ⟨i, hi⟩
  intro hbot
  have hmem : b i ∈ basisSpanSubspace b I := (self_mem_basisSpanSubspace_iff b).mpr hi
  rw [hbot, Submodule.mem_bot] at hmem
  exact b.ne_zero i hmem

theorem basisSpanSubspace_ne_top {n : ℕ} (b : Module.Basis (Fin n) F V)
    {I : Finset (Fin n)} (hI : I ≠ Finset.univ) :
    basisSpanSubspace b I ≠ ⊤ := by
  intro htop
  apply hI
  apply basisSpanSubspace_injective b
  rw [htop, basisSpanSubspace_univ]

theorem basisSpanSubspace_map {n : ℕ} (b : Module.Basis (Fin n) F V)
    (e : V ≃ₗ[F] W) (I : Finset (Fin n)) :
    basisSpanSubspace (b.map e) I = (basisSpanSubspace b I).map e.toLinearMap := by
  rw [basisSpanSubspace_eq, basisSpanSubspace_eq, Submodule.map_span, ← Set.image_comp]
  rfl

/-- Strict order embedding `ProperFinset n ↪o ProperSubspace F V` realizing the apartment attached
to an `F`-basis `b` (`\label{thm:stb-apartment-embedding}`). -/
noncomputable def apartmentEmbedding {n : ℕ} (b : Module.Basis (Fin n) F V) :
    ProperFinset n ↪o ProperSubspace F V where
  toFun I :=
    ⟨basisSpanSubspace b I.1, basisSpanSubspace_ne_bot b I.2.1, basisSpanSubspace_ne_top b I.2.2⟩
  inj' I J hIJ := by
    apply ProperFinset.ext
    exact basisSpanSubspace_injective b (congrArg Subtype.val hIJ)
  map_rel_iff' := by
    intro I J
    change basisSpanSubspace b I.1 ≤ basisSpanSubspace b J.1 ↔ I ≤ J
    rw [basisSpanSubspace_le_iff, ProperFinset.le_iff]

@[simp]
theorem toSubmodule_apartmentEmbedding {n : ℕ} (b : Module.Basis (Fin n) F V)
    (I : ProperFinset n) :
    (apartmentEmbedding b I).toSubmodule = basisSpanSubspace b I.1 :=
  rfl

theorem subspaceRank_apartmentEmbedding {n : ℕ} (b : Module.Basis (Fin n) F V)
    (I : ProperFinset n) :
    (apartmentEmbedding b I).subspaceRank = I.1.card :=
  finrank_basisSpanSubspace b I.1

theorem mapLinearEquiv_apartmentEmbedding {n : ℕ} (b : Module.Basis (Fin n) F V)
    (e : V ≃ₗ[F] W) (I : ProperFinset n) :
    ProperSubspace.mapLinearEquiv e (apartmentEmbedding b I) =
      apartmentEmbedding (b.map e) I := by
  apply ProperSubspace.ext
  exact (basisSpanSubspace_map b e I.1).symm

/-- Simplicial apartment embedding from the order complex of `ProperFinset n` into
`titsBuilding F V` (`\label{thm:stb-apartment-embedding}`). -/
noncomputable def apartmentSimplicialMap [DecidableEq (ProperSubspace F V)] {n : ℕ}
    (b : Module.Basis (Fin n) F V) :
    PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.AbstractSimplicialComplex.orderComplex
        (ProperFinset n)).toPreAbstractSimplicialComplex
      (titsBuilding F V).toPreAbstractSimplicialComplex :=
  TauCeti.AbstractSimplicialComplex.orderComplexMap (apartmentEmbedding b).toOrderHom

@[simp]
theorem apartmentSimplicialMap_apply [DecidableEq (ProperSubspace F V)] {n : ℕ}
    (b : Module.Basis (Fin n) F V) (I : ProperFinset n) :
    apartmentSimplicialMap b I = apartmentEmbedding b I := by
  change TauCeti.AbstractSimplicialComplex.orderComplexMap (apartmentEmbedding b).toOrderHom I =
    apartmentEmbedding b I
  rw [TauCeti.AbstractSimplicialComplex.orderComplexMap_apply]
  rfl

/-- Cardinality of the coordinate prefix filter `{i : Fin n | i.val < k}` for `k ≤ n`
(`\label{thm:stb-apartment-embedding}`). -/
theorem card_filter_lt_of_le {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  have heq :
      (Finset.univ.filter fun i : Fin n ↦ i.val < k).map
          ⟨Fin.val, Fin.val_injective⟩ =
        Finset.range k := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hm
      exact ⟨⟨m, Nat.lt_of_lt_of_le hm hk⟩, hm, rfl⟩
  have hcard := congrArg Finset.card heq
  simpa only [Finset.card_map, Finset.card_range] using hcard

/-- The `j`-th permuted prefix subset `{σ(0), ..., σ(j)}` as an element of `ProperFinset n`
(`\label{thm:stb-apartment-embedding}`). -/
def prefixProperFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) : ProperFinset n :=
  ⟨(Finset.univ.filter fun i : Fin n ↦ i.val < j.val + 1).map σ.toEmbedding, by
    have hjn : j.val + 1 < n := by omega
    have hcard :
        ((Finset.univ.filter fun i : Fin n ↦ i.val < j.val + 1).map σ.toEmbedding).card =
          j.val + 1 := by
      rw [Finset.card_map]
      exact card_filter_lt_of_le hjn.le
    constructor
    · refine Finset.card_pos.mp ?_
      omega
    · intro huniv
      have hcu :
          ((Finset.univ.filter fun i : Fin n ↦ i.val < j.val + 1).map σ.toEmbedding).card = n := by
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      omega⟩

@[simp]
theorem mem_prefixProperFinset_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1))
    (p : Fin n) :
    p ∈ (prefixProperFinset σ j).1 ↔ (σ.symm p).val ≤ j.val := by
  simp only [prefixProperFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Equiv.symm_apply_apply]
    omega
  · intro hp
    refine ⟨σ.symm p, ?_, σ.apply_symm_apply p⟩
    omega

theorem mem_prefixProperFinset_one_iff {n : ℕ} (j : Fin (n - 1)) (p : Fin n) :
    p ∈ (prefixProperFinset (1 : Equiv.Perm (Fin n)) j).1 ↔ p.val ≤ j.val :=
  mem_prefixProperFinset_iff 1 j p

@[simp]
theorem card_prefixProperFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    (prefixProperFinset σ j).1.card = j.val + 1 := by
  have hjn : j.val + 1 ≤ n := by omega
  simp only [prefixProperFinset, Finset.card_map]
  exact card_filter_lt_of_le hjn

theorem strictMono_prefixProperFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    StrictMono (prefixProperFinset σ) := by
  intro j₁ j₂ hj
  rw [ProperFinset.lt_iff, Finset.ssubset_iff_subset_ne]
  constructor
  · intro p hp
    rw [mem_prefixProperFinset_iff] at hp ⊢
    omega
  · intro heq
    have hc := congrArg Finset.card heq
    rw [card_prefixProperFinset, card_prefixProperFinset] at hc
    omega

/-- Complete flag `C_{b, σ}` associated to an `F`-basis `b : Basis (Fin n) F V` and permutation
`σ : Perm (Fin n)` (`\label{thm:stb-apartment-embedding}`). -/
noncomputable def basisCompleteFlag {n : ℕ} (b : Module.Basis (Fin n) F V)
    (σ : Equiv.Perm (Fin n)) : CompleteFlag F V n where
  flag j := apartmentEmbedding b (prefixProperFinset σ j)
  strictMono_flag := (apartmentEmbedding b).strictMono.comp (strictMono_prefixProperFinset σ)
  finrank_flag j := by
    rw [toSubmodule_apartmentEmbedding, finrank_basisSpanSubspace, card_prefixProperFinset]

@[simp]
theorem basisCompleteFlag_flag_toSubmodule {n : ℕ} (b : Module.Basis (Fin n) F V)
    (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    ((basisCompleteFlag b σ).flag j).toSubmodule =
      basisSpanSubspace b (prefixProperFinset σ j).1 :=
  rfl

theorem mapLinearEquiv_basisCompleteFlag {n : ℕ} (b : Module.Basis (Fin n) F V)
    (e : V ≃ₗ[F] W) (σ : Equiv.Perm (Fin n)) :
    CompleteFlag.mapLinearEquiv e (basisCompleteFlag b σ) =
      basisCompleteFlag (b.map e) σ := by
  ext j : 2
  exact mapLinearEquiv_apartmentEmbedding b e (prefixProperFinset σ j)

/-- Pullback of the first `m` steps of a complete flag in `V` of dimension `m + 2` to its top
hyperplane `H = C.flag (Fin.last m)` (`\label{thm:stb-flag-transitivity}`). -/
noncomputable def restrictCompleteFlagToLast {m : ℕ}
    (C : CompleteFlag F V (m + 2)) :
    CompleteFlag F (C.flag (Fin.last m)).toSubmodule (m + 1) where
  flag j :=
    ⟨Submodule.comap (C.flag (Fin.last m)).toSubmodule.subtype (C.flag j.castSucc).toSubmodule, by
      have hle : (C.flag j.castSucc).toSubmodule ≤ (C.flag (Fin.last m)).toSubmodule :=
        (C.strictMono_flag (Fin.castSucc_lt_last j)).le
      have hequiv := Submodule.comapSubtypeEquivOfLe hle
      have hfinH : Module.finrank F (C.flag (Fin.last m)).toSubmodule = m + 1 :=
        C.finrank_flag (Fin.last m)
      have hfinJ :
          Module.finrank F
              (Submodule.comap (C.flag (Fin.last m)).toSubmodule.subtype
                (C.flag j.castSucc).toSubmodule) =
            j.val + 1 :=
        hequiv.finrank_eq.trans (C.finrank_flag j.castSucc)
      constructor
      · intro hbot
        rw [hbot, finrank_bot] at hfinJ
        omega
      · intro htop
        rw [htop, finrank_top, hfinH] at hfinJ
        omega⟩
  strictMono_flag j₁ j₂ hj := by
    change Submodule.comap (C.flag (Fin.last m)).toSubmodule.subtype
        (C.flag j₁.castSucc).toSubmodule <
      Submodule.comap (C.flag (Fin.last m)).toSubmodule.subtype
        (C.flag j₂.castSucc).toSubmodule
    have hlt : (C.flag j₁.castSucc).toSubmodule < (C.flag j₂.castSucc).toSubmodule :=
      C.strictMono_flag (Fin.castSucc_lt_castSucc_iff.mpr hj)
    have hle₂ : (C.flag j₂.castSucc).toSubmodule ≤ (C.flag (Fin.last m)).toSubmodule :=
      (C.strictMono_flag (Fin.castSucc_lt_last j₂)).le
    apply lt_of_le_of_ne (Submodule.comap_mono hlt.le)
    intro heq
    have hmap :=
      congrArg (Submodule.map (C.flag (Fin.last m)).toSubmodule.subtype) heq
    rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_eq_right.mpr (hlt.le.trans hle₂), inf_eq_right.mpr hle₂] at hmap
    exact hlt.ne hmap
  finrank_flag j := by
    have hle : (C.flag j.castSucc).toSubmodule ≤ (C.flag (Fin.last m)).toSubmodule :=
      (C.strictMono_flag (Fin.castSucc_lt_last j)).le
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.trans (C.finrank_flag j.castSucc)

/-- Every complete flag in an `n`-dimensional vector space over a division ring `F` admits an
adapted basis `b` such that `C = basisCompleteFlag b 1`
(`\label{thm:stb-flag-transitivity}`). -/
theorem exists_adapted_basis_of_completeFlag :
    ∀ {n : ℕ} {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n → ∀ C : CompleteFlag F V n,
        ∃ b : Module.Basis (Fin n) F V, C = basisCompleteFlag b 1
  | 0, V, _, _, _, hn, C => by
      refine ⟨Module.finBasisOfFinrankEq F V hn, ?_⟩
      ext j : 2
      exact Fin.elim0 j
  | 1, V, _, _, _, hn, C => by
      refine ⟨Module.finBasisOfFinrankEq F V hn, ?_⟩
      ext j : 2
      exact Fin.elim0 j
  | m + 2, V, _, _, _, hn, C => by
      let H : Submodule F V := (C.flag (Fin.last m)).toSubmodule
      have hfinH : Module.finrank F H = m + 1 := C.finrank_flag (Fin.last m)
      obtain ⟨bH, hbH⟩ :=
        exists_adapted_basis_of_completeFlag (n := m + 1) (V := H) hfinH
          (restrictCompleteFlagToLast C)
      have hne_top : H ≠ ⊤ := (C.flag (Fin.last m)).ne_top
      have hex_y : ∃ y : V, y ∉ H := by
        by_contra hall
        push Not at hall
        apply hne_top
        rw [eq_top_iff]
        intro x _
        exact hall x
      rcases hex_y with ⟨y, hyH⟩
      have hli : ∀ (c : F), ∀ x ∈ H, c • y + x = 0 → c = 0 := by
        intro c x hx hsum
        by_contra hc
        apply hyH
        have hy_eq : y = -(c⁻¹ • x) := by
          have h1 : c • y = -x := eq_neg_of_add_eq_zero_left hsum
          calc
            y = c⁻¹ • (c • y) := (inv_smul_smul₀ hc y).symm
            _ = c⁻¹ • (-x) := by rw [h1]
            _ = -(c⁻¹ • x) := smul_neg c⁻¹ x
        rw [hy_eq]
        exact H.neg_mem (H.smul_mem c⁻¹ hx)
      let S_sup : Submodule F V := Submodule.span F ({y} : Set V) ⊔ H
      have hsup_top : S_sup = ⊤ := by
        have hlt_sup : H < S_sup := by
          apply lt_of_le_of_ne le_sup_right
          intro heq
          apply hyH
          rw [heq]
          exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self y)
        have hlt_dim : m + 1 < Module.finrank F S_sup := by
          rw [← hfinH]
          exact Submodule.finrank_lt_finrank_of_lt hlt_sup
        have hle_dim : Module.finrank F S_sup ≤ m + 2 := by
          rw [← hn]
          exact Submodule.finrank_le S_sup
        have heq_dim : Module.finrank F S_sup = Module.finrank F V := by
          omega
        exact Submodule.eq_of_le_of_finrank_eq le_top
          (heq_dim.trans (finrank_top F V).symm)
      have hsp : ∀ z : V, ∃ c : F, z + c • y ∈ H := by
        intro z
        have hz : z ∈ S_sup := by
          rw [hsup_top]
          trivial
        rw [Submodule.mem_sup] at hz
        rcases hz with ⟨u, hu, x, hx, rfl⟩
        rw [Submodule.mem_span_singleton] at hu
        rcases hu with ⟨a, rfl⟩
        refine ⟨-a, ?_⟩
        have hcancel : a • y + x + -a • y = x := by
          rw [add_right_comm, ← add_smul, add_neg_cancel, zero_smul, zero_add]
        rw [hcancel]
        exact hx
      let b : Module.Basis (Fin (m + 2)) F V := Module.Basis.mkFinSnoc bH y hli hsp
      refine ⟨b, ?_⟩
      ext j : 2
      apply ProperSubspace.ext
      change (C.flag j).toSubmodule =
        basisSpanSubspace b (prefixProperFinset (1 : Equiv.Perm (Fin (m + 2))) j).1
      refine Fin.lastCases ?_ ?_ j
      · have himg :
            b '' ((prefixProperFinset (1 : Equiv.Perm (Fin (m + 2))) (Fin.last m)).1 :
                Set (Fin (m + 2))) =
              Set.range (H.subtype ∘ bH) := by
          ext v
          simp only [Set.mem_image, Finset.mem_coe, mem_prefixProperFinset_one_iff,
            Fin.val_last, Set.mem_range, Function.comp_apply]
          constructor
          · rintro ⟨i, hi, rfl⟩
            have hi' : i ≠ Fin.last (m + 1) := by
              intro hl
              rw [hl, Fin.val_last] at hi
              omega
            obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hi'
            refine ⟨k, ?_⟩
            simp [b, Fin.snoc_castSucc]
          · rintro ⟨k, rfl⟩
            refine ⟨k.castSucc, ?_, ?_⟩
            · rw [Fin.val_castSucc]
              have hk_lt : k.val < m + 1 := k.isLt
              omega
            · simp [b, Fin.snoc_castSucc]
        rw [basisSpanSubspace_eq, himg, Set.range_comp, Submodule.span_image, bH.span_eq,
          Submodule.map_subtype_top]
      · intro k
        have hk_flag :=
          congrArg (fun D ↦ (D.flag k).toSubmodule) hbH
        change Submodule.comap H.subtype (C.flag k.castSucc).toSubmodule =
          basisSpanSubspace bH (prefixProperFinset (1 : Equiv.Perm (Fin (m + 1))) k).1 at hk_flag
        have hle_k : (C.flag k.castSucc).toSubmodule ≤ H :=
          (C.strictMono_flag (Fin.castSucc_lt_last k)).le
        have hmap_k := congrArg (Submodule.map H.subtype) hk_flag
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle_k, basisSpanSubspace_eq,
          Submodule.map_span, ← Set.image_comp] at hmap_k
        rw [hmap_k, basisSpanSubspace_eq]
        congr 1
        ext v
        simp only [Set.mem_image, Finset.mem_coe, mem_prefixProperFinset_one_iff,
          Fin.val_castSucc, Function.comp_apply]
        constructor
        · rintro ⟨i, hi, rfl⟩
          refine ⟨i.castSucc, by simpa using hi, ?_⟩
          simp [b, Fin.snoc_castSucc]
        · rintro ⟨i, hi, rfl⟩
          have hi' : i ≠ Fin.last (m + 1) := by
            intro hl
            rw [hl, Fin.val_last] at hi
            omega
          obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hi'
          refine ⟨r, by simpa using hi, ?_⟩
          simp [b, Fin.snoc_castSucc]

/-- Adapted-basis theorem specialized to `Fin n → F` (`\label{thm:stb-flag-transitivity}`). -/
theorem exists_adapted_basis_std {n : ℕ} (C : CompleteFlag F (Fin n → F) n) :
    ∃ b : Module.Basis (Fin n) F (Fin n → F), C = basisCompleteFlag b 1 :=
  exists_adapted_basis_of_completeFlag (Module.finrank_fin_fun (R := F) (n := n)) C

/-- `V ≃ₗ[F] V` acts transitively on `CompleteFlag F V n` whenever `finrank F V = n`
(`\label{thm:stb-flag-transitivity}`). -/
theorem exists_linearEquiv_map_completeFlag {n : ℕ} [FiniteDimensional F V]
    (hn : Module.finrank F V = n) (C₁ C₂ : CompleteFlag F V n) :
    ∃ e : V ≃ₗ[F] V, CompleteFlag.mapLinearEquiv e C₁ = C₂ := by
  obtain ⟨b₁, rfl⟩ := exists_adapted_basis_of_completeFlag hn C₁
  obtain ⟨b₂, rfl⟩ := exists_adapted_basis_of_completeFlag hn C₂
  let e : V ≃ₗ[F] V := b₁.equiv b₂ (Equiv.refl (Fin n))
  refine ⟨e, ?_⟩
  rw [mapLinearEquiv_basisCompleteFlag]
  have hmap : b₁.map e = b₂ := by
    ext i
    simp [e]
  rw [hmap]

end ApartmentsAndFlags

section StandardFlagAndGLTransitivity

/-- `standardSubspace F n k` agrees with `basisSpanSubspace` of the standard basis on `{i | i < k}`
(`\label{thm:stb-apartment-embedding}`). -/
theorem standardSubspace_eq_basisSpanSubspace (F : Type u) [DivisionRing F] (n k : ℕ) :
    standardSubspace F n k =
      basisSpanSubspace (Pi.basisFun F (Fin n))
        (Finset.univ.filter fun i : Fin n ↦ i.val < k) := by
  rw [standardSubspace_eq, basisSpanSubspace_eq]
  congr 1
  ext v
  constructor
  · rintro ⟨i, hik, rfl⟩
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩), ?_⟩
    exact Pi.basisFun_apply F (Fin n) i
  · rintro ⟨i, hi, rfl⟩
    have hik : i.val < k := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    exact ⟨i, hik, Pi.basisFun_apply F (Fin n) i⟩

/-- Coordinate vanishing characterization of `standardSubspace F n k`
(`\label{thm:stb-apartment-embedding}`). -/
theorem mem_standardSubspace_iff {F : Type u} [DivisionRing F] {n k : ℕ} {v : Fin n → F} :
    v ∈ standardSubspace F n k ↔ ∀ i : Fin n, k ≤ i.val → v i = 0 := by
  rw [standardSubspace_eq_basisSpanSubspace, mem_basisSpanSubspace_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Pi.basisFun_repr]

@[simp]
theorem standardSubspace_self (F : Type u) [DivisionRing F] (n : ℕ) :
    standardSubspace F n n = ⊤ := by
  rw [standardSubspace_eq_basisSpanSubspace]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val < n) = Finset.univ := by
    ext i
    exact ⟨fun _ ↦ Finset.mem_univ i,
      fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩⟩
  rw [hfilt, basisSpanSubspace_univ]

/-- Exact dimension `finrank (standardSubspace F n k) = k` for `k ≤ n`
(`\label{thm:stb-apartment-embedding}`). -/
theorem finrank_standardSubspace (F : Type u) [DivisionRing F] {n k : ℕ} (hk : k ≤ n) :
    Module.finrank F (standardSubspace F n k) = k := by
  rw [standardSubspace_eq_basisSpanSubspace, finrank_basisSpanSubspace]
  exact card_filter_lt_of_le hk

theorem standardSubspace_ne_bot_and_ne_top (F : Type u) [DivisionRing F] {n : ℕ}
    (j : Fin (n - 1)) :
    standardSubspace F n (j.val + 1) ≠ ⊥ ∧ standardSubspace F n (j.val + 1) ≠ ⊤ := by
  rw [standardSubspace_eq_basisSpanSubspace]
  have hpref :
      (Finset.univ.filter fun i : Fin n ↦ i.val < j.val + 1) =
        (prefixProperFinset (1 : Equiv.Perm (Fin n)) j).1 := by
    ext i
    rw [Finset.mem_filter, mem_prefixProperFinset_one_iff]
    exact ⟨fun h ↦ by omega, fun h ↦ ⟨Finset.mem_univ i, by omega⟩⟩
  rw [hpref]
  exact ⟨basisSpanSubspace_ne_bot (Pi.basisFun F (Fin n)) (prefixProperFinset 1 j).2.1,
    basisSpanSubspace_ne_top (Pi.basisFun F (Fin n)) (prefixProperFinset 1 j).2.2⟩

/-- The standard coordinate complete flag `(U_1 < U_2 < ... < U_{n-1})` in `Fin n → F`
built directly from `standardSubspace F n (j.val + 1)`
(`\label{thm:stb-apartment-embedding}`). -/
noncomputable def standardCompleteFlag (F : Type u) [DivisionRing F] (n : ℕ) :
    CompleteFlag F (Fin n → F) n where
  flag j := ⟨standardSubspace F n (j.val + 1), standardSubspace_ne_bot_and_ne_top F j⟩
  strictMono_flag j₁ j₂ hj := by
    change standardSubspace F n (j₁.val + 1) < standardSubspace F n (j₂.val + 1)
    apply lt_of_le_of_ne (standardSubspace_mono F n (by omega))
    intro heq
    have hdim := congrArg (fun S : Submodule F (Fin n → F) ↦ Module.finrank F S) heq
    rw [finrank_standardSubspace F (by omega), finrank_standardSubspace F (by omega)] at hdim
    omega
  finrank_flag j := finrank_standardSubspace F (by omega)

@[simp]
theorem standardCompleteFlag_flag_toSubmodule (F : Type u) [DivisionRing F] {n : ℕ}
    (j : Fin (n - 1)) :
    ((standardCompleteFlag F n).flag j).toSubmodule = standardSubspace F n (j.val + 1) :=
  rfl

/-- `standardCompleteFlag F n` coincides with `basisCompleteFlag (Pi.basisFun F (Fin n)) 1`
(`\label{thm:stb-apartment-embedding}`). -/
theorem standardCompleteFlag_eq_basisCompleteFlag (F : Type u) [DivisionRing F] (n : ℕ) :
    standardCompleteFlag F n = basisCompleteFlag (Pi.basisFun F (Fin n)) 1 := by
  ext j : 2
  apply ProperSubspace.ext
  change standardSubspace F n (j.val + 1) =
    basisSpanSubspace (Pi.basisFun F (Fin n)) (prefixProperFinset 1 j).1
  rw [standardSubspace_eq_basisSpanSubspace]
  congr 1
  ext i
  rw [Finset.mem_filter, mem_prefixProperFinset_one_iff]
  exact ⟨fun h ↦ by omega, fun h ↦ ⟨Finset.mem_univ i, by omega⟩⟩

/-- Over any field `F`, `GL_n(F)` acts transitively on `CompleteFlag F (Fin n → F) n`
(`\label{thm:stb-flag-transitivity}`). -/
theorem exists_gl_smul_completeFlag {K : Type u} [Field K] {n : ℕ}
    (C₁ C₂ : CompleteFlag K (Fin n → K) n) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) K, g • C₁ = C₂ := by
  obtain ⟨e, he⟩ :=
    exists_linearEquiv_map_completeFlag (Module.finrank_fin_fun (R := K) (n := n)) C₁ C₂
  let gLin : LinearMap.GeneralLinearGroup K (Fin n → K) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K)).symm e
  let g : Matrix.GeneralLinearGroup (Fin n) K :=
    Matrix.GeneralLinearGroup.toLin.symm gLin
  refine ⟨g, ?_⟩
  have hgl : glLinearEquiv n g = e := by
    ext v i
    change (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv v i = e v i
    rw [MulEquiv.apply_symm_apply]
    rfl
  change CompleteFlag.mapLinearEquiv (glLinearEquiv n g) C₁ = C₂
  rw [hgl, he]

instance instIsPretransitiveGLCompleteFlag (K : Type u) [Field K] (n : ℕ) :
    MulAction.IsPretransitive (Matrix.GeneralLinearGroup (Fin n) K)
      (CompleteFlag K (Fin n → K) n) where
  exists_smul_eq := exists_gl_smul_completeFlag

end StandardFlagAndGLTransitivity

/-! ### 3. Concrete unconditional witnesses and rank-two non-adjacency counterexample -/

section ConcreteActionAndApartmentWitnesses

private theorem ratVecE0_eq : ratVecE0 = Pi.single 0 (1 : ℚ) :=
  rfl

private theorem ratVecE1_eq : ratVecE1 = Pi.single 1 (1 : ℚ) :=
  rfl

/-- Coordinate swap matrix in `GL_2(ℚ)` (`\label{prop:stb-apartment-action-witnesses}`). -/
def ratSwapGL2 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]], by
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Lower-shear matrix in `GL_2(ZMod 2)` (`\label{prop:stb-apartment-action-witnesses}`). -/
def zmod2ShearGL2 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
  ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![1, 1]], by decide, by decide⟩

/-- First witness for `glLinearEquiv` over `ℚ` (`\label{prop:stb-apartment-action-witnesses}`). -/
def ratSwapLinearEquiv2 : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  glLinearEquiv 2 ratSwapGL2

/-- Second witness for `glLinearEquiv` over `ZMod 2`
(`\label{prop:stb-apartment-action-witnesses}`). -/
def zmod2ShearLinearEquiv2 : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
  glLinearEquiv 2 zmod2ShearGL2

/-- First witness for `glPosetOrderIso` and `ProperSubspace.mapLinearEquiv` over `ℚ`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def ratSwapPosetIso2 : ProperSubspacePoset ℚ 2 ≃o ProperSubspacePoset ℚ 2 :=
  glPosetOrderIso 2 ratSwapGL2

/-- Second witness for `glPosetOrderIso` and `ProperSubspace.mapLinearEquiv` over `ZMod 2`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def zmod2ShearPosetIso2 :
    ProperSubspacePoset (ZMod 2) 2 ≃o ProperSubspacePoset (ZMod 2) 2 :=
  glPosetOrderIso 2 zmod2ShearGL2

/-- `ratSwapPosetIso2` maps the standard horizontal line `ratStdLine2` to `ratOppLine2`
(`\label{prop:stb-apartment-action-witnesses}`). -/
theorem ratSwapPosetIso2_stdLine :
    ratSwapPosetIso2 ratStdLine2 = ratOppLine2 := by
  apply ProperSubspace.ext
  change (Submodule.span ℚ {ratVecE0}).map (Matrix.mulVecLin ratSwapGL2.val) =
    Submodule.span ℚ {ratVecE1}
  have hswap : Matrix.mulVecLin ratSwapGL2.val ratVecE0 = ratVecE1 := by
    rw [ratVecE0_eq, ratVecE1_eq]
    ext i
    fin_cases i
    · simp [ratSwapGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [ratSwapGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [Submodule.map_span, Set.image_singleton, hswap]

/-- First witness for `titsBuildingStdGLMap` and `titsBuildingMap` over `ℚ`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def ratSwapBuildingMap2 :
    @PreAbstractSimplicialComplex.SimplicialMap
      (ProperSubspacePoset ℚ 2) (ProperSubspacePoset ℚ 2) (Classical.decEq _)
      (titsBuildingStd ℚ 2).toPreAbstractSimplicialComplex
      (titsBuildingStd ℚ 2).toPreAbstractSimplicialComplex :=
  @titsBuildingStdGLMap ℚ _ 2 (Classical.decEq _) ratSwapGL2

/-- Second witness for `titsBuildingStdGLMap` and `titsBuildingMap` over `ZMod 2`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def zmod2ShearBuildingMap2 :
    @PreAbstractSimplicialComplex.SimplicialMap
      (ProperSubspacePoset (ZMod 2) 2) (ProperSubspacePoset (ZMod 2) 2) (Classical.decEq _)
      (titsBuildingStd (ZMod 2) 2).toPreAbstractSimplicialComplex
      (titsBuildingStd (ZMod 2) 2).toPreAbstractSimplicialComplex :=
  @titsBuildingStdGLMap (ZMod 2) _ 2 (Classical.decEq _) zmod2ShearGL2

/-- First witness for `glCompleteFlagEquiv` and `CompleteFlag.mapLinearEquiv` over `ℚ`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def ratSwapFlagEquiv2 :
    CompleteFlag ℚ (Fin 2 → ℚ) 2 ≃ CompleteFlag ℚ (Fin 2 → ℚ) 2 :=
  glCompleteFlagEquiv 2 ratSwapGL2

/-- Second witness for `glCompleteFlagEquiv` and `CompleteFlag.mapLinearEquiv` over `ZMod 2`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def zmod2ShearFlagEquiv2 :
    CompleteFlag (ZMod 2) (Fin 2 → ZMod 2) 2 ≃ CompleteFlag (ZMod 2) (Fin 2 → ZMod 2) 2 :=
  glCompleteFlagEquiv 2 zmod2ShearGL2

/-- `ratSwapFlagEquiv2` transports `ratStdChamber2` to `ratOppChamber2`
(`\label{prop:stb-apartment-action-witnesses}`). -/
theorem ratSwapFlagEquiv2_stdChamber :
    ratSwapFlagEquiv2 ratStdChamber2 = ratOppChamber2 := by
  ext j : 2
  obtain rfl : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  exact ratSwapPosetIso2_stdLine

/-- First witness for `apartmentEmbedding` over `ℚ^3`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def ratStdApartment3 : ProperFinset 3 ↪o ProperSubspacePoset ℚ 3 :=
  apartmentEmbedding (Pi.basisFun ℚ (Fin 3))

/-- Second witness for `apartmentEmbedding` over `(ZMod 2)^3`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def zmod2StdApartment3 : ProperFinset 3 ↪o ProperSubspacePoset (ZMod 2) 3 :=
  apartmentEmbedding (Pi.basisFun (ZMod 2) (Fin 3))

/-- First witness for `apartmentSimplicialMap` over `ℚ^3`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def ratStdApartmentSimplicial3 :
    @PreAbstractSimplicialComplex.SimplicialMap
      (ProperFinset 3) (ProperSubspacePoset ℚ 3) (Classical.decEq _)
      (TauCeti.AbstractSimplicialComplex.orderComplex
        (ProperFinset 3)).toPreAbstractSimplicialComplex
      (titsBuildingStd ℚ 3).toPreAbstractSimplicialComplex :=
  @apartmentSimplicialMap ℚ _ (Fin 3 → ℚ) _ _ (Classical.decEq _) 3 (Pi.basisFun ℚ (Fin 3))

/-- Second witness for `apartmentSimplicialMap` over `(ZMod 2)^3`
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def zmod2StdApartmentSimplicial3 :
    @PreAbstractSimplicialComplex.SimplicialMap
      (ProperFinset 3) (ProperSubspacePoset (ZMod 2) 3) (Classical.decEq _)
      (TauCeti.AbstractSimplicialComplex.orderComplex
        (ProperFinset 3)).toPreAbstractSimplicialComplex
      (titsBuildingStd (ZMod 2) 3).toPreAbstractSimplicialComplex :=
  @apartmentSimplicialMap (ZMod 2) _ (Fin 3 → ZMod 2) _ _ (Classical.decEq _) 3
    (Pi.basisFun (ZMod 2) (Fin 3))

/-- First witness for `prefixProperFinset` in `Fin 3`
(`\label{prop:stb-apartment-action-witnesses}`). -/
def stdPrefixFinset3Zero : ProperFinset 3 :=
  prefixProperFinset (1 : Equiv.Perm (Fin 3)) ⟨0, by omega⟩

/-- Second witness for `prefixProperFinset` in `Fin 3`
(`\label{prop:stb-apartment-action-witnesses}`). -/
def revPrefixFinset3Zero : ProperFinset 3 :=
  prefixProperFinset Fin.revPerm ⟨0, by omega⟩

theorem stdPrefixFinset3Zero_ne_rev :
    stdPrefixFinset3Zero ≠ revPrefixFinset3Zero := by
  intro h
  have hmem : (0 : Fin 3) ∈ stdPrefixFinset3Zero.1 := by
    rw [stdPrefixFinset3Zero, mem_prefixProperFinset_one_iff]
    omega
  rw [h] at hmem
  simp [revPrefixFinset3Zero] at hmem

/-- First concrete witness for `standardCompleteFlag` (`ℚ^3`)
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def ratStdCompleteFlag3 : CompleteFlag ℚ (Fin 3 → ℚ) 3 :=
  standardCompleteFlag ℚ 3

/-- Second concrete witness for `standardCompleteFlag` (`(ZMod 2)^3`)
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def zmod2StdCompleteFlag3 : CompleteFlag (ZMod 2) (Fin 3 → ZMod 2) 3 :=
  standardCompleteFlag (ZMod 2) 3

/-- First witness for `basisCompleteFlag` (`ℚ^3` reversed coordinate flag)
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def ratRevBasisFlag3 : CompleteFlag ℚ (Fin 3 → ℚ) 3 :=
  basisCompleteFlag (Pi.basisFun ℚ (Fin 3)) Fin.revPerm

/-- Second witness for `basisCompleteFlag` (`(ZMod 2)^3` reversed coordinate flag)
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def zmod2RevBasisFlag3 : CompleteFlag (ZMod 2) (Fin 3 → ZMod 2) 3 :=
  basisCompleteFlag (Pi.basisFun (ZMod 2) (Fin 3)) Fin.revPerm

/-- Subspace restriction witness 1 (`ℚ^3` complete flag restricted to `U_2`)
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def ratRestrictedFlag2 :
    CompleteFlag ℚ (ratStdCompleteFlag3.flag (Fin.last 1)).toSubmodule 2 :=
  restrictCompleteFlagToLast ratStdCompleteFlag3

/-- Subspace restriction witness 2 (`(ZMod 2)^3` complete flag restricted to `U_2`)
(`\label{prop:stb-apartment-action-witnesses}`). -/
noncomputable def zmod2RestrictedFlag2 :
    CompleteFlag (ZMod 2) (zmod2StdCompleteFlag3.flag (Fin.last 1)).toSubmodule 2 :=
  restrictCompleteFlagToLast zmod2StdCompleteFlag3

/-- Sanity verification exercising the linear, poset, building, and flag action witnesses over `ℚ`
and `ZMod 2` (`\label{prop:stb-apartment-action-witnesses}`). -/
theorem concrete_action_witnesses_props :
    ratSwapLinearEquiv2 ratVecE0 = ratVecE1 ∧
      zmod2ShearLinearEquiv2 0 = 0 ∧
      (zmod2ShearPosetIso2
          (apartmentEmbedding (Pi.basisFun (ZMod 2) (Fin 2)) properFinsetTwoZero)).subspaceRank =
        1 ∧
      ratSwapBuildingMap2 ratStdLine2 = ratOppLine2 ∧
      (zmod2ShearBuildingMap2
          (apartmentEmbedding (Pi.basisFun (ZMod 2) (Fin 2)) properFinsetTwoZero)).subspaceRank =
        1 ∧
      zmod2ShearFlagEquiv2.symm (zmod2ShearFlagEquiv2 (standardCompleteFlag (ZMod 2) 2)) =
        standardCompleteFlag (ZMod 2) 2 := by
  refine ⟨?_, map_zero _, ?_, ?_, ?_, Equiv.symm_apply_apply _ _⟩
  · rw [ratVecE0_eq, ratVecE1_eq]
    ext i
    fin_cases i
    · simp [ratSwapLinearEquiv2, ratSwapGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [ratSwapLinearEquiv2, ratSwapGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [zmod2ShearPosetIso2, subspaceRank_glPosetOrderIso, subspaceRank_apartmentEmbedding]
    decide
  · rw [ratSwapBuildingMap2, @titsBuildingStdGLMap_apply ℚ _ 2 (Classical.decEq _)]
    exact ratSwapPosetIso2_stdLine
  · rw [zmod2ShearBuildingMap2, @titsBuildingStdGLMap_apply (ZMod 2) _ 2 (Classical.decEq _),
      subspaceRank_glPosetOrderIso, subspaceRank_apartmentEmbedding]
    decide

/-- Sanity verification exercising the apartment embedding, simplicial map, basis-flag, and
restricted-flag witnesses over `ℚ` and `ZMod 2` (`\label{prop:stb-apartment-action-witnesses}`). -/
theorem concrete_apartment_and_flag_witnesses_props :
    (ratStdApartment3 stdPrefixFinset3Zero).subspaceRank = 1 ∧
      (zmod2StdApartment3 stdPrefixFinset3Zero).subspaceRank = 1 ∧
      ratStdApartmentSimplicial3 stdPrefixFinset3Zero = ratStdApartment3 stdPrefixFinset3Zero ∧
      zmod2StdApartmentSimplicial3 revPrefixFinset3Zero = zmod2StdApartment3 revPrefixFinset3Zero ∧
      Module.finrank ℚ (ratRevBasisFlag3.flag ⟨0, by omega⟩).toSubmodule = 1 ∧
      Module.finrank (ZMod 2) (zmod2RevBasisFlag3.flag ⟨0, by omega⟩).toSubmodule = 1 ∧
      Module.finrank ℚ (ratRestrictedFlag2.flag ⟨0, by omega⟩).toSubmodule = 1 ∧
      Module.finrank (ZMod 2) (zmod2RestrictedFlag2.flag ⟨0, by omega⟩).toSubmodule = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ratRevBasisFlag3.finrank_flag _, zmod2RevBasisFlag3.finrank_flag _,
    ratRestrictedFlag2.finrank_flag _, zmod2RestrictedFlag2.finrank_flag _⟩
  · rw [ratStdApartment3, subspaceRank_apartmentEmbedding, stdPrefixFinset3Zero,
      card_prefixProperFinset]
  · rw [zmod2StdApartment3, subspaceRank_apartmentEmbedding, stdPrefixFinset3Zero,
      card_prefixProperFinset]
  · rw [ratStdApartmentSimplicial3,
      @apartmentSimplicialMap_apply ℚ _ (Fin 3 → ℚ) _ _ (Classical.decEq _) 3, ratStdApartment3]
  · rw [zmod2StdApartmentSimplicial3,
      @apartmentSimplicialMap_apply (ZMod 2) _ (Fin 3 → ZMod 2) _ _ (Classical.decEq _) 3,
      zmod2StdApartment3]

/-- Negative / sharpness witness: `ratStdLine2` and `ratOppLine2` lie in the same apartment of
`ℚ^2` yet are incomparable, so their pair does NOT span an edge in `titsBuildingStd ℚ 2`
(`\label{prop:stb-apartment-action-witnesses}`). -/
theorem pair_ratStd_ratOpp_not_mem_titsBuildingStd2
    [DecidableEq (ProperSubspacePoset ℚ 2)] :
    ({ratStdLine2, ratOppLine2} : Finset (ProperSubspacePoset ℚ 2)) ∉ titsBuildingStd ℚ 2 := by
  change ({ratStdLine2, ratOppLine2} : Finset (ProperSubspacePoset ℚ 2)) ∉
    TauCeti.AbstractSimplicialComplex.orderComplex (ProperSubspacePoset ℚ 2)
  rw [TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff]
  rintro (hle | hle)
  · have hmem : ratVecE0 ∈ Submodule.span ℚ {ratVecE1} :=
      hle (Submodule.mem_span_singleton_self ratVecE0)
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have h0 : (0 : ℚ) = 1 := by
      simpa [ratVecE0_eq, ratVecE1_eq] using congrFun hc 0
    exact zero_ne_one h0
  · have hmem : ratVecE1 ∈ Submodule.span ℚ {ratVecE0} :=
      hle (Submodule.mem_span_singleton_self ratVecE1)
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have h1 : (0 : ℚ) = 1 := by
      simpa [ratVecE0_eq, ratVecE1_eq] using congrFun hc 1
    exact zero_ne_one h1

end ConcreteActionAndApartmentWitnesses

end NumberTheory.KTheory.SolomonTitsBuilding
