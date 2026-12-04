module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.VonNeumann
import PaperLib.Analysis.CStarAlgebra.Irreducible
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Lattice
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Basic.Real.Basic

/-!
# Von Neumann Automorphism Extensions for Quasi-Local Spin Algebras

This module establishes unitary implementation on the tracial GNS Hilbert space
`CStarAlgebra.QuasiLocalGNS` and unique weak-operator-topology (WOT) continuous von Neumann
algebra extension for unital `⋆`-isomorphisms between quasi-local spin algebras, together with
non-vacuity witnesses on the infinite qubit chain, using only standard Lean axioms.

## Main declarations

- `CStarAlgebra.quasiLocalGNSAutUnitary`, `CStarAlgebra.quasiLocalGNSAutUnitary_def`: unitary
  operator implementing a unital `⋆`-isomorphism
  `e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂` on the tracial GNS Hilbert
  spaces, with functoriality `quasiLocalGNSAutUnitary_symm`, `quasiLocalGNSAutUnitary_refl`,
  and `quasiLocalGNSAutUnitary_trans`.
- `CStarAlgebra.quasiLocalVNAut`, `CStarAlgebra.quasiLocalVNAut_def`: canonical von Neumann
  algebra `⋆`-isomorphism extending `e` to `(quasiLocalVN d₁).toStarSubalgebra` and preserving
  local von Neumann subalgebras (`localVN_map_quasiLocalVNAut`).
- `CStarAlgebra.continuous_wot_quasiLocalVNAut`, `CStarAlgebra.quasiLocalVNAut_unique_of_wot`:
  WOT continuity and uniqueness among all WOT-continuous `⋆`-homomorphisms extending `e`.
- `CStarAlgebra.nonVacuity_quasiLocalVN_nontrivial`: positive and negative non-vacuity witnesses
  on the infinite qubit chain.
-/

open scoped InnerProductSpace

namespace CStarAlgebra

public section

private lemma gnsHom_apply_toGNS {Γ : Type*} (d : Γ → ℕ+) (x y : QuasiLocalSiteAlgebra d) :
    quasiLocalGNSHom d x ((tracialState d).toGNS y) = (tracialState d).toGNS (x * y) := by
  simp [PositiveLinearMap.toGNS_apply]

private lemma gnsHom_apply_gnsVec {Γ : Type*} (d : Γ → ℕ+) (x : QuasiLocalSiteAlgebra d) :
    quasiLocalGNSHom d x (quasiLocalGNSVec d) = (tracialState d).toGNS x := by
  simp [PositiveLinearMap.toGNS_apply]

private lemma inner_toGNS_eq {Γ : Type*} (d : Γ → ℕ+) (x y : QuasiLocalSiteAlgebra d) :
    ⟪(tracialState d).toGNS x, (tracialState d).toGNS y⟫_ℂ = tracialState d (star x * y) := by
  rw [← gnsHom_apply_gnsVec d x, ← gnsHom_apply_gnsVec d y]
  exact inner_quasiLocalGNSHom_gnsVec d x y

private lemma norm_toGNS_sq_eq {Γ : Type*} (d : Γ → ℕ+) (x : QuasiLocalSiteAlgebra d) :
    ((‖(tracialState d).toGNS x‖ ^ 2 : ℝ) : ℂ) = tracialState d (star x * x) := by
  rw [← inner_toGNS_eq d x x, inner_self_eq_norm_sq_to_K]
  exact Complex.ofReal_pow _ 2

/-! ### Section 1: GNS Unitary Implementation and Von Neumann Automorphism Extension -/

section Automorphisms

variable {Γ₁ Γ₂ Γ₃ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) (d₃ : Γ₃ → ℕ+)

private lemma norm_toGNS_starAlgEquiv
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (x : QuasiLocalSiteAlgebra d₁) :
    ‖(tracialState d₂).toGNS (e x)‖ = ‖(tracialState d₁).toGNS x‖ := by
  have h1 := congrArg Complex.re (norm_toGNS_sq_eq d₂ (e x))
  have h2 := congrArg Complex.re (norm_toGNS_sq_eq d₁ x)
  rw [Complex.ofReal_re, ← map_star, ← map_mul, tracialState_starAlgEquiv e] at h1
  rw [Complex.ofReal_re] at h2
  nlinarith [norm_nonneg ((tracialState d₂).toGNS (e x)),
    norm_nonneg ((tracialState d₁).toGNS x)]

/-- Unitary operator between GNS Hilbert spaces implementing a unital `⋆`-algebra isomorphism
`e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂`. -/
noncomputable def quasiLocalGNSAutUnitary
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    QuasiLocalGNS d₁ ≃ₗᵢ[ℂ] QuasiLocalGNS d₂ :=
  e.toAlgEquiv.toLinearEquiv.extendOfIsometry
    (tracialState d₁).toGNS.toLinearMap
    (tracialState d₂).toGNS.toLinearMap
    (tracialState d₁).denseRange_toGNS
    (tracialState d₂).denseRange_toGNS
    (norm_toGNS_starAlgEquiv d₁ d₂ e)

/-- Unfolding formula for `quasiLocalGNSAutUnitary d₁ d₂ e` on the tracial GNS embedding. -/
theorem quasiLocalGNSAutUnitary_def
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    (quasiLocalGNSAutUnitary d₁ d₂ e : QuasiLocalGNS d₁ → QuasiLocalGNS d₂) ∘
        (tracialState d₁).toGNS =
      (tracialState d₂).toGNS ∘ e := by
  ext x
  exact e.toAlgEquiv.toLinearEquiv.extendOfIsometry_eq
    (tracialState d₁).toGNS.toLinearMap
    (tracialState d₂).toGNS.toLinearMap
    (tracialState d₁).denseRange_toGNS
    (tracialState d₂).denseRange_toGNS
    (norm_toGNS_starAlgEquiv d₁ d₂ e) x

/-- Action of `quasiLocalGNSAutUnitary` on GNS orbit vectors. -/
theorem quasiLocalGNSAutUnitary_apply_hom_vec
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (x : QuasiLocalSiteAlgebra d₁) :
    quasiLocalGNSAutUnitary d₁ d₂ e (quasiLocalGNSHom d₁ x (quasiLocalGNSVec d₁)) =
      quasiLocalGNSHom d₂ (e x) (quasiLocalGNSVec d₂) := by
  rw [gnsHom_apply_gnsVec, gnsHom_apply_gnsVec]
  exact congrFun (quasiLocalGNSAutUnitary_def d₁ d₂ e) x

/-- `quasiLocalGNSAutUnitary` fixes the canonical tracial GNS vector. -/
@[simp]
theorem quasiLocalGNSAutUnitary_gnsVec
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    quasiLocalGNSAutUnitary d₁ d₂ e (quasiLocalGNSVec d₁) = quasiLocalGNSVec d₂ := by
  have h := quasiLocalGNSAutUnitary_apply_hom_vec d₁ d₂ e 1
  rw [map_one, map_one, one_apply_eq_self, map_one, one_apply_eq_self] at h
  exact h

/-- The inverse of `quasiLocalGNSAutUnitary d₁ d₂ e` is `quasiLocalGNSAutUnitary d₂ d₁ e.symm`. -/
theorem quasiLocalGNSAutUnitary_symm
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    (quasiLocalGNSAutUnitary d₁ d₂ e).symm = quasiLocalGNSAutUnitary d₂ d₁ e.symm := by
  refine LinearIsometryEquiv.ext fun ξ ↦ congrFun ((tracialState d₂).denseRange_toGNS.equalizer
    (quasiLocalGNSAutUnitary d₁ d₂ e).symm.continuous
    (quasiLocalGNSAutUnitary d₂ d₁ e.symm).continuous (funext fun y ↦ ?_)) ξ
  dsimp only [Function.comp_apply]
  rw [← gnsHom_apply_gnsVec d₂ y, quasiLocalGNSAutUnitary_apply_hom_vec]
  apply (quasiLocalGNSAutUnitary d₁ d₂ e).injective
  rw [LinearIsometryEquiv.apply_symm_apply, quasiLocalGNSAutUnitary_apply_hom_vec,
    StarAlgEquiv.apply_symm_apply]

/-- `quasiLocalGNSAutUnitary` sends the identity automorphism to the identity unitary. -/
theorem quasiLocalGNSAutUnitary_refl :
    quasiLocalGNSAutUnitary d₁ d₁ (StarAlgEquiv.refl (R := ℂ) (A := QuasiLocalSiteAlgebra d₁)) =
      LinearIsometryEquiv.refl ℂ _ := by
  refine LinearIsometryEquiv.ext fun ξ ↦ congrFun ((tracialState d₁).denseRange_toGNS.equalizer
    (quasiLocalGNSAutUnitary d₁ d₁ (StarAlgEquiv.refl (R := ℂ) (A := _))).continuous
    continuous_id (funext fun x ↦ ?_)) ξ
  dsimp only [Function.comp_apply, id_eq]
  rw [← gnsHom_apply_gnsVec d₁ x, quasiLocalGNSAutUnitary_apply_hom_vec]
  rfl

/-- `quasiLocalGNSAutUnitary` is functorial under composition of `⋆`-isomorphisms. -/
theorem quasiLocalGNSAutUnitary_trans
    (e₁₂ : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (e₂₃ : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₃) :
    quasiLocalGNSAutUnitary d₁ d₃ (e₁₂.trans e₂₃) =
      (quasiLocalGNSAutUnitary d₁ d₂ e₁₂).trans (quasiLocalGNSAutUnitary d₂ d₃ e₂₃) := by
  refine LinearIsometryEquiv.ext fun ξ ↦ congrFun ((tracialState d₁).denseRange_toGNS.equalizer
    (quasiLocalGNSAutUnitary d₁ d₃ (e₁₂.trans e₂₃)).continuous
    ((quasiLocalGNSAutUnitary d₁ d₂ e₁₂).trans (quasiLocalGNSAutUnitary d₂ d₃ e₂₃)).continuous
    (funext fun x ↦ ?_)) ξ
  dsimp only [Function.comp_apply, LinearIsometryEquiv.trans_apply]
  rw [← gnsHom_apply_gnsVec d₁ x, quasiLocalGNSAutUnitary_apply_hom_vec,
    quasiLocalGNSAutUnitary_apply_hom_vec, quasiLocalGNSAutUnitary_apply_hom_vec,
    StarAlgEquiv.trans_apply]

/-- Unitary conjugation by `quasiLocalGNSAutUnitary d₁ d₂ e` implements `e` on
`quasiLocalGNSHom`. -/
theorem quasiLocalGNSAutUnitary_conj_hom
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (x : QuasiLocalSiteAlgebra d₁) :
    (quasiLocalGNSAutUnitary d₁ d₂ e).conjStarAlgEquiv (quasiLocalGNSHom d₁ x) =
      quasiLocalGNSHom d₂ (e x) := by
  refine ContinuousLinearMap.ext fun ξ ↦ congrFun ((tracialState d₂).denseRange_toGNS.equalizer
    ((quasiLocalGNSAutUnitary d₁ d₂ e).conjStarAlgEquiv (quasiLocalGNSHom d₁ x)).continuous
    (quasiLocalGNSHom d₂ (e x)).continuous (funext fun y ↦ ?_)) ξ
  dsimp only [Function.comp_apply]
  change quasiLocalGNSAutUnitary d₁ d₂ e
    (quasiLocalGNSHom d₁ x ((quasiLocalGNSAutUnitary d₁ d₂ e).symm ((tracialState d₂).toGNS y))) =
    quasiLocalGNSHom d₂ (e x) ((tracialState d₂).toGNS y)
  rw [quasiLocalGNSAutUnitary_symm, ← gnsHom_apply_gnsVec d₂ y,
    quasiLocalGNSAutUnitary_apply_hom_vec, gnsHom_apply_gnsVec, gnsHom_apply_toGNS,
    ← gnsHom_apply_gnsVec d₁, quasiLocalGNSAutUnitary_apply_hom_vec, map_mul,
    StarAlgEquiv.apply_symm_apply, gnsHom_apply_gnsVec, gnsHom_apply_gnsVec,
    gnsHom_apply_toGNS]

private lemma mapLinearIsometryEquiv_quasiLocalVN
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    (quasiLocalVN d₁).mapLinearIsometryEquiv (quasiLocalGNSAutUnitary d₁ d₂ e) =
      quasiLocalVN d₂ := by
  rw [quasiLocalVN_def, quasiLocalVN_def, VonNeumannAlgebra.mapLinearIsometryEquiv_adjoin]
  congr 1; ext T; simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨e x, by rw [← h, quasiLocalGNSAutUnitary_conj_hom]⟩,
    fun ⟨y, hy⟩ ↦ ⟨quasiLocalGNSHom d₁ (e.symm y), ⟨e.symm y, rfl⟩, by
      rw [quasiLocalGNSAutUnitary_conj_hom, StarAlgEquiv.apply_symm_apply, hy]⟩⟩

private lemma conj_mem_quasiLocalVN
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    {a : QuasiLocalGNS d₁ →L[ℂ] QuasiLocalGNS d₁} (ha : a ∈ quasiLocalVN d₁) :
    (quasiLocalGNSAutUnitary d₁ d₂ e).conjStarAlgEquiv a ∈ quasiLocalVN d₂ := by
  rw [← mapLinearIsometryEquiv_quasiLocalVN d₁ d₂ e,
    VonNeumannAlgebra.mem_mapLinearIsometryEquiv_iff, StarAlgEquiv.symm_apply_apply]
  exact ha

/-- Canonical von Neumann algebra `⋆`-isomorphism extending a unital `⋆`-isomorphism
`e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂`. -/
noncomputable def quasiLocalVNAut
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    (quasiLocalVN d₁).toStarSubalgebra ≃⋆ₐ[ℂ] (quasiLocalVN d₂).toStarSubalgebra :=
  let Φ := (quasiLocalGNSAutUnitary d₁ d₂ e).conjStarAlgEquiv
  let Ψ := (quasiLocalGNSAutUnitary d₂ d₁ e.symm).conjStarAlgEquiv
  { toFun := fun a ↦ ⟨Φ a.1, conj_mem_quasiLocalVN d₁ d₂ e a.2⟩
    invFun := fun b ↦ ⟨Ψ b.1, conj_mem_quasiLocalVN d₂ d₁ e.symm b.2⟩
    left_inv := fun a ↦ Subtype.ext (by
      change Ψ (Φ a.1) = a.1
      dsimp only [Φ, Ψ]; rw [← quasiLocalGNSAutUnitary_symm]
      exact (quasiLocalGNSAutUnitary d₁ d₂ e).conjStarAlgEquiv.symm_apply_apply a.1)
    right_inv := fun b ↦ Subtype.ext (by
      change Φ (Ψ b.1) = b.1
      dsimp only [Φ, Ψ]; rw [← quasiLocalGNSAutUnitary_symm]
      exact (quasiLocalGNSAutUnitary d₁ d₂ e).conjStarAlgEquiv.apply_symm_apply b.1)
    map_mul' := fun a b ↦ Subtype.ext (Φ.toStarAlgHom.map_mul' a.1 b.1)
    map_add' := fun a b ↦ Subtype.ext (Φ.toStarAlgHom.map_add' a.1 b.1)
    map_smul' := fun c a ↦ Subtype.ext (map_smul Φ c a.1)
    map_star' := fun a ↦ Subtype.ext (Φ.toStarAlgHom.map_star' a.1) }

/-- Action of `quasiLocalVNAut d₁ d₂ e` on underlying operators. -/
@[simp]
theorem quasiLocalVNAut_apply
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (a : (quasiLocalVN d₁).toStarSubalgebra) :
    (quasiLocalVNAut d₁ d₂ e a : QuasiLocalGNS d₂ →L[ℂ] QuasiLocalGNS d₂) =
      (quasiLocalGNSAutUnitary d₁ d₂ e).conjStarAlgEquiv a.1 :=
  (rfl)

/-- Unfolding formula for `quasiLocalVNAut d₁ d₂ e` on underlying operators. -/
theorem quasiLocalVNAut_def
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    (fun a : (quasiLocalVN d₁).toStarSubalgebra ↦
        (quasiLocalVNAut d₁ d₂ e a : QuasiLocalGNS d₂ →L[ℂ] QuasiLocalGNS d₂)) =
      fun a ↦ (quasiLocalGNSAutUnitary d₁ d₂ e).conjStarAlgEquiv a.1 :=
  (rfl)

/-- `quasiLocalVNAut d₁ d₂ e` extends `e` on GNS-represented quasi-local elements. -/
theorem quasiLocalVNAut_quasiLocalGNSHom
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (x : QuasiLocalSiteAlgebra d₁) :
    (quasiLocalVNAut d₁ d₂ e ⟨quasiLocalGNSHom d₁ x, apply_mem_quasiLocalVN d₁ x⟩ :
        QuasiLocalGNS d₂ →L[ℂ] QuasiLocalGNS d₂) =
      quasiLocalGNSHom d₂ (e x) :=
  quasiLocalGNSAutUnitary_conj_hom d₁ d₂ e x

/-- The inverse of `quasiLocalVNAut d₁ d₂ e` is `quasiLocalVNAut d₂ d₁ e.symm`. -/
theorem quasiLocalVNAut_symm
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    (quasiLocalVNAut d₁ d₂ e).symm = quasiLocalVNAut d₂ d₁ e.symm :=
  StarAlgEquiv.ext fun _ ↦ Subtype.ext (rfl)

/-- `quasiLocalVNAut` sends the identity automorphism to the identity. -/
theorem quasiLocalVNAut_refl :
    quasiLocalVNAut d₁ d₁ (StarAlgEquiv.refl (R := ℂ) (A := QuasiLocalSiteAlgebra d₁)) =
      StarAlgEquiv.refl (R := ℂ) (A := (quasiLocalVN d₁).toStarSubalgebra) := by
  refine StarAlgEquiv.ext fun a ↦ Subtype.ext (ContinuousLinearMap.ext fun ξ ↦ ?_)
  rw [quasiLocalVNAut_apply, quasiLocalGNSAutUnitary_refl]
  rfl

/-- `quasiLocalVNAut` is functorial under composition. -/
theorem quasiLocalVNAut_trans
    (e₁₂ : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (e₂₃ : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₃) :
    quasiLocalVNAut d₁ d₃ (e₁₂.trans e₂₃) =
      (quasiLocalVNAut d₁ d₂ e₁₂).trans (quasiLocalVNAut d₂ d₃ e₂₃) := by
  refine StarAlgEquiv.ext fun a ↦ Subtype.ext (ContinuousLinearMap.ext fun ξ ↦ ?_)
  simp only [StarAlgEquiv.trans_apply, quasiLocalVNAut_apply, quasiLocalGNSAutUnitary_trans,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply]

/-- `quasiLocalVNAut` maps local von Neumann algebras consistently with `e`. -/
theorem localVN_map_quasiLocalVNAut
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    {X : Set Γ₁} {Y : Set Γ₂}
    (hXY : ∀ x ∈ localSubalgebra d₁ X, e x ∈ localSubalgebra d₂ Y)
    (a : (quasiLocalVN d₁).toStarSubalgebra)
    (ha : (a : QuasiLocalGNS d₁ →L[ℂ] QuasiLocalGNS d₁) ∈ localVN d₁ X) :
    (quasiLocalVNAut d₁ d₂ e a : QuasiLocalGNS d₂ →L[ℂ] QuasiLocalGNS d₂) ∈ localVN d₂ Y := by
  have hle : (localVN d₁ X).mapLinearIsometryEquiv (quasiLocalGNSAutUnitary d₁ d₂ e) ≤
      localVN d₂ Y := by
    rw [localVN_def, VonNeumannAlgebra.mapLinearIsometryEquiv_adjoin,
      VonNeumannAlgebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [quasiLocalGNSAutUnitary_conj_hom]
    exact apply_mem_localVN d₂ (hXY x hx)
  rw [quasiLocalVNAut_apply]
  refine hle ?_
  rw [VonNeumannAlgebra.mem_mapLinearIsometryEquiv_iff, StarAlgEquiv.symm_apply_apply]
  exact ha

/-- `quasiLocalVNAut d₁ d₂ e` is WOT-continuous on `quasiLocalVN d₁`. -/
theorem continuous_wot_quasiLocalVNAut
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    Continuous (fun T : {T : QuasiLocalGNS d₁ →WOT[ℂ] QuasiLocalGNS d₁ //
        ContinuousLinearMapWOT.toCLM T ∈ quasiLocalVN d₁} ↦
      ContinuousLinearMapWOT.ofCLM
        (quasiLocalVNAut d₁ d₂ e ⟨ContinuousLinearMapWOT.toCLM T.1, T.2⟩ :
          QuasiLocalGNS d₂ →L[ℂ] QuasiLocalGNS d₂)) := by
  rw [ContinuousLinearMapWOT.continuous_iff]
  intro ξ η
  let U := quasiLocalGNSAutUnitary d₁ d₂ e
  have heq : (fun T : {T : QuasiLocalGNS d₁ →WOT[ℂ] QuasiLocalGNS d₁ //
      ContinuousLinearMapWOT.toCLM T ∈ quasiLocalVN d₁} ↦
      ⟪η, (ContinuousLinearMapWOT.ofCLM
        (quasiLocalVNAut d₁ d₂ e ⟨ContinuousLinearMapWOT.toCLM T.1, T.2⟩ :
          QuasiLocalGNS d₂ →L[ℂ] QuasiLocalGNS d₂)) ξ⟫_ℂ) =
      (fun T : {T : QuasiLocalGNS d₁ →WOT[ℂ] QuasiLocalGNS d₁ //
      ContinuousLinearMapWOT.toCLM T ∈ quasiLocalVN d₁} ↦
      ⟪U.symm η, T.1 (U.symm ξ)⟫_ℂ) := by
    ext T
    calc ⟪η, U ((ContinuousLinearMapWOT.toCLM T.1) (U.symm ξ))⟫_ℂ
        = ⟪U (U.symm η), U ((ContinuousLinearMapWOT.toCLM T.1) (U.symm ξ))⟫_ℂ := by
          rw [U.apply_symm_apply]
      _ = ⟪U.symm η, T.1 (U.symm ξ)⟫_ℂ := U.inner_map_map _ _
  rw [heq]
  exact ((ContinuousLinearMapWOT.continuous_iff.mp continuous_id) (U.symm ξ) (U.symm η)).comp
    continuous_subtype_val

/-- Any WOT-continuous `⋆`-homomorphism `(quasiLocalVN d₁).toStarSubalgebra →⋆ₐ[ℂ]
(quasiLocalVN d₂).toStarSubalgebra` extending `e` coincides with `quasiLocalVNAut d₁ d₂ e`. -/
theorem quasiLocalVNAut_unique_of_wot
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (β : (quasiLocalVN d₁).toStarSubalgebra →⋆ₐ[ℂ] (quasiLocalVN d₂).toStarSubalgebra)
    (hcont : Continuous (fun T : {T : QuasiLocalGNS d₁ →WOT[ℂ] QuasiLocalGNS d₁ //
        ContinuousLinearMapWOT.toCLM T ∈ quasiLocalVN d₁} ↦
      ContinuousLinearMapWOT.ofCLM
        (β ⟨ContinuousLinearMapWOT.toCLM T.1, T.2⟩ :
          QuasiLocalGNS d₂ →L[ℂ] QuasiLocalGNS d₂)))
    (hext : ∀ x : QuasiLocalSiteAlgebra d₁,
      (β ⟨quasiLocalGNSHom d₁ x, apply_mem_quasiLocalVN d₁ x⟩ :
        QuasiLocalGNS d₂ →L[ℂ] QuasiLocalGNS d₂) = quasiLocalGNSHom d₂ (e x)) :
    β = (quasiLocalVNAut d₁ d₂ e).toStarAlgHom := by
  let Dom := {T : QuasiLocalGNS d₁ →WOT[ℂ] QuasiLocalGNS d₁ //
    ContinuousLinearMapWOT.toCLM T ∈ quasiLocalVN d₁}
  have hind : Topology.IsInducing (Subtype.val : Dom → QuasiLocalGNS d₁ →WOT[ℂ] QuasiLocalGNS d₁) :=
    ⟨rfl⟩
  have hdense : DenseRange (fun x : QuasiLocalSiteAlgebra d₁ ↦
      (⟨ContinuousLinearMapWOT.ofCLM (quasiLocalGNSHom d₁ x),
        apply_mem_quasiLocalVN d₁ x⟩ : Dom)) := by
    rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro T
    rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage]
    have himg : Subtype.val '' Set.range (fun x : QuasiLocalSiteAlgebra d₁ ↦
        (⟨ContinuousLinearMapWOT.ofCLM (quasiLocalGNSHom d₁ x),
          apply_mem_quasiLocalVN d₁ x⟩ : Dom)) =
        ContinuousLinearMapWOT.ofCLM '' ((quasiLocalGNSHom d₁).range : Set _) := by
      ext A; simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨quasiLocalGNSHom d₁ x, ⟨x, rfl⟩, h⟩,
        fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨_, ⟨x, rfl⟩, h⟩⟩
    rw [himg, StarSubalgebra.closure_image_ofCLM]
    exact ⟨ContinuousLinearMapWOT.toCLM T.1, (mem_quasiLocalVN_iff d₁).mp T.2, rfl⟩
  have hfun := hdense.equalizer hcont (continuous_wot_quasiLocalVNAut d₁ d₂ e) (funext fun x ↦ by
    dsimp only [Function.comp_apply]
    change ContinuousLinearMapWOT.ofCLM
      (β ⟨quasiLocalGNSHom d₁ x, apply_mem_quasiLocalVN d₁ x⟩).1 =
      ContinuousLinearMapWOT.ofCLM
        (quasiLocalVNAut d₁ d₂ e ⟨quasiLocalGNSHom d₁ x, apply_mem_quasiLocalVN d₁ x⟩).1
    rw [hext x, quasiLocalVNAut_quasiLocalGNSHom])
  refine StarAlgHom.ext fun a ↦ Subtype.ext ?_
  exact congrArg ContinuousLinearMapWOT.toCLM
    (congrFun hfun ⟨ContinuousLinearMapWOT.ofCLM a.1, a.2⟩)

end Automorphisms

/-! ### Section 2: Non-Vacuity Witnesses -/

/-- Positive and negative non-vacuity witnesses on the infinite qubit chain `d = fun _ : ℕ ↦ 2`:
`quasiLocalVN d ≠ ⊥`, `localVN d {0} ≠ quasiLocalVN d`, and Haag duality holds at `{0}`. -/
theorem nonVacuity_quasiLocalVN_nontrivial :
    quasiLocalVN (fun _ : ℕ ↦ (2 : ℕ+)) ≠ ⊥ ∧
      localVN (fun _ : ℕ ↦ (2 : ℕ+)) ({0} : Set ℕ) ≠ quasiLocalVN (fun _ : ℕ ↦ (2 : ℕ+)) ∧
      (localVN (fun _ : ℕ ↦ (2 : ℕ+)) ({0} : Set ℕ)).commutant ⊓
        quasiLocalVN (fun _ : ℕ ↦ (2 : ℕ+)) =
        localVN (fun _ : ℕ ↦ (2 : ℕ+)) ({0} : Set ℕ)ᶜ := by
  let d2 : ℕ → ℕ+ := fun _ ↦ (2 : ℕ+)
  obtain ⟨a, b, hab⟩ := nonVacuity_site_noncomm
  refine ⟨?_, ?_, localVN_commutant_inf_quasiLocalVN d2 {0}⟩
  · intro hbot
    obtain ⟨ca, hca⟩ := VonNeumannAlgebra.mem_bot.mp
      (hbot ▸ apply_mem_quasiLocalVN d2 (siteEmbed d2 0 a))
    obtain ⟨cb, hcb⟩ := VonNeumannAlgebra.mem_bot.mp
      (hbot ▸ apply_mem_quasiLocalVN d2 (siteEmbed d2 0 b))
    have hcomm : Commute (quasiLocalGNSHom d2 (siteEmbed d2 0 a))
        (quasiLocalGNSHom d2 (siteEmbed d2 0 b)) := by
      rw [← hca, ← hcb]; exact Algebra.commutes ca (algebraMap ℂ _ cb)
    exact hab (quasiLocalGNSHom_injective d2 (by simpa [map_mul] using hcomm.eq))
  · intro heq
    have ha1 : siteEmbed d2 1 a ∈ localSubalgebra d2 ({0} : Set ℕ) := by
      rw [← mem_localVN_quasiLocalGNSHom_iff d2 ({0} : Set ℕ), heq]
      exact apply_mem_quasiLocalVN d2 (siteEmbed d2 1 a)
    have hcomm1 := commute_localSubalgebra_of_disjoint d2 (by simp) ha1
      (siteEmbed_mem_localSubalgebra d2 (Set.mem_singleton 1) b)
    have hcomm_ab : a * b = b * a :=
      siteEmbed_injective d2 1 (by rw [map_mul, map_mul]; exact hcomm1.eq)
    exact hab (show siteEmbed d2 0 a * siteEmbed d2 0 b = siteEmbed d2 0 b * siteEmbed d2 0 a by
      rw [← map_mul, ← map_mul, hcomm_ab])

end

end CStarAlgebra
