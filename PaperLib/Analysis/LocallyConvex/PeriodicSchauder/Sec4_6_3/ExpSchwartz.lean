/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.SchwartzLine

/-!
# Exponentially Weighted Schwartz Spaces `𝓢_I(ℝ, ℂ)` and `𝓢_E(ℝ, ℂ)`

This module constructs the exponentially weighted Schwartz spaces on `ℝ` for an arbitrary subset
`I ⊆ ℝ`, together with the entire-decay Schwartz space `𝓢_E(ℝ, ℂ)` (the case `I = Set.univ`), the
projective-limit Fréchet topology on `𝓢_I(ℝ, ℂ)` for nonempty open sets `I`, and the twisted
shift-difference splitting operators on `𝓢_I(ℝ, ℂ)` (when `0 ∈ I`) and `𝓢_E(ℝ, ℂ)`:

1. **Carriers and projective-limit Fréchet structure**:
   - `ModulatedBruhat.ExpSchwartz I` (`𝓢_I(ℝ, ℂ)`): functions `f : ℝ → ℂ` such that
     `u ↦ e^{β u} f(u)` lies in `𝓢(ℝ, ℂ)` for every `β ∈ I`, endowed with the projective-limit
     topology induced by `expSchwartzWeight f β : 𝓢(ℝ, ℂ)` (`β ∈ I`).
   - `ModulatedBruhat.EntireSchwartz` (`𝓢_E(ℝ, ℂ)`): abbreviation for `ExpSchwartz Set.univ`.
   - `ModulatedBruhat.expSchwartzSeminorm`: generating seminorm family indexed by `I × ℕ × ℕ`
     (and, when `I` is a nonempty open subset of `ℝ`, by a countable exhaustion via
     `schwartzExpInterp`, yielding `T2Space`, `CompleteSpace`, `FirstCountableTopology`,
     `IsFrechetSpace`, `WebbedSpace`, `BaireSpace`, and `BornologicalSpace`).
2. **Canonical inclusions and compact-support membership**:
   - `ModulatedBruhat.expSchwartzIncl` (`𝓢_{I₂}(ℝ) →L[ℂ] 𝓢_{I₁}(ℝ)` for `I₁ ⊆ I₂`),
     `ModulatedBruhat.expSchwartzToSchwartz` (`𝓢_I(ℝ) →L[ℂ] 𝓢(ℝ)` when `0 ∈ I`),
     `ModulatedBruhat.entireToExpSchwartz` (`𝓢_E(ℝ) →L[ℂ] 𝓢_I(ℝ)`).
   - `ModulatedBruhat.compactSupportToEntireSchwartz`: every compactly supported Schwartz function
     lies in `𝓢_E(ℝ, ℂ)`.
3. **Twisted shift-difference splitting on `𝓢_I(ℝ, ℂ)` and `𝓢_E(ℝ, ℂ)`**:
   - `ModulatedBruhat.expTwistedDiffOp` for arbitrary `I`, and when `0 ∈ I`,
     `ModulatedBruhat.expTwistedLeftInv`, `ModulatedBruhat.expTwistedProjOp`, and
     `ModulatedBruhat.twistedProjToEntire`, lifting `twistedDiffOp`, `twistedLeftInv`, and
     `twistedProjOp` with exact splitting identities `L ∘ D = I`, `D ∘ L + P = I`, `P ∘ D = 0`,
     `P ∘ P = P`, and uniform-in-`ζ` seminorm bounds.

## Main declarations

- `ModulatedBruhat.ExpSchwartz`, `ModulatedBruhat.EntireSchwartz`,
  `ModulatedBruhat.expSchwartzWeight`, `ModulatedBruhat.expSchwartzSeminorm`,
  `ModulatedBruhat.expSchwartz_withSeminorms`, `ModulatedBruhat.expSchwartz_t2Space`,
  `ModulatedBruhat.expSchwartz_completeSpace`, `ModulatedBruhat.expSchwartz_isFrechetSpace`,
  `ModulatedBruhat.expSchwartz_webbedSpace`, `ModulatedBruhat.expSchwartz_baireSpace`,
  `ModulatedBruhat.expSchwartz_bornologicalSpace`
- `ModulatedBruhat.expSchwartzIncl`, `ModulatedBruhat.expSchwartzToSchwartz`,
  `ModulatedBruhat.entireToExpSchwartz`, `ModulatedBruhat.compactSupportToEntireSchwartz`
- `ModulatedBruhat.expTwistedDiffOp`, `ModulatedBruhat.expTwistedLeftInv`,
  `ModulatedBruhat.expTwistedProjOp`, `ModulatedBruhat.twistedProjToEntire`,
  `ModulatedBruhat.expTwistedLeftInv_comp_diffOp`,
  `ModulatedBruhat.expTwistedDiffOp_comp_leftInv_add_proj`,
  `ModulatedBruhat.expTwistedProjOp_comp_diffOp`,
  `ModulatedBruhat.expTwistedProjOp_idempotent`,
  `ModulatedBruhat.exists_seminorm_expTwistedDiffOp_le`,
  `ModulatedBruhat.exists_seminorm_expTwistedLeftInv_le`,
  `ModulatedBruhat.exists_seminorm_expTwistedProjOp_le`,
  `ModulatedBruhat.exists_seminorm_twistedProjToEntire_le`
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ComplexOrder ContDiff SchwartzMap

namespace ModulatedBruhat

/-! ### Exponentially weighted Schwartz space `ExpSchwartz I` -/

section Carrier

/-- The space `𝓢_I(ℝ, ℂ)` of functions `f : ℝ → ℂ` such that `u ↦ e^{β u} f(u)` belongs to
`𝓢(ℝ, ℂ)` for every `β ∈ I`. -/
@[ext]
structure ExpSchwartz (I : Set ℝ) where
  /-- The underlying complex-valued function on `ℝ`. -/
  toFun : ℝ → ℂ
  /-- Witness that `u ↦ e^{β u} f(u)` belongs to `𝓢(ℝ, ℂ)` for every `β ∈ I`. -/
  exists_exp_mul : ∀ β ∈ I,
    ∃ g : 𝓢(ℝ, ℂ), ∀ u : ℝ, g u = (Real.exp (β * u) : ℂ) * toFun u

/-- The entire-decay Schwartz space `𝓢_E(ℝ, ℂ) = 𝓢_ℝ(ℝ, ℂ)`. -/
abbrev EntireSchwartz := ExpSchwartz Set.univ

variable {I : Set ℝ}

/-- Coercion from `ExpSchwartz I` to functions `ℝ → ℂ`. -/
instance instCoeFunExpSchwartz : CoeFun (ExpSchwartz I) (fun _ ↦ ℝ → ℂ) where
  coe f := f.toFun

/-- Pointwise extensionality for `ExpSchwartz I`. -/
theorem ExpSchwartz.ext_apply {f g : ExpSchwartz I} (h : ∀ u : ℝ, f u = g u) : f = g :=
  ExpSchwartz.ext (funext h)

/-- The exponentially weighted Schwartz function `u ↦ e^{β u} f(u)` associated to
`f : ExpSchwartz I` and `β : I`. -/
def expSchwartzWeight (f : ExpSchwartz I) (β : I) : 𝓢(ℝ, ℂ) :=
  (f.exists_exp_mul β.1 β.2).choose

/-- Pointwise evaluation formula for `expSchwartzWeight`. -/
@[simp]
theorem expSchwartzWeight_apply (f : ExpSchwartz I) (β : I) (u : ℝ) :
    expSchwartzWeight f β u = (Real.exp (β.1 * u) : ℂ) * f u :=
  (f.exists_exp_mul β.1 β.2).choose_spec u

/-- Uniqueness of `expSchwartzWeight`: any Schwartz function pointwise equal to `e^{β ·} f`
coincides with `expSchwartzWeight f β`. -/
theorem expSchwartzWeight_eq_of_apply (f : ExpSchwartz I) (β : I) {g : 𝓢(ℝ, ℂ)}
    (hg : ∀ u : ℝ, g u = (Real.exp (β.1 * u) : ℂ) * f u) :
    expSchwartzWeight f β = g :=
  SchwartzMap.ext fun u ↦ by rw [expSchwartzWeight_apply, hg u]

/-- When `0 ∈ I`, the weight-`0` image of `f` evaluates pointwise to `f`. -/
theorem expSchwartzWeight_zero_apply (f : ExpSchwartz I) (h0 : (0 : ℝ) ∈ I) (u : ℝ) :
    expSchwartzWeight f ⟨0, h0⟩ u = f u := by
  simp [expSchwartzWeight_apply]

/-! ### Algebraic instances on `ExpSchwartz I` -/

instance instZeroExpSchwartz : Zero (ExpSchwartz I) where
  zero := ⟨0, fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩⟩

instance instAddExpSchwartz : Add (ExpSchwartz I) where
  add f g :=
    ⟨f.toFun + g.toFun, fun β hβ ↦
      ⟨expSchwartzWeight f ⟨β, hβ⟩ + expSchwartzWeight g ⟨β, hβ⟩, fun u ↦ by
        simp only [add_apply, Pi.add_apply, expSchwartzWeight_apply]
        ring⟩⟩

instance instNegExpSchwartz : Neg (ExpSchwartz I) where
  neg f :=
    ⟨-f.toFun, fun β hβ ↦
      ⟨-expSchwartzWeight f ⟨β, hβ⟩, fun u ↦ by
        simp only [neg_apply, Pi.neg_apply, expSchwartzWeight_apply]
        ring⟩⟩

instance instSubExpSchwartz : Sub (ExpSchwartz I) where
  sub f g :=
    ⟨f.toFun - g.toFun, fun β hβ ↦
      ⟨expSchwartzWeight f ⟨β, hβ⟩ - expSchwartzWeight g ⟨β, hβ⟩, fun u ↦ by
        simp only [sub_apply, Pi.sub_apply, expSchwartzWeight_apply]
        ring⟩⟩

instance instSMulComplexExpSchwartz : SMul ℂ (ExpSchwartz I) where
  smul c f :=
    ⟨c • f.toFun, fun β hβ ↦
      ⟨c • expSchwartzWeight f ⟨β, hβ⟩, fun u ↦ by
        simp only [smul_apply, Pi.smul_apply, smul_eq_mul, expSchwartzWeight_apply]
        ring⟩⟩

instance instSMulRealExpSchwartz : SMul ℝ (ExpSchwartz I) where
  smul r f :=
    ⟨r • f.toFun, fun β hβ ↦
      ⟨r • expSchwartzWeight f ⟨β, hβ⟩, fun u ↦ by
        simp only [smul_apply, Pi.smul_apply, Complex.real_smul,
          expSchwartzWeight_apply]
        ring⟩⟩

instance instSMulNatExpSchwartz : SMul ℕ (ExpSchwartz I) where
  smul n f :=
    ⟨n • f.toFun, fun β hβ ↦
      ⟨n • expSchwartzWeight f ⟨β, hβ⟩, fun u ↦ by
        simp only [smul_apply, Pi.smul_apply, nsmul_eq_mul, expSchwartzWeight_apply]
        change (n : ℂ) * ((Real.exp (β * u) : ℂ) * f u) =
          (Real.exp (β * u) : ℂ) * ((n : ℂ) * f u)
        ring⟩⟩

instance instSMulIntExpSchwartz : SMul ℤ (ExpSchwartz I) where
  smul n f :=
    ⟨n • f.toFun, fun β hβ ↦
      ⟨n • expSchwartzWeight f ⟨β, hβ⟩, fun u ↦ by
        simp only [smul_apply, Pi.smul_apply, zsmul_eq_mul, expSchwartzWeight_apply]
        change (n : ℂ) * ((Real.exp (β * u) : ℂ) * f u) =
          (Real.exp (β * u) : ℂ) * ((n : ℂ) * f u)
        ring⟩⟩

/-- Pointwise evaluation of `0 : ExpSchwartz I`. -/
@[simp]
theorem ExpSchwartz.zero_apply (u : ℝ) : (0 : ExpSchwartz I) u = 0 := by rfl

/-- Pointwise evaluation of `f + g` in `ExpSchwartz I`. -/
@[simp]
theorem ExpSchwartz.add_apply (f g : ExpSchwartz I) (u : ℝ) :
    (f + g) u = f u + g u := by rfl

/-- Pointwise evaluation of `-f` in `ExpSchwartz I`. -/
@[simp]
theorem ExpSchwartz.neg_apply (f : ExpSchwartz I) (u : ℝ) : (-f) u = -f u := by rfl

/-- Pointwise evaluation of `f - g` in `ExpSchwartz I`. -/
@[simp]
theorem ExpSchwartz.sub_apply (f g : ExpSchwartz I) (u : ℝ) :
    (f - g) u = f u - g u := by rfl

/-- Pointwise evaluation of `c • f` (`c : ℂ`) in `ExpSchwartz I`. -/
@[simp]
theorem ExpSchwartz.smul_apply (c : ℂ) (f : ExpSchwartz I) (u : ℝ) :
    (c • f) u = c * f u := by rfl

/-- Pointwise evaluation of `r • f` (`r : ℝ`) in `ExpSchwartz I`. -/
@[simp]
theorem ExpSchwartz.real_smul_apply (r : ℝ) (f : ExpSchwartz I) (u : ℝ) :
    (r • f) u = (r : ℂ) * f u :=
  Complex.real_smul

instance instAddCommGroupExpSchwartz : AddCommGroup (ExpSchwartz I) :=
  Function.Injective.addCommGroup ExpSchwartz.toFun
    (fun _ _ h ↦ ExpSchwartz.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplexExpSchwartz : Module ℂ (ExpSchwartz I) :=
  Function.Injective.module ℂ
    { toFun := ExpSchwartz.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ExpSchwartz.ext h) (fun _ _ ↦ rfl)

instance instModuleRealExpSchwartz : Module ℝ (ExpSchwartz I) :=
  Function.Injective.module ℝ
    { toFun := ExpSchwartz.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ExpSchwartz.ext h) (fun _ _ ↦ rfl)

instance instIsScalarTowerRealComplexExpSchwartz :
    IsScalarTower ℝ ℂ (ExpSchwartz I) where
  smul_assoc r c f := ExpSchwartz.ext (smul_assoc r c f.toFun)

/-- `expSchwartzWeight` as a `ℂ`-linear map `ExpSchwartz I →ₗ[ℂ] 𝓢(ℝ, ℂ)`. -/
def expSchwartzWeightLM (I : Set ℝ) (β : I) : ExpSchwartz I →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun f := expSchwartzWeight f β
  map_add' f g := expSchwartzWeight_eq_of_apply (f + g) β fun u ↦ by
    simp [mul_add]
  map_smul' c f := expSchwartzWeight_eq_of_apply (c • f) β fun u ↦ by
    simp only [RingHom.id_apply, smul_apply, smul_eq_mul, expSchwartzWeight_apply,
      ExpSchwartz.smul_apply]
    ring

@[simp]
theorem expSchwartzWeightLM_apply (β : I) (f : ExpSchwartz I) :
    expSchwartzWeightLM I β f = expSchwartzWeight f β := by rfl

end Carrier

/-! ### Projective-limit locally convex / uniform topology on `ExpSchwartz I` -/

section Topology

variable (I : Set ℝ)

/-- Projective-limit product map `f ↦ (β ↦ expSchwartzWeight f β)` into `I → 𝓢(ℝ, ℂ)`. -/
def expSchwartzEmbedLM : ExpSchwartz I →ₗ[ℂ] (I → 𝓢(ℝ, ℂ)) where
  toFun f β := expSchwartzWeight f β
  map_add' f g := funext fun β ↦ map_add (expSchwartzWeightLM I β) f g
  map_smul' c f := funext fun β ↦ map_smul (expSchwartzWeightLM I β) c f

@[simp]
theorem expSchwartzEmbedLM_apply (f : ExpSchwartz I) (β : I) :
    expSchwartzEmbedLM I f β = expSchwartzWeight f β := by rfl

/-- `expSchwartzEmbedLM I` is injective whenever `I` is nonempty. -/
theorem expSchwartzEmbedLM_injective {I : Set ℝ} (hI_ne : I.Nonempty) :
    Function.Injective (expSchwartzEmbedLM I) := fun f g h ↦ by
  obtain ⟨β₀, hβ₀⟩ := hI_ne
  refine ExpSchwartz.ext_apply fun u ↦ ?_
  have h1 := congrArg (fun x : 𝓢(ℝ, ℂ) ↦ x u) (congrFun h ⟨β₀, hβ₀⟩)
  simp only [expSchwartzEmbedLM_apply, expSchwartzWeight_apply] at h1
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') h1

/-- The projective-limit `UniformSpace` on `ExpSchwartz I`, induced by `expSchwartzEmbedLM I`. -/
instance instUniformSpaceExpSchwartz : UniformSpace (ExpSchwartz I) :=
  UniformSpace.comap (expSchwartzEmbedLM I) inferInstance

/-- The canonical generating seminorm family on `ExpSchwartz I`, indexed by `I × ℕ × ℕ`. -/
def expSchwartzSeminorm (p : I × ℕ × ℕ) : Seminorm ℂ (ExpSchwartz I) :=
  (SchwartzMap.seminorm ℂ p.2.1 p.2.2).comp (expSchwartzWeightLM I p.1)

@[simp]
theorem expSchwartzSeminorm_apply (β : I) (k m : ℕ) (f : ExpSchwartz I) :
    expSchwartzSeminorm I (β, k, m) f =
      SchwartzMap.seminorm ℂ k m (expSchwartzWeight f β) := by rfl

/-- `ExpSchwartz I` is a uniform additive group. -/
instance instIsUniformAddGroupExpSchwartz : IsUniformAddGroup (ExpSchwartz I) :=
  IsUniformAddGroup.comap (expSchwartzEmbedLM I).toAddMonoidHom

/-- The embedding `expSchwartzEmbedLM I` is uniform-inducing. -/
theorem isUniformInducing_expSchwartzEmbedLM :
    IsUniformInducing (expSchwartzEmbedLM I) :=
  ⟨rfl⟩

/-- `expSchwartzSeminorm I` generates the topology of `ExpSchwartz I`. -/
theorem expSchwartz_withSeminorms : WithSeminorms (expSchwartzSeminorm I) := by
  have hS : WithSeminorms (fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2 :
      SeminormFamily ℂ 𝓢(ℝ, ℂ) (ℕ × ℕ)) :=
    schwartz_withSeminorms ℂ ℝ ℂ
  have hPi := withSeminorms_pi (𝕜 := ℂ) (E := fun _ : I ↦ 𝓢(ℝ, ℂ)) (fun _ ↦ hS)
  have hInd := (expSchwartzEmbedLM I).withSeminorms_induced hPi
  let e : ((_ : I) × (ℕ × ℕ)) ≃ (I × ℕ × ℕ) := Equiv.sigmaEquivProd I (ℕ × ℕ)
  have hCon := hInd.congr_equiv e.symm
  convert hCon using 1
  ext ⟨β, k, m⟩ f
  rfl

/-- `ExpSchwartz I` has continuous `ℂ`-scalar multiplication. -/
instance instContinuousSMulComplexExpSchwartz : ContinuousSMul ℂ (ExpSchwartz I) :=
  (expSchwartz_withSeminorms I).continuousSMul

/-- `ExpSchwartz I` has continuous `ℝ`-scalar multiplication. -/
instance instContinuousSMulRealExpSchwartz : ContinuousSMul ℝ (ExpSchwartz I) :=
  IsScalarTower.continuousSMul ℂ

/-- `ExpSchwartz I` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceExpSchwartz : LocallyConvexSpace ℝ (ExpSchwartz I) :=
  (expSchwartz_withSeminorms I).toLocallyConvexSpace

/-- `ExpSchwartz I` is Hausdorff whenever `I` is nonempty. -/
theorem expSchwartz_t2Space {I : Set ℝ} (hI_ne : I.Nonempty) : T2Space (ExpSchwartz I) :=
  Topology.IsEmbedding.t2Space
    ⟨(isUniformInducing_expSchwartzEmbedLM I).isInducing, expSchwartzEmbedLM_injective hI_ne⟩

/-- `EntireSchwartz` (`I = Set.univ`) is Hausdorff. -/
instance instT2SpaceEntireSchwartz : T2Space EntireSchwartz :=
  expSchwartz_t2Space ⟨0, trivial⟩

/-- `ExpSchwartz I` is complete (`CompleteSpace`) whenever `I` is nonempty. -/
theorem expSchwartz_completeSpace {I : Set ℝ} (hI_ne : I.Nonempty) :
    CompleteSpace (ExpSchwartz I) := by
  have hrange : Set.range (expSchwartzEmbedLM I) =
      ⋂ (β₁ : I) (β₂ : I) (u : ℝ),
        {g : I → 𝓢(ℝ, ℂ) |
          (Real.exp (β₂.1 * u) : ℂ) * g β₁ u = (Real.exp (β₁.1 * u) : ℂ) * g β₂ u} := by
    ext g
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨φ, rfl⟩ β₁ β₂ u
      simp only [expSchwartzEmbedLM_apply, expSchwartzWeight_apply]
      ring
    · intro h
      obtain ⟨β₀, hβ₀⟩ := hI_ne
      let toFun : ℝ → ℂ := fun u ↦ (Real.exp (-(β₀ * u)) : ℂ) * g ⟨β₀, hβ₀⟩ u
      have hcompat : ∀ (β : ℝ) (hβ : β ∈ I) (u : ℝ),
          g ⟨β, hβ⟩ u = (Real.exp (β * u) : ℂ) * toFun u := by
        intro β hβ u
        have h12 := h ⟨β₀, hβ₀⟩ ⟨β, hβ⟩ u
        dsimp only at h12
        have hmul := congrArg (fun z : ℂ ↦ (Real.exp (-(β₀ * u)) : ℂ) * z) h12
        have hexp : Real.exp (-(β₀ * u)) * Real.exp (β₀ * u) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hlhs : (Real.exp (-(β₀ * u)) : ℂ) * ((Real.exp (β * u) : ℂ) * g ⟨β₀, hβ₀⟩ u) =
            (Real.exp (β * u) : ℂ) * toFun u := by
          simp only [toFun]; ring
        have hrhs : (Real.exp (-(β₀ * u)) : ℂ) * ((Real.exp (β₀ * u) : ℂ) * g ⟨β, hβ⟩ u) =
            g ⟨β, hβ⟩ u := by
          calc (Real.exp (-(β₀ * u)) : ℂ) * ((Real.exp (β₀ * u) : ℂ) * g ⟨β, hβ⟩ u)
              = ((Real.exp (-(β₀ * u)) * Real.exp (β₀ * u) : ℝ) : ℂ) * g ⟨β, hβ⟩ u := by
                push_cast; ring
            _ = g ⟨β, hβ⟩ u := by rw [hexp, Complex.ofReal_one, one_mul]
        exact (hrhs.symm.trans (hmul.symm.trans hlhs))
      let φ : ExpSchwartz I := ⟨toFun, fun β hβ ↦ ⟨g ⟨β, hβ⟩, hcompat β hβ⟩⟩
      refine ⟨φ, funext fun β ↦ ?_⟩
      exact expSchwartzWeight_eq_of_apply φ β (hcompat β.1 β.2)
  have hclosed : IsClosed (Set.range (expSchwartzEmbedLM I)) := by
    rw [hrange]
    refine isClosed_iInter fun β₁ ↦ isClosed_iInter fun β₂ ↦ isClosed_iInter fun u ↦ ?_
    have heval : Continuous (fun f : 𝓢(ℝ, ℂ) ↦ f u) :=
      ((BoundedContinuousFunction.evalCLM ℂ u).comp
        (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)).continuous
    exact isClosed_eq
      (continuous_const.mul (heval.comp (continuous_apply β₁)))
      (continuous_const.mul (heval.comp (continuous_apply β₂)))
  exact (completeSpace_iff_isComplete_range (isUniformInducing_expSchwartzEmbedLM I)).mpr
    hclosed.isComplete

/-- `EntireSchwartz` (`I = Set.univ`) is complete (`CompleteSpace`). -/
instance instCompleteSpaceEntireSchwartz : CompleteSpace EntireSchwartz :=
  expSchwartz_completeSpace ⟨0, trivial⟩

/-- Continuous `ℂ`-linear weight map `f ↦ e^{β ·} f` from `ExpSchwartz I` to `𝓢(ℝ, ℂ)`. -/
def expSchwartzWeightCLM (β : I) : ExpSchwartz I →L[ℂ] 𝓢(ℝ, ℂ) where
  toLinearMap := expSchwartzWeightLM I β
  cont := (continuous_apply β).comp
    (isUniformInducing_expSchwartzEmbedLM I).isInducing.continuous

@[simp]
theorem expSchwartzWeightCLM_apply (β : I) (f : ExpSchwartz I) :
    expSchwartzWeightCLM I β f = expSchwartzWeight f β := by rfl

/-- Continuous `ℂ`-linear forgetful map `ExpSchwartz I →L[ℂ] 𝓢(ℝ, ℂ)` when `0 ∈ I`. -/
def expSchwartzToSchwartz (h0 : (0 : ℝ) ∈ I) : ExpSchwartz I →L[ℂ] 𝓢(ℝ, ℂ) :=
  expSchwartzWeightCLM I ⟨0, h0⟩

@[simp]
theorem expSchwartzToSchwartz_apply (h0 : (0 : ℝ) ∈ I) (f : ExpSchwartz I) (u : ℝ) :
    expSchwartzToSchwartz I h0 f u = f u := by
  simp [expSchwartzToSchwartz]

/-- `expSchwartzToSchwartz` is injective. -/
theorem expSchwartzToSchwartz_injective (h0 : (0 : ℝ) ∈ I) :
    Function.Injective (expSchwartzToSchwartz I h0) := fun _ _ hEq ↦
  ExpSchwartz.ext_apply fun u ↦ by
    simpa only [expSchwartzToSchwartz_apply] using congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g u) hEq

end Topology

/-! ### Canonical inclusions and compactly supported Schwartz functions -/

section Inclusions

/-- Continuous `ℂ`-linear inclusion `ExpSchwartz I₂ →L[ℂ] ExpSchwartz I₁` whenever `I₁ ⊆ I₂`. -/
def expSchwartzIncl {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) : ExpSchwartz I₂ →L[ℂ] ExpSchwartz I₁ where
  toFun f := ⟨f.toFun, fun β hβ ↦ f.exists_exp_mul β (h hβ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    rw [(isUniformInducing_expSchwartzEmbedLM I₁).isInducing.continuous_iff]
    refine continuous_pi fun β ↦ ?_
    have heq : (fun f : ExpSchwartz I₂ ↦
        expSchwartzWeight ⟨f.toFun, fun γ hγ ↦ f.exists_exp_mul γ (h hγ)⟩ β) =
        expSchwartzWeightCLM I₂ ⟨β.1, h β.2⟩ := by
      funext f
      exact expSchwartzWeight_eq_of_apply _ β (expSchwartzWeight_apply f ⟨β.1, h β.2⟩)
    exact heq ▸ (expSchwartzWeightCLM I₂ ⟨β.1, h β.2⟩).continuous

@[simp]
theorem expSchwartzIncl_apply_eval {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) (f : ExpSchwartz I₂) (u : ℝ) :
    expSchwartzIncl h f u = f u := by rfl

@[simp]
theorem expSchwartzWeight_expSchwartzIncl {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) (f : ExpSchwartz I₂)
    (β : I₁) :
    expSchwartzWeight (expSchwartzIncl h f) β = expSchwartzWeight f ⟨β.1, h β.2⟩ :=
  expSchwartzWeight_eq_of_apply _ β (expSchwartzWeight_apply f ⟨β.1, h β.2⟩)

/-- `expSchwartzIncl` intertwines with `expSchwartzToSchwartz` when `0 ∈ I₁`. -/
theorem expSchwartzToSchwartz_comp_incl {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) (h0 : (0 : ℝ) ∈ I₁) :
    (expSchwartzToSchwartz I₁ h0).comp (expSchwartzIncl h) =
      expSchwartzToSchwartz I₂ (h h0) := by
  ext f u
  simp

/-- `expSchwartzIncl` is injective. -/
theorem expSchwartzIncl_injective {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) :
    Function.Injective (expSchwartzIncl h) := fun _ _ hEq ↦
  ExpSchwartz.ext_apply fun u ↦ congrArg (fun g : ExpSchwartz I₁ ↦ g u) hEq

/-- Canonical continuous inclusion `EntireSchwartz →L[ℂ] ExpSchwartz I`. -/
def entireToExpSchwartz (I : Set ℝ) : EntireSchwartz →L[ℂ] ExpSchwartz I :=
  expSchwartzIncl (Set.subset_univ I)

@[simp]
theorem entireToExpSchwartz_apply_eval (I : Set ℝ) (f : EntireSchwartz) (u : ℝ) :
    entireToExpSchwartz I f u = f u := by rfl

/-- Every compactly supported Schwartz function belongs to `EntireSchwartz`. -/
def compactSupportToEntireSchwartz (f : 𝓢(ℝ, ℂ)) (hf : HasCompactSupport f) : EntireSchwartz where
  toFun := f
  exists_exp_mul β _ := by
    let g : ℝ → ℂ := fun u ↦ (Real.exp (β * u) : ℂ) * f u
    have hcd : ContDiff ℝ ∞ g :=
      (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul (f.smooth ⊤)
    have hcs : HasCompactSupport g := hf.mul_left
    exact ⟨hcs.toSchwartzMap hcd, fun _ ↦ rfl⟩

@[simp]
theorem compactSupportToEntireSchwartz_apply (f : 𝓢(ℝ, ℂ)) (hf : HasCompactSupport f) (u : ℝ) :
    compactSupportToEntireSchwartz f hf u = f u := by rfl

@[simp]
theorem expSchwartzToSchwartz_compactSupportToEntireSchwartz (f : 𝓢(ℝ, ℂ))
    (hf : HasCompactSupport f) :
    expSchwartzToSchwartz Set.univ (Set.mem_univ 0) (compactSupportToEntireSchwartz f hf) = f := by
  ext u
  simp

end Inclusions

/-! ### Countable cofinal seminorms and Fréchet, webbed, and bornological structure -/

section FrechetStructure

private lemma schwartzSup_le_expSup_image {I : Set ℝ} {s : Finset (ℕ × ℕ)}
    {t : Finset (I × ℕ × ℕ)} {β : I}
    (ht : ∀ q ∈ s, (β, q.1, q.2) ∈ t) (f : ExpSchwartz I) :
    s.sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) (expSchwartzWeight f β) ≤
      (t.sup (expSchwartzSeminorm I)) f := by
  rw [Seminorm.finset_sup_apply]
  have hle : s.sup (fun q ↦ NNReal.mk (SchwartzMap.seminorm ℂ q.1 q.2 (expSchwartzWeight f β))
      (apply_nonneg _ _)) ≤
      NNReal.mk ((t.sup (expSchwartzSeminorm I)) f) (apply_nonneg _ _) := by
    refine Finset.sup_le fun q hq ↦ ?_
    change SchwartzMap.seminorm ℂ q.1 q.2 (expSchwartzWeight f β) ≤
      (t.sup (expSchwartzSeminorm I)) f
    have h1 := Seminorm.le_def.1 (Finset.le_sup (f := expSchwartzSeminorm I) (ht q hq)) f
    simpa only [expSchwartzSeminorm_apply] using h1
  exact_mod_cast hle

/-- Exponential interpolation bound on `ExpSchwartz I`: if `a, b ∈ I` and `a ≤ β ≤ b`, then every
Schwartz seminorm of `expSchwartzWeight f β` is bounded by a finite combination of seminorms at
`a` and `b`. -/
theorem exists_seminorm_expSchwartzWeight_interp {I : Set ℝ} {a β b : ℝ}
    (ha : a ∈ I) (hβ : β ∈ I) (hb : b ∈ I) (haβ : a ≤ β) (hβb : β ≤ b) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ f : ExpSchwartz I,
      SchwartzMap.seminorm ℂ k m (expSchwartzWeight f ⟨β, hβ⟩) ≤
        C * (s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) (expSchwartzWeight f ⟨a, ha⟩) +
          s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) (expSchwartzWeight f ⟨b, hb⟩)) := by
  obtain ⟨C, hC, s, hle⟩ := exists_seminorm_schwartzExpInterp_le haβ hβb k m
  refine ⟨C, hC, s, fun f ↦ ?_⟩
  have heq : expSchwartzWeight f ⟨β, hβ⟩ =
      schwartzExpInterp haβ hβb (expSchwartzWeight f ⟨a, ha⟩, expSchwartzWeight f ⟨b, hb⟩) := by
    ext u
    rw [expSchwartzWeight_apply, schwartzExpInterp_apply,
      expSchwartzWeight_apply, expSchwartzWeight_apply]
    have h1 : Real.exp ((β - b) * u) * Real.exp (b * u) = Real.exp (β * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((β - a) * u) * Real.exp (a * u) = Real.exp (β * u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (β * u) : ℂ) * f u
        = ((Real.exp (β * u) * (cutoffPos u + cutoffNeg u) : ℝ) : ℂ) * f u := by
          rw [cutoffPos_add_cutoffNeg, mul_one]
      _ = ((Real.exp ((β - b) * u) * Real.exp (b * u) * cutoffPos u +
            Real.exp ((β - a) * u) * Real.exp (a * u) * cutoffNeg u : ℝ) : ℂ) * f u := by
          rw [h1, h2]; congr 2; ring
      _ = ((Real.exp ((β - b) * u) * cutoffPos u : ℝ) : ℂ) *
            ((Real.exp (b * u) : ℂ) * f u) +
          ((Real.exp ((β - a) * u) * cutoffNeg u : ℝ) : ℂ) *
            ((Real.exp (a * u) : ℂ) * f u) := by push_cast; ring
  rw [heq]
  exact hle _ _

/-- If `I ⊆ ℝ` is covered by closed intervals `[a n, b n]` with endpoints `a n, b n ∈ I`, then
`ExpSchwartz I` is generated by the countable seminorm family at `a n` and `b n`, hence is a
Fréchet, Baire, webbed, and bornological space when `I.Nonempty`. -/
theorem withSeminorms_countable_of_interval_cover {I : Set ℝ}
    (a b : ℕ → I) (hcov : ∀ β ∈ I, ∃ n : ℕ, (a n : ℝ) ≤ β ∧ β ≤ (b n : ℝ)) :
    WithSeminorms (fun p : (ℕ × Bool) × ℕ × ℕ ↦
      match p.1 with
      | (n, false) => expSchwartzSeminorm I (a n, p.2.1, p.2.2)
      | (n, true) => expSchwartzSeminorm I (b n, p.2.1, p.2.2)) := by
  let q : SeminormFamily ℂ (ExpSchwartz I) ((ℕ × Bool) × ℕ × ℕ) :=
    fun p ↦ match p.1 with
      | (n, false) => expSchwartzSeminorm I (a n, p.2.1, p.2.2)
      | (n, true) => expSchwartzSeminorm I (b n, p.2.1, p.2.2)
  refine (expSchwartz_withSeminorms I).congr ?_ ?_
  · rintro ⟨⟨n, bFlag⟩, k, m⟩
    cases bFlag with
    | false => exact ⟨{(a n, k, m)}, 1, by intro f; simp⟩
    | true => exact ⟨{(b n, k, m)}, 1, by intro f; simp⟩
  · rintro ⟨β, k, m⟩
    obtain ⟨n, han, hnb⟩ := hcov β.1 β.2
    obtain ⟨C, hC, s, hle⟩ := exists_seminorm_expSchwartzWeight_interp
      (a n).2 β.2 (b n).2 han hnb k m
    let s' : Finset ((ℕ × Bool) × ℕ × ℕ) :=
      s.image (fun p ↦ ((n, false), p.1, p.2)) ∪
      s.image (fun p ↦ ((n, true), p.1, p.2))
    refine ⟨s', (2 * C).toNNReal, fun f ↦ ?_⟩
    change SchwartzMap.seminorm ℂ k m (expSchwartzWeight f β) ≤
      ((2 * C).toNNReal : ℝ) * (s'.sup q) f
    have hfa : s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) (expSchwartzWeight f (a n)) ≤
        (s'.sup q) f := by
      rw [Seminorm.finset_sup_apply]
      have hnn : s.sup (fun p ↦ NNReal.mk (SchwartzMap.seminorm ℂ p.1 p.2
          (expSchwartzWeight f (a n))) (apply_nonneg _ _)) ≤
          NNReal.mk ((s'.sup q) f) (apply_nonneg _ _) := by
        refine Finset.sup_le fun p hp ↦ ?_
        have hmem : ((n, false), p.1, p.2) ∈ s' :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
        exact Seminorm.le_def.1 (Finset.le_sup (f := q) hmem) f
      exact_mod_cast hnn
    have hfb : s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) (expSchwartzWeight f (b n)) ≤
        (s'.sup q) f := by
      rw [Seminorm.finset_sup_apply]
      have hnn : s.sup (fun p ↦ NNReal.mk (SchwartzMap.seminorm ℂ p.1 p.2
          (expSchwartzWeight f (b n))) (apply_nonneg _ _)) ≤
          NNReal.mk ((s'.sup q) f) (apply_nonneg _ _) := by
        refine Finset.sup_le fun p hp ↦ ?_
        have hmem : ((n, true), p.1, p.2) ∈ s' :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
        exact Seminorm.le_def.1 (Finset.le_sup (f := q) hmem) f
      exact_mod_cast hnn
    calc SchwartzMap.seminorm ℂ k m (expSchwartzWeight f β)
        ≤ C * (s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) (expSchwartzWeight f (a n)) +
            s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) (expSchwartzWeight f (b n))) := hle f
      _ ≤ C * ((s'.sup q) f + (s'.sup q) f) := by gcongr
      _ = (2 * C) * (s'.sup q) f := by ring
      _ ≤ ((2 * C).toNNReal : ℝ) * (s'.sup q) f :=
          mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (apply_nonneg _ _)

/-- Every nonempty open subset `I ⊆ ℝ` is exhausted by a countable family of closed
subintervals `[a n, b n]` with endpoints in `I`. -/
theorem exists_countable_interval_cover {I : Set ℝ} (hI_open : IsOpen I)
    (hI_ne : I.Nonempty) :
    ∃ a b : ℕ → I, ∀ β ∈ I, ∃ n : ℕ, (a n : ℝ) ≤ β ∧ β ≤ (b n : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  let S : Set ℚ := {r : ℚ | (r : ℝ) ∈ I}
  have hS_ne : S.Nonempty := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI_open x₀ hx₀
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x₀ - ε < x₀ + ε by linarith)
    refine ⟨q, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have _ : Nonempty S := hS_ne.to_subtype
  have _ : Nonempty (S × S) := inferInstance
  obtain ⟨e, he⟩ := exists_surjective_nat (S × S)
  refine ⟨fun n ↦ ⟨((e n).1 : ℝ), (e n).1.2⟩, fun n ↦ ⟨((e n).2 : ℝ), (e n).2.2⟩, fun β hβ ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI_open β hβ
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show β - ε < β by linarith)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show β < β + ε by linarith)
  have hq₁I : (q₁ : ℝ) ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hq₂I : (q₂ : ℝ) ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨n, hn⟩ := he (⟨q₁, hq₁I⟩, ⟨q₂, hq₂I⟩)
  refine ⟨n, ?_, ?_⟩
  · change (((e n).1 : ℚ) : ℝ) ≤ β
    rw [hn]; exact hq₁b.le
  · change β ≤ (((e n).2 : ℚ) : ℝ)
    rw [hn]; exact hq₂a.le

/-- For any nonempty open subset `I ⊆ ℝ`, `ExpSchwartz I` is a Fréchet space over `ℂ`. -/
theorem expSchwartz_isFrechetSpace {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) :
    IsFrechetSpace ℂ (ExpSchwartz I) := by
  have _ : T2Space (ExpSchwartz I) := expSchwartz_t2Space hI_ne
  have _ : CompleteSpace (ExpSchwartz I) := expSchwartz_completeSpace hI_ne
  obtain ⟨a, b, hcov⟩ := exists_countable_interval_cover hI_open hI_ne
  exact IsFrechetSpace.of_withSeminorms (withSeminorms_countable_of_interval_cover a b hcov)

/-- `EntireSchwartz` (`I = Set.univ`) is a Fréchet space over `ℂ`. -/
instance instIsFrechetSpaceEntireSchwartz : IsFrechetSpace ℂ EntireSchwartz :=
  expSchwartz_isFrechetSpace isOpen_univ ⟨0, trivial⟩

/-- For any nonempty open subset `I ⊆ ℝ`, `ExpSchwartz I` is first countable. -/
theorem expSchwartz_firstCountable {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) :
    FirstCountableTopology (ExpSchwartz I) :=
  (expSchwartz_isFrechetSpace hI_open hI_ne).firstCountableTopology

/-- For any nonempty open subset `I ⊆ ℝ`, `ExpSchwartz I` is a `BaireSpace`. -/
theorem expSchwartz_baireSpace {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) :
    BaireSpace (ExpSchwartz I) :=
  let _ := expSchwartz_t2Space hI_ne
  let _ := expSchwartz_completeSpace hI_ne
  let _ := expSchwartz_isFrechetSpace hI_open hI_ne
  IsFrechetSpace.baireSpace (𝕜 := ℂ)

/-- For any nonempty open subset `I ⊆ ℝ`, `ExpSchwartz I` is a `WebbedSpace ℂ`. -/
theorem expSchwartz_webbedSpace {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) :
    WebbedSpace ℂ (ExpSchwartz I) := by
  have _ : T2Space (ExpSchwartz I) := expSchwartz_t2Space hI_ne
  have _ : CompleteSpace (ExpSchwartz I) := expSchwartz_completeSpace hI_ne
  have hF := expSchwartz_isFrechetSpace hI_open hI_ne
  have _ : FirstCountableTopology (ExpSchwartz I) := hF.firstCountableTopology
  have _ : PolynormableSpace ℂ (ExpSchwartz I) := hF.polynormableSpace
  exact WebbedSpace.of_complete_firstCountable_polynormable

/-- For any nonempty open subset `I ⊆ ℝ`, `ExpSchwartz I` is a `BornologicalSpace ℂ`. -/
theorem expSchwartz_bornologicalSpace {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) :
    BornologicalSpace ℂ (ExpSchwartz I) := by
  have _ : FirstCountableTopology (ExpSchwartz I) :=
    expSchwartz_firstCountable hI_open hI_ne
  exact FirstCountableTopology.instBornologicalSpace

end FrechetStructure

/-! ### Twisted shift-difference splitting operators on `ExpSchwartz I` and `EntireSchwartz` -/

section TwistedSplitting

/-- `twistedProjOp hT ζ` takes values continuously in `EntireSchwartz` (`𝓢_E(ℝ, ℂ)`), since
`cutoffDiff T` has compact support in `[-T, 1]`. -/
def twistedProjToEntire {T : ℝ} (hT : 0 < T) (ζ : Circle) : 𝓢(ℝ, ℂ) →L[ℂ] EntireSchwartz where
  toFun f :=
    ⟨twistedProjOp hT ζ f, fun β _ ↦
      ⟨weightedTwistedProjOp β hT ζ f, weightedTwistedProjOp_apply_eq β hT ζ f⟩⟩
  map_add' f g := ExpSchwartz.ext_apply fun u ↦ by
    simp [map_add]
  map_smul' c f := ExpSchwartz.ext_apply fun u ↦ by
    simp [map_smul]
  cont := by
    rw [(isUniformInducing_expSchwartzEmbedLM Set.univ).isInducing.continuous_iff]
    refine continuous_pi fun β ↦ ?_
    have heq : (fun f : 𝓢(ℝ, ℂ) ↦ expSchwartzWeight
        (⟨twistedProjOp hT ζ f, fun γ _ ↦
          ⟨weightedTwistedProjOp γ hT ζ f, weightedTwistedProjOp_apply_eq γ hT ζ f⟩⟩ :
          EntireSchwartz) β) =
        weightedTwistedProjOp β.1 hT ζ := by
      funext f
      exact expSchwartzWeight_eq_of_apply _ β (weightedTwistedProjOp_apply_eq β.1 hT ζ f)
    exact heq ▸ (weightedTwistedProjOp β.1 hT ζ).continuous

@[simp]
theorem twistedProjToEntire_apply {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    twistedProjToEntire hT ζ f u = twistedProjOp hT ζ f u := by rfl

@[simp]
theorem expSchwartzToSchwartz_twistedProjToEntire {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) :
    expSchwartzToSchwartz Set.univ (Set.mem_univ 0) (twistedProjToEntire hT ζ f) =
      twistedProjOp hT ζ f := by
  ext u
  simp

@[simp]
theorem expSchwartzWeight_twistedProjToEntire {T : ℝ} (hT : 0 < T) (ζ : Circle)
    (f : 𝓢(ℝ, ℂ)) (β : (Set.univ : Set ℝ)) :
    expSchwartzWeight (twistedProjToEntire hT ζ f) β = weightedTwistedProjOp β.1 hT ζ f :=
  expSchwartzWeight_eq_of_apply _ β (weightedTwistedProjOp_apply_eq β.1 hT ζ f)

/-- Uniform-in-`ζ` seminorm bound for `twistedProjToEntire : 𝓢(ℝ, ℂ) →L[ℂ] EntireSchwartz`. -/
theorem exists_seminorm_twistedProjToEntire_le {T : ℝ} (hT : 0 < T)
    (p : ↥(Set.univ : Set ℝ) × ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ (ζ : Circle) (f : 𝓢(ℝ, ℂ)),
      expSchwartzSeminorm Set.univ p (twistedProjToEntire hT ζ f) ≤
        C * s.sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) f := by
  rcases p with ⟨β, k, m⟩
  simpa [expSchwartzSeminorm_apply] using exists_seminorm_weightedTwistedProjOp_le β.1 hT k m

variable (I : Set ℝ)

private lemma weightedTwistedDiffOp_expSchwartzWeight {I : Set ℝ} (β : I) (T : ℝ) (ζ : Circle)
    (f : ExpSchwartz I) (u : ℝ) :
    weightedTwistedDiffOp β.1 T ζ (expSchwartzWeight f β) u =
      (Real.exp (β.1 * u) : ℂ) * (f u - (ζ : ℂ) * f (u + T)) := by
  rw [weightedTwistedDiffOp_apply, expSchwartzWeight_apply, expSchwartzWeight_apply]
  have hexp : Real.exp (-β.1 * T) * Real.exp (β.1 * (u + T)) = Real.exp (β.1 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (β.1 * u) : ℂ) * f u -
        (Real.exp (-β.1 * T) : ℂ) * (ζ : ℂ) * ((Real.exp (β.1 * (u + T)) : ℂ) * f (u + T))
      = (Real.exp (β.1 * u) : ℂ) * f u -
        ((Real.exp (-β.1 * T) * Real.exp (β.1 * (u + T)) : ℝ) : ℂ) * ((ζ : ℂ) * f (u + T)) := by
        push_cast; ring
    _ = (Real.exp (β.1 * u) : ℂ) * (f u - (ζ : ℂ) * f (u + T)) := by rw [hexp]; ring

/-- Twisted shift-difference operator `f ↦ (u ↦ f u - ζ * f (u + T))` on `ExpSchwartz I`. -/
def expTwistedDiffOp (T : ℝ) (ζ : Circle) : ExpSchwartz I →L[ℂ] ExpSchwartz I where
  toFun f :=
    ⟨fun u ↦ f u - (ζ : ℂ) * f (u + T), fun β hβ ↦
      ⟨weightedTwistedDiffOp β T ζ (expSchwartzWeight f ⟨β, hβ⟩),
        weightedTwistedDiffOp_expSchwartzWeight ⟨β, hβ⟩ T ζ f⟩⟩
  map_add' f g := ExpSchwartz.ext_apply fun u ↦ by
    simp only [ExpSchwartz.add_apply]
    ring
  map_smul' c f := ExpSchwartz.ext_apply fun u ↦ by
    simp only [RingHom.id_apply, ExpSchwartz.smul_apply]
    ring
  cont := by
    rw [(isUniformInducing_expSchwartzEmbedLM I).isInducing.continuous_iff]
    refine continuous_pi fun β ↦ ?_
    have heq : (fun f : ExpSchwartz I ↦ expSchwartzWeight
        (⟨fun u ↦ f u - (ζ : ℂ) * f (u + T), fun γ hγ ↦
          ⟨weightedTwistedDiffOp γ T ζ (expSchwartzWeight f ⟨γ, hγ⟩),
            weightedTwistedDiffOp_expSchwartzWeight ⟨γ, hγ⟩ T ζ f⟩⟩ :
          ExpSchwartz I) β) =
        (weightedTwistedDiffOp β.1 T ζ).comp (expSchwartzWeightCLM I β) := by
      funext f
      exact expSchwartzWeight_eq_of_apply _ β
        (weightedTwistedDiffOp_expSchwartzWeight β T ζ f)
    exact heq ▸ ((weightedTwistedDiffOp β.1 T ζ).comp (expSchwartzWeightCLM I β)).continuous

@[simp]
theorem expTwistedDiffOp_apply (T : ℝ) (ζ : Circle) (f : ExpSchwartz I) (u : ℝ) :
    expTwistedDiffOp I T ζ f u = f u - (ζ : ℂ) * f (u + T) := by rfl

@[simp]
theorem expSchwartzWeight_expTwistedDiffOp (T : ℝ) (ζ : Circle) (f : ExpSchwartz I) (β : I) :
    expSchwartzWeight (expTwistedDiffOp I T ζ f) β =
      weightedTwistedDiffOp β.1 T ζ (expSchwartzWeight f β) :=
  expSchwartzWeight_eq_of_apply _ β (weightedTwistedDiffOp_expSchwartzWeight β T ζ f)

/-- Uniform-in-`ζ` seminorm bound for `expTwistedDiffOp`. -/
theorem exists_seminorm_expTwistedDiffOp_le (T : ℝ) (p : I × ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (I × ℕ × ℕ), ∀ (ζ : Circle) (f : ExpSchwartz I),
      expSchwartzSeminorm I p (expTwistedDiffOp I T ζ f) ≤
        C * s.sup (expSchwartzSeminorm I) f := by
  rcases p with ⟨β, k, m⟩
  obtain ⟨C, hC, s, hle⟩ := exists_seminorm_weightedTwistedDiffOp_le β.1 T k m
  refine ⟨C, hC, s.image (fun q ↦ (β, q.1, q.2)), fun ζ f ↦ ?_⟩
  rw [expSchwartzSeminorm_apply, expSchwartzWeight_expTwistedDiffOp]
  exact (hle ζ (expSchwartzWeight f β)).trans (mul_le_mul_of_nonneg_left
    (schwartzSup_le_expSup_image (fun q hq ↦ Finset.mem_image_of_mem _ hq) f) hC)

/-- Continuous left inverse of `expTwistedDiffOp I T ζ` on `ExpSchwartz I` for `0 ∈ I` and
`T > 0`. -/
def expTwistedLeftInv (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    ExpSchwartz I →L[ℂ] ExpSchwartz I where
  toFun f :=
    ⟨twistedLeftInv hT ζ (expSchwartzToSchwartz I h0 f), fun β hβ ↦
      ⟨weightedTwistedLeftInv β hT ζ
          (expSchwartzToSchwartz I h0 f, expSchwartzWeight f ⟨β, hβ⟩),
        fun u ↦ weightedTwistedLeftInv_apply_eq β hT ζ (fun v ↦ by
          simp [expSchwartzWeight_apply, expSchwartzToSchwartz_apply]) u⟩⟩
  map_add' f g := ExpSchwartz.ext_apply fun u ↦ by
    simp [map_add]
  map_smul' c f := ExpSchwartz.ext_apply fun u ↦ by
    simp [map_smul]
  cont := by
    rw [(isUniformInducing_expSchwartzEmbedLM I).isInducing.continuous_iff]
    refine continuous_pi fun β ↦ ?_
    have heq : (fun f : ExpSchwartz I ↦ expSchwartzWeight
        (⟨twistedLeftInv hT ζ (expSchwartzToSchwartz I h0 f), fun γ hγ ↦
          ⟨weightedTwistedLeftInv γ hT ζ
              (expSchwartzToSchwartz I h0 f, expSchwartzWeight f ⟨γ, hγ⟩),
            fun u ↦ weightedTwistedLeftInv_apply_eq γ hT ζ (fun v ↦ by
              simp [expSchwartzWeight_apply, expSchwartzToSchwartz_apply]) u⟩⟩ :
          ExpSchwartz I) β) =
        fun f ↦ weightedTwistedLeftInv β.1 hT ζ
          (expSchwartzToSchwartz I h0 f, expSchwartzWeightCLM I β f) := by
      funext f
      exact expSchwartzWeight_eq_of_apply _ β
        (weightedTwistedLeftInv_apply_eq β.1 hT ζ (fun v ↦ by
          simp [expSchwartzWeight_apply, expSchwartzToSchwartz_apply]))
    exact heq ▸ (weightedTwistedLeftInv β.1 hT ζ).continuous.comp
      ((expSchwartzToSchwartz I h0).continuous.prodMk (expSchwartzWeightCLM I β).continuous)

@[simp]
theorem expTwistedLeftInv_apply (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T) (ζ : Circle)
    (f : ExpSchwartz I) (u : ℝ) :
    expTwistedLeftInv I h0 hT ζ f u = twistedLeftInv hT ζ (expSchwartzToSchwartz I h0 f) u := by
  rfl

@[simp]
theorem expSchwartzToSchwartz_expTwistedLeftInv (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T)
    (ζ : Circle) (f : ExpSchwartz I) :
    expSchwartzToSchwartz I h0 (expTwistedLeftInv I h0 hT ζ f) =
      twistedLeftInv hT ζ (expSchwartzToSchwartz I h0 f) := by
  ext u
  simp

@[simp]
theorem expSchwartzWeight_expTwistedLeftInv (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T) (ζ : Circle)
    (f : ExpSchwartz I) (β : I) :
    expSchwartzWeight (expTwistedLeftInv I h0 hT ζ f) β =
      weightedTwistedLeftInv β.1 hT ζ
        (expSchwartzToSchwartz I h0 f, expSchwartzWeight f β) :=
  expSchwartzWeight_eq_of_apply _ β
    (weightedTwistedLeftInv_apply_eq β.1 hT ζ (fun v ↦ by
      rw [expSchwartzWeight_apply, expSchwartzToSchwartz_apply]))

/-- Uniform-in-`ζ` seminorm bound for `expTwistedLeftInv`. -/
theorem exists_seminorm_expTwistedLeftInv_le (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T)
    (p : I × ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (I × ℕ × ℕ), ∀ (ζ : Circle) (f : ExpSchwartz I),
      expSchwartzSeminorm I p (expTwistedLeftInv I h0 hT ζ f) ≤
        C * s.sup (expSchwartzSeminorm I) f := by
  rcases p with ⟨β, k, m⟩
  obtain ⟨C, hC, s, hle⟩ := exists_seminorm_weightedTwistedLeftInv_le β.1 hT k m
  let s' : Finset (I × ℕ × ℕ) :=
    s.image (fun q ↦ (⟨0, h0⟩, q.1, q.2)) ∪ s.image (fun q ↦ (β, q.1, q.2))
  refine ⟨2 * C, by positivity, s', fun ζ f ↦ ?_⟩
  rw [expSchwartzSeminorm_apply, expSchwartzWeight_expTwistedLeftInv]
  have hw0 := schwartzSup_le_expSup_image (s := s) (t := s') (β := ⟨0, h0⟩)
    (fun q hq ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)) f
  have hβ := schwartzSup_le_expSup_image (s := s) (t := s') (β := β)
    (fun q hq ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)) f
  calc SchwartzMap.seminorm ℂ k m (weightedTwistedLeftInv β.1 hT ζ
          (expSchwartzToSchwartz I h0 f, expSchwartzWeight f β))
      ≤ C * (s.sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) (expSchwartzToSchwartz I h0 f) +
          s.sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) (expSchwartzWeight f β)) :=
        hle ζ (expSchwartzToSchwartz I h0 f) (expSchwartzWeight f β)
    _ ≤ C * ((s'.sup (expSchwartzSeminorm I)) f + (s'.sup (expSchwartzSeminorm I)) f) := by
        gcongr; exact hw0
    _ = (2 * C) * (s'.sup (expSchwartzSeminorm I)) f := by ring

/-- Complementary twisted periodization projector on `ExpSchwartz I` (`0 ∈ I`), factoring
through `twistedProjToEntire`. -/
def expTwistedProjOp (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    ExpSchwartz I →L[ℂ] ExpSchwartz I :=
  (entireToExpSchwartz I).comp ((twistedProjToEntire hT ζ).comp (expSchwartzToSchwartz I h0))

@[simp]
theorem expTwistedProjOp_apply (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T) (ζ : Circle)
    (f : ExpSchwartz I) (u : ℝ) :
    expTwistedProjOp I h0 hT ζ f u = twistedProjOp hT ζ (expSchwartzToSchwartz I h0 f) u := by
  rfl

@[simp]
theorem expSchwartzToSchwartz_expTwistedProjOp (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T)
    (ζ : Circle) (f : ExpSchwartz I) :
    expSchwartzToSchwartz I h0 (expTwistedProjOp I h0 hT ζ f) =
      twistedProjOp hT ζ (expSchwartzToSchwartz I h0 f) := by
  ext u
  simp

@[simp]
theorem expSchwartzWeight_expTwistedProjOp (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T) (ζ : Circle)
    (f : ExpSchwartz I) (β : I) :
    expSchwartzWeight (expTwistedProjOp I h0 hT ζ f) β =
      weightedTwistedProjOp β.1 hT ζ (expSchwartzToSchwartz I h0 f) :=
  expSchwartzWeight_eq_of_apply _ β
    (weightedTwistedProjOp_apply_eq β.1 hT ζ (expSchwartzToSchwartz I h0 f))

/-- Uniform-in-`ζ` seminorm bound for `expTwistedProjOp`. -/
theorem exists_seminorm_expTwistedProjOp_le (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T)
    (p : I × ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (I × ℕ × ℕ), ∀ (ζ : Circle) (f : ExpSchwartz I),
      expSchwartzSeminorm I p (expTwistedProjOp I h0 hT ζ f) ≤
        C * s.sup (expSchwartzSeminorm I) f := by
  rcases p with ⟨β, k, m⟩
  obtain ⟨C, hC, s, hle⟩ := exists_seminorm_weightedTwistedProjOp_le β.1 hT k m
  refine ⟨C, hC, s.image (fun q ↦ (⟨0, h0⟩, q.1, q.2)), fun ζ f ↦ ?_⟩
  rw [expSchwartzSeminorm_apply, expSchwartzWeight_expTwistedProjOp]
  exact (hle ζ (expSchwartzToSchwartz I h0 f)).trans (mul_le_mul_of_nonneg_left
    (schwartzSup_le_expSup_image (β := ⟨0, h0⟩)
      (fun q hq ↦ Finset.mem_image_of_mem _ hq) f) hC)

/-- `expSchwartzToSchwartz` applies `twistedDiffOp` to `expTwistedDiffOp`. -/
@[simp]
theorem expSchwartzToSchwartz_expTwistedDiffOp (h0 : (0 : ℝ) ∈ I) (T : ℝ) (ζ : Circle)
    (f : ExpSchwartz I) :
    expSchwartzToSchwartz I h0 (expTwistedDiffOp I T ζ f) =
      twistedDiffOp T ζ (expSchwartzToSchwartz I h0 f) := by
  ext u
  simp

/-- `expSchwartzToSchwartz` intertwines `expTwistedDiffOp` with `twistedDiffOp`. -/
theorem expSchwartzToSchwartz_comp_diffOp (h0 : (0 : ℝ) ∈ I) (T : ℝ) (ζ : Circle) :
    (expSchwartzToSchwartz I h0).comp (expTwistedDiffOp I T ζ) =
      (twistedDiffOp T ζ).comp (expSchwartzToSchwartz I h0) := by
  ext f u
  simp

/-- `expTwistedLeftInv I h0 hT ζ` is an exact left inverse of `expTwistedDiffOp I T ζ`. -/
theorem expTwistedLeftInv_comp_diffOp (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    (expTwistedLeftInv I h0 hT ζ).comp (expTwistedDiffOp I T ζ) =
      ContinuousLinearMap.id ℂ (ExpSchwartz I) := by
  ext f u
  have h1 : twistedLeftInv hT ζ (twistedDiffOp T ζ (expSchwartzToSchwartz I h0 f)) =
      expSchwartzToSchwartz I h0 f :=
    DFunLike.congr_fun (twistedLeftInv_comp_twistedDiffOp hT ζ) (expSchwartzToSchwartz I h0 f)
  have h2 := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g u) h1
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    expTwistedLeftInv_apply, expSchwartzToSchwartz_expTwistedDiffOp,
    expSchwartzToSchwartz_apply] using h2

/-- Exact operator splitting `expTwistedDiffOp ∘ expTwistedLeftInv + expTwistedProjOp = I`. -/
theorem expTwistedDiffOp_comp_leftInv_add_proj (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T)
    (ζ : Circle) :
    (expTwistedDiffOp I T ζ).comp (expTwistedLeftInv I h0 hT ζ) + expTwistedProjOp I h0 hT ζ =
      ContinuousLinearMap.id ℂ (ExpSchwartz I) := by
  refine ContinuousLinearMap.ext fun f ↦ ExpSchwartz.ext_apply fun u ↦ ?_
  have h1 := DFunLike.congr_fun (twistedDiffOp_comp_twistedLeftInv_add_proj hT ζ)
    (expSchwartzToSchwartz I h0 f)
  have h2 := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g u) h1
  simpa only [ExpSchwartz.add_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, expTwistedDiffOp_apply, expTwistedLeftInv_apply,
    expTwistedProjOp_apply, twistedDiffOp_apply, expSchwartzToSchwartz_apply] using h2

/-- `expTwistedProjOp` annihilates the range of `expTwistedDiffOp`. -/
theorem expTwistedProjOp_comp_diffOp (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    (expTwistedProjOp I h0 hT ζ).comp (expTwistedDiffOp I T ζ) = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ExpSchwartz.ext_apply fun u ↦ ?_
  have h1 := DFunLike.congr_fun (twistedProjOp_comp_twistedDiffOp hT ζ)
    (expSchwartzToSchwartz I h0 f)
  have h2 := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g u) h1
  simpa only [ContinuousLinearMap.comp_apply, expTwistedProjOp_apply,
    expSchwartzToSchwartz_expTwistedDiffOp, zero_apply, ExpSchwartz.zero_apply] using h2

/-- `expTwistedProjOp` is idempotent. -/
theorem expTwistedProjOp_idempotent (h0 : (0 : ℝ) ∈ I) {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    (expTwistedProjOp I h0 hT ζ).comp (expTwistedProjOp I h0 hT ζ) =
      expTwistedProjOp I h0 hT ζ := by
  ext f u
  have h1 := DFunLike.congr_fun (twistedProjOp_idempotent hT ζ) (expSchwartzToSchwartz I h0 f)
  have h2 := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g u) h1
  simpa only [ContinuousLinearMap.comp_apply, expTwistedProjOp_apply,
    expSchwartzToSchwartz_expTwistedProjOp] using h2

/-- `expTwistedDiffOp` intertwines with inclusions `expSchwartzIncl h`. -/
theorem expSchwartzIncl_comp_diffOp {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) (T : ℝ) (ζ : Circle) :
    (expSchwartzIncl h).comp (expTwistedDiffOp I₂ T ζ) =
      (expTwistedDiffOp I₁ T ζ).comp (expSchwartzIncl h) := by
  ext f u; rfl

/-- `expTwistedLeftInv` intertwines with inclusions `expSchwartzIncl h` when `0 ∈ I₁`. -/
theorem expSchwartzIncl_comp_leftInv {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) (h0 : (0 : ℝ) ∈ I₁)
    {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    (expSchwartzIncl h).comp (expTwistedLeftInv I₂ (h h0) hT ζ) =
      (expTwistedLeftInv I₁ h0 hT ζ).comp (expSchwartzIncl h) := by
  ext f u
  simp only [ContinuousLinearMap.comp_apply, expSchwartzIncl_apply_eval,
    expTwistedLeftInv_apply]
  have heq : expSchwartzToSchwartz I₁ h0 (expSchwartzIncl h f) =
      expSchwartzToSchwartz I₂ (h h0) f := by
    ext v; simp
  rw [heq]

/-- `twistedProjToEntire` intertwines with `twistedDiffOp`:
`twistedProjToEntire hT ζ ∘ twistedDiffOp T ζ = 0`. -/
theorem twistedProjToEntire_comp_diffOp {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    (twistedProjToEntire hT ζ).comp (twistedDiffOp T ζ) = 0 := by
  ext f u
  exact congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g u)
    (DFunLike.congr_fun (twistedProjOp_comp_twistedDiffOp hT ζ) f)

/-- `expTwistedDiffOp` commutes for any two shift parameters `(T₁, ζ₁)` and `(T₂, ζ₂)`. -/
theorem expTwistedDiffOp_comm (T₁ T₂ : ℝ) (ζ₁ ζ₂ : Circle) :
    (expTwistedDiffOp I T₁ ζ₁).comp (expTwistedDiffOp I T₂ ζ₂) =
      (expTwistedDiffOp I T₂ ζ₂).comp (expTwistedDiffOp I T₁ ζ₁) := by
  ext f u
  simp only [ContinuousLinearMap.comp_apply, expTwistedDiffOp_apply, add_assoc, add_comm T₁ T₂]
  ring

/-- `twistedDiffOp` commutes for any two shift parameters `(T₁, ζ₁)` and `(T₂, ζ₂)`. -/
theorem twistedDiffOp_comm (T₁ T₂ : ℝ) (ζ₁ ζ₂ : Circle) :
    (twistedDiffOp T₁ ζ₁).comp (twistedDiffOp T₂ ζ₂) =
      (twistedDiffOp T₂ ζ₂).comp (twistedDiffOp T₁ ζ₁) := by
  ext f u
  simp only [ContinuousLinearMap.comp_apply, twistedDiffOp_apply, add_assoc, add_comm T₁ T₂]
  ring

end TwistedSplitting

end ModulatedBruhat
