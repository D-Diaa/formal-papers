/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_4.LocalBruhat
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Finite-Place Schwartz--Bruhat Tensor Products and Transition Maps

This module constructs the iterated finite-place tensor product
$\bigotimes_{v \in S_f} \mathcal{S}(F_v)$ (`FinPlaceBruhatTensor F S`), proves its canonical
continuous linear equivalence `finPlaceBruhatTensorCLE F S` with $\mathcal{S}(F_{S_f})$, and
builds the compatible extension and retraction maps for $S \subseteq S'$ and
$S \hookrightarrow \mathbb{A}_F^f$.

## Main declarations

* `NumberField.AdelicSchwartz.FinPlaceBruhatTensor`,
  `NumberField.AdelicSchwartz.finPlaceBruhatTensorCLE`:
  iterated finite-place tensor product $\bigotimes_{v \in S_f} \mathcal{S}(F_v)$ and its
  canonical continuous linear equivalence with $\mathcal{S}(F_{S_f})$.
* `NumberField.AdelicSchwartz.finBruhatExtendSS'`,
  `NumberField.AdelicSchwartz.finPlaceTensorExtendSS'`,
  `NumberField.AdelicSchwartz.finBruhatRetractS'S`,
  `NumberField.AdelicSchwartz.finBruhatExtendS`,
  `NumberField.AdelicSchwartz.finBruhatRetractS`:
  extension and retraction maps compatible with the finite-place tensor equivalence.
-/

@[expose] public section

open Filter Function Set Topology ValuativeRel
open scoped ComplexOrder NumberField Pointwise TensorProduct

namespace NumberField.AdelicSchwartz

/-! ### 1. Iterated Finite-Place Tensor Product and Extension/Retraction Maps -/

section FinPlaceTensorAndMaps

variable (F : Type*) [Field F] [NumberField F]

local instance instFiniteQuotientRingOfIntegers'
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- The iterated finite-place tensor product $\bigotimes_{v \in S_f} \mathcal{S}(F_v)$, endowed
with the finest locally convex vector topology. -/
@[ext]
structure FinPlaceBruhatTensor
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) where
  /-- The underlying `PiTensorProduct` element. -/
  toPiTensor : ⨂[ℂ] v : S, LocalBruhatSpace (v.1.adicCompletion F)

section TensorInstances

variable {F} {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}

/-- Zero element of `FinPlaceBruhatTensor F S`. -/
noncomputable instance : Zero (FinPlaceBruhatTensor F S) := ⟨⟨0⟩⟩

/-- Addition on `FinPlaceBruhatTensor F S`. -/
noncomputable instance : Add (FinPlaceBruhatTensor F S) := ⟨fun x y ↦ ⟨x.toPiTensor + y.toPiTensor⟩⟩

/-- Negation on `FinPlaceBruhatTensor F S`. -/
noncomputable instance : Neg (FinPlaceBruhatTensor F S) := ⟨fun x ↦ ⟨-x.toPiTensor⟩⟩

/-- Subtraction on `FinPlaceBruhatTensor F S`. -/
noncomputable instance : Sub (FinPlaceBruhatTensor F S) := ⟨fun x y ↦ ⟨x.toPiTensor - y.toPiTensor⟩⟩

/-- Natural-number scalar multiplication on `FinPlaceBruhatTensor F S`. -/
noncomputable instance : SMul ℕ (FinPlaceBruhatTensor F S) := ⟨fun n x ↦ ⟨n • x.toPiTensor⟩⟩

/-- Integer scalar multiplication on `FinPlaceBruhatTensor F S`. -/
noncomputable instance : SMul ℤ (FinPlaceBruhatTensor F S) := ⟨fun n x ↦ ⟨n • x.toPiTensor⟩⟩

/-- Complex scalar multiplication on `FinPlaceBruhatTensor F S`. -/
noncomputable instance : SMul ℂ (FinPlaceBruhatTensor F S) := ⟨fun c x ↦ ⟨c • x.toPiTensor⟩⟩

/-- Real scalar multiplication on `FinPlaceBruhatTensor F S`. -/
noncomputable instance : SMul ℝ (FinPlaceBruhatTensor F S) := ⟨fun r x ↦ ⟨(r : ℂ) • x.toPiTensor⟩⟩

/-- Additive commutative group structure on `FinPlaceBruhatTensor F S`. -/
noncomputable instance : AddCommGroup (FinPlaceBruhatTensor F S) :=
  Function.Injective.addCommGroup FinPlaceBruhatTensor.toPiTensor
    (fun _ _ h ↦ FinPlaceBruhatTensor.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex module structure on `FinPlaceBruhatTensor F S`. -/
noncomputable instance : Module ℂ (FinPlaceBruhatTensor F S) :=
  Function.Injective.module ℂ
    { toFun := FinPlaceBruhatTensor.toPiTensor, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ FinPlaceBruhatTensor.ext h) (fun _ _ ↦ rfl)

/-- Real module structure on `FinPlaceBruhatTensor F S` via `ℝ ↪ ℂ`. -/
noncomputable instance : Module ℝ (FinPlaceBruhatTensor F S) where
  one_smul _ := FinPlaceBruhatTensor.ext (by change (1 : ℂ) • _ = _; simp)
  mul_smul r s x := FinPlaceBruhatTensor.ext (by
    change ((r * s : ℝ) : ℂ) • x.toPiTensor = (r : ℂ) • ((s : ℂ) • x.toPiTensor)
    rw [Complex.ofReal_mul, mul_smul])
  smul_zero r := FinPlaceBruhatTensor.ext (by change (r : ℂ) • (0 : _) = 0; simp)
  smul_add r x y := FinPlaceBruhatTensor.ext (smul_add (r : ℂ) x.toPiTensor y.toPiTensor)
  add_smul r s x := FinPlaceBruhatTensor.ext (by
    change ((r + s : ℝ) : ℂ) • x.toPiTensor = (r : ℂ) • x.toPiTensor + (s : ℂ) • x.toPiTensor
    rw [Complex.ofReal_add, add_smul])
  zero_smul _ := FinPlaceBruhatTensor.ext (by change ((0 : ℝ) : ℂ) • _ = 0; simp)

/-- Scalar tower `IsScalarTower ℝ ℂ (FinPlaceBruhatTensor F S)`. -/
noncomputable instance : IsScalarTower ℝ ℂ (FinPlaceBruhatTensor F S) where
  smul_assoc r c x := FinPlaceBruhatTensor.ext (by
    change (r • c : ℂ) • x.toPiTensor = (r : ℂ) • (c • x.toPiTensor)
    rw [Complex.real_smul, mul_smul])

/-- The canonical pure-tensor constructor $\bigotimes_{v \in S} f_v$. -/
noncomputable def FinPlaceBruhatTensor.tprod
    (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) : FinPlaceBruhatTensor F S :=
  ⟨PiTensorProduct.tprod ℂ f⟩

/-- Definitional formula for the underlying tensor of `FinPlaceBruhatTensor.tprod`. -/
theorem FinPlaceBruhatTensor.tprod_def
    (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) :
    (FinPlaceBruhatTensor.tprod f).toPiTensor = PiTensorProduct.tprod ℂ f := rfl

/-- Canonical linear equivalence `FinPlaceBruhatTensor F S ≃ₗ[ℂ] ⨂[ℂ] v : S, LocalBruhatSpace _`. -/
noncomputable def FinPlaceBruhatTensor.toPiTensorEquiv :
    FinPlaceBruhatTensor F S ≃ₗ[ℂ] ⨂[ℂ] v : S, LocalBruhatSpace (v.1.adicCompletion F) where
  toFun := FinPlaceBruhatTensor.toPiTensor
  invFun := FinPlaceBruhatTensor.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem FinPlaceBruhatTensor.toPiTensorEquiv_tprod
    (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) :
    FinPlaceBruhatTensor.toPiTensorEquiv (FinPlaceBruhatTensor.tprod f) =
      PiTensorProduct.tprod ℂ f := rfl

/-- Induction principle for `FinPlaceBruhatTensor F S` via pure tensors `tprod`. -/
theorem FinPlaceBruhatTensor.induction_on {motive : FinPlaceBruhatTensor F S → Prop}
    (z : FinPlaceBruhatTensor F S)
    (tprod : ∀ (c : ℂ) (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)),
      motive (c • FinPlaceBruhatTensor.tprod f))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  rcases z with ⟨z⟩
  exact PiTensorProduct.induction_on z (fun c f ↦ tprod c f) (fun x y hx hy ↦ add ⟨x⟩ ⟨y⟩ hx hy)

/-- Finest locally convex topology on `FinPlaceBruhatTensor F S`. -/
@[instance_reducible]
noncomputable instance FinPlaceBruhatTensor.instTopologicalSpace :
    TopologicalSpace (FinPlaceBruhatTensor F S) :=
  TauCeti.finestLocallyConvexTopology (FinPlaceBruhatTensor F S)

/-- Additive topological group structure on `FinPlaceBruhatTensor F S`. -/
noncomputable instance FinPlaceBruhatTensor.instIsTopologicalAddGroup :
    IsTopologicalAddGroup (FinPlaceBruhatTensor F S) :=
  inferInstanceAs <| @IsTopologicalAddGroup (FinPlaceBruhatTensor F S)
    (TauCeti.finalLocallyConvexTopology
      (Empty.elim : Empty → ℝ →ₗ[ℝ] FinPlaceBruhatTensor F S)) _

/-- Continuous real scalar multiplication on `FinPlaceBruhatTensor F S`. -/
noncomputable instance FinPlaceBruhatTensor.instContinuousSMulReal :
    ContinuousSMul ℝ (FinPlaceBruhatTensor F S) :=
  inferInstanceAs <| @ContinuousSMul ℝ (FinPlaceBruhatTensor F S) _ _
    (TauCeti.finalLocallyConvexTopology
      (Empty.elim : Empty → ℝ →ₗ[ℝ] FinPlaceBruhatTensor F S))

/-- Real locally convex space structure on `FinPlaceBruhatTensor F S`. -/
noncomputable instance FinPlaceBruhatTensor.instLocallyConvexSpaceReal :
    LocallyConvexSpace ℝ (FinPlaceBruhatTensor F S) :=
  inferInstanceAs <| @LocallyConvexSpace ℝ (FinPlaceBruhatTensor F S) _ _ _ _
    (TauCeti.finalLocallyConvexTopology
      (Empty.elim : Empty → ℝ →ₗ[ℝ] FinPlaceBruhatTensor F S))

/-- Continuous complex scalar multiplication on `FinPlaceBruhatTensor F S`. -/
noncomputable instance FinPlaceBruhatTensor.instContinuousSMulComplex :
    ContinuousSMul ℂ (FinPlaceBruhatTensor F S) :=
  continuousSMul_complex_of_finest

/-- Complex locally convex space structure on `FinPlaceBruhatTensor F S`. -/
noncomputable instance FinPlaceBruhatTensor.instLocallyConvexSpaceComplex :
    LocallyConvexSpace ℂ (FinPlaceBruhatTensor F S) := LocallyConvexSpace.of_real

/-- Complex polynormable space structure on `FinPlaceBruhatTensor F S`. -/
noncomputable instance FinPlaceBruhatTensor.instPolynormableSpaceComplex :
    PolynormableSpace ℂ (FinPlaceBruhatTensor F S) := LocallyConvexSpace.toPolynormableSpace

/-- Canonical additive uniform structure on `FinPlaceBruhatTensor F S`. -/
@[instance_reducible]
noncomputable instance FinPlaceBruhatTensor.instUniformSpace :
    UniformSpace (FinPlaceBruhatTensor F S) :=
  IsTopologicalAddGroup.rightUniformSpace (FinPlaceBruhatTensor F S)

/-- Uniform additive group structure on `FinPlaceBruhatTensor F S`. -/
noncomputable instance FinPlaceBruhatTensor.instIsUniformAddGroup :
    IsUniformAddGroup (FinPlaceBruhatTensor F S) := isUniformAddGroup_of_addCommGroup

/-- Every `ℂ`-linear map out of `FinPlaceBruhatTensor F S` into a locally convex space is
continuous. -/
theorem FinPlaceBruhatTensor.continuous_linearMap {G : Type*} [AddCommGroup G] [Module ℂ G]
    [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] (T : FinPlaceBruhatTensor F S →ₗ[ℂ] G) :
    Continuous T :=
  TauCeti.FinestLocallyConvexTopology.continuous (T.restrictScalars ℝ)

end TensorInstances

/-- A finite product of locally constant complex-valued functions is locally constant. -/
theorem isLocallyConstant_finset_prod {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (g : ι → X → ℂ) (hg : ∀ i ∈ s, IsLocallyConstant (g i)) :
    IsLocallyConstant (fun x : X ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact IsLocallyConstant.const (1 : ℂ)
  | insert i s his ih =>
    simp_rw [Finset.prod_insert his]
    exact (hg i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- The product of local Schwartz--Bruhat functions `(f v)_{v ∈ S}` in
`LocalBruhatSpace (FiniteSAdele F S)`. -/
noncomputable def finPlaceProd (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) :
    LocalBruhatSpace (FiniteSAdele F S) :=
  LocalBruhatSpace.mkOf (fun x : FiniteSAdele F S ↦ ∏ v : S, f v (x v))
    (isLocallyConstant_finset_prod Finset.univ (fun (v : S) (x : FiniteSAdele F S) ↦ f v (x v))
      fun v _ ↦ (f v).isLocallyConstant.comp_continuous (continuous_apply v))
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun v : S ↦ (f v).hasCompactSupport)
      fun _ hx v _ ↦ subset_tsupport _ fun h0 ↦
        hx (Finset.prod_eq_zero (Finset.mem_univ v) h0))

@[simp]
theorem finPlaceProd_apply (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) (x : FiniteSAdele F S) :
    finPlaceProd F S f x = ∏ v : S, f v (x v) := rfl

/-- The multilinear product map `(∀ v : S, 𝒮(F_v)) →[ℂ] 𝒮(F_S)`. -/
noncomputable def finPlaceProdMultilinear
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    MultilinearMap (RingHom.id ℂ) (fun v : S ↦ LocalBruhatSpace (v.1.adicCompletion F))
      (LocalBruhatSpace (FiniteSAdele F S)) where
  toFun := finPlaceProd F S
  map_update_add' f v g₁ g₂ := by
    classical
    ext x
    simp only [finPlaceProd_apply, LocalBruhatSpace.add_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    simp only [Function.update_self, LocalBruhatSpace.add_apply]
    have hcongr : ∀ g : LocalBruhatSpace (v.1.adicCompletion F),
        ∏ w ∈ Finset.univ.erase v, Function.update f v g w (x w) =
          ∏ w ∈ Finset.univ.erase v, f w (x w) := fun _ ↦
      Finset.prod_congr rfl fun w hw ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    rw [hcongr, hcongr, hcongr, add_mul]
  map_update_smul' f v c g := by
    classical
    ext x
    simp only [finPlaceProd_apply, LocalBruhatSpace.smul_apply, RingHom.id_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    simp only [Function.update_self, LocalBruhatSpace.smul_apply]
    have hcongr : ∀ h : LocalBruhatSpace (v.1.adicCompletion F),
        ∏ w ∈ Finset.univ.erase v, Function.update f v h w (x w) =
          ∏ w ∈ Finset.univ.erase v, f w (x w) := fun _ ↦
      Finset.prod_congr rfl fun w hw ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    rw [hcongr, hcongr, mul_assoc]

/-- The canonical `ℂ`-linear map
`FinPlaceBruhatTensor F S →ₗ[ℂ] LocalBruhatSpace (FiniteSAdele F S)`. -/
noncomputable def finPlaceTensorToBruhatLM
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    FinPlaceBruhatTensor F S →ₗ[ℂ] LocalBruhatSpace (FiniteSAdele F S) :=
  (PiTensorProduct.lift (finPlaceProdMultilinear F S)).comp
    FinPlaceBruhatTensor.toPiTensorEquiv.toLinearMap

@[simp]
theorem finPlaceTensorToBruhatLM_tprod
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) :
    finPlaceTensorToBruhatLM F S (FinPlaceBruhatTensor.tprod f) = finPlaceProd F S f := by
  simp [finPlaceTensorToBruhatLM, finPlaceProdMultilinear]

private lemma linearIndependent_finPlaceProd
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    ∀ {ι : S → Type _} (b : ∀ v : S, ι v → LocalBruhatSpace (v.1.adicCompletion F)),
      (∀ v : S, LinearIndependent ℂ (b v)) →
      LinearIndependent ℂ (fun p : ∀ v : S, ι v ↦ finPlaceProd F S (fun v ↦ b v (p v))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ι b _
    rw [linearIndependent_iff']
    intro s c hsum p hp
    have heval := congrArg (fun f : LocalBruhatSpace (FiniteSAdele F ∅) ↦ f 0) hsum
    rw [LocalBruhatSpace.finset_sum_apply] at heval
    have hsing : s = {p} := by
      ext q; simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun v ↦ False.elim (Finset.notMem_empty v.1 v.2), fun h ↦ h ▸ hp⟩
    rw [hsing, Finset.sum_singleton] at heval
    simpa [finPlaceProd_apply] using heval
  | insert v₀ T' hv₀ ih =>
    intro ι b hb
    rw [linearIndependent_iff']
    intro s c hsum p hp
    let κ' : T' → Type _ := fun v ↦ ι ⟨v.1, Finset.mem_insert_of_mem v.2⟩
    let e' : ∀ v : T', κ' v → LocalBruhatSpace (v.1.adicCompletion F) :=
      fun v k ↦ b ⟨v.1, Finset.mem_insert_of_mem v.2⟩ k
    have hIH := ih e' fun v ↦ hb ⟨v.1, Finset.mem_insert_of_mem v.2⟩
    let v₀' : (insert v₀ T' : Finset _) := ⟨v₀, Finset.mem_insert_self v₀ T'⟩
    let split : (∀ v : (insert v₀ T' : Finset _), ι v) ≃ ι v₀' × (∀ v : T', κ' v) :=
      { toFun := fun q ↦ (q v₀', fun v ↦ q ⟨v.1, Finset.mem_insert_of_mem v.2⟩)
        invFun := fun r v ↦
          if h : v.1 = v₀ then cast (by congr 1; exact Subtype.ext h.symm) r.1
          else r.2 ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left h⟩
        left_inv := fun q ↦ funext fun v ↦ by
          by_cases h : v.1 = v₀
          · have hv : v = v₀' := Subtype.ext h
            subst hv; simp [v₀']
          · simp [h]
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp [v₀']) (funext fun v ↦ by
          have hne : v.1 ≠ v₀ := fun h ↦ hv₀ (h ▸ v.2); simp [hne]) }
    let mergeX (x₀ : v₀.adicCompletion F) (x' : FiniteSAdele F T') :
        FiniteSAdele F (insert v₀ T') :=
      fun v ↦ if h : v.1 = v₀ then cast (by rw [h]) x₀
        else x' ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left h⟩
    have hprod_split : ∀ q x₀ x',
        finPlaceProd F (insert v₀ T') (fun v ↦ b v (q v)) (mergeX x₀ x') =
        b v₀' (q v₀') x₀ * finPlaceProd F T' (fun v ↦ e' v ((split q).2 v)) x' := by
      intro q x₀ x'
      rw [finPlaceProd_apply, finPlaceProd_apply,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀')]
      congr 1
      · simp [v₀', mergeX]
      · refine Finset.prod_bij
          (fun (v : (insert v₀ T' : Finset _)) hv ↦
            (⟨v.1, (Finset.mem_insert.mp v.2).resolve_left
              (fun h ↦ (Finset.ne_of_mem_erase hv) (Subtype.ext h))⟩ : T'))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun v₁ _ v₂ _ h ↦ Subtype.ext (congrArg (Subtype.val : T' → _) h))
          (fun v _ ↦ ⟨⟨v.1, Finset.mem_insert_of_mem v.2⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ hv₀ (by
              have hval : v.1 = v₀ := congrArg Subtype.val h
              exact hval ▸ v.2), Finset.mem_univ _⟩, rfl⟩)
          fun v hv ↦ by
            have hne : v.1 ≠ v₀ := fun h ↦ (Finset.ne_of_mem_erase hv) (Subtype.ext h)
            simp only [mergeX, hne, ↓reduceDIte, e', split]
            rfl
    let s₀ : Finset (ι v₀') := s.image (fun q ↦ q v₀')
    let s' : Finset (∀ v : T', κ' v) := s.image (fun q ↦ (split q).2)
    let coeff : ι v₀' → (∀ v : T', κ' v) → ℂ := fun k₀ r ↦
      if split.symm (k₀, r) ∈ s then c (split.symm (k₀, r)) else 0
    have hstep1 : ∀ x' : FiniteSAdele F T',
        ∑ k₀ ∈ s₀, (∑ r ∈ s', coeff k₀ r *
          finPlaceProd F T' (fun v ↦ e' v (r v)) x') • b v₀' k₀ = 0 := fun x' ↦ by
      ext x₀
      rw [LocalBruhatSpace.finset_sum_apply]
      simp only [LocalBruhatSpace.smul_apply, LocalBruhatSpace.zero_apply, Finset.sum_mul]
      rw [← Finset.sum_product']
      have hsub : s.image split ⊆ s₀ ×ˢ s' := fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
      have hzero : ∀ z ∈ s₀ ×ˢ s', z ∉ s.image split →
          coeff z.1 z.2 * finPlaceProd F T' (fun v ↦ e' v (z.2 v)) x' * b v₀' z.1 x₀ = 0 := by
        intro z _ hz
        have hnot : split.symm z ∉ s := fun hmem ↦
          hz (Finset.mem_image.mpr ⟨split.symm z, hmem, split.apply_symm_apply z⟩)
        simp [coeff, hnot]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun _ _ _ _ h ↦ split.injective h)]
      have hterm : ∀ q ∈ s,
          coeff (split q).1 (split q).2 *
            finPlaceProd F T' (fun v ↦ e' v ((split q).2 v)) x' * b v₀' (split q).1 x₀ =
          c q * finPlaceProd F (insert v₀ T') (fun v ↦ b v (q v)) (mergeX x₀ x') := fun q hq ↦ by
        rw [hprod_split q x₀ x']
        have hcoeff : coeff (split q).1 (split q).2 = c q := by
          simp only [coeff, Prod.mk.eta, Equiv.symm_apply_apply, hq, ↓reduceIte]
        rw [hcoeff]; change c q * _ * b v₀' (q v₀') x₀ = _; ring
      rw [Finset.sum_congr rfl hterm]
      have hev := congrArg (fun f : LocalBruhatSpace (FiniteSAdele F (insert v₀ T')) ↦
        f (mergeX x₀ x')) hsum
      rw [LocalBruhatSpace.finset_sum_apply] at hev
      simpa [LocalBruhatSpace.smul_apply, LocalBruhatSpace.zero_apply] using hev
    have hstep3 : ∑ r ∈ s', coeff (p v₀') r • finPlaceProd F T' (fun v ↦ e' v (r v)) = 0 := by
      ext x'
      rw [LocalBruhatSpace.finset_sum_apply]
      have h2 := (linearIndependent_iff'.mp (hb v₀')) s₀ _ (hstep1 x') (p v₀')
        (Finset.mem_image_of_mem _ hp)
      simpa [LocalBruhatSpace.smul_apply, LocalBruhatSpace.zero_apply] using h2
    have hcoeff0 := (linearIndependent_iff'.mp hIH) s' (coeff (p v₀')) hstep3
      (split p).2 (Finset.mem_image_of_mem _ hp)
    have hpeq : split.symm (p v₀', (split p).2) = p := split.symm_apply_apply p
    simpa [coeff, hpeq, hp] using hcoeff0

/-- The canonical linear map `finPlaceTensorToBruhatLM F S` is bijective. -/
theorem finPlaceTensorToBruhatLM_bijective
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    Bijective (finPlaceTensorToBruhatLM F S) := by
  classical
  let b : ∀ v : S, Module.Basis (BruhatBasisIdx (v.1.adicCompletion F)) ℂ
      (LocalBruhatSpace (v.1.adicCompletion F)) :=
    fun v ↦ bruhatBasis (v.1.adicCompletion F)
  let B : Module.Basis (∀ v : S, BruhatBasisIdx (v.1.adicCompletion F)) ℂ
      (⨂[ℂ] v : S, LocalBruhatSpace (v.1.adicCompletion F)) :=
    Basis.piTensorProduct b
  have hinj_pi : Injective (PiTensorProduct.lift (finPlaceProdMultilinear F S)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hli : LinearIndependent ℂ
        (fun p : ∀ v : S, BruhatBasisIdx (v.1.adicCompletion F) ↦
          PiTensorProduct.lift (finPlaceProdMultilinear F S) (B p)) := by
      have heq : (fun p : ∀ v : S, BruhatBasisIdx (v.1.adicCompletion F) ↦
          PiTensorProduct.lift (finPlaceProdMultilinear F S) (B p)) =
          fun p ↦ finPlaceProd F S (fun v ↦ b v (p v)) := by
        ext p x; simp [B, finPlaceProdMultilinear]
      rw [heq]
      exact linearIndependent_finPlaceProd F S (fun v ↦ b v) (fun v ↦ (b v).linearIndependent)
    have hsum : ∑ p ∈ (B.repr u).support,
        (B.repr u p) • PiTensorProduct.lift (finPlaceProdMultilinear F S) (B p) = 0 := by
      calc ∑ p ∈ (B.repr u).support,
            (B.repr u p) • PiTensorProduct.lift (finPlaceProdMultilinear F S) (B p)
        _ = ∑ p ∈ (B.repr u).support,
            PiTensorProduct.lift (finPlaceProdMultilinear F S) ((B.repr u p) • B p) :=
          Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm
        _ = PiTensorProduct.lift (finPlaceProdMultilinear F S)
            (∑ p ∈ (B.repr u).support, (B.repr u p) • B p) := (map_sum _ _ _).symm
        _ = PiTensorProduct.lift (finPlaceProdMultilinear F S) u := by
          congr 1
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr u
        _ = 0 := hu
    have h0 := (linearIndependent_iff'.mp hli) (B.repr u).support (B.repr u) hsum
    apply B.repr.injective; ext p
    by_cases hp : p ∈ (B.repr u).support
    · simpa using h0 p hp
    · simpa using Finsupp.notMem_support_iff.mp hp
  refine ⟨hinj_pi.comp FinPlaceBruhatTensor.toPiTensorEquiv.injective, fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_bruhatStage_compactOpenSeq g
  choose k hk using fun v : S ↦
    exists_subset_valuationBall_of_isCompact (g.hasCompactSupport.image (continuous_apply v))
  have hU : ((compactOpenSeq (FiniteSAdele F S) n).small : Set (FiniteSAdele F S)) ∈
      𝓝 (0 : FiniteSAdele F S) :=
    (compactOpenSeq (FiniteSAdele F S) n).small.isOpen.mem_nhds
      (compactOpenSeq (FiniteSAdele F S) n).small.toAddSubgroup.zero_mem
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨_, t, ht, hsub⟩ := hU
  choose m hm using fun v : S ↦ exists_valuationBall_subset_nhds_zero (ht v)
  let N : ℕ := max (Finset.univ.sup k) (Finset.univ.sup fun v : S ↦ (m v).toNat)
  let locPair : ∀ v : S, CompactOpenPair (v.1.adicCompletion F) := fun v ↦
    ⟨⟨TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) (N : ℤ),
      isCompact_valuationBall_localField (N : ℤ), isOpen_valuationBall_localField (N : ℤ)⟩,
     ⟨TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) (-(N : ℤ)),
      isCompact_valuationBall_localField (-(N : ℤ)), isOpen_valuationBall_localField (-(N : ℤ))⟩,
     valuationBallAddSubgroup_antitone (by omega)⟩
  let prodPair : CompactOpenPair (FiniteSAdele F S) :=
    ⟨⟨AddSubgroup.pi univ (fun v : S ↦ (locPair v).small.toAddSubgroup),
      isCompact_univ_pi fun v ↦ (locPair v).small.isCompact,
      isOpen_set_pi finite_univ fun v _ ↦ (locPair v).small.isOpen⟩,
     ⟨AddSubgroup.pi univ (fun v : S ↦ (locPair v).big.toAddSubgroup),
      isCompact_univ_pi fun v ↦ (locPair v).big.isCompact,
      isOpen_set_pi finite_univ fun v _ ↦ (locPair v).big.isOpen⟩,
     fun _ hx v _ ↦ (locPair v).le (hx v trivial)⟩
  have hg_mem : g ∈ bruhatStage (FiniteSAdele F S) prodPair := by
    refine ⟨fun x hx ↦ by_contra fun hgx ↦ hx fun v _ ↦ ?_, fun x u hu ↦ ?_⟩
    · have hle : k v ≤ N := (Finset.le_sup (f := k) (Finset.mem_univ v)).trans (le_max_left _ _)
      exact valuationBallAddSubgroup_antitone (by omega) (hk v ⟨x, subset_tsupport _ hgx, rfl⟩)
    · refine hn.2 x u (hsub fun v _ ↦ hm v ?_)
      have h1 : (m v).toNat ≤ N :=
        (Finset.le_sup (f := fun w : S ↦ (m w).toNat) (Finset.mem_univ v)).trans (le_max_right _ _)
      exact valuationBallAddSubgroup_antitone (by omega : m v ≤ (N : ℤ)) (hu v trivial)
  have hcoset_range : ∀ q : prodPair.Quotient,
      prodPair.cosetIndicator q ∈ LinearMap.range (finPlaceTensorToBruhatLM F S) := fun q ↦ by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    let locQ : ∀ v : S, (locPair v).Quotient := fun v ↦
      QuotientAddGroup.mk ⟨a.1 v, a.2 v trivial⟩
    refine ⟨FinPlaceBruhatTensor.tprod (fun v ↦ (locPair v).cosetIndicator (locQ v)), ?_⟩
    rw [finPlaceTensorToBruhatLM_tprod]; ext x
    rw [finPlaceProd_apply, CompactOpenPair.cosetIndicator_apply]
    by_cases hx : x ∈ prodPair.cosetSet (QuotientAddGroup.mk a)
    · rw [Set.indicator_of_mem hx]
      rw [prodPair.cosetSet_eq_vadd a] at hx; rcases hx with ⟨u, hu, rfl⟩
      refine Finset.prod_eq_one fun v _ ↦ ?_
      rw [CompactOpenPair.cosetIndicator_apply, Set.indicator_of_mem]
      rw [(locPair v).cosetSet_eq_vadd ⟨a.1 v, a.2 v trivial⟩]
      exact ⟨u v, hu v trivial, rfl⟩
    · rw [Set.indicator_of_notMem hx]
      rw [prodPair.cosetSet_eq_vadd a] at hx
      have hex : ∃ v : S, x v ∉ (locPair v).cosetSet (locQ v) := by
        by_contra hall; push Not at hall; apply hx
        refine ⟨x - a.1, fun v _ ↦ ?_, by simp⟩
        have hv := hall v
        rw [(locPair v).cosetSet_eq_vadd ⟨a.1 v, a.2 v trivial⟩] at hv
        rcases hv with ⟨uv, huv, hEq⟩
        have hsub_eq : x v - a.1 v = uv := by
          dsimp only at hEq; rw [vadd_eq_add] at hEq; rw [← hEq]; abel
        simpa [hsub_eq] using huv
      obtain ⟨v, hv⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [CompactOpenPair.cosetIndicator_apply]; exact Set.indicator_of_notMem hv _
  have : Finite prodPair.Quotient := prodPair.finite_quotient
  have : Fintype prodPair.Quotient := Fintype.ofFinite prodPair.Quotient
  have hg_eq : g = ∑ q : prodPair.Quotient,
      bruhatStageEquivFun prodPair ⟨g, hg_mem⟩ q • prodPair.cosetIndicator q := by
    have hsym := (bruhatStageEquivFun prodPair).symm_apply_apply ⟨g, hg_mem⟩
    ext x
    rw [congrArg (fun f : bruhatStage (FiniteSAdele F S) prodPair ↦ f.1 x) hsym.symm,
      LocalBruhatSpace.finset_sum_apply, bruhatStageEquivFun_symm_apply]
    by_cases hxb : x ∈ prodPair.big
    · simp only [hxb, ↓reduceDIte]
      rw [Finset.sum_eq_single (QuotientAddGroup.mk ⟨x, hxb⟩)]
      · simp only [LocalBruhatSpace.smul_apply, CompactOpenPair.cosetIndicator_apply]
        rw [Set.indicator_of_mem (s := prodPair.cosetSet (QuotientAddGroup.mk ⟨x, hxb⟩))
          ⟨hxb, rfl⟩, mul_one]
      · intro q _ hq
        simp only [LocalBruhatSpace.smul_apply, CompactOpenPair.cosetIndicator_apply]
        rw [Set.indicator_of_notMem (s := prodPair.cosetSet q) (fun hmem ↦ hq hmem.2.symm),
          mul_zero]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    · simp only [hxb, ↓reduceDIte]; symm
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp only [LocalBruhatSpace.smul_apply, CompactOpenPair.cosetIndicator_apply]
      rw [Set.indicator_of_notMem (s := prodPair.cosetSet q) (fun hmem ↦ hxb hmem.1), mul_zero]
  change g ∈ LinearMap.range (finPlaceTensorToBruhatLM F S)
  rw [hg_eq]
  exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hcoset_range q)

/-- **Canonical tensor identification at finite places:**
$\bigotimes_{v \in S} \mathcal{S}(F_v) \simeq_L \mathcal{S}(F_S)$ sending
$\bigotimes_{v \in S} f_v$ to $x \mapsto \prod_{v \in S} f_v(x_v)$. -/
noncomputable def finPlaceBruhatTensorCLE
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    FinPlaceBruhatTensor F S ≃L[ℂ] LocalBruhatSpace (FiniteSAdele F S) :=
  let e := LinearEquiv.ofBijective (finPlaceTensorToBruhatLM F S)
    (finPlaceTensorToBruhatLM_bijective F S)
  { e with
    continuous_toFun := FinPlaceBruhatTensor.continuous_linearMap e.toLinearMap
    continuous_invFun := LocalBruhatSpace.continuous_linearMap e.symm.toLinearMap }

@[simp]
theorem finPlaceBruhatTensorCLE_tprod
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) (x : FiniteSAdele F S) :
    finPlaceBruhatTensorCLE F S (FinPlaceBruhatTensor.tprod f) x = ∏ v : S, f v (x v) := by
  change finPlaceTensorToBruhatLM F S (FinPlaceBruhatTensor.tprod f) x = _
  rw [finPlaceTensorToBruhatLM_tprod, finPlaceProd_apply]

/-! #### Extension and retraction maps of finite-place Schwartz--Bruhat spaces -/

section ExtensionAndRetraction

attribute [local instance] Classical.propDecidable

private lemma isLocallyConstant_indicator_of_isClopen {X : Type*} [TopologicalSpace X]
    {U : Set X} (ho : IsOpen U) (hc : IsClosed U) :
    IsLocallyConstant (U.indicator (fun _ : X ↦ (1 : ℂ))) :=
  IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun x ↦ by
    by_cases hx : x ∈ U
    · convert ho using 1; ext y; by_cases hy : y ∈ U <;> simp [hx, hy]
    · convert hc.isOpen_compl using 1; ext y; by_cases hy : y ∈ U <;> simp [hx, hy]

/-- Local constancy and compact support for extension along `S ⊆ S'`. -/
theorem finBruhatExtendSS'_mem
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    let fn : FiniteSAdele F S' → ℂ := fun y ↦
      if ∀ v : S', v.1 ∉ S → y v ∈ v.1.adicCompletionIntegers F
      then g (fun v ↦ y ⟨v.1, hSS' v.2⟩) else 0
    IsLocallyConstant fn ∧ HasCompactSupport fn := by
  let proj : FiniteSAdele F S' → FiniteSAdele F S := fun y v ↦ y ⟨v.1, hSS' v.2⟩
  let intSet : Set (FiniteSAdele F S') :=
    {y | ∀ v : S', v.1 ∉ S → y v ∈ v.1.adicCompletionIntegers F}
  have hint_eq : intSet = ⋂ (v : S') (_ : v.1 ∉ S),
      (fun y : FiniteSAdele F S' ↦ y v) ⁻¹'
        (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) := by
    ext y; simp [intSet]
  have hint_open : IsOpen intSet := hint_eq ▸ isOpen_iInter_of_finite fun v ↦
    isOpen_iInter_of_finite fun _ ↦
      (Valued.isOpen_valuationSubring (v.1.adicCompletion F)).preimage (continuous_apply v)
  have hint_closed : IsClosed intSet := hint_eq ▸ isClosed_iInter fun v ↦
    isClosed_iInter fun _ ↦
      (isCompact_adicCompletionIntegers F v.1).isClosed.preimage (continuous_apply v)
  have hfn_eq : (fun y : FiniteSAdele F S' ↦
      if ∀ v : S', v.1 ∉ S → y v ∈ v.1.adicCompletionIntegers F
      then g (fun v ↦ y ⟨v.1, hSS' v.2⟩) else 0) =
      fun y ↦ intSet.indicator (fun _ ↦ (1 : ℂ)) y * g (proj y) := by
    ext y
    by_cases hy : ∀ v : S', v.1 ∉ S → y v ∈ v.1.adicCompletionIntegers F
    · have hy' : y ∈ intSet := hy
      rw [Set.indicator_of_mem hy', one_mul]
      split_ifs; rfl
    · have hy' : y ∉ intSet := hy
      rw [Set.indicator_of_notMem hy', zero_mul]
      split_ifs; rfl
  rw [hfn_eq]
  refine ⟨(isLocallyConstant_indicator_of_isClopen hint_open hint_closed).mul
    (g.isLocallyConstant.comp_continuous (continuous_pi fun v : S ↦
      continuous_apply (⟨v.1, hSS' v.2⟩ : S'))),
    ?_⟩
  let K : Set (FiniteSAdele F S') := Set.pi univ fun v : S' ↦
    if hv : v.1 ∈ S then (fun x : FiniteSAdele F S ↦ x ⟨v.1, hv⟩) ''
      tsupport (g : FiniteSAdele F S → ℂ)
    else (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))
  have hK_comp : IsCompact K := isCompact_univ_pi fun v ↦ by
    by_cases hv : v.1 ∈ S
    · simp only [hv, ↓reduceDIte]
      exact g.hasCompactSupport.image (continuous_apply (⟨v.1, hv⟩ : S))
    · simp only [hv, ↓reduceDIte]; exact isCompact_adicCompletionIntegers F v.1
  refine HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy v _ ↦ ?_
  have hy_int : y ∈ intSet := by_contra fun hnot ↦ hy (by simp [Set.indicator_of_notMem hnot])
  have hgy_ne : g (proj y) ≠ 0 := fun h0 ↦ hy (by simp [h0])
  by_cases hv : v.1 ∈ S
  · simp only [hv, ↓reduceDIte]; exact ⟨proj y, subset_tsupport _ hgy_ne, rfl⟩
  · simp only [hv, ↓reduceDIte]; exact hy_int v hv

/-- Transition map $\mathcal{S}(F_S) \to_L \mathcal{S}(F_{S'})$ for $S \subseteq S'$, multiplying
by $\mathbf{1}_{\mathcal{O}_v}$ at places $v \in S' \setminus S$. -/
noncomputable def finBruhatExtendSS'
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    LocalBruhatSpace (FiniteSAdele F S) →L[ℂ] LocalBruhatSpace (FiniteSAdele F S') :=
  LocalBruhatSpace.toContinuousLinearMap
    { toFun := fun g ↦
        LocalBruhatSpace.mkOf
          (fun y ↦
            if ∀ v : S', v.1 ∉ S → y v ∈ v.1.adicCompletionIntegers F
            then g (fun v ↦ y ⟨v.1, hSS' v.2⟩) else 0)
          (finBruhatExtendSS'_mem F hSS' g).1 (finBruhatExtendSS'_mem F hSS' g).2
      map_add' := fun g₁ g₂ ↦ by
        ext y
        simp only [LocalBruhatSpace.mkOf_apply, LocalBruhatSpace.add_apply]
        split_ifs
        · rfl
        · simp
      map_smul' := fun c g ↦ by
        ext y
        simp only [LocalBruhatSpace.mkOf_apply, RingHom.id_apply, LocalBruhatSpace.smul_apply]
        split_ifs
        · rfl
        · simp }

@[simp]
theorem finBruhatExtendSS'_apply
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (g : LocalBruhatSpace (FiniteSAdele F S)) (y : FiniteSAdele F S') :
    finBruhatExtendSS' F hSS' g y =
      if ∀ v : S', v.1 ∉ S → y v ∈ v.1.adicCompletionIntegers F
      then g (fun v ↦ y ⟨v.1, hSS' v.2⟩) else 0 := rfl

/-- Compatibility of `Function.update` with `S ⊆ S'` extension by `localIntIndicator`. -/
theorem update_extendSS'_eq
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    [DecidableEq S]
    (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) (v : S)
    (h : LocalBruhatSpace (v.1.adicCompletion F)) :
    (fun u : S' ↦ if hu : u.1 ∈ S then Function.update f v h ⟨u.1, hu⟩
      else localIntIndicator F u.1) =
    Function.update (fun u : S' ↦ if hu : u.1 ∈ S then f ⟨u.1, hu⟩
      else localIntIndicator F u.1) ⟨v.1, hSS' v.2⟩ h := by
  ext u x
  by_cases huw : u = ⟨v.1, hSS' v.2⟩
  · subst huw; simp [v.2]
  · have hne : u.1 ≠ v.1 := fun h1 ↦ huw (Subtype.ext h1)
    rw [Function.update_of_ne huw]
    by_cases huS : u.1 ∈ S
    · simp only [huS, ↓reduceDIte]
      have hne' : (⟨u.1, huS⟩ : S) ≠ v := fun h1 ↦ hne (congrArg Subtype.val h1)
      rw [Function.update_of_ne hne']
    · simp [huS]

/-- Transition map $\bigotimes_{v \in S} \mathcal{S}(F_v) \to_L \bigotimes_{v \in S'}
\mathcal{S}(F_v)$ for $S \subseteq S'$, inserting $\mathbf{1}_{\mathcal{O}_v}$ at each
$v \in S' \setminus S$. -/
noncomputable def finPlaceTensorExtendSS'
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    FinPlaceBruhatTensor F S →L[ℂ] FinPlaceBruhatTensor F S' := by
  let m : MultilinearMap (RingHom.id ℂ) (fun v : S ↦ LocalBruhatSpace (v.1.adicCompletion F))
      (FinPlaceBruhatTensor F S') :=
    { toFun := fun f ↦ FinPlaceBruhatTensor.tprod (fun v : S' ↦
        if h : v.1 ∈ S then f ⟨v.1, h⟩ else localIntIndicator F v.1)
      map_update_add' := fun f v g₁ g₂ ↦ by
        apply FinPlaceBruhatTensor.ext
        change PiTensorProduct.tprod ℂ
          (fun u : S' ↦ if hu : u.1 ∈ S then Function.update f v (g₁ + g₂) ⟨u.1, hu⟩
            else localIntIndicator F u.1) =
          PiTensorProduct.tprod ℂ
            (fun u : S' ↦ if hu : u.1 ∈ S then Function.update f v g₁ ⟨u.1, hu⟩
              else localIntIndicator F u.1) +
          PiTensorProduct.tprod ℂ
            (fun u : S' ↦ if hu : u.1 ∈ S then Function.update f v g₂ ⟨u.1, hu⟩
              else localIntIndicator F u.1)
        rw [update_extendSS'_eq F hSS' f v (g₁ + g₂), update_extendSS'_eq F hSS' f v g₁,
          update_extendSS'_eq F hSS' f v g₂, MultilinearMap.map_update_add]
      map_update_smul' := fun f v c g ↦ by
        apply FinPlaceBruhatTensor.ext
        change PiTensorProduct.tprod ℂ
          (fun u : S' ↦ if hu : u.1 ∈ S then Function.update f v (c • g) ⟨u.1, hu⟩
            else localIntIndicator F u.1) =
          c • PiTensorProduct.tprod ℂ
            (fun u : S' ↦ if hu : u.1 ∈ S then Function.update f v g ⟨u.1, hu⟩
              else localIntIndicator F u.1)
        rw [update_extendSS'_eq F hSS' f v (c • g), update_extendSS'_eq F hSS' f v g,
          MultilinearMap.map_update_smul, RingHom.id_apply] }
  let L : FinPlaceBruhatTensor F S →ₗ[ℂ] FinPlaceBruhatTensor F S' :=
    (PiTensorProduct.lift m).comp FinPlaceBruhatTensor.toPiTensorEquiv.toLinearMap
  exact ⟨L, FinPlaceBruhatTensor.continuous_linearMap L⟩

@[simp]
theorem finPlaceTensorExtendSS'_tprod
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (f : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) :
    finPlaceTensorExtendSS' F hSS' (FinPlaceBruhatTensor.tprod f) =
      FinPlaceBruhatTensor.tprod (fun v : S' ↦
        if h : v.1 ∈ S then f ⟨v.1, h⟩ else localIntIndicator F v.1) := by
  simp [finPlaceTensorExtendSS']

/-- Compatibility of `finPlaceBruhatTensorCLE` with the transition maps `finPlaceTensorExtendSS'`
and `finBruhatExtendSS'`. -/
theorem finPlaceBruhatTensorCLE_finPlaceTensorExtendSS'
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (u : FinPlaceBruhatTensor F S) :
    finPlaceBruhatTensorCLE F S' (finPlaceTensorExtendSS' F hSS' u) =
      finBruhatExtendSS' F hSS' (finPlaceBruhatTensorCLE F S u) := by
  refine FinPlaceBruhatTensor.induction_on
    (motive := fun u ↦ finPlaceBruhatTensorCLE F S' (finPlaceTensorExtendSS' F hSS' u) =
      finBruhatExtendSS' F hSS' (finPlaceBruhatTensorCLE F S u))
    u (fun c f ↦ ?_) (fun _ _ hx hy ↦ by simp [hx, hy])
  simp only [map_smul]; congr 1
  rw [finPlaceTensorExtendSS'_tprod]; ext y
  rw [finPlaceBruhatTensorCLE_tprod, finBruhatExtendSS'_apply, finPlaceBruhatTensorCLE_tprod]
  split_ifs with hy
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : S' ↦ v.1 ∈ S)]
    have hnot : ∏ v ∈ Finset.univ.filter (fun v : S' ↦ ¬ v.1 ∈ S),
        (if h : v.1 ∈ S then f ⟨v.1, h⟩ else localIntIndicator F v.1) (y v) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by
        have hv' : v.1 ∉ S := (Finset.mem_filter.mp hv).2
        simp only [hv', ↓reduceDIte, localIntIndicator_apply, Set.indicator_of_mem (hy v hv')]
    rw [hnot, mul_one]
    exact Finset.prod_bij (fun (v : S') hv ↦ (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : S))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → _) h))
      (fun v _ ↦ ⟨⟨v.1, hSS' v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
      (fun _ hv ↦ by simp only [(Finset.mem_filter.mp hv).2, ↓reduceDIte])
  · push Not at hy; obtain ⟨v, hvS, hv_not⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ v)
      (by simp only [hvS, ↓reduceDIte, localIntIndicator_apply, Set.indicator_of_notMem hv_not])

/-- Zero-extension of an element of `FiniteSAdele F S` to `FiniteSAdele F S'`. -/
noncomputable def zeroExtendSS'
    (S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (x : FiniteSAdele F S) : FiniteSAdele F S' :=
  fun v ↦ if h : v.1 ∈ S then x ⟨v.1, h⟩ else 0

/-- `zeroExtendSS' F S S'` is a closed topological embedding for `S ⊆ S'`. -/
theorem isClosedEmbedding_zeroExtendSS'
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    Topology.IsClosedEmbedding (zeroExtendSS' F S S') := by
  let proj : FiniteSAdele F S' → FiniteSAdele F S := fun y v ↦ y ⟨v.1, hSS' v.2⟩
  have hcont : Continuous (zeroExtendSS' F S S') := continuous_pi fun v ↦ by
    change Continuous (fun x : FiniteSAdele F S ↦
      if h : v.1 ∈ S then x ⟨v.1, h⟩ else (0 : v.1.adicCompletion F))
    by_cases hv : v.1 ∈ S
    · simp only [hv, ↓reduceDIte]
      exact continuous_apply (⟨v.1, hv⟩ : S)
    · simp only [hv, ↓reduceDIte]; exact continuous_const
  have hleft : LeftInverse proj (zeroExtendSS' F S S') := fun _ ↦ funext fun v ↦ by
    simp [proj, zeroExtendSS', v.2]
  refine ⟨hleft.isEmbedding
    (continuous_pi fun v : S ↦ continuous_apply (⟨v.1, hSS' v.2⟩ : S')) hcont, ?_⟩
  have hrange : Set.range (zeroExtendSS' F S S') =
      ⋂ (v : S') (_ : v.1 ∉ S), (fun y : FiniteSAdele F S' ↦ y v) ⁻¹' {0} := by
    ext y; simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff]; constructor
    · rintro ⟨_, rfl⟩ v hv; simp [zeroExtendSS', hv]
    · intro hy; refine ⟨proj y, funext fun v ↦ ?_⟩
      by_cases hv : v.1 ∈ S
      · simp [zeroExtendSS', proj, hv]
      · simp [zeroExtendSS', hv, hy v hv]
  rw [hrange]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_apply v)

/-- Retraction $\mathcal{S}(F_{S'}) \to_L \mathcal{S}(F_S)$ for $S \subseteq S'$, evaluating
coordinates in $S' \setminus S$ at $0$. -/
noncomputable def finBruhatRetractS'S
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    LocalBruhatSpace (FiniteSAdele F S') →L[ℂ] LocalBruhatSpace (FiniteSAdele F S) :=
  LocalBruhatSpace.toContinuousLinearMap
    { toFun := fun g ↦
        LocalBruhatSpace.mkOf (fun x ↦ g (zeroExtendSS' F S S' x))
          (g.isLocallyConstant.comp_continuous (isClosedEmbedding_zeroExtendSS' F hSS').continuous)
          (g.hasCompactSupport.comp_isClosedEmbedding (isClosedEmbedding_zeroExtendSS' F hSS'))
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

@[simp]
theorem finBruhatRetractS'S_apply
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (g : LocalBruhatSpace (FiniteSAdele F S')) (x : FiniteSAdele F S) :
    finBruhatRetractS'S F hSS' g x = g (zeroExtendSS' F S S' x) := rfl

@[simp]
theorem finBruhatRetractS'S_finBruhatExtendSS'
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    finBruhatRetractS'S F hSS' (finBruhatExtendSS' F hSS' g) = g := by
  ext x; rw [finBruhatRetractS'S_apply, finBruhatExtendSS'_apply]
  have hint : ∀ v : S', v.1 ∉ S → zeroExtendSS' F S S' x v ∈ v.1.adicCompletionIntegers F :=
    fun v hv ↦ by simp [zeroExtendSS', hv]
  split_ifs
  congr 1; ext v; simp [zeroExtendSS', v.2]

/-- Local constancy and compact support for extension from `FiniteSAdele F S` to the finite adele
ring. -/
theorem finBruhatExtendS_mem
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    let fn : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F → ℂ := fun x ↦
      if ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F then g (fun v ↦ x v.1) else 0
    IsLocallyConstant fn ∧ HasCompactSupport fn := by
  let sInt : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) :=
    (IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (S : Set _) : Set _)
  let proj : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F → FiniteSAdele F S := fun x v ↦ x v.1
  have hfn_eq : (fun x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F ↦
      if ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F then g (fun v ↦ x v.1) else 0) =
      fun x ↦ sInt.indicator (fun _ ↦ (1 : ℂ)) x * g (proj x) := by
    ext x
    by_cases hx : ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F
    · have hxs : x ∈ sInt := IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles.mpr hx
      rw [Set.indicator_of_mem hxs, one_mul]
      split_ifs; rfl
    · have hxs : x ∉ sInt := fun hs ↦
        hx (IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles.mp hs)
      rw [Set.indicator_of_notMem hxs, zero_mul]
      split_ifs; rfl
  rw [hfn_eq]
  refine ⟨(isLocallyConstant_indicator_of_isClopen
      (IsDedekindDomain.FiniteAdeleRing.isOpen_sIntegralAdeles (𝓞 F) F _)
      (IsDedekindDomain.FiniteAdeleRing.isClosed_sIntegralAdeles (𝓞 F) F _)).mul
    (g.isLocallyConstant.comp_continuous (continuous_pi fun v : S ↦
      RestrictedProduct.continuous_eval v.1)), ?_⟩
  choose k hk using fun v : S ↦
    exists_subset_valuationBall_of_isCompact (g.hasCompactSupport.image (continuous_apply v))
  let N : ℕ := Finset.univ.sup k
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_finiteAdeleBoxAddSubgroup F S (-(N : ℤ))) fun x hx ↦ ?_
  have hxs : x ∈ sInt := by_contra fun hnot ↦ hx (by simp [Set.indicator_of_notMem hnot])
  have hgx_ne : g (proj x) ≠ 0 := fun h0 ↦ hx (by simp [h0])
  refine ⟨fun v hv ↦ ?_, IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles.mp hxs⟩
  have hle : k ⟨v, hv⟩ ≤ N := Finset.le_sup (f := k) (Finset.mem_univ (⟨v, hv⟩ : S))
  exact valuationBallAddSubgroup_antitone (by omega)
    (hk ⟨v, hv⟩ ⟨proj x, subset_tsupport _ hgx_ne, rfl⟩)

/-- Extension map $\mathcal{S}(F_S) \to_L \mathcal{S}(\mathbb{A}_F^f)$, multiplying by
$\mathbf{1}_{\mathcal{O}_v}$ at all finite places $v \notin S$. -/
noncomputable def finBruhatExtendS
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    LocalBruhatSpace (FiniteSAdele F S) →L[ℂ]
      LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) :=
  LocalBruhatSpace.toContinuousLinearMap
    { toFun := fun g ↦
        LocalBruhatSpace.mkOf
          (fun x ↦ if ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F then g (fun v ↦ x v.1) else 0)
          (finBruhatExtendS_mem F S g).1 (finBruhatExtendS_mem F S g).2
      map_add' := fun g₁ g₂ ↦ by
        ext x
        simp only [LocalBruhatSpace.mkOf_apply, LocalBruhatSpace.add_apply]
        split_ifs
        · rfl
        · simp
      map_smul' := fun c g ↦ by
        ext x
        simp only [LocalBruhatSpace.mkOf_apply, RingHom.id_apply, LocalBruhatSpace.smul_apply]
        split_ifs
        · rfl
        · simp }

@[simp]
theorem finBruhatExtendS_apply
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (g : LocalBruhatSpace (FiniteSAdele F S))
    (x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) :
    finBruhatExtendS F S g x =
      if ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F then g (fun v ↦ x v.1) else 0 := rfl

/-- Zero-extension of an element of `FiniteSAdele F S` to the finite adele ring. -/
noncomputable def zeroExtendS
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (x : FiniteSAdele F S) : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F := by
  refine ⟨fun v ↦ if h : v ∈ S then x ⟨v, h⟩ else 0, ?_⟩
  rw [Filter.eventually_cofinite]
  refine S.finite_toSet.subset fun v hv ↦ by_contra fun hvS ↦ hv ?_
  have hvS' : v ∉ S := hvS
  change (if h : v ∈ S then x ⟨v, h⟩ else 0) ∈ v.adicCompletionIntegers F
  simp only [hvS', ↓reduceDIte]
  exact zero_mem _

/-- `zeroExtendS F S` is a closed topological embedding into the finite adele ring. -/
theorem isClosedEmbedding_zeroExtendS
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    Topology.IsClosedEmbedding (zeroExtendS F S) := by
  let sInt := IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (S : Set _)
  have hemb_sInt :=
    IsDedekindDomain.FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles (R := 𝓞 F) (K := F)
      S.finite_toSet
  let toSInt : FiniteSAdele F S → sInt := fun x ↦
    ⟨zeroExtendS F S x, IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles.mpr fun v hv ↦ by
      have hv' : v ∉ S := hv
      change (if h : v ∈ S then x ⟨v, h⟩ else 0) ∈ v.adicCompletionIntegers F
      simp only [hv', ↓reduceDIte]; exact zero_mem _⟩
  have hcont_toSInt : Continuous toSInt := by
    rw [hemb_sInt.continuous_iff]
    refine continuous_pi fun v ↦ ?_
    change Continuous (fun x : FiniteSAdele F S ↦
      if h : v ∈ S then x ⟨v, h⟩ else (0 : v.adicCompletion F))
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceDIte]
      exact continuous_apply (⟨v, hv⟩ : S)
    · simp only [hv, ↓reduceDIte]; exact continuous_const
  let proj : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F → FiniteSAdele F S := fun y v ↦ y v.1
  have hleft : LeftInverse proj (zeroExtendS F S) := fun x ↦ funext fun v ↦ by
    change (if h : v.1 ∈ S then x ⟨v.1, h⟩ else (0 : v.1.adicCompletion F)) = x v; simp [v.2]
  refine ⟨hleft.isEmbedding (continuous_pi fun v : S ↦ RestrictedProduct.continuous_eval v.1)
    (continuous_subtype_val.comp hcont_toSInt), ?_⟩
  have hrange : Set.range (zeroExtendS F S) =
      ⋂ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (_ : v ∉ S),
        (fun y : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F ↦ y v) ⁻¹' {0} := by
    ext y; simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff]; constructor
    · rintro ⟨x, rfl⟩ v hv
      change (if h : v ∈ S then x ⟨v, h⟩ else (0 : v.adicCompletion F)) = 0
      simp only [hv, ↓reduceDIte]
    · intro hy; refine ⟨proj y, Subtype.ext (funext fun v ↦ ?_)⟩
      change (if h : v ∈ S then y v else (0 : v.adicCompletion F)) = y v
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceDIte]
      · simp only [hv, ↓reduceDIte]; exact (hy v hv).symm
  rw [hrange]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (RestrictedProduct.continuous_eval v)

/-- Retraction $\mathcal{S}(\mathbb{A}_F^f) \to_L \mathcal{S}(F_S)$, evaluating coordinates outside
$S$ at $0$. -/
noncomputable def finBruhatRetractS
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) →L[ℂ]
      LocalBruhatSpace (FiniteSAdele F S) :=
  LocalBruhatSpace.toContinuousLinearMap
    { toFun := fun g ↦
        LocalBruhatSpace.mkOf (fun x ↦ g (zeroExtendS F S x))
          (g.isLocallyConstant.comp_continuous (isClosedEmbedding_zeroExtendS F S).continuous)
          (g.hasCompactSupport.comp_isClosedEmbedding (isClosedEmbedding_zeroExtendS F S))
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

@[simp]
theorem finBruhatRetractS_apply
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
    (x : FiniteSAdele F S) :
    finBruhatRetractS F S g x = g (zeroExtendS F S x) := rfl

@[simp]
theorem finBruhatRetractS_finBruhatExtendS
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    finBruhatRetractS F S (finBruhatExtendS F S g) = g := by
  ext x; rw [finBruhatRetractS_apply, finBruhatExtendS_apply]
  have hint : ∀ v ∉ S, zeroExtendS F S x v ∈ v.adicCompletionIntegers F := fun v hv ↦ by
    change (if h : v ∈ S then x ⟨v, h⟩ else (0 : v.adicCompletion F)) ∈ v.adicCompletionIntegers F
    simp only [hv, ↓reduceDIte]; exact zero_mem _
  split_ifs
  congr 1; funext v
  change (if h : v.1 ∈ S then x ⟨v.1, h⟩ else (0 : v.1.adicCompletion F)) = x v; simp [v.2]

/-- Compatibility of global finite-adele extension with finite-place transition maps:
`finBruhatExtendS F S' ∘ finBruhatExtendSS' F hSS' = finBruhatExtendS F S`. -/
theorem finBruhatExtendS_comp_finBruhatExtendSS'
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    finBruhatExtendS F S' (finBruhatExtendSS' F hSS' g) = finBruhatExtendS F S g := by
  ext x; rw [finBruhatExtendS_apply, finBruhatExtendS_apply]
  by_cases hS' : ∀ v ∉ S', x v ∈ v.adicCompletionIntegers F
  · by_cases hdiff : ∀ v : S', v.1 ∉ S → x v.1 ∈ v.1.adicCompletionIntegers F
    · have hall : ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F := fun v hvS ↦
        if hvS' : v ∈ S' then hdiff ⟨v, hvS'⟩ hvS else hS' v hvS'
      split_ifs
      rw [finBruhatExtendSS'_apply]
      split_ifs
      rfl
    · have hnot : ¬ ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F :=
        fun hall ↦ hdiff fun v hv ↦ hall v.1 hv
      split_ifs
      rw [finBruhatExtendSS'_apply]
      split_ifs
      rfl
  · have hnot : ¬ ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F :=
      fun hall ↦ hS' fun v hvS' ↦ hall v fun hvS ↦ hvS' (hSS' hvS)
    split_ifs
    rfl

end ExtensionAndRetraction

end FinPlaceTensorAndMaps

end NumberField.AdelicSchwartz
