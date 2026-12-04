module

public import PaperLib.Algebra.NonAssociative.Bicommutative.Basic
public import PaperLib.LinearAlgebra.Grassmannian.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Skjelbred–Sund Classification Method for Nilpotent Bicommutative Algebras

Formalizes the complete Skjelbred–Sund central extension classification machinery for
finite-dimensional bicommutative algebras over a field `K`:

1. **Extension decomposition**: every bicommutative `K`-algebra `A` with
   `Ann(A) ≠ ⊥` is isomorphic to a central extension `CentralExt θ` of `A' = QuotAnn K A`
   by `V = annihilator K A` with `cocycleAnnihilator θ ⊓ annihilator K A' = ⊥`
   (`exists_centralExt_equiv_quotAnn`), and `A'` is uniquely determined up to isomorphism
   (`quotAnnEquivOfCentralExtEquiv`).
2. **Coordinate decomposition of cocycles and annihilator-component criterion**:
   fixing a basis `b : Module.Basis ι K V` (or `V = Fin s → K`), a cocycle
   `θ : cocycleSubmodule K A V` splits into scalar cocycles `coordCocycle b θ i ∈ Z²(A, K)`,
   with `θ ∈ B²(A, V) ↔ ∀ i, coordCocycle b θ i ∈ B²(A, K)` and
   `cocycleAnnihilator θ = ⨅ i, cocycleAnnihilator (coordCocycle b θ i)`. When
   `cocycleAnnihilator θ ⊓ annihilator K A = ⊥`, the central extension `CentralExt θ` has an
   annihilator component if and only if the cohomology classes `[coordCocycle b θ i]` are
   linearly dependent in `H²(A, K)`
   (`hasAnnihilatorComponent_centralExt_iff_not_linearIndependent`).
3. **The Grassmannian locus $T_s(A)$ and `Aut(A)`-orbits**:
   the `Aut(A)`-action on `Grassmannian K s (SecondCohomology K A K)`, well-definedness of
   `subspaceAnnihilator` ($\bigcap_{i} \mathrm{Ann}(\theta_i) \cap \mathrm{Ann}(A) = 0$) on
   subspaces of $H^2(A, K)$, the admissible locus `admissibleGrassmannian K A s` ($T_s(A)$) and
   its `Aut(A)`-invariance, and the orbit relation `SameAutOrbit`.
4. **Isomorphism theorem for non-split central extensions**:
   two non-split central extensions `CentralExt θ` and `CentralExt ϑ` over `A` by `Fin s → K`
   with `cocycleAnnihilator θ ⊓ annihilator K A = ⊥` and
   `cocycleAnnihilator ϑ ⊓ annihilator K A = ⊥` are isomorphic as non-unital `K`-algebras if and
   only if their cohomology subspaces in `T_s(A)` lie in the same `Aut(A)`-orbit
   (`nonempty_equiv_centralExt_iff_sameAutOrbit`).
5. **One-generatedness of non-split central extensions**:
   if `CentralExt θ` is one-generated then `A` is one-generated (`isOneGenerated_of_centralExt`),
   and conversely if `A` is one-generated and `CentralExt θ` has no annihilator component, then
   `CentralExt θ` is one-generated (`isOneGenerated_centralExt_of_not_hasAnnihilatorComponent`),
   yielding the master inductive reduction
   `exists_nonSplit_centralExt_of_isOneGenerated_isNilpotent`.

## Main declarations

- `NonAssocAlgebra.BicommutativeAlgebra.exists_centralExt_equiv_quotAnn`,
  `NonAssocAlgebra.BicommutativeAlgebra.quotAnnEquivOfCentralExtEquiv`.
- `NonAssocAlgebra.BicommutativeAlgebra.coordCocycle`,
  `NonAssocAlgebra.BicommutativeAlgebra.piCocycle`,
  `NonAssocAlgebra.BicommutativeAlgebra.mem_coboundarySubmodule_iff_forall_coordCocycle`,
  `NonAssocAlgebra.BicommutativeAlgebra.cocycleAnnihilator_eq_iInf_coordCocycle`,
  `BicommutativeAlgebra.hasAnnihilatorComponent_centralExt_iff_not_linearIndependent`.
- `NonAssocAlgebra.BicommutativeAlgebra.cohomologyAnnihilator`,
  `NonAssocAlgebra.BicommutativeAlgebra.subspaceAnnihilator`,
  `NonAssocAlgebra.BicommutativeAlgebra.admissibleGrassmannian`,
  `NonAssocAlgebra.BicommutativeAlgebra.autActGrassmannian`,
  `NonAssocAlgebra.BicommutativeAlgebra.SameAutOrbit`,
  `NonAssocAlgebra.BicommutativeAlgebra.nonempty_equiv_centralExt_iff_sameAutOrbit`.
- `NonAssocAlgebra.BicommutativeAlgebra.isOneGenerated_of_centralExt`,
  `NonAssocAlgebra.BicommutativeAlgebra.isOneGenerated_centralExt_of_not_hasAnnihilatorComponent`,
  `NonAssocAlgebra.BicommutativeAlgebra.exists_nonSplit_centralExt_of_isOneGenerated_isNilpotent`.
-/

@[expose] public section

open PaperLib (BicommutativeRing BicommutativeAlgebra)

namespace NonAssocAlgebra.BicommutativeAlgebra

/-! ### 1. Lemma 1: Decomposition via the annihilator quotient -/

section Lemma1
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [BicommutativeRing A]
  [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

/-- Every bicommutative `K`-algebra `A` is isomorphic to a central extension of
`QuotAnn K A` by `annihilator K A` via a cocycle `θ` satisfying
`cocycleAnnihilator θ ⊓ annihilator K (QuotAnn K A) = ⊥`. -/
theorem exists_centralExt_equiv_quotAnn :
    ∃ (θ : cocycleSubmodule K (NonAssocAlgebra.QuotAnn K A) (NonAssocAlgebra.annihilator K A)),
      cocycleAnnihilator θ.1 ⊓
          NonAssocAlgebra.annihilator K (NonAssocAlgebra.QuotAnn K A) = ⊥ ∧
        Nonempty (A ≃ₙₐ[K] CentralExt θ.1) := by
  -- Choose a `K`-linear section `σ : QuotAnn K A →ₗ[K] A` of `QuotAnn.mkLinear`.
  have hsurj : Function.Surjective (NonAssocAlgebra.QuotAnn.mkLinear K A) :=
    NonAssocAlgebra.QuotAnn.mkLinear_surjective
  obtain ⟨σ, hσ⟩ := (NonAssocAlgebra.QuotAnn.mkLinear K A)
    |>.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hmkσ : ∀ q : NonAssocAlgebra.QuotAnn K A, NonAssocAlgebra.QuotAnn.of (σ q) = q :=
    fun q ↦ LinearMap.congr_fun hσ q
  -- For any `a : A`, `a - σ (of a) ∈ annihilator K A`.
  have hdiff_mem : ∀ a : A, a - σ (NonAssocAlgebra.QuotAnn.of a) ∈
      NonAssocAlgebra.annihilator K A := fun a ↦ by
    rw [← NonAssocAlgebra.QuotAnn.of_eq_zero_iff, NonAssocAlgebra.QuotAnn.of_sub, hmkσ, sub_self]
  -- Define the bilinear map `θ(p, q) = σ p * σ q - σ (p * q) ∈ annihilator K A`.
  have hθ_mem : ∀ p q : NonAssocAlgebra.QuotAnn K A,
      σ p * σ q - σ (p * q) ∈ NonAssocAlgebra.annihilator K A := fun p q ↦ by
    rw [← NonAssocAlgebra.QuotAnn.of_eq_zero_iff, NonAssocAlgebra.QuotAnn.of_sub,
      NonAssocAlgebra.QuotAnn.of_mul, hmkσ, hmkσ, hmkσ, sub_self]
  let θBilin : NonAssocAlgebra.QuotAnn K A →ₗ[K] NonAssocAlgebra.QuotAnn K A →ₗ[K]
      NonAssocAlgebra.annihilator K A :=
    LinearMap.mk₂ K (fun p q ↦ ⟨σ p * σ q - σ (p * q), hθ_mem p q⟩)
      (fun p₁ p₂ q ↦ Subtype.ext <| by
        simp only [map_add, add_mul, Submodule.coe_add]; abel)
      (fun c p q ↦ Subtype.ext <| by
        simp only [map_smul, smul_mul_assoc, SetLike.val_smul, smul_sub])
      (fun p q₁ q₂ ↦ Subtype.ext <| by
        simp only [map_add, mul_add, Submodule.coe_add]; abel)
      (fun c p q ↦ Subtype.ext <| by
        simp only [map_smul, mul_smul_comm, SetLike.val_smul, smul_sub])
  -- Verify `θBilin` is a bicommutative 2-cocycle.
  have hθ_coc :
      IsCocycle K (NonAssocAlgebra.QuotAnn K A) (NonAssocAlgebra.annihilator K A) θBilin := by
    refine ⟨fun p q r ↦ Subtype.ext ?_, fun p q r ↦ Subtype.ext ?_⟩
    · change σ (p * q) * σ r - σ ((p * q) * r) = σ (p * r) * σ q - σ ((p * r) * q)
      have hpq : σ p * σ q - σ (p * q) ∈ NonAssocAlgebra.annihilator K A := hθ_mem p q
      have hpr : σ p * σ r - σ (p * r) ∈ NonAssocAlgebra.annihilator K A := hθ_mem p r
      have h1 : σ (p * q) * σ r = (σ p * σ q) * σ r := by
        have := (NonAssocAlgebra.mem_annihilator_iff.mp hpq (σ r)).1
        rw [sub_mul, sub_eq_zero] at this; exact this.symm
      have h2 : σ (p * r) * σ q = (σ p * σ r) * σ q := by
        have := (NonAssocAlgebra.mem_annihilator_iff.mp hpr (σ q)).1
        rw [sub_mul, sub_eq_zero] at this; exact this.symm
      rw [h1, h2, BicommutativeRing.mul_right_comm, BicommutativeRing.mul_right_comm p q r]
    · change σ p * σ (q * r) - σ (p * (q * r)) = σ q * σ (p * r) - σ (q * (p * r))
      have hqr : σ q * σ r - σ (q * r) ∈ NonAssocAlgebra.annihilator K A := hθ_mem q r
      have hpr : σ p * σ r - σ (p * r) ∈ NonAssocAlgebra.annihilator K A := hθ_mem p r
      have h1 : σ p * σ (q * r) = σ p * (σ q * σ r) := by
        have := (NonAssocAlgebra.mem_annihilator_iff.mp hqr (σ p)).2
        rw [mul_sub, sub_eq_zero] at this; exact this.symm
      have h2 : σ q * σ (p * r) = σ q * (σ p * σ r) := by
        have := (NonAssocAlgebra.mem_annihilator_iff.mp hpr (σ q)).2
        rw [mul_sub, sub_eq_zero] at this; exact this.symm
      rw [h1, h2, BicommutativeRing.mul_left_comm, BicommutativeRing.mul_left_comm p q r]
  let θ : cocycleSubmodule K (NonAssocAlgebra.QuotAnn K A) (NonAssocAlgebra.annihilator K A) :=
    ⟨θBilin, hθ_coc⟩
  -- Build the algebra isomorphism `A ≃ₙₐ[K] CentralExt θ.1`.
  let e : A ≃ₙₐ[K] CentralExt θ.1 :=
    { toFun := fun a ↦
        ⟨NonAssocAlgebra.QuotAnn.of a, ⟨a - σ (NonAssocAlgebra.QuotAnn.of a), hdiff_mem a⟩⟩
      invFun := fun x ↦ σ x.fst + x.snd.1
      left_inv := fun a ↦ by simp
      right_inv := fun x ↦ by
        apply CentralExt.ext
        · simp only [NonAssocAlgebra.QuotAnn.of_add, hmkσ,
            NonAssocAlgebra.QuotAnn.of_eq_zero_iff.mpr x.snd.2, add_zero]
        · apply Subtype.ext
          simp only [NonAssocAlgebra.QuotAnn.of_add, hmkσ,
            NonAssocAlgebra.QuotAnn.of_eq_zero_iff.mpr x.snd.2, add_zero, add_sub_cancel_left]
      map_add' := fun a b ↦ CentralExt.ext (NonAssocAlgebra.QuotAnn.of_add a b)
        (Subtype.ext <| by
          simp only [NonAssocAlgebra.QuotAnn.of_add, CentralExt.add_snd, Submodule.coe_add,
            map_add]; abel)
      map_smul' := fun c a ↦ CentralExt.ext (NonAssocAlgebra.QuotAnn.of_smul c a)
        (Subtype.ext <| by
          simp only [NonAssocAlgebra.QuotAnn.of_smul, CentralExt.smul_snd, SetLike.val_smul,
            map_smul, smul_sub])
      map_mul' := fun a b ↦ CentralExt.ext (NonAssocAlgebra.QuotAnn.of_mul a b) (Subtype.ext <| by
        change a * b - σ (NonAssocAlgebra.QuotAnn.of (a * b)) =
          σ (NonAssocAlgebra.QuotAnn.of a) * σ (NonAssocAlgebra.QuotAnn.of b) -
            σ (NonAssocAlgebra.QuotAnn.of a * NonAssocAlgebra.QuotAnn.of b)
        rw [NonAssocAlgebra.QuotAnn.of_mul]
        have ha := hdiff_mem a; have hb := hdiff_mem b
        have h1 : (a - σ (NonAssocAlgebra.QuotAnn.of a)) * b = 0 :=
          (NonAssocAlgebra.mem_annihilator_iff.mp ha b).1
        have h2 : σ (NonAssocAlgebra.QuotAnn.of a) * (b - σ (NonAssocAlgebra.QuotAnn.of b)) = 0 :=
          (NonAssocAlgebra.mem_annihilator_iff.mp hb (σ (NonAssocAlgebra.QuotAnn.of a))).2
        rw [sub_mul, sub_eq_zero] at h1
        rw [mul_sub, sub_eq_zero] at h2
        rw [h1, h2]) }
  -- Verify `cocycleAnnihilator θ.1 ⊓ annihilator K (QuotAnn K A) = ⊥`.
  refine ⟨θ, ?_, ⟨e⟩⟩
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  have hp_ext : (⟨p, 0⟩ : CentralExt θ.1) ∈ NonAssocAlgebra.annihilator K (CentralExt θ.1) :=
    (CentralExt.mem_annihilator_iff ⟨p, 0⟩).mpr hp
  have hσp_ann : σ p ∈ NonAssocAlgebra.annihilator K A := by
    have heinv : e.symm ⟨p, 0⟩ = σ p := by
      change σ p + (0 : NonAssocAlgebra.annihilator K A).1 = σ p
      simp
    have hmem : σ p ∈ (NonAssocAlgebra.annihilator K (CentralExt θ.1)).map
        (NonAssocAlgebra.toLinearEquiv e.symm).toLinearMap :=
      ⟨⟨p, 0⟩, hp_ext, heinv⟩
    rw [NonAssocAlgebra.annihilator_map e.symm] at hmem
    exact hmem
  rw [← hmkσ p, NonAssocAlgebra.QuotAnn.of_eq_zero_iff]
  exact hσp_ann

/-- Uniqueness part of Lemma 1: if `A ≃ₙₐ[K] CentralExt θ` where
`cocycleAnnihilator θ ⊓ annihilator K A' = ⊥`, then `QuotAnn K A ≃ₙₐ[K] A'`. -/
def quotAnnEquivOfCentralExtEquiv {A' V : Type*}
    [NonUnitalNonAssocRing A']
    [Module K A'] [IsScalarTower K A' A'] [SMulCommClass K A' A']
    [AddCommGroup V] [Module K V]
    {θ : cocycleSubmodule K A' V}
    (hθ : cocycleAnnihilator (θ : A' →ₗ[K] A' →ₗ[K] V) ⊓ NonAssocAlgebra.annihilator K A' = ⊥)
    (e : A ≃ₙₐ[K] CentralExt θ.1) :
    NonAssocAlgebra.QuotAnn K A ≃ₙₐ[K] A' := by
  have hquot : NonAssocAlgebra.QuotAnn K (CentralExt θ.1) ≃ₙₐ[K] A' :=
    { toFun := fun q ↦ Submodule.liftQ (NonAssocAlgebra.annihilator K (CentralExt θ.1))
        CentralExt.fstLinear
        (by
          intro x hx
          simp only [LinearMap.mem_ker, CentralExt.fstLinear_apply]
          have hmem := (CentralExt.mem_annihilator_iff x).mp hx
          rw [hθ] at hmem; exact (Submodule.mem_bot K).mp hmem) q.val
      invFun := fun a ↦ NonAssocAlgebra.QuotAnn.of ⟨a, 0⟩
      left_inv := fun q ↦ by
        induction q using NonAssocAlgebra.QuotAnn.induction_on with | _ x =>
        apply NonAssocAlgebra.QuotAnn.of_eq_of_iff.mpr
        rw [CentralExt.mem_annihilator_iff]
        dsimp only
        rw [NonAssocAlgebra.QuotAnn.of_def, Submodule.liftQ_apply, CentralExt.fstLinear_apply,
          CentralExt.sub_fst, sub_self]
        exact Submodule.zero_mem _
      right_inv := fun a ↦ rfl
      map_add' := fun x y ↦ map_add _ x.val y.val
      map_smul' := fun c x ↦ map_smul _ c x.val
      map_mul' := fun x y ↦ by
        induction x using NonAssocAlgebra.QuotAnn.induction_on with | _ a =>
        induction y using NonAssocAlgebra.QuotAnn.induction_on with | _ b =>
        rw [← NonAssocAlgebra.QuotAnn.of_mul]; rfl }
  exact (NonAssocAlgebra.QuotAnn.congr e).trans hquot

end Lemma1

/-! ### 2. Coordinate decomposition of cocycles and Lemma 2 (annihilator components) -/

section Lemma2
variable {K A V ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- For a basis `b : Module.Basis ι K V`, the `i`-th scalar coordinate cocycle
`θ_i ∈ Z²(A, K)` of a vector-valued cocycle `θ ∈ Z²(A, V)`. -/
def coordCocycle (b : Module.Basis ι K V) (θ : cocycleSubmodule K A V) (i : ι) :
    cocycleSubmodule K A K :=
  ⟨LinearMap.mk₂ K (fun x y ↦ b.repr (θ.1 x y) i)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp),
   ⟨fun x y z ↦ by simp only [LinearMap.mk₂_apply, θ.2.1],
    fun x y z ↦ by simp only [LinearMap.mk₂_apply, θ.2.2]⟩⟩

@[simp, grind =] theorem coordCocycle_apply (b : Module.Basis ι K V) (θ : cocycleSubmodule K A V)
    (i : ι) (x y : A) :
    (coordCocycle b θ i : A →ₗ[K] A →ₗ[K] K) x y = b.repr (θ.1 x y) i := rfl

/-- Given a family of scalar cocycles `θ_i ∈ Z²(A, K)` indexed by `Fin s`, assemble the
vector-valued cocycle `θ ∈ Z²(A, Fin s → K)`. -/
def piCocycle {s : ℕ} (θs : Fin s → cocycleSubmodule K A K) :
    cocycleSubmodule K A (Fin s → K) :=
  ⟨LinearMap.mk₂ K (fun x y i ↦ (θs i : A →ₗ[K] A →ₗ[K] K) x y)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp),
   ⟨fun x y z ↦ funext fun i ↦ (θs i).2.1 x y z,
    fun x y z ↦ funext fun i ↦ (θs i).2.2 x y z⟩⟩

@[simp, grind =] theorem piCocycle_apply {s : ℕ} (θs : Fin s → cocycleSubmodule K A K)
    (x y : A) (i : Fin s) :
    (piCocycle θs : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y i =
      (θs i : A →ₗ[K] A →ₗ[K] K) x y := rfl

@[simp, grind =] theorem coordCocycle_piBasisFun {s : ℕ} (θs : Fin s → cocycleSubmodule K A K)
    (i : Fin s) :
    coordCocycle (Pi.basisFun K (Fin s)) (piCocycle θs) i = θs i := by
  apply Subtype.ext; ext x y; simp

/-- `θ ∈ B²(A, V)` if and only if every coordinate `coordCocycle b θ i ∈ B²(A, K)`
(when `ι` is finite). -/
theorem mem_coboundarySubmodule_iff_forall_coordCocycle [Finite ι]
    [BicommutativeRing A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K V) (θ : cocycleSubmodule K A V) :
    θ ∈ coboundarySubmodule K A V ↔
      ∀ i : ι, coordCocycle b θ i ∈ coboundarySubmodule K A K := by
  simp only [mem_coboundarySubmodule_iff]
  constructor
  · rintro ⟨f, hf⟩ i
    refine ⟨(Finsupp.lapply i).comp (b.repr.toLinearMap.comp f), fun x y ↦ ?_⟩
    simp [hf]
  · intro h
    classical
    have := Fintype.ofFinite ι
    choose fi hfi using h
    refine ⟨∑ i : ι, LinearMap.smulRight (fi i) (b i), fun x y ↦ ?_⟩
    apply b.repr.injective
    ext j
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
      Module.Basis.repr_self]
    change (b.repr (θ.1 x y)) j =
      Finsupp.applyAddHom j (∑ i : ι, (fi i) (x * y) • Finsupp.single i (1 : K))
    rw [map_sum, Finset.sum_eq_single j]
    · simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, ← hfi j x y]
      rfl
    · intro i _ hij
      simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hij), smul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- The annihilator of `θ` is the intersection of the annihilators of its coordinate cocycles. -/
theorem cocycleAnnihilator_eq_iInf_coordCocycle (b : Module.Basis ι K V)
    (θ : cocycleSubmodule K A V) :
    cocycleAnnihilator (θ : A →ₗ[K] A →ₗ[K] V) =
      ⨅ i : ι, cocycleAnnihilator (coordCocycle b θ i : A →ₗ[K] A →ₗ[K] K) := by
  ext x
  simp only [Submodule.mem_iInf, mem_cocycleAnnihilator_iff, coordCocycle_apply]
  constructor
  · intro h i y
    rw [(h y).1, (h y).2, map_zero]; exact ⟨rfl, rfl⟩
  · intro h y
    exact ⟨b.repr.injective
        (Finsupp.ext fun i ↦ by rw [(h i y).1, map_zero, Finsupp.zero_apply]),
      b.repr.injective
        (Finsupp.ext fun i ↦ by rw [(h i y).2, map_zero, Finsupp.zero_apply])⟩

variable [IsScalarTower K A A] [SMulCommClass K A A]

/-- Helper: if a nonzero linear functional `φ : V →ₗ[K] K` pulls `θ` into `B²(A, K)`,
then `CentralExt θ` has an annihilator component. -/
private theorem hasAnnihilatorComponent_of_exists_functional_coboundary
    {θ : cocycleSubmodule K A V}
    (hφ : ∃ (φ : V →ₗ[K] K), φ ≠ 0 ∧
      ∃ f : A →ₗ[K] K, ∀ x y : A, φ (θ.1 x y) = f (x * y)) :
    NonAssocAlgebra.HasAnnihilatorComponent K (CentralExt θ.1) := by
  obtain ⟨φ, hφne, f, hf⟩ := hφ
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, φ v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hφne (LinearMap.ext hall)
  -- Subalgebra `A₀ = {(a, v) | φ v = f a}` and annihilator component `I = K • (0, v₀)`.
  let A₀ : NonUnitalSubalgebra K (CentralExt θ.1) :=
    { carrier := {x | φ x.snd = f x.fst}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [CentralExt.add_snd, CentralExt.add_fst, map_add, hx, hy]
      mul_mem' := fun {x y} _ _ ↦ by
        simp only [Set.mem_ofPred_eq, CentralExt.mul_snd, CentralExt.mul_fst, hf]
      smul_mem' := fun c {x} hx ↦ by
        rw [Set.mem_ofPred_eq] at hx ⊢
        simp only [CentralExt.smul_snd, CentralExt.smul_fst, map_smul, hx] }
  let I : Submodule K (CentralExt θ.1) := Submodule.span K ({⟨0, v₀⟩} : Set (CentralExt θ.1))
  refine ⟨A₀, I, ?_, ?_, ?_⟩
  · intro hbot
    have hmem : (⟨0, v₀⟩ : CentralExt θ.1) ∈ (⊥ : Submodule K (CentralExt θ.1)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton _)
    have h0 : v₀ = 0 := congrArg CentralExt.snd ((Submodule.mem_bot K).mp hmem)
    exact hv₀ (h0 ▸ map_zero φ)
  · rw [Submodule.span_singleton_le_iff_mem, CentralExt.mem_annihilator_iff]
    exact Submodule.zero_mem _
  · refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hxA, hxI⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxI
      have hcond : φ (c • v₀) = f (c • 0) := hxA
      simp only [smul_zero, map_smul, map_zero, smul_eq_mul, mul_eq_zero] at hcond
      have hc0 : c = 0 := hcond.resolve_right hv₀
      rw [hc0, zero_smul]; exact Submodule.zero_mem _
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      let c : K := (φ v₀)⁻¹ * (φ x.snd - f x.fst)
      let x₀ : CentralExt θ.1 := x - c • ⟨0, v₀⟩
      have hx₀ : x₀ ∈ A₀.toSubmodule := by
        change φ (x.snd - c • v₀) = f (x.fst - c • 0)
        simp only [smul_zero, sub_zero, map_sub, map_smul, smul_eq_mul, c]
        rw [mul_assoc, mul_comm (φ x.snd - f x.fst), ← mul_assoc, inv_mul_cancel₀ hv₀, one_mul]
        ring
      have hsum : x₀ + c • ⟨0, v₀⟩ = x := sub_add_cancel x _
      rw [← hsum]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hx₀)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

/-- **Lemma 2** (`\label{l:ind}`): Let `b : Module.Basis ι K V` be a finite basis of `V` and
`θ ∈ Z²(A, V)` with `cocycleAnnihilator θ ⊓ annihilator K A = ⊥`. Then `CentralExt θ` has an
annihilator component if and only if the cohomology classes `[θ_i] ∈ H²(A, K)` are linearly
dependent over `K`. -/
theorem hasAnnihilatorComponent_centralExt_iff_not_linearIndependent [Finite ι]
    [BicommutativeRing A] (b : Module.Basis ι K V) {θ : cocycleSubmodule K A V}
    (hθ : cocycleAnnihilator (θ : A →ₗ[K] A →ₗ[K] V) ⊓ NonAssocAlgebra.annihilator K A = ⊥) :
    NonAssocAlgebra.HasAnnihilatorComponent K (CentralExt θ.1) ↔
      ¬ LinearIndependent K (fun i : ι ↦ mkCohomology K A K (coordCocycle b θ i)) := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨A₀, I, hIne, hIle, hcompl⟩ hli
    -- Every element of `I` lies in `annihilator (CentralExt θ.1) = {0} × V`, so `x.fst = 0`.
    have hI_fst : ∀ x ∈ I, x.fst = 0 := fun x hx ↦ by
      have hmem := (CentralExt.mem_annihilator_iff x).mp (hIle hx)
      rw [hθ] at hmem; exact (Submodule.mem_bot K).mp hmem
    -- Pick a nonzero `u ∈ I`, write `u = (0, v₀)` with `v₀ ≠ 0`.
    obtain ⟨u, huI, hu0⟩ : ∃ u ∈ I, u ≠ 0 := by
      by_contra hall; push Not at hall; exact hIne ((Submodule.eq_bot_iff I).mpr hall)
    have hufst : u.fst = 0 := hI_fst u huI
    have hv0ne : u.snd ≠ 0 := fun h0 ↦ hu0 (CentralExt.ext hufst h0)
    -- Construct a nonzero linear functional `ψ : CentralExt θ.1 →ₗ[K] K` vanishing on `A₀`
    -- and nonzero on `u`.
    have hu_notA₀ : u ∉ A₀.toSubmodule := fun huA ↦
      hu0 ((Submodule.mem_bot K).mp ((disjoint_iff.mp hcompl.1) ▸ ⟨huA, huI⟩))
    -- Quotient `CentralExt θ.1 ⧸ A₀.toSubmodule` has `mk u ≠ 0`, so choose a functional on it.
    have hq_ne : (Submodule.Quotient.mk u : CentralExt θ.1 ⧸ A₀.toSubmodule) ≠ 0 := by
      rw [ne_eq, Submodule.Quotient.mk_eq_zero]; exact hu_notA₀
    obtain ⟨ψq, hψq⟩ := Module.Projective.exists_dual_ne_zero K hq_ne
    let ψ : CentralExt θ.1 →ₗ[K] K := ψq.comp (Submodule.mkQ A₀.toSubmodule)
    have hψ_A₀ : ∀ x ∈ A₀.toSubmodule, ψ x = 0 := fun x hx ↦ by
      simp [ψ, (Submodule.Quotient.mk_eq_zero _).mpr hx]
    have hψ_u : ψ u ≠ 0 := hψq
    -- Define `φ : V →ₗ[K] K` by `φ v = ψ (0, v)`, and `f : A →ₗ[K] K` by `f a = -ψ (a, 0)`.
    let φ : V →ₗ[K] K := ψ.comp CentralExt.inrLinear
    let f : A →ₗ[K] K := -ψ.comp
      (LinearMap.mk₂ K (fun (c : K) (a : A) ↦ (⟨c • a, 0⟩ : CentralExt θ.1))
        (fun _ _ _ ↦ CentralExt.ext (add_smul _ _ _) (add_zero 0).symm)
        (fun _ _ _ ↦ CentralExt.ext (mul_smul _ _ _) (smul_zero _).symm)
        (fun _ _ _ ↦ CentralExt.ext (smul_add _ _ _) (add_zero 0).symm)
        (fun _ _ _ ↦ CentralExt.ext (smul_comm _ _ _) (smul_zero _).symm) 1)
    -- For every `x, y : CentralExt θ.1`, `x * y ∈ A₀` because `A = A₀ + I` and `I ≤ Ann`.
    have hmul_A₀ : ∀ x y : CentralExt θ.1, x * y ∈ A₀.toSubmodule := fun x y ↦ by
      have hx : x ∈ A₀.toSubmodule ⊔ I := by
        rw [codisjoint_iff.mp hcompl.2]; exact Submodule.mem_top
      have hy : y ∈ A₀.toSubmodule ⊔ I := by
        rw [codisjoint_iff.mp hcompl.2]; exact Submodule.mem_top
      obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hy
      have hx₁a := hIle hx₁; have hy₁a := hIle hy₁
      rw [add_mul, mul_add, mul_add,
        (NonAssocAlgebra.mem_annihilator_iff.mp hx₁a y₀).1,
        (NonAssocAlgebra.mem_annihilator_iff.mp hx₁a y₁).1,
        (NonAssocAlgebra.mem_annihilator_iff.mp hy₁a x₀).2,
        add_zero, add_zero, add_zero]
      exact A₀.mul_mem hx₀ hy₀
    -- Hence `ψ ((a, 0) * (b, 0)) = 0`, which means `ψ (a * b, 0) + φ (θ a b) = 0`,
    -- i.e. `φ (θ a b) = f (a * b)`.
    have hφ_cob : ∀ a b : A, φ (θ.1 a b) = f (a * b) := fun a b ↦ by
      have h0 : ψ (⟨a, 0⟩ * ⟨b, 0⟩) = 0 := hψ_A₀ _ (hmul_A₀ ⟨a, 0⟩ ⟨b, 0⟩)
      have hsplit : (⟨a, 0⟩ * ⟨b, 0⟩ : CentralExt θ.1) =
          ⟨a * b, 0⟩ + CentralExt.inrLinear (θ.1 a b) :=
        CentralExt.ext (add_zero _).symm (zero_add _).symm
      rw [hsplit, map_add] at h0
      have hf_ab : f (a * b) = -ψ ⟨a * b, 0⟩ := by
        simp [f, one_smul]
      rw [hf_ab]
      exact eq_neg_of_add_eq_zero_right h0
    -- Write `c i := φ (b i)`. Then `∑ i, c i • [θ_i] = [φ ∘ θ] = [δ f] = 0`, contradicting `hli`!
    let c : ι → K := fun i ↦ φ (b i)
    have hsum_zero : ∑ i : ι, c i • mkCohomology K A K (coordCocycle b θ i) = 0 := by
      simp only [← map_smul, ← map_sum, mkCohomology_eq_zero_iff, mem_coboundarySubmodule_iff]
      refine ⟨f, fun x y ↦ ?_⟩
      simp only [Submodule.coe_sum, SetLike.val_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        coordCocycle_apply, smul_eq_mul, c]
      rw [← hφ_cob x y]
      conv_rhs => rw [← b.sum_repr (θ.1 x y)]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hc_all : ∀ i : ι, c i = 0 := Fintype.linearIndependent_iff.mp hli c hsum_zero
    have hφ_zero : φ u.snd = 0 := by
      rw [← b.sum_repr u.snd, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hci : φ (b i) = 0 := hc_all i
        rw [map_smul, hci, smul_zero]
    have hu_eq : u = CentralExt.inrLinear u.snd := CentralExt.ext hufst rfl
    exact hψ_u (by rw [hu_eq]; exact hφ_zero)
  · intro hdep
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c, hsum, i₀, hi₀⟩ := hdep
    simp only [← map_smul, ← map_sum, mkCohomology_eq_zero_iff,
      mem_coboundarySubmodule_iff] at hsum
    obtain ⟨f, hf⟩ := hsum
    let φ : V →ₗ[K] K := ∑ i : ι, c i • ((Finsupp.lapply i).comp b.repr.toLinearMap)
    refine hasAnnihilatorComponent_of_exists_functional_coboundary ⟨φ, ?_, f, fun x y ↦ ?_⟩
    · intro hφ0
      have hval : φ (b i₀) = 0 := by rw [hφ0]; rfl
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, Finsupp.lapply_apply,
        smul_eq_mul] at hval
      rw [Finset.sum_eq_single i₀] at hval
      · simp [hi₀] at hval
      · intro j _ hji; rw [Finsupp.single_eq_of_ne hji, mul_zero]
      · intro hi0; exact (hi0 (Finset.mem_univ i₀)).elim
    · rw [← hf x y]
      simp only [φ, Submodule.coe_sum, SetLike.val_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
        coordCocycle_apply, smul_eq_mul]

end Lemma2

/-! ### 3. The Grassmannian locus $T_s(A)$, `Aut(A)`-orbits, and Lemma 3 -/

section Lemma3
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [BicommutativeRing A]
  [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

/-- Annihilator of a cohomology class `c : SecondCohomology K A K` intersected with
`annihilator K A`, well-defined independently of the cocycle representative. -/
noncomputable def cohomologyAnnihilator (c : SecondCohomology K A K) : Submodule K A :=
  cocycleAnnihilator
    ((Classical.choose (Submodule.Quotient.mk_surjective (coboundarySubmodule K A K) c) :
      cocycleSubmodule K A K) : A →ₗ[K] A →ₗ[K] K) ⊓ NonAssocAlgebra.annihilator K A

theorem cohomologyAnnihilator_def (c : SecondCohomology K A K) :
    cohomologyAnnihilator c =
      cocycleAnnihilator
        ((Classical.choose (Submodule.Quotient.mk_surjective (coboundarySubmodule K A K) c) :
          cocycleSubmodule K A K) : A →ₗ[K] A →ₗ[K] K) ⊓ NonAssocAlgebra.annihilator K A :=
  rfl

/-- Computing `cohomologyAnnihilator` on any representative `θ : cocycleSubmodule K A K`. -/
theorem cohomologyAnnihilator_mk (θ : cocycleSubmodule K A K) :
    cohomologyAnnihilator (mkCohomology K A K θ) =
      cocycleAnnihilator (θ : A →ₗ[K] A →ₗ[K] K) ⊓ NonAssocAlgebra.annihilator K A := by
  rw [cohomologyAnnihilator_def]
  exact cocycleAnnihilator_inf_annihilator_eq_of_mkCohomology_eq
    (by
      rw [mkCohomology_apply]
      exact Classical.choose_spec
        (Submodule.Quotient.mk_surjective (coboundarySubmodule K A K) (mkCohomology K A K θ)))

/-- The annihilator of a subspace `W ≤ H²(A, K)` intersected with `Ann(A)`:
`subspaceAnnihilator W = (⨅ c ∈ W, cohomologyAnnihilator c) ⊓ Ann(A)`. -/
noncomputable def subspaceAnnihilator (W : Submodule K (SecondCohomology K A K)) :
    Submodule K A :=
  (⨅ c ∈ W, cohomologyAnnihilator c) ⊓ NonAssocAlgebra.annihilator K A

theorem subspaceAnnihilator_def (W : Submodule K (SecondCohomology K A K)) :
    subspaceAnnihilator W =
      (⨅ c ∈ W, cohomologyAnnihilator c) ⊓ NonAssocAlgebra.annihilator K A :=
  rfl

@[simp, grind =] theorem mem_subspaceAnnihilator_iff
    {W : Submodule K (SecondCohomology K A K)} {x : A} :
    x ∈ subspaceAnnihilator W ↔
      (∀ c ∈ W, x ∈ cohomologyAnnihilator c) ∧ x ∈ NonAssocAlgebra.annihilator K A := by
  rw [subspaceAnnihilator_def, Submodule.mem_inf, Submodule.mem_iInf]
  simp only [Submodule.mem_iInf]

/-- For any spanning family `[θ_1], ..., [θ_s]` of `W`, `subspaceAnnihilator W` equals
`(⨅ i, Ann(θ_i)) ⊓ Ann(A)`. This establishes well-definedness of `T_s(A)`. -/
theorem subspaceAnnihilator_span {ι : Type*} (θs : ι → cocycleSubmodule K A K) :
    subspaceAnnihilator (Submodule.span K (Set.range (fun i ↦ mkCohomology K A K (θs i)))) =
      (⨅ i : ι, cocycleAnnihilator (θs i : A →ₗ[K] A →ₗ[K] K)) ⊓
        NonAssocAlgebra.annihilator K A := by
  ext x
  simp only [mem_subspaceAnnihilator_iff, Submodule.mem_inf, Submodule.mem_iInf]
  constructor
  · rintro ⟨hW, hA⟩
    refine ⟨fun i ↦ ?_, hA⟩
    have hi := hW (mkCohomology K A K (θs i)) (Submodule.subset_span ⟨i, rfl⟩)
    rw [cohomologyAnnihilator_mk] at hi
    exact hi.1
  · rintro ⟨hi, hA⟩
    refine ⟨fun c hc ↦ ?_, hA⟩
    refine Submodule.span_induction (p := fun c _ ↦ x ∈ cohomologyAnnihilator c) ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨i, rfl⟩
      rw [cohomologyAnnihilator_mk]
      exact ⟨hi i, hA⟩
    · have h0 : (0 : SecondCohomology K A K) = mkCohomology K A K 0 := rfl
      rw [h0, cohomologyAnnihilator_mk]
      exact ⟨fun _ ↦ ⟨rfl, rfl⟩, hA⟩
    · intro c₁ c₂ _ _ h₁ h₂
      induction c₁ using Submodule.Quotient.induction_on with | _ θ₁ =>
      induction c₂ using Submodule.Quotient.induction_on with | _ θ₂ =>
        rw [← mkCohomology_apply] at h₁ h₂
        change x ∈ cohomologyAnnihilator (mkCohomology K A K (θ₁ + θ₂))
        rw [cohomologyAnnihilator_mk] at h₁ h₂ ⊢
        refine ⟨fun y ↦ ?_, hA⟩
        simp only [Submodule.coe_add, LinearMap.add_apply, (h₁.1 y).1, (h₁.1 y).2,
          (h₂.1 y).1, (h₂.1 y).2, add_zero, and_self]
    · intro r c _ hc
      induction c using Submodule.Quotient.induction_on with | _ θ =>
        rw [← mkCohomology_apply] at hc
        change x ∈ cohomologyAnnihilator (mkCohomology K A K (r • θ))
        rw [cohomologyAnnihilator_mk] at hc ⊢
        refine ⟨fun y ↦ ?_, hA⟩
        simp only [SetLike.val_smul, LinearMap.smul_apply, (hc.1 y).1, (hc.1 y).2, smul_zero,
          and_self]

/-- The `Aut(A)`-action on `Grassmannian K s (SecondCohomology K A K)` induced by
`autActCohomology φ`. -/
def autActGrassmannian {s : ℕ} (φ : A ≃ₙₐ[K] A) :
    Grassmannian K s (SecondCohomology K A K) ≃ Grassmannian K s (SecondCohomology K A K) :=
  Grassmannian.mapEquiv (autActCohomology φ)

@[simp, grind =] theorem autActGrassmannian_submodule {s : ℕ} (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (SecondCohomology K A K)) :
    (autActGrassmannian φ W).submodule = W.submodule.map (autActCohomology φ).toLinearMap := rfl

variable (K A) in
/-- The admissible Grassmannian locus $T_s(A) \subseteq G_s(H^2(A, K))$ consisting of
$s$-dimensional subspaces `W` with `subspaceAnnihilator W = ⊥`. -/
def admissibleGrassmannian (s : ℕ) :
    Set (Grassmannian K s (SecondCohomology K A K)) :=
  {W | subspaceAnnihilator W.submodule = ⊥}

@[simp, grind =] theorem mem_admissibleGrassmannian_iff {s : ℕ}
    (W : Grassmannian K s (SecondCohomology K A K)) :
    W ∈ admissibleGrassmannian K A s ↔ subspaceAnnihilator W.submodule = ⊥ := Iff.rfl

/-- Compatibility of `subspaceAnnihilator` with `autActCohomology φ`. -/
theorem mem_subspaceAnnihilator_map_autActCohomology_iff (φ : A ≃ₙₐ[K] A)
    (W : Submodule K (SecondCohomology K A K)) (x : A) :
    x ∈ subspaceAnnihilator (W.map (autActCohomology φ).toLinearMap) ↔
      φ x ∈ subspaceAnnihilator W := by
  simp only [mem_subspaceAnnihilator_iff, Submodule.mem_map]
  have hAnn : x ∈ NonAssocAlgebra.annihilator K A ↔ φ x ∈ NonAssocAlgebra.annihilator K A := by
    conv_rhs => rw [← NonAssocAlgebra.annihilator_map φ]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by
      have : y = x := φ.injective hyx; exact this ▸ hy⟩
  constructor
  · rintro ⟨hW, hA⟩
    refine ⟨fun c hc ↦ ?_, hAnn.mp hA⟩
    have hc' := hW (autActCohomology φ c) ⟨c, hc, rfl⟩
    induction c using Submodule.Quotient.induction_on with | _ θ =>
      rw [← mkCohomology_apply] at hc' ⊢
      rw [autActCohomology_mk, cohomologyAnnihilator_mk] at hc'
      rw [cohomologyAnnihilator_mk]
      exact ⟨(mem_cocycleAnnihilator_autActBilin_iff φ θ.1 x).mp hc'.1, hAnn.mp hA⟩
  · rintro ⟨hW, hA⟩
    refine ⟨fun c ⟨c₀, hc₀, hcc⟩ ↦ ?_, hAnn.mpr hA⟩
    rw [← hcc]
    induction c₀ using Submodule.Quotient.induction_on with | _ θ =>
      rw [← mkCohomology_apply] at hc₀ ⊢
      have h0 := hW (mkCohomology K A K θ) hc₀
      rw [cohomologyAnnihilator_mk] at h0
      simp only [LinearEquiv.coe_coe, autActCohomology_mk, cohomologyAnnihilator_mk]
      exact ⟨(mem_cocycleAnnihilator_autActBilin_iff φ θ.1 x).mpr h0.1, hAnn.mpr hA⟩

/-- $T_s(A)$ is invariant under `autActGrassmannian φ`. -/
theorem autActGrassmannian_mem_admissibleGrassmannian_iff {s : ℕ} (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (SecondCohomology K A K)) :
    autActGrassmannian φ W ∈ admissibleGrassmannian K A s ↔
      W ∈ admissibleGrassmannian K A s := by
  simp only [mem_admissibleGrassmannian_iff, autActGrassmannian_submodule,
    Submodule.eq_bot_iff]
  constructor
  · intro h y hy
    have h1 := h (φ.symm y)
      ((mem_subspaceAnnihilator_map_autActCohomology_iff φ W.submodule _).mpr (by simpa using hy))
    simpa using congrArg φ h1
  · intro h x hx
    have h1 := h (φ x) ((mem_subspaceAnnihilator_map_autActCohomology_iff φ W.submodule x).mp hx)
    exact φ.injective (h1.trans (map_zero φ).symm)

/-- Two subspaces in `Grassmannian K s (SecondCohomology K A K)` lie in the same
`Aut(A)`-orbit if there exists `φ : A ≃ₙₐ[K] A` mapping one to the other. -/
def SameAutOrbit {s : ℕ} (W₁ W₂ : Grassmannian K s (SecondCohomology K A K)) : Prop :=
  ∃ φ : A ≃ₙₐ[K] A, autActGrassmannian φ W₁ = W₂

theorem sameAutOrbit_def {s : ℕ} (W₁ W₂ : Grassmannian K s (SecondCohomology K A K)) :
    SameAutOrbit W₁ W₂ = (∃ φ : A ≃ₙₐ[K] A, autActGrassmannian φ W₁ = W₂) :=
  rfl

theorem sameAutOrbit_iff {s : ℕ} (W₁ W₂ : Grassmannian K s (SecondCohomology K A K)) :
    SameAutOrbit W₁ W₂ ↔ ∃ φ : A ≃ₙₐ[K] A,
      W₁.submodule.map (autActCohomology φ).toLinearMap = W₂.submodule := by
  constructor
  · rintro ⟨φ, hφ⟩; exact ⟨φ, congrArg Grassmannian.submodule hφ⟩
  · rintro ⟨φ, hφ⟩; exact ⟨φ, Subtype.ext hφ⟩

/-- Helper: given a tuple of `s` scalar cocycles `θs : Fin s → Z²(A, K)` whose cohomology
classes are linearly independent, construct the corresponding point of
`Grassmannian K s (SecondCohomology K A K)`. -/
def cocycleSubspace {s : ℕ} (θs : Fin s → cocycleSubmodule K A K)
    (hli : LinearIndependent K (fun i ↦ mkCohomology K A K (θs i))) :
    Grassmannian K s (SecondCohomology K A K) :=
  ⟨Submodule.span K (Set.range (fun i ↦ mkCohomology K A K (θs i))),
   ⟨Module.Finite.span_of_finite K (Set.finite_range _), by
     rw [finrank_span_eq_card hli, Fintype.card_fin]⟩⟩

@[simp, grind =] theorem cocycleSubspace_submodule {s : ℕ} (θs : Fin s → cocycleSubmodule K A K)
    (hli : LinearIndependent K (fun i ↦ mkCohomology K A K (θs i))) :
    (cocycleSubspace θs hli).submodule =
      Submodule.span K (Set.range (fun i ↦ mkCohomology K A K (θs i))) := rfl

private noncomputable def centralExtBaseEquiv {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {θ : A →ₗ[K] A →ₗ[K] V} {ϑ : A →ₗ[K] A →ₗ[K] W}
    (e : CentralExt θ ≃ₙₐ[K] CentralExt ϑ)
    (he : ∀ v : V, (e ⟨0, v⟩).fst = 0)
    (hesymm : ∀ w : W, (e.symm ⟨0, w⟩).fst = 0) :
    A ≃ₙₐ[K] A where
  toFun a := (e ⟨a, 0⟩).fst
  invFun a := (e.symm ⟨a, 0⟩).fst
  left_inv a := by
    have h1 : (⟨(e ⟨a, 0⟩).fst, 0⟩ : CentralExt ϑ) = e ⟨a, 0⟩ - ⟨0, (e ⟨a, 0⟩).snd⟩ :=
      CentralExt.ext (sub_zero _).symm (sub_self _).symm
    have h2 := congrArg CentralExt.fst ((congrArg e.symm h1).trans (map_sub e.symm _ _))
    rw [e.symm_apply_apply, CentralExt.sub_fst, hesymm, sub_zero] at h2
    exact h2
  right_inv a := by
    have h1 : (⟨(e.symm ⟨a, 0⟩).fst, 0⟩ : CentralExt θ) =
        e.symm ⟨a, 0⟩ - ⟨0, (e.symm ⟨a, 0⟩).snd⟩ :=
      CentralExt.ext (sub_zero _).symm (sub_self _).symm
    have h2 := congrArg CentralExt.fst ((congrArg e h1).trans (map_sub e _ _))
    rw [e.apply_symm_apply, CentralExt.sub_fst, he, sub_zero] at h2
    exact h2
  map_add' a b := by
    have hadd : (⟨a + b, 0⟩ : CentralExt θ) = ⟨a, 0⟩ + ⟨b, 0⟩ :=
      CentralExt.ext rfl (add_zero 0).symm
    exact congrArg CentralExt.fst ((congrArg e hadd).trans (e.map_add ⟨a, 0⟩ ⟨b, 0⟩))
  map_smul' c a := by
    have hsmul : (⟨c • a, 0⟩ : CentralExt θ) = c • ⟨a, 0⟩ :=
      CentralExt.ext rfl (smul_zero c).symm
    exact congrArg CentralExt.fst ((congrArg e hsmul).trans (map_smul e c ⟨a, 0⟩))
  map_mul' a b := by
    have hmul : (⟨a * b, 0⟩ : CentralExt θ) = ⟨a, 0⟩ * ⟨b, 0⟩ - ⟨0, θ a b⟩ :=
      CentralExt.ext (sub_zero _).symm (sub_self _).symm
    have hsub := congrArg CentralExt.fst ((congrArg e hmul).trans (map_sub e _ _))
    have hmul2 := congrArg CentralExt.fst (e.map_mul ⟨a, 0⟩ ⟨b, 0⟩)
    rw [CentralExt.sub_fst, he, sub_zero] at hsub
    exact hsub.trans hmul2

private noncomputable def centralExtFiberEquiv {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {θ : A →ₗ[K] A →ₗ[K] V} {ϑ : A →ₗ[K] A →ₗ[K] W}
    (e : CentralExt θ ≃ₙₐ[K] CentralExt ϑ)
    (he : ∀ v : V, (e ⟨0, v⟩).fst = 0)
    (hesymm : ∀ w : W, (e.symm ⟨0, w⟩).fst = 0) :
    V ≃ₗ[K] W where
  toFun v := (e ⟨0, v⟩).snd
  invFun w := (e.symm ⟨0, w⟩).snd
  left_inv v := by
    have h1 : (⟨0, (e ⟨0, v⟩).snd⟩ : CentralExt ϑ) = e ⟨0, v⟩ :=
      CentralExt.ext (he v).symm rfl
    exact congrArg CentralExt.snd ((congrArg e.symm h1).trans (e.symm_apply_apply ⟨0, v⟩))
  right_inv w := by
    have h1 : (⟨0, (e.symm ⟨0, w⟩).snd⟩ : CentralExt θ) = e.symm ⟨0, w⟩ :=
      CentralExt.ext (hesymm w).symm rfl
    exact congrArg CentralExt.snd ((congrArg e h1).trans (e.apply_symm_apply ⟨0, w⟩))
  map_add' u v := by
    have hadd : (⟨0, u + v⟩ : CentralExt θ) = ⟨0, u⟩ + ⟨0, v⟩ :=
      CentralExt.ext (add_zero 0).symm rfl
    exact congrArg CentralExt.snd ((congrArg e hadd).trans (e.map_add ⟨0, u⟩ ⟨0, v⟩))
  map_smul' c v := by
    have hsmul : (⟨0, c • v⟩ : CentralExt θ) = c • ⟨0, v⟩ :=
      CentralExt.ext (smul_zero c).symm rfl
    exact congrArg CentralExt.snd ((congrArg e hsmul).trans (map_smul e c ⟨0, v⟩))

private noncomputable def centralExtCrossMap {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {θ : A →ₗ[K] A →ₗ[K] V} {ϑ : A →ₗ[K] A →ₗ[K] W}
    (e : CentralExt θ ≃ₙₐ[K] CentralExt ϑ) :
    A →ₗ[K] W where
  toFun a := (e ⟨a, 0⟩).snd
  map_add' a b := by
    have hadd : (⟨a + b, 0⟩ : CentralExt θ) = ⟨a, 0⟩ + ⟨b, 0⟩ :=
      CentralExt.ext rfl (add_zero 0).symm
    exact congrArg CentralExt.snd ((congrArg e hadd).trans (e.map_add ⟨a, 0⟩ ⟨b, 0⟩))
  map_smul' c a := by
    have hsmul : (⟨c • a, 0⟩ : CentralExt θ) = c • ⟨a, 0⟩ :=
      CentralExt.ext rfl (smul_zero c).symm
    exact congrArg CentralExt.snd ((congrArg e hsmul).trans (map_smul e c ⟨a, 0⟩))

private theorem sameAutOrbit_of_equiv_centralExt {s : ℕ}
    (θs ϑs : Fin s → cocycleSubmodule K A K)
    (hliθ : LinearIndependent K (fun i ↦ mkCohomology K A K (θs i)))
    (hliϑ : LinearIndependent K (fun i ↦ mkCohomology K A K (ϑs i)))
    (hAnnθ : cocycleAnnihilator (piCocycle θs : A →ₗ[K] A →ₗ[K] (Fin s → K)) ⊓
      NonAssocAlgebra.annihilator K A = ⊥)
    (hAnnϑ : cocycleAnnihilator (piCocycle ϑs : A →ₗ[K] A →ₗ[K] (Fin s → K)) ⊓
      NonAssocAlgebra.annihilator K A = ⊥)
    (e : CentralExt (piCocycle θs).1 ≃ₙₐ[K] CentralExt (piCocycle ϑs).1) :
    SameAutOrbit (cocycleSubspace ϑs hliϑ) (cocycleSubspace θs hliθ) := by
  have he_snd : ∀ v : Fin s → K, (e ⟨0, v⟩).fst = 0 := fun v ↦ by
    have hv_ann : (⟨0, v⟩ : CentralExt (piCocycle θs).1) ∈
        NonAssocAlgebra.annihilator K (CentralExt (piCocycle θs).1) := by
      rw [CentralExt.mem_annihilator_iff]; exact Submodule.zero_mem _
    have hev_ann : e ⟨0, v⟩ ∈ NonAssocAlgebra.annihilator K (CentralExt (piCocycle ϑs).1) := by
      rw [← NonAssocAlgebra.annihilator_map e]; exact ⟨⟨0, v⟩, hv_ann, rfl⟩
    have hmem := (CentralExt.mem_annihilator_iff (e ⟨0, v⟩)).mp hev_ann
    rw [hAnnϑ] at hmem; exact (Submodule.mem_bot K).mp hmem
  have hesymm_snd : ∀ v : Fin s → K, (e.symm ⟨0, v⟩).fst = 0 := fun v ↦ by
    have hv_ann : (⟨0, v⟩ : CentralExt (piCocycle ϑs).1) ∈
        NonAssocAlgebra.annihilator K (CentralExt (piCocycle ϑs).1) := by
      rw [CentralExt.mem_annihilator_iff]; exact Submodule.zero_mem _
    have hev_ann :
        e.symm ⟨0, v⟩ ∈ NonAssocAlgebra.annihilator K (CentralExt (piCocycle θs).1) := by
      rw [← NonAssocAlgebra.annihilator_map e.symm]; exact ⟨⟨0, v⟩, hv_ann, rfl⟩
    have hmem := (CentralExt.mem_annihilator_iff (e.symm ⟨0, v⟩)).mp hev_ann
    rw [hAnnθ] at hmem; exact (Submodule.mem_bot K).mp hmem
  let φ : A ≃ₙₐ[K] A := centralExtBaseEquiv e he_snd hesymm_snd
  let ψ : (Fin s → K) ≃ₗ[K] (Fin s → K) := centralExtFiberEquiv e he_snd hesymm_snd
  let f : A →ₗ[K] (Fin s → K) := centralExtCrossMap e
  have hrel : ∀ a b : A, f (a * b) + ψ ((piCocycle θs).1 a b) =
      (piCocycle ϑs).1 (φ a) (φ b) := fun a b ↦ by
    have hmul := congrArg CentralExt.snd (map_mul e ⟨a, 0⟩ ⟨b, 0⟩)
    have hdecomp : (⟨a, 0⟩ * ⟨b, 0⟩ : CentralExt (piCocycle θs).1) =
        ⟨a * b, 0⟩ + ⟨0, (piCocycle θs).1 a b⟩ :=
      CentralExt.ext (add_zero _).symm (zero_add _).symm
    rw [hdecomp, map_add, CentralExt.add_snd, CentralExt.mul_snd] at hmul
    exact hmul
  rw [sameAutOrbit_iff]
  refine ⟨φ, ?_⟩
  have hle : (cocycleSubspace ϑs hliϑ).submodule.map (autActCohomology φ).toLinearMap ≤
      (cocycleSubspace θs hliθ).submodule := by
    rw [cocycleSubspace_submodule, cocycleSubspace_submodule, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change autActCohomology φ (mkCohomology K A K (ϑs i)) ∈ _
    rw [autActCohomology_mk]
    have hcoord : mkCohomology K A K (autActCocycle φ (ϑs i)) =
        ∑ j : Fin s, (ψ (Pi.single j 1) i) • mkCohomology K A K (θs j) := by
      rw [← sub_eq_zero]
      simp only [← map_smul, ← map_sum, ← map_sub, mkCohomology_eq_zero_iff,
        mem_coboundarySubmodule_iff]
      refine ⟨(LinearMap.proj i).comp f, fun a b ↦ ?_⟩
      simp only [Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul, LinearMap.sub_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, autActCocycle_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, smul_eq_mul]
      have hri := congrFun (hrel a b) i
      simp only [Pi.add_apply, piCocycle_apply] at hri
      rw [← hri]
      have hψexpand : ψ ((piCocycle θs).1 a b) i =
          ∑ j : Fin s, ψ (Pi.single j 1) i * (θs j).1 a b := by
        have hv : (piCocycle θs).1 a b = ∑ j : Fin s, ((θs j).1 a b) • Pi.single j (1 : K) := by
          ext k; simp [Pi.single_apply]
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hψexpand]
      ring
    rw [hcoord]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfin : Module.finrank K
      ((cocycleSubspace ϑs hliϑ).submodule.map (autActCohomology φ).toLinearMap) =
      Module.finrank K (cocycleSubspace θs hliθ).submodule := by
    have heq := ((cocycleSubspace ϑs hliϑ).submodule.equivMapOfInjective
      (autActCohomology φ).toLinearMap (autActCohomology φ).injective).finrank_eq
    rw [← heq, Grassmannian.finrank_submodule, Grassmannian.finrank_submodule]
  have : Module.Finite K (cocycleSubspace θs hliθ).submodule := (cocycleSubspace θs hliθ).2.1
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

private theorem nonempty_equiv_centralExt_of_sameAutOrbit {s : ℕ}
    (θs ϑs : Fin s → cocycleSubmodule K A K)
    (hliθ : LinearIndependent K (fun i ↦ mkCohomology K A K (θs i)))
    (hliϑ : LinearIndependent K (fun i ↦ mkCohomology K A K (ϑs i)))
    (horb : SameAutOrbit (cocycleSubspace ϑs hliϑ) (cocycleSubspace θs hliθ)) :
    Nonempty (CentralExt (piCocycle θs).1 ≃ₙₐ[K] CentralExt (piCocycle ϑs).1) := by
  rw [sameAutOrbit_iff] at horb
  obtain ⟨φ, hφ⟩ := horb
  let Wθ : Submodule K (SecondCohomology K A K) :=
    Submodule.span K (Set.range (fun i ↦ mkCohomology K A K (θs i)))
  have hWθ : Wθ = (cocycleSubspace θs hliθ).submodule := (cocycleSubspace_submodule θs hliθ).symm
  let bθ : Module.Basis (Fin s) K Wθ := Module.Basis.span hliθ
  have hmem : ∀ i : Fin s,
      autActCohomology φ (mkCohomology K A K (ϑs i)) ∈ Wθ := by
    intro i
    rw [hWθ, ← hφ]
    exact ⟨mkCohomology K A K (ϑs i), Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  let M : Matrix (Fin s) (Fin s) K := fun i j ↦
    bθ.repr ⟨autActCohomology φ (mkCohomology K A K (ϑs i)), hmem i⟩ j
  have hli_img : LinearIndependent K (fun i : Fin s ↦
      (⟨autActCohomology φ (mkCohomology K A K (ϑs i)), hmem i⟩ : Wθ)) := by
    have h1 : LinearIndependent K (Wθ.subtype ∘ fun i : Fin s ↦
        (⟨autActCohomology φ (mkCohomology K A K (ϑs i)), hmem i⟩ : Wθ)) := by
      change LinearIndependent K (fun i : Fin s ↦
        (autActCohomology φ).toLinearMap (mkCohomology K A K (ϑs i)))
      exact hliϑ.map' (autActCohomology φ).toLinearMap (LinearEquiv.ker _)
    exact LinearIndependent.of_comp Wθ.subtype h1
  let ψLin : (Fin s → K) →ₗ[K] (Fin s → K) := Matrix.toLin' M
  have hψ_inj : Function.Injective ψLin := by
    have hli_rows : LinearIndependent K (fun i : Fin s ↦ M i) :=
      hli_img.map' bθ.equivFun.toLinearMap (LinearEquiv.ker _)
    have hM_mulVec_ker : LinearMap.ker (Matrix.toLin' M.transpose) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have h0 : ∑ i : Fin s, w i • M i = 0 := by
        ext j
        have hwj := congrFun (LinearMap.mem_ker.mp hw) j
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm] using hwj
      exact funext (Fintype.linearIndependent_iff.mp hli_rows w h0)
    have hdetT : IsUnit (M.transpose).det := by
      rw [← LinearMap.det_toLin', ← LinearMap.isUnit_iff_isUnit_det,
        LinearMap.isUnit_iff_ker_eq_bot]
      exact hM_mulVec_ker
    have hunitM : IsUnit (Matrix.toLin' M) := by
      rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.det_toLin', ← Matrix.det_transpose]
      exact hdetT
    rw [← LinearMap.ker_eq_bot]
    exact (LinearMap.isUnit_iff_ker_eq_bot _).mp hunitM
  let ψ : (Fin s → K) ≃ₗ[K] (Fin s → K) :=
    LinearEquiv.ofBijective ψLin ⟨hψ_inj, LinearMap.injective_iff_surjective.mp hψ_inj⟩
  have hcob_each : ∀ i : Fin s, ∃ fi : A →ₗ[K] K,
      ∀ a b : A, (ϑs i).1 (φ a) (φ b) - ∑ j : Fin s, M i j * (θs j).1 a b = fi (a * b) := by
    intro i
    have hrep := bθ.sum_repr ⟨autActCohomology φ (mkCohomology K A K (ϑs i)), hmem i⟩
    have hval : ∑ j : Fin s, M i j • mkCohomology K A K (θs j) =
        autActCohomology φ (mkCohomology K A K (ϑs i)) := by
      have h1 := congrArg Subtype.val hrep
      simp only [Submodule.coe_sum, SetLike.val_smul] at h1
      have hbx : ∀ j : Fin s, (bθ j : SecondCohomology K A K) = mkCohomology K A K (θs j) :=
        fun j ↦ Module.Basis.coe_span_apply hliθ j
      simpa only [hbx] using h1
    have hsub :
        autActCocycle φ (ϑs i) - ∑ j : Fin s, M i j • θs j ∈ coboundarySubmodule K A K := by
      rw [← mkCohomology_eq_zero_iff, map_sub, map_sum, ← autActCohomology_mk]
      simp_rw [map_smul]
      rw [hval, sub_self]
    obtain ⟨fi, hfi⟩ := mem_coboundarySubmodule_iff.mp hsub
    refine ⟨fi, fun a b ↦ ?_⟩
    simpa [Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul, smul_eq_mul] using hfi a b
  choose fi hfi using hcob_each
  let f : A →ₗ[K] (Fin s → K) := LinearMap.pi fi
  refine ⟨{
    toFun := fun x ↦ ⟨φ x.fst, f x.fst + ψ x.snd⟩
    invFun := fun y ↦ ⟨φ.symm y.fst, ψ.symm (y.snd - f (φ.symm y.fst))⟩
    left_inv := fun x ↦ CentralExt.ext (φ.symm_apply_apply x.fst) (by
      dsimp only
      rw [φ.symm_apply_apply, add_sub_cancel_left, ψ.symm_apply_apply])
    right_inv := fun y ↦ CentralExt.ext (φ.apply_symm_apply y.fst) (by
      dsimp only
      rw [ψ.apply_symm_apply, add_sub_cancel])
    map_add' := fun x y ↦ CentralExt.ext (map_add φ _ _) (by
      simp only [CentralExt.add_fst, CentralExt.add_snd, map_add]; abel)
    map_smul' := fun c x ↦ CentralExt.ext (map_smul φ _ _) (by
      simp only [CentralExt.smul_fst, CentralExt.smul_snd, map_smul, smul_add])
    map_mul' := fun x y ↦ CentralExt.ext (map_mul φ x.fst y.fst) (funext fun i ↦ by
      have hψval : ψ (fun j ↦ (θs j).1 x.fst y.fst) i =
          ∑ j : Fin s, M i j * (θs j).1 x.fst y.fst := by
        change (Matrix.toLin' M (fun j ↦ (θs j).1 x.fst y.fst)) i = _
        rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      have hpi : (piCocycle θs).1 x.fst y.fst = fun j ↦ (θs j).1 x.fst y.fst := rfl
      simp only [CentralExt.mul_fst, CentralExt.mul_snd, Pi.add_apply, f, LinearMap.pi_apply]
      rw [hpi, hψval, piCocycle_apply]
      have hi := hfi i x.fst y.fst
      rw [← hi]
      ring) }⟩

/-- **Lemma 3** (`\label{l2}`): Let `θs, ϑs : Fin s → Z²(A, K)` be linearly independent families
in `H²(A, K)` whose spans lie in `T_s(A)`. Then the non-split central extensions
`CentralExt (piCocycle θs).1` and `CentralExt (piCocycle ϑs).1` are isomorphic as non-unital
`K`-algebras if and only if their cohomology subspaces lie in the same `Aut(A)`-orbit. -/
theorem nonempty_equiv_centralExt_iff_sameAutOrbit {s : ℕ}
    (θs ϑs : Fin s → cocycleSubmodule K A K)
    (hliθ : LinearIndependent K (fun i ↦ mkCohomology K A K (θs i)))
    (hliϑ : LinearIndependent K (fun i ↦ mkCohomology K A K (ϑs i)))
    (hTθ : cocycleSubspace θs hliθ ∈ admissibleGrassmannian K A s)
    (hTϑ : cocycleSubspace ϑs hliϑ ∈ admissibleGrassmannian K A s) :
    Nonempty (CentralExt (piCocycle θs).1 ≃ₙₐ[K] CentralExt (piCocycle ϑs).1) ↔
      SameAutOrbit (cocycleSubspace ϑs hliϑ) (cocycleSubspace θs hliθ) := by
  have hAnnθ : cocycleAnnihilator (piCocycle θs : A →ₗ[K] A →ₗ[K] (Fin s → K)) ⊓
      NonAssocAlgebra.annihilator K A = ⊥ := by
    rw [cocycleAnnihilator_eq_iInf_coordCocycle (Pi.basisFun K (Fin s)) (piCocycle θs)]
    simp only [coordCocycle_piBasisFun]
    rw [← subspaceAnnihilator_span θs]
    exact hTθ
  have hAnnϑ : cocycleAnnihilator (piCocycle ϑs : A →ₗ[K] A →ₗ[K] (Fin s → K)) ⊓
      NonAssocAlgebra.annihilator K A = ⊥ := by
    rw [cocycleAnnihilator_eq_iInf_coordCocycle (Pi.basisFun K (Fin s)) (piCocycle ϑs)]
    simp only [coordCocycle_piBasisFun]
    rw [← subspaceAnnihilator_span ϑs]
    exact hTϑ
  exact ⟨fun ⟨e⟩ ↦ sameAutOrbit_of_equiv_centralExt θs ϑs hliθ hliϑ hAnnθ hAnnϑ e,
    nonempty_equiv_centralExt_of_sameAutOrbit θs ϑs hliθ hliϑ⟩

end Lemma3

/-! ### 4. One-generatedness of non-split central extensions -/

section OneGeneratedExt

/-- If a central extension `CentralExt θ.1` is one-generated over `R`, then the base algebra `A`
is one-generated over `R`. -/
theorem isOneGenerated_of_centralExt {R A V : Type*} [CommRing R]
    [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [AddCommGroup V] [Module R V]
    {θ : cocycleSubmodule R A V}
    (h : NonAssocAlgebra.IsOneGenerated R (CentralExt θ.1)) :
    NonAssocAlgebra.IsOneGenerated R A :=
  h.of_surjective CentralExt.fstHom fun a ↦ ⟨⟨a, 0⟩, rfl⟩

variable {K A V : Type*} [Field K] [NonUnitalNonAssocRing A]
  [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [AddCommGroup V] [Module K V]

/-- If `A` is one-generated over a field `K` and a central extension `CentralExt θ.1` has no
annihilator component, then `CentralExt θ.1` is one-generated (specifically, if `x` generates `A`,
then `(x, 0)` generates `CentralExt θ.1`). -/
theorem isOneGenerated_centralExt_of_not_hasAnnihilatorComponent
    {θ : cocycleSubmodule K A V}
    (hgen : NonAssocAlgebra.IsOneGenerated K A)
    (hns : ¬ NonAssocAlgebra.HasAnnihilatorComponent K (CentralExt θ.1)) :
    NonAssocAlgebra.IsOneGenerated K (CentralExt θ.1) := by
  obtain ⟨x, hx⟩ := hgen
  refine ⟨⟨x, 0⟩, ?_⟩
  set S : NonUnitalSubalgebra K (CentralExt θ.1) := NonUnitalAlgebra.adjoin K {⟨x, 0⟩}
  -- First show `S.map fstHom = ⊤`, i.e. for every `a : A`, there exists `v : V` with `(a, v) ∈ S`.
  have hsurj_S : ∀ a : A, ∃ v : V, (⟨a, v⟩ : CentralExt θ.1) ∈ S := by
    intro a
    have ha : a ∈ NonUnitalAlgebra.adjoin K ({x} : Set A) := by rw [hx]; trivial
    have hmap : S.map CentralExt.fstHom = NonUnitalAlgebra.adjoin K ({x} : Set A) := by
      simp [S, NonUnitalAlgHom.map_adjoin_singleton]
    rw [← hmap, NonUnitalSubalgebra.mem_map] at ha
    obtain ⟨y, hyS, hyfst⟩ := ha
    exact ⟨y.snd, by rwa [← hyfst]⟩
  -- Next show `{0} × V ⊆ S`! Otherwise `S ⊓ ({0} × V) < {0} × V`, so we can find a complementary
  -- nonzero subspace `I ≤ {0} × V ≤ Ann(CentralExt θ)` with `S + ({0} × V) = ⊤`, hence
  -- `CentralExt θ` has an annihilator component!
  have hS_sup_V : S.toSubmodule ⊔ LinearMap.range (CentralExt.inrLinear (θ := θ.1)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨v, hv⟩ := hsurj_S y.fst
    have hdecomp : y = ⟨y.fst, v⟩ + CentralExt.inrLinear (y.snd - v) :=
      CentralExt.ext (add_zero _).symm (by simp)
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hv)
      (Submodule.mem_sup_right ⟨y.snd - v, rfl⟩)
  -- Pick a complement `I` of `S ⊓ range inrLinear` inside `range inrLinear`.
  have hV_le_S : LinearMap.range (CentralExt.inrLinear (θ := θ.1)) ≤ S.toSubmodule := by
    by_contra hnot
    let Vsub : Submodule K (CentralExt θ.1) := LinearMap.range CentralExt.inrLinear
    let W : Submodule K Vsub := (S.toSubmodule ⊓ Vsub).comap Vsub.subtype
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let I : Submodule K (CentralExt θ.1) := W'.map Vsub.subtype
    have hI_le_V : I ≤ Vsub := Submodule.map_subtype_le Vsub W'
    have hI_le_Ann : I ≤ NonAssocAlgebra.annihilator K (CentralExt θ.1) := by
      intro y hy
      obtain ⟨v, rfl⟩ := hI_le_V hy
      rw [CentralExt.mem_annihilator_iff]; exact Submodule.zero_mem _
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      have hW'_bot : W' = ⊥ :=
        (Submodule.map_injective_of_injective Vsub.injective_subtype).eq_iff.mp
          (hbot.trans (Submodule.map_bot _).symm)
      have hW_top : W = ⊤ := by
        have hcod := codisjoint_iff.mp hW'.2
        rw [hW'_bot, sup_bot_eq] at hcod; exact hcod
      apply hnot
      intro y hyV
      have hyW : (⟨y, hyV⟩ : Vsub) ∈ W := hW_top.symm ▸ Submodule.mem_top
      exact hyW.1
    have hcompl : IsCompl S.toSubmodule I := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff, eq_bot_iff]
        intro y ⟨hyS, hyI⟩
        obtain ⟨⟨z, hzV⟩, hzW', rfl⟩ := hyI
        have hzW : (⟨z, hzV⟩ : Vsub) ∈ W := ⟨hyS, hzV⟩
        have hz0 : (⟨z, hzV⟩ : Vsub) = 0 :=
          (Submodule.mem_bot K).mp ((disjoint_iff.mp hW'.1) ▸ ⟨hzW, hzW'⟩)
        exact (Submodule.mem_bot K).mpr (congrArg Subtype.val hz0)
      · rw [codisjoint_iff, eq_top_iff]
        intro y _
        have hsup : y ∈ S.toSubmodule ⊔ Vsub := hS_sup_V.symm ▸ Submodule.mem_top
        obtain ⟨s, hs, v, hvV, rfl⟩ := Submodule.mem_sup.mp hsup
        have hv_sup : (⟨v, hvV⟩ : Vsub) ∈ W ⊔ W' :=
          (codisjoint_iff.mp hW'.2).symm ▸ Submodule.mem_top
        obtain ⟨⟨w, hwV⟩, hwW, ⟨w', hw'V⟩, hw'W', hww'⟩ := Submodule.mem_sup.mp hv_sup
        have hv_eq : v = w + w' := (congrArg Subtype.val hww').symm
        rw [hv_eq, ← add_assoc]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (S.toSubmodule.add_mem hs hwW.1))
          (Submodule.mem_sup_right ⟨⟨w', hw'V⟩, hw'W', rfl⟩)
    exact hns ⟨S, I, hI_ne, hI_le_Ann, hcompl⟩
  -- Since `S ⊔ range inrLinear = ⊤` and `range inrLinear ≤ S`, we conclude `S = ⊤`!
  rw [eq_top_iff]
  intro y _
  have h1 : y ∈ S.toSubmodule ⊔ LinearMap.range (CentralExt.inrLinear (θ := θ.1)) :=
    hS_sup_V.symm ▸ Submodule.mem_top
  exact (sup_le le_rfl hV_le_S) h1

/-- **Master inductive reduction for one-generated nilpotent bicommutative algebras**:
every finite-dimensional one-generated nilpotent bicommutative `K`-algebra `A` with
`2 ≤ finrank K A` has `1 ≤ s := finrank K (annihilator K A) < finrank K A`, its annihilator
quotient `A' = QuotAnn K A` is a `(finrank K A - s)`-dimensional one-generated nilpotent
bicommutative algebra, and `A` is isomorphic to a non-split central extension
`CentralExt (piCocycle θs).1` of `A'` by `Fin s → K` for a linearly independent family
`θs : Fin s → Z²(A', K)` in `T_s(A')`. -/
theorem exists_nonSplit_centralExt_of_isOneGenerated_isNilpotent [BicommutativeRing A]
    [Module.Finite K A]
    (hdim : 2 ≤ Module.finrank K A)
    (hgen : NonAssocAlgebra.IsOneGenerated K A)
    (hnil : NonAssocAlgebra.IsNilpotent K A) :
    let s := Module.finrank K (NonAssocAlgebra.annihilator K A)
    1 ≤ s ∧ s < Module.finrank K A ∧
      ∃ (θs : Fin s → cocycleSubmodule K (NonAssocAlgebra.QuotAnn K A) K)
        (hli : LinearIndependent K (fun i ↦ mkCohomology K _ K (θs i))),
        cocycleSubspace θs hli ∈ admissibleGrassmannian K (NonAssocAlgebra.QuotAnn K A) s ∧
          Nonempty (A ≃ₙₐ[K] CentralExt (piCocycle θs).1) := by
  intro s
  have hNontriv : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (M := A) (by omega)
  have hAnn_ne : NonAssocAlgebra.annihilator K A ≠ ⊥ :=
    annihilator_ne_bot_of_isNilpotent hNontriv hnil
  have hs_pos : 1 ≤ s := by
    have : 0 < Module.finrank K (NonAssocAlgebra.annihilator K A) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hAnn_ne)
    exact this
  -- `A² ≠ ⊥`, because if `A² = ⊥`, then `adjoin {x} = span {x}` has dimension `≤ 1 < 2`.
  have hsq_ne : NonAssocAlgebra.squareSubmodule K A ≠ ⊥ := by
    intro hsq
    obtain ⟨x, hx⟩ := hgen
    have hadj_le : (NonUnitalAlgebra.adjoin K ({x} : Set A)).toSubmodule ≤
        Submodule.span K ({x} : Set A) := by
      let T : NonUnitalSubalgebra K A :=
        { toSubmodule := Submodule.span K ({x} : Set A)
          mul_mem' := fun {y z} _ _ ↦ by
            have h0 : y * z = 0 :=
              (Submodule.mem_bot K).mp (hsq ▸ NonAssocAlgebra.mul_mem_squareSubmodule y z)
            rw [h0]; exact Submodule.zero_mem _ }
      exact NonUnitalAlgebra.adjoin_le (S := T)
        (Set.singleton_subset_iff.mpr (Submodule.subset_span rfl))
    have htop_le : (⊤ : Submodule K A) ≤ Submodule.span K ({x} : Set A) := by
      intro z _; exact hadj_le (by rw [hx]; trivial)
    have hle1 : Module.finrank K A ≤ 1 := by
      calc Module.finrank K A = Module.finrank K (⊤ : Submodule K A) := (finrank_top K A).symm
        _ ≤ Module.finrank K (Submodule.span K ({x} : Set A)) := Submodule.finrank_mono htop_le
        _ ≤ 1 := (finrank_span_le_ncard ({x} : Set A) (Set.finite_singleton x)).trans_eq
          (Set.ncard_singleton x)
    omega
  have hs_lt : s < Module.finrank K A := by
    by_contra hge
    have hle : s ≤ Module.finrank K A := Submodule.finrank_le _
    have heq : s = Module.finrank K A := by omega
    have htop : NonAssocAlgebra.annihilator K A = ⊤ := Submodule.eq_top_of_finrank_eq heq
    apply hsq_ne
    rw [eq_bot_iff, NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _
    have hxAnn : x ∈ NonAssocAlgebra.annihilator K A := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot]
    exact (NonAssocAlgebra.mem_annihilator_iff.mp hxAnn y).1
  -- Apply Lemma 1 to get `A ≃ₙₐ[K] CentralExt θ` over `QuotAnn K A` by `V = annihilator K A`.
  obtain ⟨θ, hθAnn, ⟨e⟩⟩ := exists_centralExt_equiv_quotAnn (K := K) (A := A)
  -- Choose a basis `b : Module.Basis (Fin s) K (annihilator K A)`.
  let b : Module.Basis (Fin s) K (NonAssocAlgebra.annihilator K A) :=
    Module.finBasisOfFinrankEq K (NonAssocAlgebra.annihilator K A) rfl
  let θs : Fin s → cocycleSubmodule K (NonAssocAlgebra.QuotAnn K A) K := coordCocycle b θ
  -- Build `CentralExt θ.1 ≃ₙₐ[K] CentralExt (piCocycle θs).1` via `b.equivFun`.
  let eCoord : CentralExt θ.1 ≃ₙₐ[K] CentralExt (piCocycle θs).1 :=
    { toFun := fun x ↦ ⟨x.fst, b.equivFun x.snd⟩
      invFun := fun y ↦ ⟨y.fst, b.equivFun.symm y.snd⟩
      left_inv := fun x ↦ CentralExt.ext rfl (b.equivFun.symm_apply_apply x.snd)
      right_inv := fun y ↦ CentralExt.ext rfl (b.equivFun.apply_symm_apply y.snd)
      map_add' := fun x y ↦ CentralExt.ext rfl (map_add b.equivFun _ _)
      map_smul' := fun c x ↦ CentralExt.ext rfl (map_smul b.equivFun _ _)
      map_mul' := fun x y ↦ CentralExt.ext rfl (funext fun i ↦ rfl) }
  -- Since `A` is one-generated, nilpotent, and `A² ≠ ⊥`, `A` has no annihilator component,
  -- hence `CentralExt θ.1` has no annihilator component, hence `[θs i]` are linearly independent!
  have hnsA : ¬ NonAssocAlgebra.HasAnnihilatorComponent K A :=
    NonAssocAlgebra.not_hasAnnihilatorComponent_of_isOneGenerated_of_isNilpotent hgen hnil hsq_ne
  have hnsExt : ¬ NonAssocAlgebra.HasAnnihilatorComponent K (CentralExt θ.1) := by
    rwa [← NonAssocAlgebra.hasAnnihilatorComponent_congr e]
  have hli : LinearIndependent K (fun i ↦ mkCohomology K _ K (θs i)) := by
    by_contra hdep
    exact hnsExt ((hasAnnihilatorComponent_centralExt_iff_not_linearIndependent b hθAnn).mpr hdep)
  have hT : cocycleSubspace θs hli ∈ admissibleGrassmannian K (NonAssocAlgebra.QuotAnn K A) s := by
    rw [mem_admissibleGrassmannian_iff, cocycleSubspace_submodule, subspaceAnnihilator_span,
      ← cocycleAnnihilator_eq_iInf_coordCocycle b θ]
    exact hθAnn
  exact ⟨hs_pos, hs_lt, θs, hli, hT, ⟨e.trans eCoord⟩⟩

end OneGeneratedExt

end NonAssocAlgebra.BicommutativeAlgebra
