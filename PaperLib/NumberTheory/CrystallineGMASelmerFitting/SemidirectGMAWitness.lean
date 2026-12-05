module

public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.UnramifiedCocyclePurity
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.SelmerFittingBound

/-!
# Concrete Semidirect Block GMA and Exact Cohomological Selmer Equivalence

This module constructs the canonical semidirect upper-triangular group
`UpperTriGroup R χ = R ⋊_χ H` for any commutative ring `R`, group `H`, and character
`χ : H →* Rˣ`, equips it with a canonical unit representation (faithful whenever `χ` is injective)
into the `1 × 1` block GMA `blockGMA (Fin 1) (Fin 1) ⊤ ⊥`, proves surjectivity of
`R[UpperTriGroup R χ] → A` whenever `χ(u₀) - 1` is a unit in `R`, and establishes an exact
`R`-linear equivalence `R ≃ₗ[R] selmerModule` for its canonical two-place cohomological Selmer
structure (locally split on the diagonal subgroup `H` and `R`-linear on the abelian normal subgroup
`R × {1}`), strictly under standard Lean axioms.

## Main declarations

* `UpperTriGroup`, `UpperTriGroup.diagHom`, `UpperTriGroup.normalHom`: the semidirect
  upper-triangular group `R ⋊_χ H` together with its diagonal (`H`) and abelian normal (`R × {1}`)
  subgroup embeddings.
* `UpperTriGroup.hBC_top_bot`, `UpperTriGroup.reducibilityIdeal_top_bot`, `UpperTriGroup.mkGMA`,
  `UpperTriGroup.gmaRep`: the canonical block-GMA representation `(b, u) ↦ [[1, b], [0, χ u]]`
  (faithful whenever `χ` is injective).
* `UpperTriGroup.monoidAlgebraLift_surjective`: surjectivity of `R[G] → A` when `IsUnit (χ u₀ - 1)`.
* `UpperTriGroup.normalScalarClassMap`, `UpperTriGroup.normalLinearH1`,
  `UpperTriGroup.normalEvalMap`: cohomological `R`-linearity submodule and evaluation functionals on
  `H¹(Multiplicative R, Ad|_N)`.
* `UpperTriGroup.UpperTriPlace`, `UpperTriGroup.upperTriHloc`, `UpperTriGroup.upperTriLoc`,
  `UpperTriGroup.upperTriSelmerStructure`, `UpperTriGroup.mem_upperTriSelmerModule_iff`:
  two-place cohomological Selmer system imposing local splitting on `diagHom` and `R`-linearity on
  `normalHom`.
* `UpperTriGroup.gmaCocycleClass_mem_upperTriSelmerStructure`,
  `UpperTriGroup.upperTriSelmerEquiv`: local purity and exact `R`-linear Selmer equivalence.
-/

namespace PaperLib.NumberTheory.CrystallineGMASelmerFitting

open _root_.NumberTheory _root_.NumberTheory.CrystallineGMASelmerFitting GaloisDeformation

/-- Semidirect upper-triangular Galois group `R ⋊_χ H` modeling `[[1, b], [0, χ u]]`, with
multiplication `(b₁, u₁) * (b₂, u₂) = (b₁ * χ(u₂) + b₂, u₁ * u₂)`. -/
@[ext]
public structure UpperTriGroup (R : Type*) [CommRing R] {H : Type*} [Group H]
    (χ : H →* Rˣ) where
  /-- Upper-right additive coordinate in `R`. -/
  upper : R
  /-- Lower-right inertial/diagonal character element in `H`. -/
  diag : H

namespace UpperTriGroup

/-- Pairing closure for `B = ⊤` and `C = ⊥` inside `R`. -/
public theorem hBC_top_bot (R : Type*) [CommRing R] :
    ∀ b ∈ (⊤ : Submodule R R), ∀ c ∈ (⊥ : Submodule R R),
      b * c ∈ Set.range (algebraMap R R) := fun _ _ c hc ↦ by
  rw [(Submodule.mem_bot R).mp hc, mul_zero]; exact ⟨0, map_zero _⟩

/-- The reducibility ideal of `(⊤, ⊥)` in `R` is `⊥`. -/
public theorem reducibilityIdeal_top_bot (R : Type*) [CommRing R] :
    reducibilityIdeal (⊤ : Submodule R R) (⊥ : Submodule R R) ≤ (⊥ : Ideal R) := by
  rw [reducibilityIdeal_def, Submodule.mul_bot]
  intro r hr
  exact hr

section GroupAPI
variable {R H : Type*} [CommRing R] [Group H] {χ : H →* Rˣ}

public instance instGroup : Group (UpperTriGroup R χ) where
  mul x y := ⟨x.upper * (χ y.diag : R) + y.upper, x.diag * y.diag⟩
  one := ⟨0, 1⟩
  inv x := ⟨-(x.upper * ((χ x.diag⁻¹ : Rˣ) : R)), x.diag⁻¹⟩
  mul_assoc x y z := UpperTriGroup.ext (by
    change (x.upper * (χ y.diag : R) + y.upper) * (χ z.diag : R) + z.upper =
      x.upper * (χ (y.diag * z.diag) : R) + (y.upper * (χ z.diag : R) + z.upper)
    rw [map_mul, Units.val_mul]; ring) (mul_assoc _ _ _)
  one_mul x := UpperTriGroup.ext (by change 0 * (χ x.diag : R) + x.upper = x.upper; ring)
    (one_mul _)
  mul_one x := UpperTriGroup.ext (by
    change x.upper * (χ 1 : R) + 0 = x.upper; rw [map_one]; simp) (mul_one _)
  inv_mul_cancel x := UpperTriGroup.ext (by
    change -(x.upper * (χ x.diag⁻¹ : R)) * (χ x.diag : R) + x.upper = 0
    have hmul : (χ x.diag⁻¹ : R) * (χ x.diag : R) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    calc -(x.upper * (χ x.diag⁻¹ : R)) * (χ x.diag : R) + x.upper
        = -(x.upper * ((χ x.diag⁻¹ : R) * (χ x.diag : R))) + x.upper := by ring
      _ = 0 := by rw [hmul]; ring) (inv_mul_cancel _)

@[simp, grind =] public theorem upper_one : (1 : UpperTriGroup R χ).upper = 0 := rfl

@[simp, grind =] public theorem diag_one : (1 : UpperTriGroup R χ).diag = 1 := rfl

@[simp, grind =] public theorem upper_mul (x y : UpperTriGroup R χ) :
    (x * y).upper = x.upper * (χ y.diag : R) + y.upper := rfl

@[simp, grind =] public theorem diag_mul (x y : UpperTriGroup R χ) :
    (x * y).diag = x.diag * y.diag := rfl

@[simp, grind =] public theorem upper_inv (x : UpperTriGroup R χ) :
    x⁻¹.upper = -(x.upper * (χ x.diag⁻¹ : R)) := rfl

@[simp, grind =] public theorem diag_inv (x : UpperTriGroup R χ) : x⁻¹.diag = x.diag⁻¹ := rfl

/-- Canonical embedding of the inertial/diagonal subgroup `H ↪ UpperTriGroup R χ`. -/
@[expose] public def diagHom : H →* UpperTriGroup R χ where
  toFun u := ⟨0, u⟩
  map_one' := rfl
  map_mul' _ _ := UpperTriGroup.ext (by simp) rfl

@[simp, grind =] public theorem diagHom_upper (u : H) : (diagHom (χ := χ) u).upper = 0 := rfl

@[simp, grind =] public theorem diagHom_diag (u : H) : (diagHom (χ := χ) u).diag = u := rfl

/-- Canonical embedding of the abelian normal subgroup `R × {1} ↪ UpperTriGroup R χ`. -/
@[expose] public def normalHom : Multiplicative R →* UpperTriGroup R χ where
  toFun r := ⟨Multiplicative.toAdd r, 1⟩
  map_one' := rfl
  map_mul' r₁ r₂ := UpperTriGroup.ext (by
    change Multiplicative.toAdd (r₁ * r₂) = Multiplicative.toAdd r₁ * (χ 1 : R) +
      Multiplicative.toAdd r₂
    rw [map_one, Units.val_one, mul_one, toAdd_mul]) (mul_one 1).symm

@[simp, grind =] public theorem normalHom_upper (r : Multiplicative R) :
    (normalHom (χ := χ) r).upper = Multiplicative.toAdd r := rfl

@[simp, grind =] public theorem normalHom_diag (r : Multiplicative R) :
    (normalHom (χ := χ) r).diag = 1 := rfl

/-- Construct an element of `blockGMA (Fin 1) (Fin 1) ⊤ ⊥` from entries `(a, b, d)`. -/
@[expose] public def mkGMA (a b d : R) :
    blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R) (hBC_top_bot R) :=
  ⟨Matrix.of fun p q ↦ match p, q with
    | .inl _, .inl _ => a
    | .inl _, .inr _ => b
    | .inr _, .inl _ => 0
    | .inr _, .inr _ => d,
   ⟨fun _ _ ↦ ⟨a, rfl⟩, fun _ _ ↦ trivial, fun _ _ ↦ Submodule.zero_mem _,
    fun _ _ ↦ ⟨d, rfl⟩⟩⟩

@[simp, grind =] public theorem mkGMA_val_inl_inl (a b d : R) (i j : Fin 1) :
    (mkGMA a b d : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (Sum.inl i) (Sum.inl j) = a := rfl

@[simp, grind =] public theorem mkGMA_val_inl_inr (a b d : R) (i j : Fin 1) :
    (mkGMA a b d : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (Sum.inl i) (Sum.inr j) = b := rfl

@[simp, grind =] public theorem mkGMA_val_inr_inl (a b d : R) (i j : Fin 1) :
    (mkGMA a b d : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =] public theorem mkGMA_val_inr_inr (a b d : R) (i j : Fin 1) :
    (mkGMA a b d : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (Sum.inr i) (Sum.inr j) = d := rfl

/-- Canonical representation `UpperTriGroup R χ →* (blockGMA (Fin 1) (Fin 1) ⊤ ⊥)ˣ` sending
`(b, u) ↦ [[1, b], [0, χ(u)]]` (faithful whenever `χ` is injective). -/
public def gmaRep :
    UpperTriGroup R χ →*
      (blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R) (hBC_top_bot R))ˣ where
  toFun g :=
    { val := mkGMA 1 g.upper (χ g.diag : R)
      inv := mkGMA 1 (-(g.upper * (χ g.diag⁻¹ : R))) (χ g.diag⁻¹ : R)
      val_inv := by
        apply Subtype.ext; ext p q; rcases p with i | i <;> rcases q with j | j <;>
          rw [Fin.eq_zero i, Fin.eq_zero j] <;> simp [mkGMA, Matrix.mul_apply, Fintype.sum_sum_type]
      inv_val := by
        apply Subtype.ext; ext p q; rcases p with i | i <;> rcases q with j | j <;>
          rw [Fin.eq_zero i, Fin.eq_zero j] <;> simp [mkGMA, Matrix.mul_apply,
            Fintype.sum_sum_type] }
  map_one' := by
    apply Units.ext; apply Subtype.ext; ext p q; rcases p with i | i <;> rcases q with j | j <;>
      rw [Fin.eq_zero i, Fin.eq_zero j] <;> simp [mkGMA]
  map_mul' g₁ g₂ := by
    apply Units.ext; apply Subtype.ext; ext p q; rcases p with i | i <;> rcases q with j | j <;>
      rw [Fin.eq_zero i, Fin.eq_zero j] <;>
      simp [mkGMA, Matrix.mul_apply, Fintype.sum_sum_type, map_mul, Units.val_mul, add_comm]

@[simp, grind =] public theorem coe_gmaRep (g : UpperTriGroup R χ) :
    (gmaRep (χ := χ) g :
      blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R) (hBC_top_bot R)) =
      mkGMA 1 g.upper (χ g.diag : R) := by
  simp [gmaRep]

/-- Surjectivity of `R[UpperTriGroup R χ] → blockGMA (Fin 1) (Fin 1) ⊤ ⊥` whenever there exists
`u₀ ∈ H` such that `χ(u₀) - 1` is a unit in `R`. -/
public theorem monoidAlgebraLift_surjective (u₀ : H) (hu₀ : IsUnit ((χ u₀ : R) - 1)) :
    Function.Surjective
      (MonoidAlgebra.lift R
        (blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R) (hBC_top_bot R))
        (UpperTriGroup R χ)
        ((Units.coeHom _).comp (gmaRep (χ := χ)))) := by
  obtain ⟨w, hw⟩ := hu₀
  set L := MonoidAlgebra.lift R
    (blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R) (hBC_top_bot R))
    (UpperTriGroup R χ) ((Units.coeHom _).comp (gmaRep (χ := χ)))
  intro x
  let a : R := x.1 (.inl 0) (.inl 0); let b : R := x.1 (.inl 0) (.inr 0)
  let d : R := x.1 (.inr 0) (.inr 0)
  let e12 : MonoidAlgebra R (UpperTriGroup R χ) :=
    MonoidAlgebra.single ⟨1, 1⟩ 1 - MonoidAlgebra.single (1 : UpperTriGroup R χ) 1
  let e22 : MonoidAlgebra R (UpperTriGroup R χ) :=
    (↑w⁻¹ : R) • (MonoidAlgebra.single ⟨0, u₀⟩ 1 - MonoidAlgebra.single (1 : UpperTriGroup R χ) 1)
  let e11 : MonoidAlgebra R (UpperTriGroup R χ) :=
    MonoidAlgebra.single (1 : UpperTriGroup R χ) 1 - e22
  refine ⟨a • e11 + b • e12 + d • e22, ?_⟩
  have h12 : L e12 = mkGMA 0 1 0 := by
    apply Subtype.ext; ext p q; rcases p with i | i <;> rcases q with j | j <;>
      rw [Fin.eq_zero i, Fin.eq_zero j] <;> simp [L, e12, mkGMA, gmaRep, MonoidAlgebra.lift_single]
  have h22 : L e22 = mkGMA 0 0 1 := by
    have hinv : (↑w⁻¹ : R) * ((χ u₀ : R) - 1) = 1 := by rw [← hw]; exact w.inv_val
    apply Subtype.ext; ext p q; rcases p with i | i <;> rcases q with j | j <;>
      rw [Fin.eq_zero i, Fin.eq_zero j] <;>
      simp [L, e22, mkGMA, gmaRep, MonoidAlgebra.lift_single, hinv]
  have h11 : L e11 = mkGMA 1 0 0 := by
    have hL1 : L (MonoidAlgebra.single (1 : UpperTriGroup R χ) 1) = mkGMA 1 0 1 := by
      apply Subtype.ext; ext p' q'; rcases p' with i | i <;> rcases q' with j | j <;>
        rw [Fin.eq_zero i, Fin.eq_zero j] <;> simp [L, mkGMA, gmaRep, MonoidAlgebra.lift_single]
    rw [show L e11 = mkGMA 1 0 1 - mkGMA 0 0 1 by simp only [e11, map_sub, hL1, h22]]
    apply Subtype.ext; ext p q; rcases p with i | i <;> rcases q with j | j <;>
      rw [Fin.eq_zero i, Fin.eq_zero j] <;> simp [mkGMA]
  apply Subtype.ext; ext p q
  have hx0 : x.1 (.inr 0) (.inl 0) = 0 := (Submodule.mem_bot R).mp (x.2.2.2.1 0 0)
  rw [show L (a • e11 + b • e12 + d • e22) =
      a • mkGMA 1 0 0 + b • mkGMA 0 1 0 + d • mkGMA 0 0 1 by
    rw [map_add, map_add, map_smul, map_smul, map_smul, h11, h12, h22]]
  rcases p with i | i <;> rcases q with j | j <;>
    rw [Fin.eq_zero i, Fin.eq_zero j] <;> simp [mkGMA, a, b, d, hx0]

/-- Diagonal left representation of `gmaRep` is trivial (`1`). -/
public theorem diagLeftRep_apply (g : UpperTriGroup R χ) :
    (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
      (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)) g :
        Matrix (Fin 1) (Fin 1) R) 0 0 = 1 := by
  rw [coe_blockGMADiagLeftRep]
  simpa [gmaRep, mkGMA] using algebraMap_blockGMADiagLeft (gmaRep (χ := χ) g :
    blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R) (hBC_top_bot R)) 0 0

/-- Diagonal right representation of `gmaRep` is the character `χ(g.diag)`. -/
public theorem diagRightRep_apply (g : UpperTriGroup R χ) :
    (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
      (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)) g :
        Matrix (Fin 1) (Fin 1) R) 0 0 = (χ g.diag : R) := by
  rw [coe_blockGMADiagRightRep]
  simpa [gmaRep, mkGMA] using algebraMap_blockGMADiagRight (gmaRep (χ := χ) g :
    blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R) (hBC_top_bot R)) 0 0

/-- Upper-right block of `gmaRep` vanishes identically on `diagHom H`. -/
public theorem upperRight_diagHom_eq_zero (u : H) (i j : Fin 1) :
    blockGMAUpperRight (gmaRep (χ := χ) (diagHom (χ := χ) u) :
      blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R) (hBC_top_bot R)) i j = 0 :=
  Subtype.ext (by rw [coe_blockGMAUpperRight]; rfl)

end GroupAPI

private def liftCohomEval {R G M N : Type*} [Ring R] [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    [AddCommGroup N] [Module R N]
    (f : oneCocycleSubmodule R G M →ₗ[R] N)
    (hf : ∀ c : oneCocycleSubmodule R G M, c.1 ∈ oneCoboundarySubmodule R G M → f c = 0) :
    FirstCohomology G M →ₗ[R] N :=
  Submodule.liftQ ((oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype) f
    (fun c hc ↦ LinearMap.mem_ker.mpr (hf c hc))

private lemma liftCohomEval_apply_mk {R G M N : Type*} [Ring R] [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    [AddCommGroup N] [Module R N]
    (f : oneCocycleSubmodule R G M →ₗ[R] N)
    (hf : ∀ c : oneCocycleSubmodule R G M, c.1 ∈ oneCoboundarySubmodule R G M → f c = 0)
    (c : oneCocycleSubmodule R G M) :
    liftCohomEval f hf (firstCohomologyLinearMk R G M c) = f c := rfl

section NormalCohomology
universe u
variable {R H : Type u} [CommRing R] [Group H] {χ : H →* Rˣ}

private lemma normal_smul_adjoint (r : R)
    (X : BlockGMAAdjoint
      (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
        (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
      (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
        (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R) :
    (⟨r, 1⟩ : UpperTriGroup R χ) • X = X := by
  apply BlockGMAAdjoint.ext; ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, BlockGMAAdjoint.toMatrix_smul_group]
  have h1 : (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
      (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)) ⟨r, 1⟩ :
        Matrix (Fin 1) (Fin 1) R) = 1 := by
    ext p q; rw [Fin.eq_zero p, Fin.eq_zero q, diagLeftRep_apply]; rfl
  have h2 : blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
      (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)) ⟨r, 1⟩ = 1 := by
    apply Units.ext; ext p q; rw [Fin.eq_zero p, Fin.eq_zero q, diagRightRep_apply]; simp
  rw [h1, h2, inv_one]
  simp [matMulRight_apply, matMulLeft_apply, Finset.univ_unique, Fin.default_eq_zero]

private lemma normalHom_smul_pullback (r : Multiplicative R)
    (X : PullbackAction (normalHom (χ := χ))
      (BlockGMAAdjoint
        (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
          (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
        (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
          (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R)) :
    r • X = X :=
  PullbackAction.ext (normal_smul_adjoint (χ := χ) (Multiplicative.toAdd r) X.val)

private noncomputable def normalScalarCocycle :
    R →ₗ[R]
      oneCocycleSubmodule R (Multiplicative R)
        (PullbackAction (normalHom (χ := χ))
          (BlockGMAAdjoint
            (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
            (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R)) where
  toFun a :=
    ⟨fun r ↦ PullbackAction.of
      (BlockGMAAdjoint.ofMatrix (Matrix.of fun _ _ ↦ Multiplicative.toAdd r * a)),
     fun r₁ r₂ ↦ by
      rw [normalHom_smul_pullback (χ := χ) r₁]
      apply PullbackAction.ext; apply BlockGMAAdjoint.ext; ext i j
      rw [PullbackAction.val_add, BlockGMAAdjoint.toMatrix_add, Matrix.add_apply]
      change Multiplicative.toAdd (r₁ * r₂) * a =
        Multiplicative.toAdd r₁ * a + Multiplicative.toAdd r₂ * a
      rw [toAdd_mul, add_mul]⟩
  map_add' a b := by
    apply Subtype.ext; funext r
    apply PullbackAction.ext; apply BlockGMAAdjoint.ext; ext i j
    change Multiplicative.toAdd r * (a + b) =
      Multiplicative.toAdd r * a + Multiplicative.toAdd r * b
    rw [mul_add]
  map_smul' s a := by
    apply Subtype.ext; funext r
    apply PullbackAction.ext; apply BlockGMAAdjoint.ext; ext i j
    change Multiplicative.toAdd r * (s * a) = s * (Multiplicative.toAdd r * a)
    ring

/-- Canonical `R`-linear embedding `R →ₗ[R] H¹(Multiplicative R, Ad|_N)` sending `a ∈ R` to the
`1`-cocycle class `r ↦ r * a` on the abelian normal subgroup `N = R × {1}`. -/
public noncomputable def normalScalarClassMap :
    R →ₗ[R]
      FirstCohomology (Multiplicative R)
        (PullbackAction (normalHom (χ := χ))
          (BlockGMAAdjoint
            (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
            (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R)) :=
  (firstCohomologyLinearMk R (Multiplicative R) _).comp (normalScalarCocycle (R := R) (χ := χ))

/-- The `R`-submodule of `R`-linear cohomology classes inside `H¹(Multiplicative R, Ad|_N)`, defined
as the image of `normalScalarClassMap`. -/
public noncomputable def normalLinearH1 :
    Submodule R
      (FirstCohomology (Multiplicative R)
        (PullbackAction (normalHom (χ := χ))
          (BlockGMAAdjoint
            (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
            (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R))) :=
  LinearMap.range (normalScalarClassMap (R := R) (χ := χ))

private noncomputable def normalEvalCocycle (r : R) :
    oneCocycleSubmodule R (Multiplicative R)
        (PullbackAction (normalHom (χ := χ))
          (BlockGMAAdjoint
            (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
            (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R)) →ₗ[R]
      R where
  toFun c := (c.1 (Multiplicative.ofAdd r)).val.toMatrix 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Because the abelian normal subgroup `N = R × {1}` acts trivially on the adjoint module, every
`1`-coboundary on `N` vanishes identically, so evaluation at `r ∈ R` yields a well-defined
`R`-linear functional `H¹(Multiplicative R, Ad|_N) →ₗ[R] R`. -/
public noncomputable def normalEvalMap (r : R) :
    FirstCohomology (Multiplicative R)
        (PullbackAction (normalHom (χ := χ))
          (BlockGMAAdjoint
            (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
            (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R)) →ₗ[R]
      R :=
  liftCohomEval (normalEvalCocycle (R := R) (χ := χ) r) fun c hc ↦ by
    rw [mem_oneCoboundarySubmodule_iff] at hc
    obtain ⟨X, hX⟩ := hc
    have hr := congrFun hX (Multiplicative.ofAdd r)
    have h0 : c.1 (Multiplicative.ofAdd r) = 0 := by
      rw [← hr, principalOneCoboundary_apply, normalHom_smul_pullback (χ := χ), sub_self]
    change (c.1 (Multiplicative.ofAdd r)).val.toMatrix 0 0 = 0
    rw [h0, PullbackAction.val_zero, BlockGMAAdjoint.toMatrix_zero]; rfl

/-- Evaluation formula for `normalEvalMap` on an explicit `1`-cocycle class. -/
public theorem normalEvalMap_apply_mk (r : R)
    (c : oneCocycleSubmodule R (Multiplicative R)
      (PullbackAction (normalHom (χ := χ))
        (BlockGMAAdjoint
          (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
            (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
          (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
            (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R))) :
    normalEvalMap (R := R) (χ := χ) r (firstCohomologyLinearMk R (Multiplicative R) _ c) =
      (c.1 (Multiplicative.ofAdd r)).val.toMatrix 0 0 := by
  rw [normalEvalMap, liftCohomEval_apply_mk]; rfl

/-- Evaluating `normalScalarClassMap a` at `r` returns `r * a`. -/
@[simp] public theorem normalEvalMap_normalScalarClassMap (r a : R) :
    normalEvalMap (R := R) (χ := χ) r (normalScalarClassMap (R := R) (χ := χ) a) = r * a := by
  rw [normalScalarClassMap, LinearMap.comp_apply, normalEvalMap_apply_mk]
  rfl

/-- Every class `y ∈ normalLinearH1` is uniquely determined by `normalEvalMap 1 y` and satisfies
`normalEvalMap r y = r * normalEvalMap 1 y`. -/
public theorem normalEvalMap_eq_mul_of_mem_normalLinearH1
    {y : FirstCohomology (Multiplicative R)
      (PullbackAction (normalHom (χ := χ))
        (BlockGMAAdjoint
          (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
            (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
          (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
            (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R))}
    (hy : y ∈ normalLinearH1 (R := R) (χ := χ)) (r : R) :
    normalEvalMap (R := R) (χ := χ) r y = r * normalEvalMap (R := R) (χ := χ) 1 y := by
  obtain ⟨a, rfl⟩ := hy
  simp

end NormalCohomology

/-- The two local places of the canonical cohomological Selmer system on `UpperTriGroup R χ`:
- `diag`: restriction to the diagonal/inertial subgroup `H` (locally split / unramified),
- `normal`: restriction to the abelian normal subgroup `R × {1}` (`R`-linear cocycle classes). -/
public inductive UpperTriPlace : Type
  | diag
  | normal
  deriving DecidableEq

/-- Two-place cohomological Selmer target family on `UpperTriGroup R χ`:
- at `.diag`: `H¹(H, Ad|_H)` (restriction to the diagonal subgroup `H`),
- at `.normal`: `H¹(Multiplicative R, Ad|_N)` (restriction to the abelian normal subgroup
  `R × {1}`). -/
@[expose] public def upperTriHloc.{u} (R : Type u) [CommRing R] {H : Type u} [Group H]
    (χ : H →* Rˣ) : UpperTriPlace → Type u
  | .diag => FirstCohomology H
      (PullbackAction (diagHom (χ := χ))
        (BlockGMAAdjoint
          (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
            (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
          (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
            (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R))
  | .normal => FirstCohomology (Multiplicative R)
      (PullbackAction (normalHom (χ := χ))
        (BlockGMAAdjoint
          (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
            (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
          (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
            (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R))

public noncomputable instance instAddCommMonoidUpperTriHloc.{u} {R H : Type u} [CommRing R]
    [Group H] {χ : H →* Rˣ} (v : UpperTriPlace) :
    AddCommMonoid (upperTriHloc R χ v) :=
  match v with
  | .diag => inferInstanceAs (AddCommMonoid (FirstCohomology _ _))
  | .normal => inferInstanceAs (AddCommMonoid (FirstCohomology _ _))

public noncomputable instance instModuleUpperTriHloc.{u} {R H : Type u} [CommRing R] [Group H]
    {χ : H →* Rˣ} (v : UpperTriPlace) : Module R (upperTriHloc R χ v) :=
  match v with
  | .diag => inferInstanceAs (Module R (FirstCohomology _ _))
  | .normal => inferInstanceAs (Module R (FirstCohomology _ _))

/-- Local restriction maps for the two-place cohomological Selmer system on `UpperTriGroup R χ`. -/
public noncomputable def upperTriLoc.{u} (R : Type u) [CommRing R] {H : Type u} [Group H]
    (χ : H →* Rˣ) :
    ∀ v : UpperTriPlace,
      FirstCohomology (UpperTriGroup R χ)
          (BlockGMAAdjoint
            (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
            (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
              (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R) →ₗ[R]
        upperTriHloc R χ v
  | .diag => cohomPullbackLinearMap R (diagHom (χ := χ)) _
  | .normal => cohomPullbackLinearMap R (normalHom (χ := χ)) _

@[simp] public theorem upperTriLoc_diag.{u} (R : Type u) [CommRing R] {H : Type u} [Group H]
    (χ : H →* Rˣ) : upperTriLoc R χ .diag = cohomPullbackLinearMap R (diagHom (χ := χ)) _ := by
  unfold upperTriLoc; rfl

@[simp] public theorem upperTriLoc_normal.{u} (R : Type u) [CommRing R] {H : Type u} [Group H]
    (χ : H →* Rˣ) :
    upperTriLoc R χ .normal = cohomPullbackLinearMap R (normalHom (χ := χ)) _ := by
  unfold upperTriLoc; rfl

/-- Two-place cohomological Selmer structure on `UpperTriGroup R χ`: locally split on `diagHom`
(`⊥ ≤ H¹(H, Ad|_H)`) and `R`-linear on `normalHom` (`normalLinearH1 ≤ H¹(N, Ad|_N)`). -/
public noncomputable def upperTriSelmerStructure.{u} (R : Type u) [CommRing R] {H : Type u}
    [Group H] (χ : H →* Rˣ) : LinearSelmerStructure R (upperTriHloc R χ) where
  localCond
  | .diag => ⊥
  | .normal => normalLinearH1 (R := R) (χ := χ)

@[simp] public theorem upperTriSelmerStructure_localCond_diag.{u} (R : Type u) [CommRing R]
    {H : Type u} [Group H] (χ : H →* Rˣ) :
    (upperTriSelmerStructure R χ).localCond .diag = ⊥ := by
  unfold upperTriSelmerStructure; rfl

@[simp] public theorem upperTriSelmerStructure_localCond_normal.{u} (R : Type u) [CommRing R]
    {H : Type u} [Group H] (χ : H →* Rˣ) :
    (upperTriSelmerStructure R χ).localCond .normal = normalLinearH1 (R := R) (χ := χ) := by
  unfold upperTriSelmerStructure; rfl

section SelmerEquivalence
universe u
variable {R H : Type u} [CommRing R] [Group H] {χ : H →* Rˣ}

/-- A cohomology class on `UpperTriGroup R χ` lies in the two-place Selmer module if and only if
it is unramified (locally split) along `diagHom` and its restriction along `normalHom` lies in
`normalLinearH1`. -/
public theorem mem_upperTriSelmerModule_iff
    {x : FirstCohomology (UpperTriGroup R χ)
      (BlockGMAAdjoint
        (blockGMADiagLeftRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
          (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)))
        (blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
          (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))) R)} :
    x ∈ selmerModule (upperTriLoc R χ) (upperTriSelmerStructure R χ) ↔
      x ∈ unramifiedH1 R (diagHom (χ := χ)) _ ∧
        cohomPullbackLinearMap R (normalHom (χ := χ)) _ x ∈ normalLinearH1 (R := R) (χ := χ) := by
  rw [mem_selmerModule_iff]
  constructor
  · intro hx
    exact ⟨(mem_unramifiedH1_iff (R := R)).mpr ((Submodule.mem_bot R).mp (hx .diag)), hx .normal⟩
  · rintro ⟨hdiag, hnorm⟩ v
    cases v
    · exact (Submodule.mem_bot R).mpr ((mem_unramifiedH1_iff (R := R)).mp hdiag)
    · exact hnorm

/-- Every GMA extension class of `UpperTriGroup R χ` satisfies both local conditions of
`upperTriSelmerStructure R χ`. -/
public theorem gmaCocycleClass_mem_upperTriSelmerStructure
    (φ : (⊤ : Submodule R R) →ₗ[R] R) (v : UpperTriPlace) :
    upperTriLoc R χ v
        (gmaCocycleClass (S := R) R Function.injective_id (reducibilityIdeal_top_bot R)
          (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ)) φ) ∈
      (upperTriSelmerStructure R χ).localCond v := by
  cases v
  · rw [upperTriLoc_diag, upperTriSelmerStructure_localCond_diag, Submodule.mem_bot]
    change cohomPullbackLinearMap R (diagHom (χ := χ)) _ _ = 0
    rw [← mem_unramifiedH1_iff (R := R)]
    exact gmaCocycleClass_mem_unramifiedH1_of_upperRight_zero
      (R := R) (K := R) (S := R) (ι := diagHom (χ := χ)) (M := R)
      Function.injective_id (reducibilityIdeal_top_bot R) (fun _ hr ↦ (Submodule.mem_bot R).mp hr)
      (gmaRep (χ := χ)) φ (fun u ↦ Matrix.ext fun i j ↦ upperRight_diagHom_eq_zero (χ := χ) u i j)
  · rw [upperTriLoc_normal, upperTriSelmerStructure_localCond_normal]
    refine ⟨φ ⟨1, trivial⟩, ?_⟩
    let hIk : ∀ s ∈ (⊥ : Ideal R), algebraMap R R s = 0 := fun _ hs ↦ (Submodule.mem_bot R).mp hs
    let c0 : oneCocycleSubmodule R (UpperTriGroup R χ) _ :=
      ⟨gmaCocycle (S := R) Function.injective_id (reducibilityIdeal_top_bot R) hIk (gmaRep (χ := χ))
        φ, isOneCocycle_gmaCocycle Function.injective_id (reducibilityIdeal_top_bot R) hIk
        (gmaRep (χ := χ)) φ⟩
    change firstCohomologyLinearMk R (Multiplicative R) _
        (normalScalarCocycle (R := R) (χ := χ) (φ ⟨1, trivial⟩)) =
      cohomPullbackLinearMap R (normalHom (χ := χ)) _
        (firstCohomologyLinearMk R (UpperTriGroup R χ) _ c0)
    rw [cohomPullbackLinearMap_apply_mk]
    congr 1
    apply Subtype.ext; funext r
    apply PullbackAction.ext; apply BlockGMAAdjoint.ext; ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, cocyclePullbackLinearMap_apply_val]
    have hval : (c0.1 ⟨Multiplicative.toAdd r, 1⟩).toMatrix 0 0 =
        φ ⟨Multiplicative.toAdd r, trivial⟩ := by
      rw [show c0.1 ⟨Multiplicative.toAdd r, 1⟩ =
        gmaCocycle (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
          hIk (gmaRep (χ := χ)) φ ⟨Multiplicative.toAdd r, 1⟩ from rfl,
        toMatrix_gmaCocycle, matMulRight_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.map_apply]
      have h1 : blockGMADiagRightRep (S := R) Function.injective_id (reducibilityIdeal_top_bot R)
          hIk (gmaRep (χ := χ)) ⟨Multiplicative.toAdd r, 1⟩ = 1 := by
        apply Units.ext; ext p q; rw [Fin.eq_zero p, Fin.eq_zero q, diagRightRep_apply]; simp
      rw [h1, inv_one]; simp [Units.val_one]; congr 1
    change Multiplicative.toAdd r * φ ⟨1, trivial⟩ = (c0.1 ⟨Multiplicative.toAdd r, 1⟩).toMatrix 0 0
    rw [hval, show (⟨Multiplicative.toAdd r, trivial⟩ : (⊤ : Submodule R R)) =
      Multiplicative.toAdd r • ⟨1, trivial⟩ from Subtype.ext (by simp), map_smul, smul_eq_mul]

/-- **Exact Selmer Equivalence for `UpperTriGroup R χ`**: the GMA extension map identifies
`R ≃ₗ[R] selmerModule (upperTriLoc R χ) (upperTriSelmerStructure R χ)`, i.e. the `R`-linear
cocycle classes on `UpperTriGroup R χ` that split on `diagHom`. -/
public noncomputable def upperTriSelmerEquiv :
    R ≃ₗ[R] selmerModule (upperTriLoc R χ) (upperTriSelmerStructure R χ) := by
  let hIk : ∀ r ∈ (⊥ : Ideal R), algebraMap R R r = 0 := fun _ hr ↦ (Submodule.mem_bot R).mp hr
  let gmaMap : ((⊤ : Submodule R R) →ₗ[R] R) →ₗ[R]
      selmerModule (upperTriLoc R χ) (upperTriSelmerStructure R χ) :=
    gmaCocycleClassToSelmerSLinear Function.injective_id (reducibilityIdeal_top_bot R) hIk
      (gmaRep (χ := χ)) R (upperTriLoc R χ) (upperTriSelmerStructure R χ)
      (gmaCocycleClass_mem_upperTriSelmerStructure (χ := χ))
  let toFun : R →ₗ[R] selmerModule (upperTriLoc R χ) (upperTriSelmerStructure R χ) :=
    { toFun := fun a ↦ gmaMap (a • (⊤ : Submodule R R).subtype)
      map_add' := fun a b ↦ by rw [add_smul, map_add]
      map_smul' := fun r a ↦ by rw [smul_eq_mul, mul_smul, map_smul, RingHom.id_apply] }
  let invFun : selmerModule (upperTriLoc R χ) (upperTriSelmerStructure R χ) →ₗ[R] R :=
    ((normalEvalMap (R := R) (χ := χ) 1).comp
      (cohomPullbackLinearMap R (normalHom (χ := χ)) _)).comp
        (selmerModule (upperTriLoc R χ) (upperTriSelmerStructure R χ)).subtype
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · ext x
    have hx_diag : cohomPullbackLinearMap R (diagHom (χ := χ)) _ x.1 = 0 :=
      (Submodule.mem_bot R).mp ((mem_selmerModule_iff.mp x.2) .diag)
    have hx_norm : cohomPullbackLinearMap R (normalHom (χ := χ)) _ x.1 ∈
        normalLinearH1 (R := R) (χ := χ) :=
      (mem_selmerModule_iff.mp x.2) .normal
    obtain ⟨c, hc⟩ := firstCohomologyLinearMk_surjective (R := R) (G := UpperTriGroup R χ) x.1
    rw [← hc, cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists] at hx_diag
    obtain ⟨m, hm⟩ := hx_diag
    let X₀ := m.val
    let a : R := normalEvalMap (R := R) (χ := χ) 1
      (cohomPullbackLinearMap R (normalHom (χ := χ)) _ x.1)
    have hdiff : x.1 = firstCohomologyLinearMk R (UpperTriGroup R χ) _
        ⟨gmaCocycle (S := R) Function.injective_id (reducibilityIdeal_top_bot R) hIk
          (gmaRep (χ := χ)) (a • (⊤ : Submodule R R).subtype),
         isOneCocycle_gmaCocycle Function.injective_id (reducibilityIdeal_top_bot R) hIk
          (gmaRep (χ := χ)) (a • (⊤ : Submodule R R).subtype)⟩ := by
      rw [← hc, firstCohomologyLinearMk_apply, firstCohomologyLinearMk_apply,
        firstCohomologyMk_eq_iff, mem_oneCoboundaryAddSubgroup_iff]
      refine ⟨X₀, funext fun g ↦ ?_⟩
      have hgm : g = diagHom (χ := χ) g.diag * ⟨g.upper, 1⟩ := by
        apply UpperTriGroup.ext <;> simp
      have hcoc := c.2 (diagHom (χ := χ) g.diag) ⟨g.upper, 1⟩
      rw [← hgm] at hcoc
      have hdiag : c.1 (diagHom (χ := χ) g.diag) =
          diagHom (χ := χ) g.diag • X₀ - X₀ := by
        have h := congrArg PullbackAction.val (hm g.diag)
        simpa [cocyclePullbackLinearMap_def, PullbackAction.val_sub,
          PullbackAction.val_smul_group] using h
      have hact_g : g • X₀ = diagHom (χ := χ) g.diag • X₀ := by
        conv_lhs => rw [hgm]
        rw [mul_smul, normal_smul_adjoint (χ := χ)]
      have hlin : (c.1 ⟨g.upper, 1⟩).toMatrix 0 0 = g.upper * a := by
        have h3 := normalEvalMap_eq_mul_of_mem_normalLinearH1 (R := R) (χ := χ) hx_norm g.upper
        have hlhs : normalEvalMap (R := R) (χ := χ) g.upper
            (cohomPullbackLinearMap R (normalHom (χ := χ)) _ x.1) =
            (c.1 ⟨g.upper, 1⟩).toMatrix 0 0 := by
          rw [← hc, cohomPullbackLinearMap_apply_mk, normalEvalMap_apply_mk,
            cocyclePullbackLinearMap_apply_val]
          rfl
        rw [hlhs] at h3
        exact h3
      have hinv_r : ∀ h : UpperTriGroup R χ,
          (↑(blockGMADiagRightRep (S := R) Function.injective_id
            (reducibilityIdeal_top_bot R) hIk (gmaRep (χ := χ)) h)⁻¹ :
              Matrix (Fin 1) (Fin 1) R) 0 0 = (χ h.diag⁻¹ : R) := fun h ↦ by
        have hm0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) R ↦ M 0 0)
          (Units.inv_mul (blockGMADiagRightRep (S := R) Function.injective_id
            (reducibilityIdeal_top_bot R) hIk (gmaRep (χ := χ)) h))
        simp only [Matrix.mul_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, diagRightRep_apply] at hm0
        have hmul_inv : (χ h.diag : R) * (χ h.diag⁻¹ : R) = 1 := by
          rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        calc _ = _ * ((χ h.diag : R) * (χ h.diag⁻¹ : R)) := by rw [hmul_inv, mul_one]
          _ = (_ * (χ h.diag : R)) * (χ h.diag⁻¹ : R) := by ring
          _ = (χ h.diag⁻¹ : R) := by rw [hm0, one_mul]
      have hsec_eq : diagHom (χ := χ) g.diag • c.1 ⟨g.upper, 1⟩ =
          gmaCocycle (S := R) Function.injective_id (reducibilityIdeal_top_bot R) hIk
            (gmaRep (χ := χ)) (a • (⊤ : Submodule R R).subtype) g := by
        apply BlockGMAAdjoint.ext; ext i j
        rw [Fin.eq_zero i, Fin.eq_zero j, BlockGMAAdjoint.toMatrix_smul_group, toMatrix_gmaCocycle]
        simp only [matMulRight_apply, matMulLeft_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.map_apply]
        rw [diagLeftRep_apply, hinv_r, hinv_r, diagHom_diag, hlin, one_smul]
        have hUR : (blockGMAUpperRight (gmaRep (χ := χ) g :
            blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R)
              (hBC_top_bot R)) 0 0 : R) = g.upper := by rw [coe_blockGMAUpperRight]; rfl
        change (χ g.diag⁻¹ : R) * (g.upper * a) =
          (χ g.diag⁻¹ : R) * (a * (blockGMAUpperRight (gmaRep (χ := χ) g :
            blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R)
              (hBC_top_bot R)) 0 0 : R))
        rw [hUR]; ring
      change g • X₀ - X₀ = c.1 g - gmaCocycle (S := R) Function.injective_id
        (reducibilityIdeal_top_bot R) hIk (gmaRep (χ := χ)) (a • (⊤ : Submodule R R).subtype) g
      rw [hcoc, hsec_eq, add_sub_cancel_right, hdiag, hact_g]
    exact hdiff.symm
  · apply LinearMap.ext; intro a
    change normalEvalMap (R := R) (χ := χ) 1
      (cohomPullbackLinearMap R (normalHom (χ := χ)) _
        (firstCohomologyLinearMk R (UpperTriGroup R χ) _
          ⟨gmaCocycle (S := R) Function.injective_id (reducibilityIdeal_top_bot R) hIk
            (gmaRep (χ := χ)) (a • (⊤ : Submodule R R).subtype),
           isOneCocycle_gmaCocycle Function.injective_id (reducibilityIdeal_top_bot R) hIk
            (gmaRep (χ := χ)) (a • (⊤ : Submodule R R).subtype)⟩)) = a
    rw [cohomPullbackLinearMap_apply_mk, normalEvalMap_apply_mk, cocyclePullbackLinearMap_apply_val,
      normalHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toMatrix_gmaCocycle,
      matMulRight_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.map_apply]
    have h1 : blockGMADiagRightRep (S := R) Function.injective_id
        (reducibilityIdeal_top_bot R) hIk (gmaRep (χ := χ)) ⟨1, 1⟩ = 1 := by
      apply Units.ext; ext p q; rw [Fin.eq_zero p, Fin.eq_zero q, diagRightRep_apply]; simp
    rw [h1, inv_one]
    have hUR : (blockGMAUpperRight (gmaRep (χ := χ) ⟨1, 1⟩ :
        blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R)
          (hBC_top_bot R)) (0 : Fin 1) (0 : Fin 1) : R) = 1 := by rw [coe_blockGMAUpperRight]; rfl
    change (1 : R) • (a * (blockGMAUpperRight (gmaRep (χ := χ) ⟨1, 1⟩ :
        blockGMA (Fin 1) (Fin 1) (⊤ : Submodule R R) (⊥ : Submodule R R)
          (hBC_top_bot R)) (0 : Fin 1) (0 : Fin 1) : R)) = a
    rw [hUR, one_smul, mul_one]

/-- Forward formula for `upperTriSelmerEquiv`: sends `a ∈ R` to the GMA class of `a • id`. -/
@[simp] public theorem upperTriSelmerEquiv_apply (a : R) :
    (upperTriSelmerEquiv (R := R) (χ := χ) a).1 =
      gmaCocycleClass (S := R) R Function.injective_id (reducibilityIdeal_top_bot R)
        (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (gmaRep (χ := χ))
        (a • (⊤ : Submodule R R).subtype) := by
  simp [upperTriSelmerEquiv]

/-- Inverse formula for `upperTriSelmerEquiv`: sends `[c] ∈ Sel` to
`normalEvalMap 1 (cohomPullbackLinearMap R normalHom _ [c])`. -/
@[simp] public theorem upperTriSelmerEquiv_symm_apply
    (x : selmerModule (upperTriLoc R χ) (upperTriSelmerStructure R χ)) :
    (upperTriSelmerEquiv (R := R) (χ := χ)).symm x =
      normalEvalMap (R := R) (χ := χ) 1
        (cohomPullbackLinearMap R (normalHom (χ := χ)) _ x.1) := by
  simp [upperTriSelmerEquiv]

end SelmerEquivalence
end UpperTriGroup

end PaperLib.NumberTheory.CrystallineGMASelmerFitting
