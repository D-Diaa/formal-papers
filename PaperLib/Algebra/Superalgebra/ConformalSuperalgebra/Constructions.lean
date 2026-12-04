module

public import PaperLib.Algebra.Superalgebra.ConformalSuperalgebra.Defs
public import PaperLib.Algebra.LieSuperalgebra.Basic
import PaperLib.Algebra.Superalgebra.ConformalSuperalgebra.Basic

/-!
# Current, Direct-Sum, Free Rank-`1`, Rank-`(1+1)`, Virasoro, and Neveu–Schwarz Conformal Algebras

Universal constructions and canonical examples of conformal superalgebras over arbitrary
commutative rings `R`:

1. **Current conformal superalgebras**: the current grading `currentGrading` and current
   `λ`-operation `currentConformalMap` on `R[X] ⊗[R] A`, producing Lie and commutative associative
   current conformal superalgebras.
2. **Direct sums of conformal superalgebras**: componentwise grading `biprodGrading` and operation
   `biprodConformalMap` on `L₁ × L₂` preserving conformal, commutative associative, and Lie
   conformal superalgebra structures.
3. **Free rank-`1` and rank-`(1 + 1)` classifications, Virasoro, and Neveu–Schwarz**: universal
   parameterizations `freeRankOneConformalMap` and `rankOneOneEvenConformalMap`, the centerless
   Virasoro Lie conformal algebra `virasoroBracket`, and the centerless `N = 1` Neveu–Schwarz Lie
   conformal superalgebra `neveuSchwarzBracket`.

## Main definitions

- `PaperLib.ConformalSuperalgebra.currentGrading`,
  `PaperLib.ConformalSuperalgebra.currentConformalMap`,
  `PaperLib.ConformalSuperalgebra.biprodGrading`,
  `PaperLib.ConformalSuperalgebra.biprodConformalMap`,
  `PaperLib.ConformalSuperalgebra.freeRankOneConformalMap`,
  `PaperLib.ConformalSuperalgebra.rankOneOneEvenConformalMap`,
  `PaperLib.ConformalSuperalgebra.virasoroBracket`,
  `PaperLib.ConformalSuperalgebra.neveuSchwarzBracket`.

## Main results

- `PaperLib.ConformalSuperalgebra.isConformalSuperalgebra_currentConformalMap`,
  `PaperLib.ConformalSuperalgebra.isLieConformalSuperalgebra_currentBracket`,
  `PaperLib.ConformalSuperalgebra.isCommAssocConformalSuperalgebra_currentMul`,
  `PaperLib.ConformalSuperalgebra.isCommAssocConformalSuperalgebra_currentAlgebraMul`.
- `PaperLib.ConformalSuperalgebra.IsConformalSuperalgebra.biprod`,
  `PaperLib.ConformalSuperalgebra.IsCommAssocConformalSuperalgebra.biprod`,
  `PaperLib.ConformalSuperalgebra.IsLieConformalSuperalgebra.biprod`.
- `PaperLib.ConformalSuperalgebra.eq_freeRankOneConformalMap`,
  `PaperLib.ConformalSuperalgebra.eq_rankOneOneEvenConformalMap`,
  `PaperLib.ConformalSuperalgebra.isConformalSuperalgebra_rankOneOneEvenConformalMap`.
- `PaperLib.ConformalSuperalgebra.isLieConformalSuperalgebra_virasoroBracket`,
  `PaperLib.ConformalSuperalgebra.virasoroBracket_ne_zero`,
  `PaperLib.ConformalSuperalgebra.isLieConformalSuperalgebra_neveuSchwarzBracket`,
  `PaperLib.ConformalSuperalgebra.neveuSchwarzBracket_ne_zero`.

## References

- V. G. Kac, *Vertex Algebras for Beginners*, AMS University Lecture Series 10, 1998,
  DOI `10.1090/ulect/010`.
- A. D'Andrea and V. G. Kac, *Structure theory of finite conformal algebras*, Selecta Math. (N.S.)
  4 (1998), 377–418, DOI `10.1007/s000290050036`.
- B. Bakalov, V. G. Kac, and A. A. Voronov, *Cohomology of Conformal Algebras*, Comm. Math. Phys.
  200 (1999), 561–598, DOI `10.1007/s002200050541`.
- C. Boyallian, V. G. Kac, and J. I. Liberati, *Classification of Finite Irreducible Modules over
  the Lie Conformal Superalgebra CK6*, Comm. Math. Phys. 317 (2013), 503–546,
  DOI `10.1007/s00220-012-1623-8`.
-/

public section
noncomputable section

open scoped TensorProduct
open Polynomial

namespace PaperLib.ConformalSuperalgebra

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma lTensor_smul_poly {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] (f : L →ₗ[R] M) (p : R[X]) (G : R[X] ⊗[R] L) :
    LinearMap.lTensor R[X] f (p • G) = p • LinearMap.lTensor R[X] f G :=
  TensorProduct.inductionOn G (fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])

private lemma lTensor_partialPoly_hom {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [Module R[X] L] [IsScalarTower R R[X] L] [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M] (f : L →ₗ[R[X]] M) (G : R[X] ⊗[R] L) :
    LinearMap.lTensor R[X] (f.restrictScalars R) (partialPoly G) =
      partialPoly (LinearMap.lTensor R[X] (f.restrictScalars R) G) :=
  TensorProduct.inductionOn G (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp [hx, hy])

private lemma conformalAct_C_apply {R L σ : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [Module R[X] L] [IsScalarTower R R[X] L] (r : R) (z : MvPolynomial σ R ⊗[R] L) :
    conformalAct (MvPolynomial.C r) z = r • z := by
  rw [conformalAct_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]; rfl

/-! ### Current conformal superalgebras on `R[X] ⊗[R] A` -/

section CurrentConformal
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

variable (R) in
/-- Current `ZMod 2`-grading `R[X] ⊗[R] 𝒜 i` inside `R[X] ⊗[R] A`, defined as the range of
`LinearMap.baseChange R[X] (Superalgebra.proj 𝒜 i)`. -/
@[expose] def currentGrading (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] (i : ZMod 2) :
    Submodule R[X] (R[X] ⊗[R] A) :=
  LinearMap.range (LinearMap.baseChange R[X] (Superalgebra.proj 𝒜 i))

theorem currentGrading_def (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] (i : ZMod 2) :
    currentGrading R 𝒜 i = LinearMap.range (LinearMap.baseChange R[X] (Superalgebra.proj 𝒜 i)) :=
  rfl

/-- Pure tensors `f ⊗ₜ[R] a` with `a ∈ 𝒜 i` belong to `currentGrading R 𝒜 i`. -/
theorem tmul_mem_currentGrading {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜]
    {i : ZMod 2} (f : R[X]) {a : A} (ha : a ∈ 𝒜 i) :
    f ⊗ₜ[R] a ∈ currentGrading R 𝒜 i :=
  ⟨f ⊗ₜ[R] a, by simp [Superalgebra.proj_of_mem_same 𝒜 ha]⟩

/-- Internal `R[X]`-module direct-sum decomposition of `R[X] ⊗[R] A` along `currentGrading R 𝒜`. -/
instance instDecompositionCurrentGrading (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] : DirectSum.Decomposition (currentGrading R 𝒜) :=
  let p (i : ZMod 2) : (R[X] ⊗[R] A) →ₗ[R[X]] ↥(currentGrading R 𝒜 i) :=
    (LinearMap.baseChange R[X] (Superalgebra.proj 𝒜 i)).codRestrict (currentGrading R 𝒜 i)
      (LinearMap.mem_range_self _)
  DirectSum.Decomposition.ofLinearMap (currentGrading R 𝒜)
    ((DirectSum.lof R[X] (ZMod 2) (fun i ↦ ↥(currentGrading R 𝒜 i)) 0).comp (p 0) +
      (DirectSum.lof R[X] (ZMod 2) (fun i ↦ ↥(currentGrading R 𝒜 i)) 1).comp (p 1))
    (LinearMap.restrictScalars_injective R <| TensorProduct.ext' fun f a ↦ by
      simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearMap.add_apply,
        map_add, DirectSum.coeLinearMap_lof, LinearMap.id_apply, p]
      change (f ⊗ₜ[R] Superalgebra.proj 𝒜 0 a) + (f ⊗ₜ[R] Superalgebra.proj 𝒜 1 a) = f ⊗ₜ[R] a
      rw [← TensorProduct.tmul_add, Superalgebra.proj_zero_add_proj_one])
    (DirectSum.linearMap_ext R[X] fun i ↦ LinearMap.ext fun y ↦ by
      rcases y with ⟨_, ⟨z, rfl⟩⟩
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hid : ∀ k : ZMod 2, p k (LinearMap.baseChange R[X] (Superalgebra.proj 𝒜 k) z) =
          ⟨LinearMap.baseChange R[X] (Superalgebra.proj 𝒜 k) z,
            LinearMap.mem_range_self _ z⟩ := fun k ↦ Subtype.ext <|
        TensorProduct.inductionOn z
          (fun f a ↦ by
            change (LinearMap.baseChange R[X] (Superalgebra.proj 𝒜 k))
              (f ⊗ₜ[R] Superalgebra.proj 𝒜 k a) = f ⊗ₜ[R] Superalgebra.proj 𝒜 k a
            simp [Superalgebra.proj_proj_self])
          (fun _ _ hx hy ↦ by
            simp only [p, map_add] at hx hy ⊢
            exact congrArg₂ (· + ·) hx hy)
      have hne : ∀ {k l : ZMod 2}, k ≠ l →
          p k (LinearMap.baseChange R[X] (Superalgebra.proj 𝒜 l) z) = 0 := fun {k l} hkl ↦
        Subtype.ext <| TensorProduct.inductionOn z
          (fun f a ↦ by
            change (LinearMap.baseChange R[X] (Superalgebra.proj 𝒜 k))
              (f ⊗ₜ[R] Superalgebra.proj 𝒜 l a) = 0
            simp [Superalgebra.proj_proj_of_ne 𝒜 hkl a])
          (fun _ _ hx hy ↦ by
            simp only [p, map_add] at hx hy ⊢
            change ((_ : R[X] ⊗[R] A) + (_ : R[X] ⊗[R] A)) = 0
            rw [hx, hy]; exact add_zero 0)
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · rw [hid 0, hne (by decide : (1 : ZMod 2) ≠ 0), map_zero, add_zero]
      · rw [hne (by decide : (0 : ZMod 2) ≠ 1), hid 1, map_zero, zero_add])

@[simp, grind =] theorem proj_currentGrading_tmul (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (i : ZMod 2) (f : R[X]) (a : A) :
    Superalgebra.proj (currentGrading R 𝒜) i (f ⊗ₜ[R] a) = f ⊗ₜ[R] Superalgebra.proj 𝒜 i a := by
  have hx : f ⊗ₜ[R] Superalgebra.proj 𝒜 0 a + f ⊗ₜ[R] Superalgebra.proj 𝒜 1 a = f ⊗ₜ[R] a := by
    rw [← TensorProduct.tmul_add, Superalgebra.proj_zero_add_proj_one]
  have h0 := tmul_mem_currentGrading f (Superalgebra.proj_mem 𝒜 0 a)
  have h1 := tmul_mem_currentGrading f (Superalgebra.proj_mem 𝒜 1 a)
  conv_lhs => rw [← hx]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, Superalgebra.proj_of_mem_same _ h0,
      Superalgebra.proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, Superalgebra.proj_of_mem_ne _ h0 (by decide),
      Superalgebra.proj_of_mem_same _ h1, zero_add]

/-- `currentGrading R 𝒜 i` is contained in the `R[X]`-span of `(1 ⊗ₜ ·) '' (𝒜 i)`. -/
theorem currentGrading_le_span (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (i : ZMod 2) :
    currentGrading R 𝒜 i ≤
      Submodule.span R[X] ((fun a : A ↦ (1 : R[X]) ⊗ₜ[R] a) '' (𝒜 i : Set A)) := by
  rintro _ ⟨z, rfl⟩
  refine TensorProduct.inductionOn z (fun f a ↦ ?_) (fun _ _ hx hy ↦ by simp [add_mem, hx, hy])
  have hsmul : f ⊗ₜ[R] Superalgebra.proj 𝒜 i a =
      f • ((1 : R[X]) ⊗ₜ[R] Superalgebra.proj 𝒜 i a) := by simp [TensorProduct.smul_tmul']
  rw [LinearMap.baseChange_tmul, hsmul]
  exact Submodule.smul_mem _ f
    (Submodule.subset_span ⟨Superalgebra.proj 𝒜 i a, Superalgebra.proj_mem 𝒜 i a, rfl⟩)

/-- Current conformal map `(f ⊗ₜ a, g ⊗ₜ b) ↦ f(-λ) g(∂ + λ) ⊗ op a b` on `R[X] ⊗[R] A`. -/
@[expose] def currentConformalMap (op : A →ₗ[R] A →ₗ[R] A) :
    (R[X] ⊗[R] A) →ₗ[R] (R[X] ⊗[R] A) →ₗ[R] (R[X] ⊗[R] (R[X] ⊗[R] A)) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun f a ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun g b ↦ (f.comp (-Polynomial.X)) •
        Polynomial.aeval
          (partialPoly + Algebra.lsmul R R (R[X] ⊗[R] (R[X] ⊗[R] A)) (Polynomial.X : R[X]) :
            Module.End R (R[X] ⊗[R] (R[X] ⊗[R] A)))
          g (1 ⊗ₜ[R] (1 ⊗ₜ[R] op a b)))
      (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, smul_add])
      (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_comm])
      (fun _ _ _ ↦ by
        rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, smul_add])
      (fun _ _ _ ↦ by
        rw [map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul, smul_comm]))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        Polynomial.add_comp, add_smul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        Polynomial.smul_comp, ← smul_assoc])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_add,
        TensorProduct.tmul_add, smul_add])
    (fun r _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_smul,
        TensorProduct.tmul_smul]
      exact smul_comm _ r _)

theorem currentConformalMap_def (op : A →ₗ[R] A →ₗ[R] A) :
    currentConformalMap op =
      TensorProduct.lift (LinearMap.mk₂ R
        (fun f a ↦ TensorProduct.lift <| LinearMap.mk₂ R
          (fun g b ↦ (f.comp (-Polynomial.X)) •
            Polynomial.aeval
              (partialPoly + Algebra.lsmul R R (R[X] ⊗[R] (R[X] ⊗[R] A)) (Polynomial.X : R[X]) :
                Module.End R (R[X] ⊗[R] (R[X] ⊗[R] A)))
              g (1 ⊗ₜ[R] (1 ⊗ₜ[R] op a b)))
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, smul_add])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_comm])
          (fun _ _ _ ↦ by
            rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, smul_add])
          (fun _ _ _ ↦ by
            rw [map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul, smul_comm]))
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
          simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
            Polynomial.add_comp, add_smul])
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
          simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
            Polynomial.smul_comp, ← smul_assoc])
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
          simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_add,
            TensorProduct.tmul_add, smul_add])
        (fun r _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
          simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_smul,
            TensorProduct.tmul_smul]
          exact smul_comm _ r _)) := rfl

/-- Explicit pure-tensor formula `(f(∂) ⊗ a)_λ (g(∂) ⊗ b) = f(-λ) g(∂ + λ) ⊗ op a b`. -/
theorem currentConformalMap_tmul (op : A →ₗ[R] A →ₗ[R] A) (f g : R[X]) (a b : A) :
    currentConformalMap op (f ⊗ₜ[R] a) (g ⊗ₜ[R] b) =
      (f.comp (-Polynomial.X)) •
        Polynomial.aeval
          (partialPoly + Algebra.lsmul R R (R[X] ⊗[R] (R[X] ⊗[R] A)) (Polynomial.X : R[X]) :
            Module.End R (R[X] ⊗[R] (R[X] ⊗[R] A)))
          g (1 ⊗ₜ[R] (1 ⊗ₜ[R] op a b)) := rfl

@[simp, grind =] theorem currentConformalMap_one_tmul (op : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    currentConformalMap op ((1 : R[X]) ⊗ₜ[R] a) ((1 : R[X]) ⊗ₜ[R] b) =
      1 ⊗ₜ[R] (1 ⊗ₜ[R] op a b) := by
  simp [currentConformalMap_tmul]

/-- `currentConformalMap op` is conformal sesquilinear for every `R`-bilinear map `op` on `A`. -/
theorem isConformalSesquilinear_currentConformalMap (op : A →ₗ[R] A →ₗ[R] A) :
    IsConformalSesquilinear R (currentConformalMap op) := by
  rw [isConformalSesquilinear_iff]
  refine ⟨fun x y ↦ TensorProduct.inductionOn x
      (fun f a ↦ TensorProduct.inductionOn y (fun g b ↦ ?_)
        (fun _ _ hx hy ↦ by simp only [map_add, smul_add, neg_add, hx, hy]))
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, smul_add, neg_add, hx, hy]),
    fun x y ↦ TensorProduct.inductionOn x
      (fun f a ↦ TensorProduct.inductionOn y (fun g b ↦ ?_)
        (fun _ _ hx hy ↦ by simp only [map_add, smul_add, hx, hy]; abel))
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]; abel)⟩
  · rw [partialOp_apply, TensorProduct.smul_tmul', smul_eq_mul, currentConformalMap_tmul,
      currentConformalMap_tmul, Polynomial.mul_comp, Polynomial.X_comp, neg_mul, neg_smul,
      mul_smul]
  · rw [partialOp_apply, TensorProduct.smul_tmul', smul_eq_mul, currentConformalMap_tmul,
      currentConformalMap_tmul, map_mul, mul_apply_eq_comp, Polynomial.aeval_X,
      LinearMap.add_apply, Algebra.lsmul_apply, smul_add, partialPoly_smul,
      smul_comm (f.comp (-Polynomial.X)) Polynomial.X]

/-- Every even bilinear map `op` on `(A, 𝒜)` induces a conformal superalgebra on
`(R[X] ⊗[R] A, currentGrading R 𝒜)`. -/
theorem isConformalSuperalgebra_currentConformalMap {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {op : A →ₗ[R] A →ₗ[R] A}
    (hop : Superalgebra.IsHomogeneousBilinearMap 𝒜 0 op) :
    IsConformalSuperalgebra (currentGrading R 𝒜) (currentConformalMap op) := by
  have hsesq := isConformalSesquilinear_currentConformalMap op
  refine ⟨isEvenConformal_of_span hsesq (currentGrading_le_span 𝒜) ?_, hsesq⟩
  rintro i j _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ n
  rw [currentConformalMap_one_tmul, ← pow_zero (Polynomial.X : R[X]), conformalCoeff_X_pow_tmul,
    pow_zero]
  split_ifs
  · exact tmul_mem_currentGrading 1 (by simpa only [add_zero] using hop ha hb)
  · exact zero_mem _

/-- The current conformal superbracket of a Lie superalgebra `(A, 𝒜)` forms a Lie conformal
superalgebra on `R[X] ⊗[R] A`. -/
theorem isLieConformalSuperalgebra_currentBracket (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [LieSuperalgebra R 𝒜] :
    IsLieConformalSuperalgebra (currentGrading R 𝒜)
      (currentConformalMap (LieSuperalgebra.bracket 𝒜)) := by
  have hconf := isConformalSuperalgebra_currentConformalMap
    (LieSuperalgebra.isHomogeneousBilinearMap_zero_bracket 𝒜)
  refine ⟨hconf,
    isSkewSymmConformal_of_span hconf.2 (currentGrading_le_span 𝒜) ?_,
    isJacobiConformal_of_span hconf.2 (currentGrading_le_span 𝒜) ?_⟩
  · rintro i j _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [currentConformalMap_one_tmul, currentConformalMap_one_tmul, conformalNegSub_one_tmul,
      LieSuperalgebra.bracket_skew ha hb, TensorProduct.tmul_neg, TensorProduct.tmul_neg]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with hsgn | hsgn <;>
      simp [hsgn, TensorProduct.tmul_neg]
  · rintro i j k _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, _, rfl⟩
    simp only [currentConformalMap_one_tmul, conformalSubst_one_tmul, conformalRight_tmul,
      conformalLeft_tmul, one_smul, LieSuperalgebra.bracket_jacobi c ha hb,
      TensorProduct.tmul_add]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with hsgn | hsgn <;>
      simp [hsgn, TensorProduct.tmul_neg]

/-- An even Koszul-commutative associative `R`-bilinear multiplication `op` on `(A, 𝒜)` induces a
commutative associative current conformal superalgebra on `R[X] ⊗[R] A`. -/
theorem isCommAssocConformalSuperalgebra_currentMul {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {op : A →ₗ[R] A →ₗ[R] A}
    (hop : Superalgebra.IsHomogeneousBilinearMap 𝒜 0 op)
    (hcomm : ∀ (i j : ZMod 2), ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, op a b = Superalgebra.koszulSign i j • op b a)
    (hassoc : ∀ a b c : A, op a (op b c) = op (op a b) c) :
    IsCommAssocConformalSuperalgebra (currentGrading R 𝒜) (currentConformalMap op) := by
  have hconf := isConformalSuperalgebra_currentConformalMap hop
  refine ⟨⟨hconf, isAssociativeConformal_of_span (currentGrading R 𝒜) hconf.2
      (currentGrading_le_span 𝒜) ?_⟩,
    isCommutativeConformal_of_span hconf.2 (currentGrading_le_span 𝒜) ?_⟩
  · rintro i j k _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _ ⟨c, _, rfl⟩
    simp [hassoc a b c]
  · rintro i j _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [currentConformalMap_one_tmul, currentConformalMap_one_tmul, conformalNegSub_one_tmul,
      hcomm i j a ha b hb]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with hsgn | hsgn <;>
      simp [hsgn, TensorProduct.tmul_neg]

/-- Every supercommutative `ZMod 2`-graded `R`-algebra `(B, 𝒜)` induces a commutative associative
current conformal superalgebra via `LinearMap.mul R B`. -/
theorem isCommAssocConformalSuperalgebra_currentAlgebraMul {B : Type*} [Ring B] [Algebra R B]
    (𝒜 : ZMod 2 → Submodule R B) [GradedAlgebra 𝒜] [Superalgebra.IsSuperCommutative 𝒜] :
    IsCommAssocConformalSuperalgebra (currentGrading R 𝒜)
      (currentConformalMap (LinearMap.mul R B)) :=
  isCommAssocConformalSuperalgebra_currentMul
    (fun _ _ _ _ ha hb ↦ by rw [add_zero]; exact SetLike.mul_mem_graded ha hb)
    (fun _ _ _ ha _ hb ↦ Superalgebra.IsSuperCommutative.mul_comm_koszul ha hb)
    (fun a b c ↦ (mul_assoc a b c).symm)

end CurrentConformal

/-! ### Direct sum of conformal superalgebras on `L₁ × L₂` -/

section BiprodGrading
variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R[X] L₁]
  [AddCommGroup L₂] [Module R[X] L₂]

/-- Direct-product `ZMod 2`-grading `i ↦ (ℒ₁ i).prod (ℒ₂ i)` on `L₁ × L₂`. -/
@[expose] def biprodGrading (ℒ₁ : ZMod 2 → Submodule R[X] L₁) (ℒ₂ : ZMod 2 → Submodule R[X] L₂)
    (i : ZMod 2) : Submodule R[X] (L₁ × L₂) :=
  (ℒ₁ i).prod (ℒ₂ i)

theorem biprodGrading_def (ℒ₁ : ZMod 2 → Submodule R[X] L₁) (ℒ₂ : ZMod 2 → Submodule R[X] L₂)
    (i : ZMod 2) : biprodGrading ℒ₁ ℒ₂ i = (ℒ₁ i).prod (ℒ₂ i) := rfl

@[simp, grind =] theorem mem_biprodGrading_iff {ℒ₁ : ZMod 2 → Submodule R[X] L₁}
    {ℒ₂ : ZMod 2 → Submodule R[X] L₂} {i : ZMod 2} {x : L₁ × L₂} :
    x ∈ biprodGrading ℒ₁ ℒ₂ i ↔ x.1 ∈ ℒ₁ i ∧ x.2 ∈ ℒ₂ i := Iff.rfl

/-- Internal direct-sum decomposition of `L₁ × L₂` along `biprodGrading ℒ₁ ℒ₂`. -/
instance instDecompositionBiprodGrading (ℒ₁ : ZMod 2 → Submodule R[X] L₁)
    (ℒ₂ : ZMod 2 → Submodule R[X] L₂) [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] :
    DirectSum.Decomposition (biprodGrading ℒ₁ ℒ₂) :=
  let p (i : ZMod 2) : (L₁ × L₂) →ₗ[R[X]] ↥(biprodGrading ℒ₁ ℒ₂ i) :=
    ((Superalgebra.proj ℒ₁ i).prodMap (Superalgebra.proj ℒ₂ i)).codRestrict
      (biprodGrading ℒ₁ ℒ₂ i) fun x ↦ ⟨Superalgebra.proj_mem ℒ₁ i x.1,
        Superalgebra.proj_mem ℒ₂ i x.2⟩
  DirectSum.Decomposition.ofLinearMap (biprodGrading ℒ₁ ℒ₂)
    ((DirectSum.lof R[X] (ZMod 2) (fun i ↦ ↥(biprodGrading ℒ₁ ℒ₂ i)) 0).comp (p 0) +
      (DirectSum.lof R[X] (ZMod 2) (fun i ↦ ↥(biprodGrading ℒ₁ ℒ₂ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, p]
      exact Prod.ext (Superalgebra.proj_zero_add_proj_one ℒ₁ x.1)
        (Superalgebra.proj_zero_add_proj_one ℒ₂ x.2))
    (DirectSum.linearMap_ext R[X] fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · rw [show p 0 y = y from Subtype.ext (Prod.ext (Superalgebra.proj_of_mem_same ℒ₁ y.2.1)
            (Superalgebra.proj_of_mem_same ℒ₂ y.2.2)),
          show p 1 y = 0 from Subtype.ext (Prod.ext
            (Superalgebra.proj_of_mem_ne ℒ₁ y.2.1 (by decide))
            (Superalgebra.proj_of_mem_ne ℒ₂ y.2.2 (by decide))),
          map_zero, add_zero]
      · rw [show p 0 y = 0 from Subtype.ext (Prod.ext
            (Superalgebra.proj_of_mem_ne ℒ₁ y.2.1 (by decide))
            (Superalgebra.proj_of_mem_ne ℒ₂ y.2.2 (by decide))),
          show p 1 y = y from Subtype.ext (Prod.ext (Superalgebra.proj_of_mem_same ℒ₁ y.2.1)
            (Superalgebra.proj_of_mem_same ℒ₂ y.2.2)),
          map_zero, zero_add])

@[simp, grind =] theorem proj_biprodGrading_apply (ℒ₁ : ZMod 2 → Submodule R[X] L₁)
    (ℒ₂ : ZMod 2 → Submodule R[X] L₂) [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    (i : ZMod 2) (x : L₁ × L₂) :
    Superalgebra.proj (biprodGrading ℒ₁ ℒ₂) i x =
      (Superalgebra.proj ℒ₁ i x.1, Superalgebra.proj ℒ₂ i x.2) := by
  have hx : (Superalgebra.proj ℒ₁ 0 x.1, Superalgebra.proj ℒ₂ 0 x.2) +
      (Superalgebra.proj ℒ₁ 1 x.1, Superalgebra.proj ℒ₂ 1 x.2) = x :=
    Prod.ext (Superalgebra.proj_zero_add_proj_one ℒ₁ x.1)
      (Superalgebra.proj_zero_add_proj_one ℒ₂ x.2)
  have h0 : (Superalgebra.proj ℒ₁ 0 x.1, Superalgebra.proj ℒ₂ 0 x.2) ∈ biprodGrading ℒ₁ ℒ₂ 0 :=
    ⟨Superalgebra.proj_mem ℒ₁ 0 x.1, Superalgebra.proj_mem ℒ₂ 0 x.2⟩
  have h1 : (Superalgebra.proj ℒ₁ 1 x.1, Superalgebra.proj ℒ₂ 1 x.2) ∈ biprodGrading ℒ₁ ℒ₂ 1 :=
    ⟨Superalgebra.proj_mem ℒ₁ 1 x.1, Superalgebra.proj_mem ℒ₂ 1 x.2⟩
  conv_lhs => rw [← hx]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, Superalgebra.proj_of_mem_same _ h0,
      Superalgebra.proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, Superalgebra.proj_of_mem_ne _ h0 (by decide),
      Superalgebra.proj_of_mem_same _ h1, zero_add]

end BiprodGrading

section BiprodMap
variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂]

/-- Componentwise conformal map on `L₁ × L₂`. -/
@[expose] def biprodConformalMap (op₁ : L₁ →ₗ[R] L₁ →ₗ[R] (R[X] ⊗[R] L₁))
    (op₂ : L₂ →ₗ[R] L₂ →ₗ[R] (R[X] ⊗[R] L₂)) :
    (L₁ × L₂) →ₗ[R] (L₁ × L₂) →ₗ[R] (R[X] ⊗[R] (L₁ × L₂)) :=
  LinearMap.mk₂ R
    (fun x y ↦ LinearMap.lTensor R[X] (LinearMap.inl R L₁ L₂) (op₁ x.1 y.1) +
      LinearMap.lTensor R[X] (LinearMap.inr R L₁ L₂) (op₂ x.2 y.2))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_add])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add])

theorem biprodConformalMap_def (op₁ : L₁ →ₗ[R] L₁ →ₗ[R] (R[X] ⊗[R] L₁))
    (op₂ : L₂ →ₗ[R] L₂ →ₗ[R] (R[X] ⊗[R] L₂)) :
    biprodConformalMap op₁ op₂ =
      LinearMap.mk₂ R
        (fun x y ↦ LinearMap.lTensor R[X] (LinearMap.inl R L₁ L₂) (op₁ x.1 y.1) +
          LinearMap.lTensor R[X] (LinearMap.inr R L₁ L₂) (op₂ x.2 y.2))
        (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
        (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
          smul_add])
        (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]) := rfl

@[simp, grind =] theorem biprodConformalMap_apply (op₁ : L₁ →ₗ[R] L₁ →ₗ[R] (R[X] ⊗[R] L₁))
    (op₂ : L₂ →ₗ[R] L₂ →ₗ[R] (R[X] ⊗[R] L₂)) (x y : L₁ × L₂) :
    biprodConformalMap op₁ op₂ x y =
      LinearMap.lTensor R[X] (LinearMap.inl R L₁ L₂) (op₁ x.1 y.1) +
        LinearMap.lTensor R[X] (LinearMap.inr R L₁ L₂) (op₂ x.2 y.2) := rfl

/-- Extracting `conformalCoeff n` on `biprodConformalMap op₁ op₂` acts componentwise. -/
@[grind =] theorem conformalCoeff_biprodConformalMap (op₁ : L₁ →ₗ[R] L₁ →ₗ[R] (R[X] ⊗[R] L₁))
    (op₂ : L₂ →ₗ[R] L₂ →ₗ[R] (R[X] ⊗[R] L₂)) (n : ℕ) (x y : L₁ × L₂) :
    conformalCoeff n (biprodConformalMap op₁ op₂ x y) =
      (conformalCoeff n (op₁ x.1 y.1), conformalCoeff n (op₂ x.2 y.2)) := by
  simp [conformalCoeff_lTensor]

/-- Projecting `biprodConformalMap op₁ op₂ x y` onto the first factor yields `op₁ x.1 y.1`. -/
theorem lTensor_fst_biprodConformalMap (op₁ : L₁ →ₗ[R] L₁ →ₗ[R] (R[X] ⊗[R] L₁))
    (op₂ : L₂ →ₗ[R] L₂ →ₗ[R] (R[X] ⊗[R] L₂)) (x y : L₁ × L₂) :
    LinearMap.lTensor R[X] (LinearMap.fst R L₁ L₂) (biprodConformalMap op₁ op₂ x y) =
      op₁ x.1 y.1 := by
  rw [biprodConformalMap_apply, map_add, ← LinearMap.lTensor_comp_apply,
    ← LinearMap.lTensor_comp_apply]
  simp

/-- Projecting `biprodConformalMap op₁ op₂ x y` onto the second factor yields `op₂ x.2 y.2`. -/
theorem lTensor_snd_biprodConformalMap (op₁ : L₁ →ₗ[R] L₁ →ₗ[R] (R[X] ⊗[R] L₁))
    (op₂ : L₂ →ₗ[R] L₂ →ₗ[R] (R[X] ⊗[R] L₂)) (x y : L₁ × L₂) :
    LinearMap.lTensor R[X] (LinearMap.snd R L₁ L₂) (biprodConformalMap op₁ op₂ x y) =
      op₂ x.2 y.2 := by
  rw [biprodConformalMap_apply, map_add, ← LinearMap.lTensor_comp_apply,
    ← LinearMap.lTensor_comp_apply]
  simp

/-- Joint injectivity of `lTensor S fst` and `lTensor S snd` on `S ⊗[R] (L₁ × L₂)`. -/
theorem ext_lTensor_fst_snd {S : Type*} [AddCommGroup S] [Module R S]
    {z₁ z₂ : S ⊗[R] (L₁ × L₂)}
    (h₁ : LinearMap.lTensor S (LinearMap.fst R L₁ L₂) z₁ =
      LinearMap.lTensor S (LinearMap.fst R L₁ L₂) z₂)
    (h₂ : LinearMap.lTensor S (LinearMap.snd R L₁ L₂) z₁ =
      LinearMap.lTensor S (LinearMap.snd R L₁ L₂) z₂) : z₁ = z₂ := by
  have hrec : ∀ z : S ⊗[R] (L₁ × L₂),
      LinearMap.lTensor S (LinearMap.inl R L₁ L₂)
          (LinearMap.lTensor S (LinearMap.fst R L₁ L₂) z) +
        LinearMap.lTensor S (LinearMap.inr R L₁ L₂)
          (LinearMap.lTensor S (LinearMap.snd R L₁ L₂) z) = z := fun z ↦
    TensorProduct.inductionOn z
      (fun _ _ ↦ by simp [← TensorProduct.tmul_add])
      (fun _ _ hx hy ↦ by simp only [map_add]; rw [add_add_add_comm, hx, hy])
  rw [← hrec z₁, ← hrec z₂, h₁, h₂]

end BiprodMap

section BiprodConformal
variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁] [Module R[X] L₁]
  [IsScalarTower R R[X] L₁] [AddCommGroup L₂] [Module R L₂] [Module R[X] L₂]
  [IsScalarTower R R[X] L₂]

private lemma lTensor_hom_assoc {L M : Type*} [AddCommGroup L] [Module R L] [Module R[X] L]
    [IsScalarTower R R[X] L] [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M] {opL : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    {opM : M →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (f : L →ₗ[R[X]] M)
    (hf : ∀ a b : L, LinearMap.lTensor R[X] (f.restrictScalars R) (opL a b) = opM (f a) (f b))
    (hM : IsAssociativeConformal R opM) (a b c : L) :
    LinearMap.lTensor (MvPolynomial (Fin 2) R) (f.restrictScalars R)
        (conformalRight opL (MvPolynomial.X (some (0 : Fin 2))) a
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (opL b c))) =
      LinearMap.lTensor (MvPolynomial (Fin 2) R) (f.restrictScalars R)
        (conformalLeft opL (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (opL a b)) c) := by
  rw [conformalRight_lTensor_hom f hf, conformalLeft_lTensor_hom f hf,
    ← conformalSubst_lTensor_hom, ← conformalSubst_lTensor_hom, hf, hf]
  exact hM (f a) (f b) (f c)

private lemma lTensor_hom_jacobi {L M : Type*} [AddCommGroup L] [Module R L] [Module R[X] L]
    [IsScalarTower R R[X] L] [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M] {ℳ : ZMod 2 → Submodule R[X] M}
    {brL : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} {brM : M →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (f : L →ₗ[R[X]] M)
    (hf : ∀ a b : L, LinearMap.lTensor R[X] (f.restrictScalars R) (brL a b) = brM (f a) (f b))
    (hM : IsJacobiConformal ℳ brM) {i j : ZMod 2} {a b : L} (c : L)
    (ha : f a ∈ ℳ i) (hb : f b ∈ ℳ j) :
    LinearMap.lTensor (MvPolynomial (Fin 2) R) (f.restrictScalars R)
        (conformalRight brL (MvPolynomial.X (some (0 : Fin 2))) a
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (brL b c))) =
      LinearMap.lTensor (MvPolynomial (Fin 2) R) (f.restrictScalars R)
        (conformalLeft brL (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (brL a b)) c +
          Superalgebra.koszulSign i j • conformalRight brL (MvPolynomial.X (some (1 : Fin 2))) b
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (brL a c))) := by
  rw [map_add, map_units_smul, conformalRight_lTensor_hom f hf, conformalLeft_lTensor_hom f hf,
    conformalRight_lTensor_hom f hf, ← conformalSubst_lTensor_hom, ← conformalSubst_lTensor_hom,
    ← conformalSubst_lTensor_hom, hf, hf, hf]
  exact hM.jacobi (f c) ha hb

private lemma fst_rx_coe :
    ((LinearMap.fst R[X] L₁ L₂).restrictScalars R : (L₁ × L₂) →ₗ[R] L₁) =
      LinearMap.fst R L₁ L₂ := rfl

private lemma snd_rx_coe :
    ((LinearMap.snd R[X] L₁ L₂).restrictScalars R : (L₁ × L₂) →ₗ[R] L₂) =
      LinearMap.snd R L₁ L₂ := rfl

/-- Direct product of two conformal superalgebras. -/
theorem IsConformalSuperalgebra.biprod {ℒ₁ : ZMod 2 → Submodule R[X] L₁}
    {ℒ₂ : ZMod 2 → Submodule R[X] L₂} {op₁ : L₁ →ₗ[R] L₁ →ₗ[R] (R[X] ⊗[R] L₁)}
    {op₂ : L₂ →ₗ[R] L₂ →ₗ[R] (R[X] ⊗[R] L₂)}
    (h₁ : IsConformalSuperalgebra ℒ₁ op₁) (h₂ : IsConformalSuperalgebra ℒ₂ op₂) :
    IsConformalSuperalgebra (biprodGrading ℒ₁ ℒ₂) (biprodConformalMap op₁ op₂) := by
  refine ⟨isEvenConformal_iff.mpr fun i j x y hx hy n ↦ ?_,
    isConformalSesquilinear_iff.mpr ⟨fun x y ↦ ext_lTensor_fst_snd ?_ ?_,
      fun x y ↦ ext_lTensor_fst_snd ?_ ?_⟩⟩
  · rw [mem_biprodGrading_iff, conformalCoeff_biprodConformalMap]
    exact ⟨h₁.isEven.coeff_mem hx.1 hy.1 n, h₂.isEven.coeff_mem hx.2 hy.2 n⟩
  · rw [lTensor_fst_biprodConformalMap, map_neg, lTensor_smul_poly,
      lTensor_fst_biprodConformalMap]
    exact h₁.partialOp_left x.1 y.1
  · rw [lTensor_snd_biprodConformalMap, map_neg, lTensor_smul_poly,
      lTensor_snd_biprodConformalMap]
    exact h₂.partialOp_left x.2 y.2
  · rw [← fst_rx_coe, map_add, lTensor_partialPoly_hom, lTensor_smul_poly, fst_rx_coe,
      lTensor_fst_biprodConformalMap, lTensor_fst_biprodConformalMap]
    exact h₁.partialOp_right x.1 y.1
  · rw [← snd_rx_coe, map_add, lTensor_partialPoly_hom, lTensor_smul_poly, snd_rx_coe,
      lTensor_snd_biprodConformalMap, lTensor_snd_biprodConformalMap]
    exact h₂.partialOp_right x.2 y.2

/-- Direct product of two commutative associative conformal superalgebras. -/
theorem IsCommAssocConformalSuperalgebra.biprod {ℒ₁ : ZMod 2 → Submodule R[X] L₁}
    {ℒ₂ : ZMod 2 → Submodule R[X] L₂} {op₁ : L₁ →ₗ[R] L₁ →ₗ[R] (R[X] ⊗[R] L₁)}
    {op₂ : L₂ →ₗ[R] L₂ →ₗ[R] (R[X] ⊗[R] L₂)}
    (h₁ : IsCommAssocConformalSuperalgebra ℒ₁ op₁)
    (h₂ : IsCommAssocConformalSuperalgebra ℒ₂ op₂) :
    IsCommAssocConformalSuperalgebra (biprodGrading ℒ₁ ℒ₂) (biprodConformalMap op₁ op₂) :=
  ⟨⟨h₁.toConformalSuperalgebra.biprod h₂.toConformalSuperalgebra,
    isAssociativeConformal_iff.mpr fun x y z ↦ ext_lTensor_fst_snd
      (lTensor_hom_assoc (LinearMap.fst R[X] L₁ L₂) (lTensor_fst_biprodConformalMap op₁ op₂)
        h₁.toAssociative.isAssociative x y z)
      (lTensor_hom_assoc (LinearMap.snd R[X] L₁ L₂) (lTensor_snd_biprodConformalMap op₁ op₂)
        h₂.toAssociative.isAssociative x y z)⟩,
    isCommutativeConformal_iff.mpr fun _ _ _ _ hx hy ↦ ext_lTensor_fst_snd
      (by
        rw [← fst_rx_coe, map_units_smul, ← conformalNegSub_lTensor_hom, fst_rx_coe,
          lTensor_fst_biprodConformalMap, lTensor_fst_biprodConformalMap]
        exact h₁.comm hx.1 hy.1)
      (by
        rw [← snd_rx_coe, map_units_smul, ← conformalNegSub_lTensor_hom, snd_rx_coe,
          lTensor_snd_biprodConformalMap, lTensor_snd_biprodConformalMap]
        exact h₂.comm hx.2 hy.2)⟩

/-- Direct product of two Lie conformal superalgebras. -/
theorem IsLieConformalSuperalgebra.biprod {ℒ₁ : ZMod 2 → Submodule R[X] L₁}
    {ℒ₂ : ZMod 2 → Submodule R[X] L₂} {br₁ : L₁ →ₗ[R] L₁ →ₗ[R] (R[X] ⊗[R] L₁)}
    {br₂ : L₂ →ₗ[R] L₂ →ₗ[R] (R[X] ⊗[R] L₂)}
    (h₁ : IsLieConformalSuperalgebra ℒ₁ br₁) (h₂ : IsLieConformalSuperalgebra ℒ₂ br₂) :
    IsLieConformalSuperalgebra (biprodGrading ℒ₁ ℒ₂) (biprodConformalMap br₁ br₂) :=
  ⟨h₁.toConformalSuperalgebra.biprod h₂.toConformalSuperalgebra,
    isSkewSymmConformal_iff.mpr fun _ _ _ _ hx hy ↦ ext_lTensor_fst_snd
      (by
        rw [← fst_rx_coe, map_neg, map_units_smul, ← conformalNegSub_lTensor_hom, fst_rx_coe,
          lTensor_fst_biprodConformalMap, lTensor_fst_biprodConformalMap]
        exact h₁.skew hx.1 hy.1)
      (by
        rw [← snd_rx_coe, map_neg, map_units_smul, ← conformalNegSub_lTensor_hom, snd_rx_coe,
          lTensor_snd_biprodConformalMap, lTensor_snd_biprodConformalMap]
        exact h₂.skew hx.2 hy.2),
    isJacobiConformal_iff.mpr fun _ _ _ _ z hx hy ↦ ext_lTensor_fst_snd
      (lTensor_hom_jacobi (LinearMap.fst R[X] L₁ L₂) (lTensor_fst_biprodConformalMap br₁ br₂)
        h₁.isJacobi z hx.1 hy.1)
      (lTensor_hom_jacobi (LinearMap.snd R[X] L₁ L₂) (lTensor_snd_biprodConformalMap br₁ br₂)
        h₂.isJacobi z hx.2 hy.2)⟩

end BiprodConformal

/-! ### Free rank-`1` and rank-`(1 + 1)` classifications, Virasoro, and Neveu–Schwarz -/

section FreeRankClassification
variable {R : Type*} [CommRing R]

/-- Universal conformal sesquilinear map on `R[X]` sending `(1, 1)` to `F : R[X] ⊗[R] R[X]`. -/
@[expose] def freeRankOneConformalMap (F : R[X] ⊗[R] R[X]) :
    R[X] →ₗ[R] R[X] →ₗ[R] (R[X] ⊗[R] R[X]) :=
  LinearMap.mk₂ R
    (fun f g ↦ (f.comp (-Polynomial.X)) •
      Polynomial.aeval
        (partialPoly + Algebra.lsmul R R (R[X] ⊗[R] R[X]) (Polynomial.X : R[X]) :
          Module.End R (R[X] ⊗[R] R[X])) g F)
    (fun _ _ _ ↦ by simp only [Polynomial.add_comp, add_smul])
    (fun _ _ _ ↦ by simp only [Polynomial.smul_comp, ← smul_assoc])
    (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, smul_add])
    (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_comm])

theorem freeRankOneConformalMap_def (F : R[X] ⊗[R] R[X]) :
    freeRankOneConformalMap F =
      LinearMap.mk₂ R
        (fun f g ↦ (f.comp (-Polynomial.X)) •
          Polynomial.aeval
            (partialPoly + Algebra.lsmul R R (R[X] ⊗[R] R[X]) (Polynomial.X : R[X]) :
              Module.End R (R[X] ⊗[R] R[X])) g F)
        (fun _ _ _ ↦ by simp only [Polynomial.add_comp, add_smul])
        (fun _ _ _ ↦ by simp only [Polynomial.smul_comp, ← smul_assoc])
        (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, smul_add])
        (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_comm]) := rfl

theorem freeRankOneConformalMap_apply (F : R[X] ⊗[R] R[X]) (f g : R[X]) :
    freeRankOneConformalMap F f g =
      (f.comp (-Polynomial.X)) •
        Polynomial.aeval
          (partialPoly + Algebra.lsmul R R (R[X] ⊗[R] R[X]) (Polynomial.X : R[X]) :
            Module.End R (R[X] ⊗[R] R[X])) g F := rfl

@[simp, grind =] theorem freeRankOneConformalMap_one_one (F : R[X] ⊗[R] R[X]) :
    freeRankOneConformalMap F 1 1 = F := by
  simp [freeRankOneConformalMap_apply]

/-- `freeRankOneConformalMap F` is conformal sesquilinear for every `F : R[X] ⊗[R] R[X]`. -/
theorem isConformalSesquilinear_freeRankOneConformalMap (F : R[X] ⊗[R] R[X]) :
    IsConformalSesquilinear R (freeRankOneConformalMap F) := by
  rw [isConformalSesquilinear_iff]
  refine ⟨fun f g ↦ ?_, fun f g ↦ ?_⟩
  · rw [partialOp_apply, smul_eq_mul, freeRankOneConformalMap_apply, freeRankOneConformalMap_apply,
      Polynomial.mul_comp, Polynomial.X_comp, neg_mul, neg_smul, mul_smul]
  · rw [partialOp_apply, smul_eq_mul, freeRankOneConformalMap_apply, freeRankOneConformalMap_apply,
      map_mul, mul_apply_eq_comp, Polynomial.aeval_X, LinearMap.add_apply, Algebra.lsmul_apply,
      smul_add, partialPoly_smul, smul_comm (f.comp (-Polynomial.X)) Polynomial.X]

private lemma sesquilinear_eq_of_span {L : Type*} [AddCommGroup L] [Module R L] [Module R[X] L]
    [IsScalarTower R R[X] L] {ℒ : ZMod 2 → Submodule R[X] L} [DirectSum.Decomposition ℒ]
    {op₁ op₂ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (h₁ : IsConformalSesquilinear R op₁) (h₂ : IsConformalSesquilinear R op₂)
    {S : ZMod 2 → Set L} (hspan : ∀ i, ℒ i ≤ Submodule.span R[X] (S i))
    (hgen : ∀ (i j : ZMod 2), ∀ a ∈ S i, ∀ b ∈ S j, op₁ a b = op₂ a b) : op₁ = op₂ :=
  conformalMap_ext_of_mem ℒ fun i j a ha b hb ↦
    Submodule.span_induction (p := fun x _ ↦
        ∀ (y : L), y ∈ ℒ j → op₁ x y = op₂ x y)
      (fun s hs y hy ↦ Submodule.span_induction (p := fun y _ ↦ op₁ s y = op₂ s y)
        (fun t ht ↦ hgen i j s hs t ht) (by simp)
        (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
        (fun p z _ hz ↦ by
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁' h₂' => simp only [add_smul, map_add, h₁', h₂']
          | monomial n r =>
            have hpow : ∀ m : ℕ, op₁ s (((Polynomial.X : R[X]) ^ m) • z) =
                op₂ s (((Polynomial.X : R[X]) ^ m) • z) := fun m ↦ by
              induction m with
              | zero => simpa using hz
              | succ m ihm =>
                rw [pow_succ', mul_smul, ← partialOp_apply, h₁.partialOp_right, h₂.partialOp_right,
                  ihm]
            have hmon : (Polynomial.monomial n r : R[X]) • z =
                r • (((Polynomial.X : R[X]) ^ n) • z) := by
              rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
                algebraMap_smul]
            rw [hmon]
            simpa only [map_smul] using congrArg (r • ·) (hpow n))
        (hspan j hy))
      (fun y _ ↦ by simp) (fun _ _ _ _ hx hy y hy' ↦ by simp [hx y hy', hy y hy'])
      (fun p x _ hx y hy ↦ by
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁' h₂' => simp only [add_smul, map_add, LinearMap.add_apply, h₁', h₂']
        | monomial n r =>
          have hpow : ∀ m : ℕ, op₁ (((Polynomial.X : R[X]) ^ m) • x) y =
              op₂ (((Polynomial.X : R[X]) ^ m) • x) y := fun m ↦ by
            induction m with
            | zero => simpa using hx y hy
            | succ m ihm =>
              rw [pow_succ', mul_smul, ← partialOp_apply, h₁.partialOp_left, h₂.partialOp_left,
                ihm]
          have hmon : (Polynomial.monomial n r : R[X]) • x =
              r • (((Polynomial.X : R[X]) ^ n) • x) := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
              algebraMap_smul]
          rw [hmon]
          simpa only [map_smul, LinearMap.smul_apply] using congrArg (r • ·) (hpow n))
      (hspan i ha) b hb

/-- Every conformal sesquilinear map `op` on `R[X]` equals `freeRankOneConformalMap (op 1 1)`. -/
theorem eq_freeRankOneConformalMap {op : R[X] →ₗ[R] R[X] →ₗ[R] (R[X] ⊗[R] R[X])}
    (h : IsConformalSesquilinear R op) : op = freeRankOneConformalMap (op 1 1) := by
  let S : ZMod 2 → Set R[X] := fun i ↦ if i = 0 then {(1 : R[X])} else ∅
  have hspan : ∀ i, Superalgebra.purelyEvenGrading R[X] R[X] i ≤ Submodule.span R[X] (S i) := by
    intro i p hp
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [← mul_one p, ← smul_eq_mul]
      exact Submodule.smul_mem _ p (Submodule.subset_span (by simp [S]))
    · rw [(Superalgebra.mem_purelyEvenGrading_one_iff R[X] R[X]).mp hp]; exact zero_mem _
  refine sesquilinear_eq_of_span h (isConformalSesquilinear_freeRankOneConformalMap (op 1 1))
    hspan fun i j a ha b hb ↦ ?_
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;> simp_all [S]

/-- Universal even conformal sesquilinear map on `R[X] × R[X]` parameterized by four structure
tensors `F₀₀, F₀₁, F₁₀, F₁₁ : R[X] ⊗[R] R[X]`. -/
@[expose] def rankOneOneEvenConformalMap (F₀₀ F₀₁ F₁₀ F₁₁ : R[X] ⊗[R] R[X]) :
    (R[X] × R[X]) →ₗ[R] (R[X] × R[X]) →ₗ[R] (R[X] ⊗[R] (R[X] × R[X])) :=
  LinearMap.mk₂ R
    (fun x y ↦
      LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X])
        (freeRankOneConformalMap F₀₀ x.1 y.1 + freeRankOneConformalMap F₁₁ x.2 y.2) +
      LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X])
        (freeRankOneConformalMap F₀₁ x.1 y.2 + freeRankOneConformalMap F₁₀ x.2 y.1))
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun r x y ↦ by
      change LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X])
          (freeRankOneConformalMap F₀₀ (r • x.1) y.1 +
            freeRankOneConformalMap F₁₁ (r • x.2) y.2) +
        LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X])
          (freeRankOneConformalMap F₀₁ (r • x.1) y.2 +
            freeRankOneConformalMap F₁₀ (r • x.2) y.1) = _
      simp only [map_smul, LinearMap.smul_apply, map_add, smul_add])
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (fun r x y ↦ by
      change LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X])
          (freeRankOneConformalMap F₀₀ x.1 (r • y.1) +
            freeRankOneConformalMap F₁₁ x.2 (r • y.2)) +
        LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X])
          (freeRankOneConformalMap F₀₁ x.1 (r • y.2) +
            freeRankOneConformalMap F₁₀ x.2 (r • y.1)) = _
      simp only [map_smul, map_add, smul_add])

theorem rankOneOneEvenConformalMap_def (F₀₀ F₀₁ F₁₀ F₁₁ : R[X] ⊗[R] R[X]) :
    rankOneOneEvenConformalMap F₀₀ F₀₁ F₁₀ F₁₁ =
      LinearMap.mk₂ R
        (fun x y ↦
          LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X])
            (freeRankOneConformalMap F₀₀ x.1 y.1 + freeRankOneConformalMap F₁₁ x.2 y.2) +
          LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X])
            (freeRankOneConformalMap F₀₁ x.1 y.2 + freeRankOneConformalMap F₁₀ x.2 y.1))
        (fun _ _ _ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
        (fun r x y ↦ by
          change LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X])
              (freeRankOneConformalMap F₀₀ (r • x.1) y.1 +
                freeRankOneConformalMap F₁₁ (r • x.2) y.2) +
            LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X])
              (freeRankOneConformalMap F₀₁ (r • x.1) y.2 +
                freeRankOneConformalMap F₁₀ (r • x.2) y.1) = _
          simp only [map_smul, LinearMap.smul_apply, map_add, smul_add])
        (fun _ _ _ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        (fun r x y ↦ by
          change LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X])
              (freeRankOneConformalMap F₀₀ x.1 (r • y.1) +
                freeRankOneConformalMap F₁₁ x.2 (r • y.2)) +
            LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X])
              (freeRankOneConformalMap F₀₁ x.1 (r • y.2) +
                freeRankOneConformalMap F₁₀ x.2 (r • y.1)) = _
          simp only [map_smul, map_add, smul_add]) := rfl

theorem rankOneOneEvenConformalMap_apply (F₀₀ F₀₁ F₁₀ F₁₁ : R[X] ⊗[R] R[X])
    (x y : R[X] × R[X]) :
    rankOneOneEvenConformalMap F₀₀ F₀₁ F₁₀ F₁₁ x y =
      LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X])
        (freeRankOneConformalMap F₀₀ x.1 y.1 + freeRankOneConformalMap F₁₁ x.2 y.2) +
      LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X])
        (freeRankOneConformalMap F₀₁ x.1 y.2 + freeRankOneConformalMap F₁₀ x.2 y.1) := rfl

@[simp, grind =] theorem rankOneOneEvenConformalMap_even_even
    (F₀₀ F₀₁ F₁₀ F₁₁ : R[X] ⊗[R] R[X]) :
    rankOneOneEvenConformalMap F₀₀ F₀₁ F₁₀ F₁₁ (1, 0) (1, 0) =
      LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X]) F₀₀ := by
  simp [rankOneOneEvenConformalMap_apply]

@[simp, grind =] theorem rankOneOneEvenConformalMap_even_odd
    (F₀₀ F₀₁ F₁₀ F₁₁ : R[X] ⊗[R] R[X]) :
    rankOneOneEvenConformalMap F₀₀ F₀₁ F₁₀ F₁₁ (1, 0) (0, 1) =
      LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X]) F₀₁ := by
  simp [rankOneOneEvenConformalMap_apply]

@[simp, grind =] theorem rankOneOneEvenConformalMap_odd_even
    (F₀₀ F₀₁ F₁₀ F₁₁ : R[X] ⊗[R] R[X]) :
    rankOneOneEvenConformalMap F₀₀ F₀₁ F₁₀ F₁₁ (0, 1) (1, 0) =
      LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X]) F₁₀ := by
  simp [rankOneOneEvenConformalMap_apply]

@[simp, grind =] theorem rankOneOneEvenConformalMap_odd_odd
    (F₀₀ F₀₁ F₁₀ F₁₁ : R[X] ⊗[R] R[X]) :
    rankOneOneEvenConformalMap F₀₀ F₀₁ F₁₀ F₁₁ (0, 1) (0, 1) =
      LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X]) F₁₁ := by
  simp [rankOneOneEvenConformalMap_apply]

private lemma prodGrading_rx_le_span :
    ∀ i, Superalgebra.prodGrading R[X] R[X] R[X] i ≤
      Submodule.span R[X] (if i = 0 then {((1 : R[X]), (0 : R[X]))} else {(0, 1)}) := by
  intro i x hx
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · have hx2 : x.2 = 0 := (Superalgebra.mem_prodGrading_zero_iff R[X] R[X] R[X]).mp hx
    have hsmul : x = x.1 • ((1 : R[X]), (0 : R[X])) := Prod.ext (by simp) (by simp [hx2])
    rw [hsmul]; exact Submodule.smul_mem _ x.1 (Submodule.subset_span (by simp))
  · have hx1 : x.1 = 0 := (Superalgebra.mem_prodGrading_one_iff R[X] R[X] R[X]).mp hx
    have hsmul : x = x.2 • ((0 : R[X]), (1 : R[X])) := Prod.ext (by simp [hx1]) (by simp)
    rw [hsmul]; exact Submodule.smul_mem _ x.2 (Submodule.subset_span (by simp))

/-- `rankOneOneEvenConformalMap F₀₀ F₀₁ F₁₀ F₁₁` defines a conformal superalgebra on
`R[X] × R[X]` with respect to `Superalgebra.prodGrading R[X] R[X] R[X]`. -/
theorem isConformalSuperalgebra_rankOneOneEvenConformalMap
    (F₀₀ F₀₁ F₁₀ F₁₁ : R[X] ⊗[R] R[X]) :
    IsConformalSuperalgebra (Superalgebra.prodGrading R[X] R[X] R[X])
      (rankOneOneEvenConformalMap F₀₀ F₀₁ F₁₀ F₁₁) := by
  have hs₀₀ := isConformalSesquilinear_freeRankOneConformalMap F₀₀
  have hs₀₁ := isConformalSesquilinear_freeRankOneConformalMap F₀₁
  have hs₁₀ := isConformalSesquilinear_freeRankOneConformalMap F₁₀
  have hs₁₁ := isConformalSesquilinear_freeRankOneConformalMap F₁₁
  have hfst : ∀ a b : R[X] ⊗[R] R[X],
      LinearMap.lTensor R[X] (LinearMap.fst R R[X] R[X])
        (LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X]) a +
          LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X]) b) = a := fun a b ↦ by
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp]; simp
  have hsnd : ∀ a b : R[X] ⊗[R] R[X],
      LinearMap.lTensor R[X] (LinearMap.snd R R[X] R[X])
        (LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X]) a +
          LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X]) b) = b := fun a b ↦ by
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp]; simp
  have hfst_coe : ((LinearMap.fst R[X] R[X] R[X]).restrictScalars R :
      (R[X] × R[X]) →ₗ[R] R[X]) = LinearMap.fst R R[X] R[X] := rfl
  have hsnd_coe : ((LinearMap.snd R[X] R[X] R[X]).restrictScalars R :
      (R[X] × R[X]) →ₗ[R] R[X]) = LinearMap.snd R R[X] R[X] := rfl
  have hsesq : IsConformalSesquilinear R (rankOneOneEvenConformalMap F₀₀ F₀₁ F₁₀ F₁₁) := by
    rw [isConformalSesquilinear_iff]
    refine ⟨fun x y ↦ ext_lTensor_fst_snd ?_ ?_, fun x y ↦ ext_lTensor_fst_snd ?_ ?_⟩
    · rw [map_neg, lTensor_smul_poly, rankOneOneEvenConformalMap_apply,
        rankOneOneEvenConformalMap_apply, hfst, hfst, partialOp_apply, Prod.smul_fst,
        Prod.smul_snd, ← partialOp_apply, ← partialOp_apply, hs₀₀.partialOp_left,
        hs₁₁.partialOp_left, smul_add]; abel
    · rw [map_neg, lTensor_smul_poly, rankOneOneEvenConformalMap_apply,
        rankOneOneEvenConformalMap_apply, hsnd, hsnd, partialOp_apply, Prod.smul_fst,
        Prod.smul_snd, ← partialOp_apply, ← partialOp_apply, hs₀₁.partialOp_left,
        hs₁₀.partialOp_left, smul_add]; abel
    · rw [← hfst_coe, map_add, lTensor_partialPoly_hom, lTensor_smul_poly, hfst_coe,
        rankOneOneEvenConformalMap_apply, rankOneOneEvenConformalMap_apply, hfst, hfst,
        partialOp_apply, Prod.smul_fst, Prod.smul_snd, ← partialOp_apply, ← partialOp_apply,
        hs₀₀.partialOp_right, hs₁₁.partialOp_right, map_add, smul_add]; abel
    · rw [← hsnd_coe, map_add, lTensor_partialPoly_hom, lTensor_smul_poly, hsnd_coe,
        rankOneOneEvenConformalMap_apply, rankOneOneEvenConformalMap_apply, hsnd, hsnd,
        partialOp_apply, Prod.smul_fst, Prod.smul_snd, ← partialOp_apply, ← partialOp_apply,
        hs₀₁.partialOp_right, hs₁₀.partialOp_right, map_add, smul_add]; abel
  refine ⟨isEvenConformal_of_span hsesq prodGrading_rx_le_span fun i j a ha b hb n ↦ ?_, hsesq⟩
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all [conformalCoeff_lTensor]

/-- Every conformal superalgebra structure `op` on `(R[X] × R[X], prodGrading)` is uniquely of the
form `rankOneOneEvenConformalMap` applied to its four generator values. -/
theorem eq_rankOneOneEvenConformalMap
    {op : (R[X] × R[X]) →ₗ[R] (R[X] × R[X]) →ₗ[R] (R[X] ⊗[R] (R[X] × R[X]))}
    (h : IsConformalSuperalgebra (Superalgebra.prodGrading R[X] R[X] R[X]) op) :
    op = rankOneOneEvenConformalMap
      (LinearMap.lTensor R[X] (LinearMap.fst R R[X] R[X]) (op (1, 0) (1, 0)))
      (LinearMap.lTensor R[X] (LinearMap.snd R R[X] R[X]) (op (1, 0) (0, 1)))
      (LinearMap.lTensor R[X] (LinearMap.snd R R[X] R[X]) (op (0, 1) (1, 0)))
      (LinearMap.lTensor R[X] (LinearMap.fst R R[X] R[X]) (op (0, 1) (0, 1))) := by
  have heven_eq : ∀ {G : R[X] ⊗[R] (R[X] × R[X])},
      (∀ n, conformalCoeff n G ∈ Superalgebra.prodGrading R[X] R[X] R[X] 0) →
      G = LinearMap.lTensor R[X] (LinearMap.inl R R[X] R[X])
        (LinearMap.lTensor R[X] (LinearMap.fst R R[X] R[X]) G) := fun hG ↦
    conformalExt fun n ↦ Prod.ext (by simp [conformalCoeff_lTensor])
      (by simpa [conformalCoeff_lTensor] using
        (Superalgebra.mem_prodGrading_zero_iff R[X] R[X] R[X]).mp (hG n))
  have hodd_eq : ∀ {G : R[X] ⊗[R] (R[X] × R[X])},
      (∀ n, conformalCoeff n G ∈ Superalgebra.prodGrading R[X] R[X] R[X] 1) →
      G = LinearMap.lTensor R[X] (LinearMap.inr R R[X] R[X])
        (LinearMap.lTensor R[X] (LinearMap.snd R R[X] R[X]) G) := fun hG ↦
    conformalExt fun n ↦ Prod.ext
      (by simpa [conformalCoeff_lTensor] using
        (Superalgebra.mem_prodGrading_one_iff R[X] R[X] R[X]).mp (hG n))
      (by simp [conformalCoeff_lTensor])
  have h10 : ((1 : R[X]), (0 : R[X])) ∈ Superalgebra.prodGrading R[X] R[X] R[X] 0 := by simp
  have h01 : ((0 : R[X]), (1 : R[X])) ∈ Superalgebra.prodGrading R[X] R[X] R[X] 1 := by simp
  refine sesquilinear_eq_of_span h.2
    (isConformalSuperalgebra_rankOneOneEvenConformalMap _ _ _ _).2
    prodGrading_rx_le_span fun i j a ha b hb ↦ ?_
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · simp only [↓reduceIte, Set.mem_singleton_iff] at ha hb; subst ha hb
    rw [rankOneOneEvenConformalMap_even_even]
    exact heven_eq (by simpa using h.isEven.coeff_mem h10 h10)
  · simp only [↓reduceIte, one_ne_zero, Set.mem_singleton_iff] at ha hb; subst ha hb
    rw [rankOneOneEvenConformalMap_even_odd]
    exact hodd_eq (by simpa using h.isEven.coeff_mem h10 h01)
  · simp only [one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at ha hb; subst ha hb
    rw [rankOneOneEvenConformalMap_odd_even]
    exact hodd_eq (by simpa using h.isEven.coeff_mem h01 h10)
  · simp only [one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at ha hb; subst ha hb
    rw [rankOneOneEvenConformalMap_odd_odd]
    exact heven_eq (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
      h.isEven.coeff_mem h01 h01)

end FreeRankClassification

section VirasoroAndNeveuSchwarz

/-- Action of `conformalRight op u x` on `conformalAct P (1 ⊗ₜ[R] y)` for sesquilinear `op`. -/
theorem conformalRight_act_one_tmul {R L σ : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [Module R[X] L] [IsScalarTower R R[X] L]
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op)
    (u : MvPolynomial (Option σ) R) (x y : L) (P : MvPolynomial (Option σ) R) :
    conformalRight op u x (conformalAct P (1 ⊗ₜ[R] y)) =
      conformalAct (MvPolynomial.aeval
          (fun o ↦ o.elim (MvPolynomial.X none + u) (fun i ↦ MvPolynomial.X (some i))) P)
        (conformalSubst u (op x y)) := by
  have hψ : ∀ w : L, ((conformalSubst u).comp (op x)) (partialOp R L w) =
      conformalAct (MvPolynomial.X none + u) (((conformalSubst u).comp (op x)) w) := fun w ↦ by
    simp only [LinearMap.comp_apply, h.partialOp_right x w, map_add, conformalSubst_partialPoly,
      conformalSubst_smul_poly, Polynomial.aeval_X, LinearMap.add_apply]
  rw [conformalRight_def, conformalExtend_conformalAct hψ, conformalExtend_tmul, one_smul,
    LinearMap.comp_apply]

/-- Action of `conformalLeft op t · y` on `conformalAct P (1 ⊗ₜ[R] x)` for sesquilinear `op`. -/
theorem conformalLeft_act_one_tmul {R L σ : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [Module R[X] L] [IsScalarTower R R[X] L]
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op)
    (t : MvPolynomial (Option σ) R) (x y : L) (P : MvPolynomial (Option σ) R) :
    conformalLeft op t (conformalAct P (1 ⊗ₜ[R] x)) y =
      conformalAct (MvPolynomial.aeval (fun o ↦ o.elim (-t) (fun i ↦ MvPolynomial.X (some i))) P)
        (conformalSubst t (op x y)) := by
  have hψ : ∀ w : L, ((conformalSubst t).comp (op.flip y)) (partialOp R L w) =
      conformalAct (-t) (((conformalSubst t).comp (op.flip y)) w) := fun w ↦ by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, h.partialOp_left w y, map_neg,
      conformalSubst_smul_poly, Polynomial.aeval_X, LinearMap.neg_apply]
  rw [conformalLeft_def, conformalExtend_conformalAct hψ, conformalExtend_tmul, one_smul,
    LinearMap.comp_apply, LinearMap.flip_apply]

private lemma conformalSubst_linear_gen {R L σ : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [Module R[X] L] [IsScalarTower R R[X] L]
    (s : MvPolynomial (Option σ) R) (c₁ c₂ : R) (e : L) :
    conformalSubst s
        (c₁ • ((1 : R[X]) ⊗ₜ[R] partialOp R L e) + c₂ • ((Polynomial.X : R[X]) ⊗ₜ[R] e)) =
      conformalAct (MvPolynomial.C c₁ * MvPolynomial.X none + MvPolynomial.C c₂ * s)
        (1 ⊗ₜ[R] e) := by
  have h1 : (1 : R[X]) ⊗ₜ[R] partialOp R L e = partialPoly (1 ⊗ₜ[R] e) := rfl
  rw [h1, map_add, map_smul, map_smul, conformalSubst_partialPoly, conformalSubst_one_tmul,
    conformalSubst_X_tmul, ← conformalAct_C_apply, ← conformalAct_C_apply,
    ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply,
    ← map_add]

/-- Centerless Virasoro conformal bracket `1_λ 1 = (∂ + 2λ) 1` on `R[X]`. -/
@[expose] def virasoroBracket (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] →ₗ[R] (R[X] ⊗[R] R[X]) :=
  freeRankOneConformalMap
    ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X]) +
      (2 : R) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])))

theorem virasoroBracket_def (R : Type*) [CommRing R] :
    virasoroBracket R =
      freeRankOneConformalMap
        ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X]) +
          (2 : R) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X]))) := rfl

@[simp, grind =] theorem virasoroBracket_one_one (R : Type*) [CommRing R] :
    virasoroBracket R 1 1 =
      (1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X]) +
        (2 : R) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])) := by
  simp [virasoroBracket_def]

/-- `virasoroBracket R` defines a Lie conformal (super)algebra on `(R[X], purelyEvenGrading)`. -/
theorem isLieConformalSuperalgebra_virasoroBracket (R : Type*) [CommRing R] :
    IsLieConformalSuperalgebra (Superalgebra.purelyEvenGrading R[X] R[X]) (virasoroBracket R) := by
  have hsesq := isConformalSesquilinear_freeRankOneConformalMap
    ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X]) +
      (2 : R) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])))
  rw [← virasoroBracket_def] at hsesq
  let S : ZMod 2 → Set R[X] := fun i ↦ if i = 0 then {(1 : R[X])} else ∅
  have hspan : ∀ i, Superalgebra.purelyEvenGrading R[X] R[X] i ≤ Submodule.span R[X] (S i) := by
    intro i p hp
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [← mul_one p, ← smul_eq_mul]
      exact Submodule.smul_mem _ p (Submodule.subset_span (by simp [S]))
    · rw [(Superalgebra.mem_purelyEvenGrading_one_iff R[X] R[X]).mp hp]; exact zero_mem _
  have heven : IsEvenConformal (Superalgebra.purelyEvenGrading R[X] R[X]) (virasoroBracket R) :=
    isEvenConformal_of_span hsesq hspan fun i j a ha b hb _ ↦ by
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;> simp_all [S]
  have hsubst : ∀ s : MvPolynomial (Option (Fin 2)) R,
      conformalSubst s (virasoroBracket R 1 1) =
        conformalAct (MvPolynomial.X none + 2 * s) (1 ⊗ₜ[R] (1 : R[X])) := fun s ↦ by
    have hrew : virasoroBracket R 1 1 =
        (1 : R) • ((1 : R[X]) ⊗ₜ[R] partialOp R R[X] 1) +
          (2 : R) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])) := by simp [partialOp_apply]
    rw [hrew, conformalSubst_linear_gen, MvPolynomial.C_1, one_mul, map_ofNat]
  refine ⟨⟨heven, hsesq⟩,
    isSkewSymmConformal_of_span hsesq hspan fun i j a ha b hb ↦ ?_,
    isJacobiConformal_of_span hsesq hspan fun i j k a ha b hb c hc ↦ ?_⟩
  · rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · simp only [S, ↓reduceIte, Set.mem_singleton_iff] at ha hb; subst ha hb
      rw [Superalgebra.koszulSign_zero_left, one_smul, virasoroBracket_one_one, map_add, map_smul,
        conformalNegSub_one_tmul, conformalNegSub_X_tmul, partialPoly_tmul, partialOp_apply,
        smul_eq_mul, mul_one, smul_neg]
      simp only [neg_add, neg_neg, smul_add]
      rw [← one_smul R ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X])), ← neg_smul,
        show (2 : R) • (1 : R) • ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X])) =
          (2 : R) • ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X])) by rw [one_smul],
        ← add_assoc, ← add_smul, show (-1 : R) + 2 = 1 by ring]
    all_goals simp_all [S]
  · rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
    · simp only [S, ↓reduceIte, Set.mem_singleton_iff] at ha hb hc; subst ha hb hc
      rw [Superalgebra.koszulSign_zero_left, one_smul]
      change conformalRight (virasoroBracket R) (MvPolynomial.X (some (0 : Fin 2))) 1
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (virasoroBracket R 1 1)) =
        conformalLeft (virasoroBracket R)
            (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (virasoroBracket R 1 1)) 1 +
          conformalRight (virasoroBracket R) (MvPolynomial.X (some (1 : Fin 2))) 1
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (virasoroBracket R 1 1))
      simp only [hsubst, conformalRight_act_one_tmul hsesq, conformalLeft_act_one_tmul hsesq,
        ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply, ← map_add]
      refine congrArg (fun P ↦ conformalAct P (1 ⊗ₜ[R] (1 : R[X]))) ?_
      simp only [map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, Option.elim_none,
        Option.elim_some]; ring
    all_goals simp_all [S]

/-- Over any nontrivial commutative ring `R`, `virasoroBracket R` is nonzero. -/
theorem virasoroBracket_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    virasoroBracket R ≠ 0 := fun h ↦ by
  have hc := congrArg (fun F ↦ (conformalCoeff 0 F).coeff 1)
    (LinearMap.congr_fun (LinearMap.congr_fun h 1) 1)
  simp at hc

/-- Centerless `N = 1` Neveu–Schwarz Lie conformal superbracket on `R[X] × R[X]` when `2` is
invertible in `R`, with even Virasoro generator `L = (1, 0)` and odd weight-`3/2` generator
`G = (0, 1)` satisfying `[L_λ L] = (∂ + 2λ) L`, `[L_λ G] = (∂ + (3/2)λ) G`,
`[G_λ L] = ((1/2)∂ + (3/2)λ) G`, and `[G_λ G] = L`. -/
@[expose] def neveuSchwarzBracket (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (R[X] × R[X]) →ₗ[R] (R[X] × R[X]) →ₗ[R] (R[X] ⊗[R] (R[X] × R[X])) :=
  rankOneOneEvenConformalMap
    ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X]) +
      (2 : R) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])))
    ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X]) +
      (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])))
    (⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X])) +
      (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])))
    ((1 : R[X]) ⊗ₜ[R] (1 : R[X]))

theorem neveuSchwarzBracket_def (R : Type*) [CommRing R] [Invertible (2 : R)] :
    neveuSchwarzBracket R =
      rankOneOneEvenConformalMap
        ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X]) +
          (2 : R) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])))
        ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X]) +
          (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])))
        (⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] (Polynomial.X : R[X])) +
          (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : R[X])))
        ((1 : R[X]) ⊗ₜ[R] (1 : R[X])) := rfl

@[simp, grind =] theorem neveuSchwarzBracket_even_even (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    neveuSchwarzBracket R (1, 0) (1, 0) =
      (1 : R[X]) ⊗ₜ[R] ((Polynomial.X : R[X]), (0 : R[X])) +
        (2 : R) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((1 : R[X]), (0 : R[X]))) := by
  simp [neveuSchwarzBracket_def]

@[simp, grind =] theorem neveuSchwarzBracket_even_odd (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    neveuSchwarzBracket R (1, 0) (0, 1) =
      (1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])) +
        (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((0 : R[X]), (1 : R[X]))) := by
  simp [neveuSchwarzBracket_def]

@[simp, grind =] theorem neveuSchwarzBracket_odd_even (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    neveuSchwarzBracket R (0, 1) (1, 0) =
      ⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X]))) +
        (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((0 : R[X]), (1 : R[X]))) := by
  simp [neveuSchwarzBracket_def]

@[simp, grind =] theorem neveuSchwarzBracket_odd_odd (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    neveuSchwarzBracket R (0, 1) (0, 1) =
      (1 : R[X]) ⊗ₜ[R] ((1 : R[X]), (0 : R[X])) := by
  simp [neveuSchwarzBracket_def]

/-- `neveuSchwarzBracket R` defines a Lie conformal superalgebra on
`(R[X] × R[X], prodGrading R[X] R[X] R[X])` over any commutative ring `R` with
`[Invertible (2 : R)]`. -/
theorem isLieConformalSuperalgebra_neveuSchwarzBracket (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    IsLieConformalSuperalgebra (Superalgebra.prodGrading R[X] R[X] R[X])
      (neveuSchwarzBracket R) := by
  have hconf : IsConformalSuperalgebra (Superalgebra.prodGrading R[X] R[X] R[X])
      (neveuSchwarzBracket R) := by
    rw [neveuSchwarzBracket_def]; exact isConformalSuperalgebra_rankOneOneEvenConformalMap _ _ _ _
  let q : MvPolynomial (Option (Fin 2)) R := MvPolynomial.C (⅟(2 : R))
  have hq : 2 * q - 1 = 0 := by
    rw [← map_ofNat (MvPolynomial.C : R →+* MvPolynomial (Option (Fin 2)) R) 2, ← map_mul,
      mul_invOf_self, map_one, sub_self]
  have hsLL : ∀ s : MvPolynomial (Option (Fin 2)) R,
      conformalSubst s (neveuSchwarzBracket R (1, 0) (1, 0)) =
        conformalAct (MvPolynomial.X none + 2 * s) (1 ⊗ₜ[R] ((1 : R[X]), (0 : R[X]))) := fun s ↦ by
    have hrw : neveuSchwarzBracket R (1, 0) (1, 0) =
        (1 : R) • ((1 : R[X]) ⊗ₜ[R] partialOp R (R[X] × R[X]) (1, 0)) +
          (2 : R) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((1 : R[X]), (0 : R[X]))) := by
      simp [partialOp_apply]
    rw [hrw, conformalSubst_linear_gen, MvPolynomial.C_1, one_mul, map_ofNat]
  have hsLG : ∀ s : MvPolynomial (Option (Fin 2)) R,
      conformalSubst s (neveuSchwarzBracket R (1, 0) (0, 1)) =
        conformalAct (MvPolynomial.X none + 3 * q * s)
          (1 ⊗ₜ[R] ((0 : R[X]), (1 : R[X]))) := fun s ↦ by
    have hrw : neveuSchwarzBracket R (1, 0) (0, 1) =
        (1 : R) • ((1 : R[X]) ⊗ₜ[R] partialOp R (R[X] × R[X]) (0, 1)) +
          (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((0 : R[X]), (1 : R[X]))) := by
      simp [partialOp_apply]
    rw [hrw, conformalSubst_linear_gen, MvPolynomial.C_1, one_mul, map_mul, map_ofNat, mul_assoc]
  have hsGL : ∀ s : MvPolynomial (Option (Fin 2)) R,
      conformalSubst s (neveuSchwarzBracket R (0, 1) (1, 0)) =
        conformalAct (q * MvPolynomial.X none + 3 * q * s)
          (1 ⊗ₜ[R] ((0 : R[X]), (1 : R[X]))) := fun s ↦ by
    have hrw : neveuSchwarzBracket R (0, 1) (1, 0) =
        ⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] partialOp R (R[X] × R[X]) (0, 1)) +
          (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((0 : R[X]), (1 : R[X]))) := by
      simp [partialOp_apply]
    rw [hrw, conformalSubst_linear_gen, map_mul, map_ofNat, mul_assoc]
  have hsGG : ∀ s : MvPolynomial (Option (Fin 2)) R,
      conformalSubst s (neveuSchwarzBracket R (0, 1) (0, 1)) =
        conformalAct 1 (1 ⊗ₜ[R] ((1 : R[X]), (0 : R[X]))) := fun s ↦ by simp
  have hskew : IsSkewSymmConformal (Superalgebra.prodGrading R[X] R[X] R[X])
      (neveuSchwarzBracket R) :=
    isSkewSymmConformal_of_span hconf.2 prodGrading_rx_le_span fun i j a ha b hb ↦ by
      have h2r : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · simp only [↓reduceIte, Set.mem_singleton_iff] at ha hb; subst ha hb
        rw [Superalgebra.koszulSign_zero_left, one_smul, neveuSchwarzBracket_even_even, map_add,
          map_smul, conformalNegSub_one_tmul, conformalNegSub_X_tmul, partialPoly_tmul,
          partialOp_apply, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, smul_neg]
        simp only [neg_add, neg_neg, smul_add]
        rw [← one_smul R ((1 : R[X]) ⊗ₜ[R] ((Polynomial.X : R[X]), (0 : R[X]))), ← neg_smul,
          show (2 : R) • (1 : R) • ((1 : R[X]) ⊗ₜ[R] ((Polynomial.X : R[X]), (0 : R[X]))) =
            (2 : R) • ((1 : R[X]) ⊗ₜ[R] ((Polynomial.X : R[X]), (0 : R[X]))) by rw [one_smul],
          ← add_assoc, ← add_smul, show (-1 : R) + 2 = 1 by ring]
      · simp only [↓reduceIte, one_ne_zero, Set.mem_singleton_iff] at ha hb; subst ha hb
        rw [Superalgebra.koszulSign_zero_left, one_smul, neveuSchwarzBracket_even_odd,
          neveuSchwarzBracket_odd_even, map_add, map_smul, map_smul, conformalNegSub_one_tmul,
          conformalNegSub_X_tmul, partialPoly_tmul, partialOp_apply, Prod.smul_mk]
        simp only [smul_eq_mul, mul_zero, mul_one, smul_neg, smul_add, neg_add, neg_neg]
        have h1 : (1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])) +
            (⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X]))) -
              (3 * ⅟(2 : R)) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])))) = 0 := by
          rw [sub_eq_add_neg, ← neg_smul, ← add_smul]
          conv_lhs =>
            congr
            · rw [← one_smul R ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])))]
          rw [← add_smul,
            show (1 : R) + (⅟(2 : R) + -(3 * ⅟(2 : R))) = 1 - 2 * ⅟(2 : R) by ring,
            h2r, sub_self, zero_smul]
        refine eq_of_sub_eq_zero ?_
        calc
          (1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])) +
              (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((0 : R[X]), (1 : R[X]))) -
            (-(⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])))) +
              ((3 * ⅟(2 : R)) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X]))) +
                (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((0 : R[X]), (1 : R[X])))))
            = (1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])) +
                (⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X]))) -
                  (3 * ⅟(2 : R)) •
                    ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])))) := by abel
          _ = 0 := h1
      · simp only [one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at ha hb; subst ha hb
        rw [Superalgebra.koszulSign_zero_right, one_smul, neveuSchwarzBracket_odd_even,
          neveuSchwarzBracket_even_odd, map_add, map_smul, conformalNegSub_one_tmul,
          conformalNegSub_X_tmul, partialPoly_tmul, partialOp_apply, Prod.smul_mk]
        simp only [smul_eq_mul, mul_zero, mul_one, smul_neg, smul_add, neg_add, neg_neg]
        have h1 : ⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X]))) +
            ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])) -
              (3 * ⅟(2 : R)) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])))) = 0 := by
          rw [sub_eq_add_neg, ← neg_smul]
          conv_lhs =>
            congr
            · skip
            · congr
              · rw [← one_smul R ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])))]
          rw [← add_smul, ← add_smul,
            show ⅟(2 : R) + (1 + -(3 * ⅟(2 : R))) = 1 - 2 * ⅟(2 : R) by ring,
            h2r, sub_self, zero_smul]
        refine eq_of_sub_eq_zero ?_
        calc
          ⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X]))) +
              (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((0 : R[X]), (1 : R[X]))) -
            (-((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X]))) +
              ((3 * ⅟(2 : R)) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X]))) +
                (3 * ⅟(2 : R)) • ((Polynomial.X : R[X]) ⊗ₜ[R] ((0 : R[X]), (1 : R[X])))))
            = ⅟(2 : R) • ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X]))) +
                ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])) -
                  (3 * ⅟(2 : R)) •
                    ((1 : R[X]) ⊗ₜ[R] ((0 : R[X]), (Polynomial.X : R[X])))) := by abel
          _ = 0 := h1
      · simp only [one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at ha hb; subst ha hb
        rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, neg_neg,
          neveuSchwarzBracket_odd_odd, conformalNegSub_one_tmul]
  refine ⟨hconf, hskew,
    isJacobiConformal_of_span hconf.2 prodGrading_rx_le_span fun i j k a ha b hb c hc ↦ ?_⟩
  have hcheck : ∀ {e : R[X] × R[X]} {P : MvPolynomial (Option (Fin 2)) R},
      (∃ Q, P = Q * (2 * q - 1)) → conformalAct P (1 ⊗ₜ[R] e) = 0 := by
    rintro e _ ⟨Q, rfl⟩; rw [hq, mul_zero, conformalAct_zero, LinearMap.zero_apply]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl <;>
    simp only [↓reduceIte, one_ne_zero, Set.mem_singleton_iff] at ha hb hc <;>
    subst ha hb hc
  · rw [Superalgebra.koszulSign_zero_left, one_smul]
    simp only [hsLL, conformalRight_act_one_tmul hconf.2, conformalLeft_act_one_tmul hconf.2,
      ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply, ← map_add]
    refine congrArg (fun P ↦ conformalAct P (1 ⊗ₜ[R] ((1 : R[X]), (0 : R[X])))) ?_
    simp only [map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, Option.elim_none,
      Option.elim_some]; ring
  · rw [Superalgebra.koszulSign_zero_left, one_smul]
    simp only [hsLL, hsLG, conformalRight_act_one_tmul hconf.2, conformalLeft_act_one_tmul hconf.2,
      ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply, ← map_add]
    refine congrArg (fun P ↦ conformalAct P (1 ⊗ₜ[R] ((0 : R[X]), (1 : R[X])))) ?_
    simp only [q, map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, Option.elim_none, Option.elim_some]; ring
  · rw [Superalgebra.koszulSign_zero_left, one_smul]
    simp only [hsLL, hsLG, hsGL, conformalRight_act_one_tmul hconf.2,
      conformalLeft_act_one_tmul hconf.2, ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply,
      ← map_add]
    refine eq_of_sub_eq_zero (by
      rw [← LinearMap.sub_apply, ← map_sub conformalAct]
      refine hcheck ⟨-3 * q * MvPolynomial.X (some 0) ^ 2, ?_⟩
      simp only [q, map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        ← MvPolynomial.C_eq_algebraMap, Option.elim_none, Option.elim_some]; ring)
  · rw [Superalgebra.koszulSign_zero_left, one_smul]
    simp only [hsLL, hsLG, hsGG, conformalRight_act_one_tmul hconf.2,
      conformalLeft_act_one_tmul hconf.2, ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply,
      ← map_add]
    refine eq_of_sub_eq_zero (by
      rw [← LinearMap.sub_apply, ← map_sub conformalAct]
      refine hcheck ⟨-3 * MvPolynomial.X (some 0), ?_⟩
      simp only [q, map_one, map_add, map_mul, map_ofNat, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap, Option.elim_none,
        Option.elim_some]; ring)
  · rw [Superalgebra.koszulSign_zero_right, one_smul]
    simp only [hsLL, hsLG, hsGL, conformalRight_act_one_tmul hconf.2,
      conformalLeft_act_one_tmul hconf.2, ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply,
      ← map_add]
    refine eq_of_sub_eq_zero (by
      rw [← LinearMap.sub_apply, ← map_sub conformalAct]
      refine hcheck
        ⟨-q * (MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) * MvPolynomial.X none -
          3 * q * (MvPolynomial.X (some 0) ^ 2 +
            2 * MvPolynomial.X (some 0) * MvPolynomial.X (some 1)), ?_⟩
      simp only [q, map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        ← MvPolynomial.C_eq_algebraMap, Option.elim_none, Option.elim_some]; ring)
  · rw [Superalgebra.koszulSign_zero_right, one_smul]
    simp only [hsLL, hsLG, hsGL, hsGG, conformalRight_act_one_tmul hconf.2,
      conformalLeft_act_one_tmul hconf.2, ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply,
      ← map_add]
    refine eq_of_sub_eq_zero (by
      rw [← LinearMap.sub_apply, ← map_sub conformalAct]
      refine hcheck ⟨-MvPolynomial.X (some 0) + 2 * MvPolynomial.X (some 1), ?_⟩
      simp only [q, map_one, map_add, map_mul, map_ofNat, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap, Option.elim_none,
        Option.elim_some]; ring)
  · rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]
    simp only [hsLL, hsGL, hsGG, conformalRight_act_one_tmul hconf.2,
      conformalLeft_act_one_tmul hconf.2, ← mul_apply_eq_comp, ← map_mul]
    refine eq_of_sub_eq_zero (by
      rw [← neg_eq_zero, neg_sub]
      rw [← LinearMap.neg_apply, ← map_neg conformalAct, ← LinearMap.add_apply,
        ← map_add conformalAct, ← LinearMap.sub_apply, ← map_sub conformalAct]
      refine hcheck ⟨-(MvPolynomial.X none + 2 * MvPolynomial.X (some 0) +
        2 * MvPolynomial.X (some 1)), ?_⟩
      simp only [q, map_one, map_add, map_mul, map_ofNat, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap, Option.elim_none,
        Option.elim_some]; ring)
  · rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]
    simp only [hsLG, hsGL, hsGG, conformalRight_act_one_tmul hconf.2,
      conformalLeft_act_one_tmul hconf.2, ← mul_apply_eq_comp, ← map_mul]
    refine eq_of_sub_eq_zero (by
      rw [← LinearMap.neg_apply, ← map_neg conformalAct, ← LinearMap.add_apply,
        ← map_add conformalAct, ← LinearMap.sub_apply, ← map_sub conformalAct]
      refine hcheck ⟨MvPolynomial.X none, ?_⟩
      simp only [map_one]; ring)

/-- Over any nontrivial commutative ring `R` with `[Invertible (2 : R)]`, `neveuSchwarzBracket R`
is nonzero. -/
theorem neveuSchwarzBracket_ne_zero (R : Type*) [CommRing R] [Invertible (2 : R)] [Nontrivial R] :
    neveuSchwarzBracket R ≠ 0 := fun h ↦ by
  have hc := congrArg (fun F ↦ (conformalCoeff 0 F).1)
    (LinearMap.congr_fun (LinearMap.congr_fun h (0, 1)) (0, 1))
  simp at hc

end VirasoroAndNeveuSchwarz

end PaperLib.ConformalSuperalgebra
