module

public import Mathlib.Tactic
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import PaperLib.RingTheory.Flat.FaithfullyFlat
public import PaperLib.AlgebraicGeometry.Analytification.Basic
public import PaperLib.AlgebraicGeometry.Analytification.Morphism
public import PaperLib.AlgebraicGeometry.Analytification.Projective

@[expose] public section

namespace PaperLib.AlgebraicGeometry.Cohomology.SerreGAGAFdn.AnalytificationFlat

open _root_.AlgebraicGeometry CategoryTheory
open scoped TensorProduct

/-!
# Analytification Functor and Faithfully Flat Local Rings

This module formalizes:
1. The complex analytification functor from schemes over `Spec ℂ` to topological spaces,
   together with its basic functorial and topological properties (closed immersions,
   naturality of the comparison map to the underlying scheme, and compactness and
   Hausdorffness for complex projective schemes).
2. Flatness of the `I`-adic completion of any Noetherian commutative ring (via the
   Artin–Rees lemma and the tensor product identification of completions of finite modules),
   and faithful flatness of the maximal-adic completion of any Noetherian local ring.
3. The comparison criterion for completions of local rings: a local homomorphism of
   Noetherian local rings inducing bijections on all powers of the maximal ideal induces an
   isomorphism on completions and is faithfully flat (hence flat and injective).
4. Application to the algebraic local ring `𝒪_{𝔸ⁿ_ℂ, 0}` of complex affine `n`-space at the
   origin: identification of its completion with `ℂ⟦X₁, …, Xₙ⟧` and faithful flatness of
   `𝒪_{𝔸ⁿ_ℂ, 0} → ℂ⟦X₁, …, Xₙ⟧`.
-/

/-! ### Part I: Complex Analytification Functor -/

/-- Canonical `Scheme.Over (Spec (.of ℂ))` instance extracted from an object of
`Over (Spec (.of ℂ))`. -/
noncomputable abbrev overSpecComplex (X : Over (Spec (.of ℂ))) :
    X.left.Over (Spec (.of ℂ)) :=
  ⟨X.hom⟩

/-- Canonical `Scheme.Hom.IsOver` instance extracted from a morphism in
`Over (Spec (.of ℂ))`. -/
noncomputable abbrev homIsOverSpecComplex {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) :
    letI := overSpecComplex X
    letI := overSpecComplex Y
    f.left.IsOver (Spec (.of ℂ)) :=
  ⟨f.w⟩

/-- The complex analytification functor from schemes over `Spec ℂ` to topological spaces,
sending `X / Spec ℂ` to its complex analytification `X.Analytification ℂ` and a morphism
of `ℂ`-schemes to the induced continuous map. -/
noncomputable def analytificationFunctor : Over (Spec (.of ℂ)) ⥤ TopCat.{0} where
  obj X :=
    letI := overSpecComplex X
    TopCat.of (X.left.Analytification ℂ)
  map {X Y} f :=
    letI := overSpecComplex X
    letI := overSpecComplex Y
    letI := homIsOverSpecComplex f
    TopCat.ofHom (f.left.analytificationContinuousMap (K := ℂ))
  map_id X := by
    let := overSpecComplex X
    ext p
    exact congrArg Scheme.Analytification.hom (Scheme.Hom.analytificationMap_id p)
  map_comp {X Y Z} f g := by
    let := overSpecComplex X
    let := overSpecComplex Y
    let := overSpecComplex Z
    let := homIsOverSpecComplex f
    let := homIsOverSpecComplex g
    ext p
    exact congrArg Scheme.Analytification.hom (Scheme.Hom.analytificationMap_comp f.left g.left p)

/-- Naturality of the comparison map `Analytification.toScheme` with respect to morphisms
of `ℂ`-schemes. -/
lemma analytificationFunctor_toScheme_natural {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y)
    (p : analytificationFunctor.obj X) :
    letI := overSpecComplex X
    letI := overSpecComplex Y
    (analytificationFunctor.map f p).toScheme = f.left p.toScheme := by
  let := overSpecComplex X
  let := overSpecComplex Y
  let := homIsOverSpecComplex f
  exact Scheme.Analytification.toScheme_analytificationMap f.left p

/-- The complex analytification functor sends closed immersions of `ℂ`-schemes to closed
embeddings of topological spaces. -/
theorem analytificationFunctor_isClosedEmbedding {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y)
    [IsClosedImmersion f.left] :
    Topology.IsClosedEmbedding (analytificationFunctor.map f) := by
  let := overSpecComplex X
  let := overSpecComplex Y
  let := homIsOverSpecComplex f
  exact Scheme.Hom.isClosedEmbedding_analytificationMap (K := ℂ) f.left

/-- The complex analytification of any complex projective scheme is compact and Hausdorff. -/
theorem analytificationFunctor_compact_t2_of_isProjectiveOver (X : Over (Spec (.of ℂ)))
    [letI := overSpecComplex X; X.left.IsProjectiveOver ℂ] :
    CompactSpace (analytificationFunctor.obj X) ∧ T2Space (analytificationFunctor.obj X) := by
  let := overSpecComplex X
  exact Scheme.Analytification.compactSpace_and_t2Space_of_isProjectiveOver (X := X.left)

/-! ### Part II: Flatness and Faithful Flatness of Adic Completions -/

section AdicCompletionFlat

variable {R : Type*} [CommRing R]

/-- For a Noetherian ring `R`, an ideal `I`, and any ideal `J`, the induced map on
`I`-adic completions `AdicCompletion I J → AdicCompletion I R` is injective (via the
Artin–Rees lemma). -/
lemma adicCompletion_map_subtype_injective [IsNoetherianRing R] (I J : Ideal R) :
    Function.Injective (AdicCompletion.map I J.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I J
  ext m
  have hmk : m ≤ m + k := Nat.le_add_right m k
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (m + k))
  have hxmk : (y : R) ∈ (I ^ (m + k) • ⊤ : Submodule R R) := by
    have h1 : (AdicCompletion.map I J.subtype x).val (m + k) = 0 := by
      rw [hx]
      rfl
    have hle : I ^ (m + k) • (⊤ : Submodule R J) ≤
        Submodule.comap J.subtype (I ^ (m + k) • (⊤ : Submodule R R)) := fun z hz =>
      Submodule.smul_induction_on hz
        (fun r hr s _ => by
          change J.subtype (r • s) ∈ I ^ (m + k) • (⊤ : Submodule R R)
          rw [map_smul]
          exact Submodule.smul_mem_smul hr Submodule.mem_top)
        (fun _ _ ha hb => add_mem ha hb)
    change Submodule.mapQ _ _ J.subtype hle (x.val (m + k)) = 0 at h1
    rw [← hy, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  have hy_inf : (y : R) ∈ I ^ m • J := by
    have h1 : (y : R) ∈ (I ^ (m + k) • ⊤ : Submodule R R) ⊓ J := ⟨hxmk, y.2⟩
    rw [hk (m + k) (Nat.le_add_left k m), Nat.add_sub_cancel] at h1
    exact Submodule.smul_induction_on h1
      (fun r hr s hs => Submodule.smul_mem_smul hr hs.2)
      (fun _ _ ha hb => add_mem ha hb)
  have hy_mem : y ∈ (I ^ m • ⊤ : Submodule R J) := by
    have h1 : (y : R) ∈ Submodule.map J.subtype (I ^ m • (⊤ : Submodule R J)) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      exact hy_inf
    rcases h1 with ⟨z, hz, hzy⟩
    exact Subtype.ext hzy ▸ hz
  have hxm : x.val m = Submodule.Quotient.mk y := by
    rw [← x.property hmk, ← hy]
    rfl
  change x.val m = 0
  rw [hxm, Submodule.Quotient.mk_eq_zero]
  exact hy_mem

/-- Naturality of `AdicCompletion.ofTensorProduct` with respect to `J.subtype : J →ₗ[R] R`. -/
lemma ofTensorProduct_lTensor_subtype (I J : Ideal R)
    (t : AdicCompletion I R ⊗[R] J) :
    AdicCompletion.ofTensorProduct I R (LinearMap.lTensor (AdicCompletion I R) J.subtype t) =
      AdicCompletion.map I J.subtype (AdicCompletion.ofTensorProduct I J t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    simp [LinearMap.lTensor_tmul, AdicCompletion.ofTensorProduct_tmul, AdicCompletion.map_of]
  | add x y hx hy =>
    simp [hx, hy]

/-- For any ideal `J` of a Noetherian ring `R`, tensoring `J.subtype` with
`AdicCompletion I R` yields an injective linear map. -/
lemma lTensor_subtype_injective_adicCompletion [IsNoetherianRing R] (I J : Ideal R) :
    Function.Injective (LinearMap.lTensor (AdicCompletion I R) J.subtype) := by
  intro x y h
  have h1 :
      AdicCompletion.ofTensorProduct I R (LinearMap.lTensor (AdicCompletion I R) J.subtype x) =
        AdicCompletion.ofTensorProduct I R (LinearMap.lTensor (AdicCompletion I R) J.subtype y) :=
    congrArg (AdicCompletion.ofTensorProduct I R) h
  rw [ofTensorProduct_lTensor_subtype, ofTensorProduct_lTensor_subtype] at h1
  exact (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I J).1
    (adicCompletion_map_subtype_injective I J h1)

/-- The `I`-adic completion of any Noetherian commutative ring `R` is flat over `R`. -/
theorem adicCompletion_flat_of_isNoetherian [IsNoetherianRing R] (I : Ideal R) :
    Module.Flat R (AdicCompletion I R) := by
  rw [Module.Flat.iff_lTensor_injective]
  intro J _
  exact lTensor_subtype_injective_adicCompletion I J

/-- For a proper ideal `I` of `R`, the extended ideal `I.map (algebraMap R (AdicCompletion I R))`
is strictly contained in `⊤`. -/
lemma ideal_map_adicCompletion_ne_top (I : Ideal R) (hI : I ≠ ⊤) :
    Ideal.map (algebraMap R (AdicCompletion I R)) I ≠ ⊤ := by
  intro h
  have h1 : (1 : AdicCompletion I R) ∈ Ideal.map (algebraMap R (AdicCompletion I R)) I := by
    rw [h]
    exact Submodule.mem_top
  rw [Ideal.map, Submodule.mem_span_set'] at h1
  rcases h1 with ⟨n, f, g, hsum⟩
  have heval := congrArg (AdicCompletion.eval I R 1) hsum
  rw [map_sum] at heval
  have hzero :
      ∑ i, AdicCompletion.eval I R 1 (f i • (g i : AdicCompletion I R)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases (g i).2 with ⟨r, hr, hrg⟩
    have hterm : f i • (g i : AdicCompletion I R) = r • f i := by
      rw [← hrg, smul_eq_mul, mul_comm, ← Algebra.smul_def]
    rw [hterm, map_smul]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I R 1 (f i))
    rw [← ha, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, pow_one]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  rw [hzero] at heval
  have hone :
      AdicCompletion.eval I R 1 (1 : AdicCompletion I R) =
        (Submodule.Quotient.mk (1 : R) : R ⧸ (I ^ 1 • (⊤ : Submodule R R))) := by
    rw [← map_one (algebraMap R (AdicCompletion I R)), AdicCompletion.algebraMap_apply, map_one]
    rfl
  rw [hone, eq_comm, Submodule.Quotient.mk_eq_zero, pow_one, smul_eq_mul, Ideal.mul_top] at heval
  exact hI ((Ideal.eq_top_iff_one I).mpr heval)

/-- A flat `R`-algebra `S` over a local ring `R` is faithfully flat provided `m_R · S ≠ S`. -/
lemma faithfullyFlat_of_flat_of_maximalIdeal_map_ne_top {S : Type*} [CommRing S]
    [IsLocalRing R] [Algebra R S] [Module.Flat R S]
    (hm : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ≠ ⊤) :
    Module.FaithfullyFlat R S := by
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨inferInstance, fun I hI htop => hm ?_⟩
  rw [Ideal.smul_top_eq_map] at htop
  have hItop : Ideal.map (algebraMap R S) I = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true]
    change x ∈ (Ideal.map (algebraMap R S) I).restrictScalars R
    rw [htop]
    trivial
  exact top_unique (hItop ▸ Ideal.map_mono (IsLocalRing.le_maximalIdeal hI))

/-- The maximal-adic completion of a Noetherian local ring `R` is faithfully flat over `R`. -/
theorem adicCompletion_faithfullyFlat_of_isLocalRing [IsNoetherianRing R] [IsLocalRing R] :
    Module.FaithfullyFlat R (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  have : Module.Flat R (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    adicCompletion_flat_of_isNoetherian (IsLocalRing.maximalIdeal R)
  exact faithfullyFlat_of_flat_of_maximalIdeal_map_ne_top
    (ideal_map_adicCompletion_ne_top (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top)

/-- Ring-homomorphism form: `algebraMap R (AdicCompletion (maximalIdeal R) R)` is
faithfully flat for any Noetherian local ring `R`. -/
theorem adicCompletion_ringHom_faithfullyFlat_of_isLocalRing [IsNoetherianRing R]
    [IsLocalRing R] :
    (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)).FaithfullyFlat := by
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  exact adicCompletion_faithfullyFlat_of_isLocalRing

end AdicCompletionFlat

/-! ### Part III: Comparison of Completed Local Rings and Faithful Flatness Criterion -/

section LocalCompletionComparison

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Given `f : A →+* B` mapping an ideal `I` into `J`, the induced ring homomorphism on
`n`-th power quotients `A ⧸ I^n →+* B ⧸ J^n`. -/
def quotientPowMap {I : Ideal A} {J : Ideal B} (f : A →+* B) (hIJ : I.map f ≤ J) (n : ℕ) :
    A ⧸ I ^ n →+* B ⧸ J ^ n :=
  Ideal.quotientMap (J ^ n) f (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hIJ n)

/-- Canonical identification `A ⧸ (I ^ n • (⊤ : Ideal A)) ≃+* A ⧸ I ^ n`. -/
def quotientSmulTopEquiv (I : Ideal A) (n : ℕ) :
    A ⧸ (I ^ n • (⊤ : Ideal A)) ≃+* A ⧸ I ^ n :=
  Ideal.quotEquivOfEq (by simp [smul_eq_mul])

/-- Level-`n` map on `A ⧸ (I ^ n • ⊤) →+* B ⧸ (J ^ n • ⊤)` matching the inverse system
defining `AdicCompletion`. -/
def quotientSmulTopMap {I : Ideal A} {J : Ideal B} (f : A →+* B) (hIJ : I.map f ≤ J)
    (n : ℕ) :
    A ⧸ (I ^ n • (⊤ : Ideal A)) →+* B ⧸ (J ^ n • (⊤ : Ideal B)) :=
  ((quotientSmulTopEquiv J n).symm.toRingHom.comp (quotientPowMap f hIJ n)).comp
    (quotientSmulTopEquiv I n).toRingHom

/-- Compatibility of `quotientSmulTopMap` with the transition maps in `AdicCompletion`. -/
lemma quotientSmulTopMap_transition {I : Ideal A} {J : Ideal B} (f : A →+* B)
    (hIJ : I.map f ≤ J) {m n : ℕ} (hmn : m ≤ n) (x : A ⧸ (I ^ n • (⊤ : Ideal A))) :
    AdicCompletion.transitionMap J B hmn (quotientSmulTopMap f hIJ n x) =
      quotientSmulTopMap f hIJ m (AdicCompletion.transitionMap I A hmn x) := by
  refine Quotient.inductionOn' x fun _ => rfl

/-- The canonical ring homomorphism on adic completions
`AdicCompletion I A →+* AdicCompletion J B` induced by `f : A →+* B` with `I.map f ≤ J`. -/
def mapCompletion {I : Ideal A} {J : Ideal B} (f : A →+* B) (hIJ : I.map f ≤ J) :
    AdicCompletion I A →+* AdicCompletion J B where
  toFun x :=
    ⟨fun n => quotientSmulTopMap f hIJ n (x.val n), fun {m n} hmn => by
      rw [quotientSmulTopMap_transition f hIJ hmn (x.val n), x.property hmn]⟩
  map_one' := by
    ext n
    exact map_one (quotientSmulTopMap f hIJ n)
  map_mul' x y := by
    ext n
    exact map_mul (quotientSmulTopMap f hIJ n) (x.val n) (y.val n)
  map_zero' := by
    ext n
    exact map_zero (quotientSmulTopMap f hIJ n)
  map_add' x y := by
    ext n
    exact map_add (quotientSmulTopMap f hIJ n) (x.val n) (y.val n)

/-- Naturality square relating `f : A →+* B` and `mapCompletion f hIJ`. -/
lemma mapCompletion_comp_algebraMap {I : Ideal A} {J : Ideal B} (f : A →+* B)
    (hIJ : I.map f ≤ J) :
    (mapCompletion f hIJ).comp (algebraMap A (AdicCompletion I A)) =
      (algebraMap B (AdicCompletion J B)).comp f := by
  ext a n
  rfl

/-- For a local homomorphism `f : A →+* B` of local rings, `m_A` maps into `m_B`. -/
lemma map_maximalIdeal_le [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    (IsLocalRing.maximalIdeal A).map f ≤ IsLocalRing.maximalIdeal B := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
    (IsLocalRing.mem_maximalIdeal _).1 hx (isUnit_of_map_unit f x hu)

/-- If `quotientPowMap f hIJ n` is bijective for every `n : ℕ`, then `mapCompletion f hIJ`
is bijective. -/
lemma mapCompletion_bijective_of_quotientPow_bijective {I : Ideal A} {J : Ideal B}
    (f : A →+* B) (hIJ : I.map f ≤ J)
    (hbij : ∀ n : ℕ, Function.Bijective (quotientPowMap f hIJ n)) :
    Function.Bijective (mapCompletion f hIJ) := by
  have hbij' : ∀ n : ℕ, Function.Bijective (quotientSmulTopMap f hIJ n) := fun n =>
    ((quotientSmulTopEquiv J n).symm.bijective.comp (hbij n)).comp
      (quotientSmulTopEquiv I n).bijective
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · ext n
    exact (hbij' n).1 (congrArg (fun z => z.val n) hxy)
  · choose x hx using fun n => (hbij' n).2 (y.val n)
    refine ⟨⟨x, fun {m n} hmn => (hbij' m).1 ?_⟩, ?_⟩
    · rw [← quotientSmulTopMap_transition f hIJ hmn (x n), hx n, y.property hmn, hx m]
    · ext n
      exact hx n

/-- Ring isomorphism between adic completions induced by levelwise bijections on
`A ⧸ I^n → B ⧸ J^n`. -/
noncomputable def completionRingEquivOfQuotientPowBijective {I : Ideal A} {J : Ideal B}
    (f : A →+* B) (hIJ : I.map f ≤ J)
    (hbij : ∀ n : ℕ, Function.Bijective (quotientPowMap f hIJ n)) :
    AdicCompletion I A ≃+* AdicCompletion J B :=
  RingEquiv.ofBijective (mapCompletion f hIJ)
    (mapCompletion_bijective_of_quotientPow_bijective f hIJ hbij)

/-- A bijective ring homomorphism is faithfully flat. -/
lemma ringHom_faithfullyFlat_of_bijective (f : A →+* B) (hf : Function.Bijective f) :
    f.FaithfullyFlat := RingHom.FaithfullyFlat.of_bijective hf

/-- Composition of faithfully flat ring homomorphisms is faithfully flat. -/
lemma ringHom_faithfullyFlat_comp {C : Type*} [CommRing C] {f : A →+* B} {g : B →+* C}
    (hf : f.FaithfullyFlat) (hg : g.FaithfullyFlat) : (g.comp f).FaithfullyFlat := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.FaithfullyFlat A B := hf
  have : Module.FaithfullyFlat B C := hg
  exact Module.FaithfullyFlat.trans A B C

/-- **Serre's Faithful Flatness Criterion (Completion Form)**:
If `f : A →+* B` is a local homomorphism of Noetherian local rings whose induced map on
maximal-adic completions `mapCompletion f (map_maximalIdeal_le f)` is bijective, then `f`
is faithfully flat. -/
theorem faithfullyFlat_of_mapCompletion_bijective [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (hbij : Function.Bijective (mapCompletion f (map_maximalIdeal_le f))) :
    f.FaithfullyFlat := by
  have hA : (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)).FaithfullyFlat :=
    adicCompletion_ringHom_faithfullyFlat_of_isLocalRing
  have hB : (algebraMap B (AdicCompletion (IsLocalRing.maximalIdeal B) B)).FaithfullyFlat :=
    adicCompletion_ringHom_faithfullyFlat_of_isLocalRing
  have hmap : (mapCompletion f (map_maximalIdeal_le f)).FaithfullyFlat :=
    ringHom_faithfullyFlat_of_bijective _ hbij
  have hcomp :
      ((algebraMap B (AdicCompletion (IsLocalRing.maximalIdeal B) B)).comp f).FaithfullyFlat := by
    rw [← mapCompletion_comp_algebraMap f (map_maximalIdeal_le f)]
    exact ringHom_faithfullyFlat_comp hA hmap
  exact PaperLib.RingHom.FaithfullyFlat.of_comp hcomp hB

/-- **Serre's Faithful Flatness Criterion (Artinian Quotient Form)**:
If `f : A →+* B` is a local homomorphism of Noetherian local rings such that
`A ⧸ m_A^n → B ⧸ m_B^n` is bijective for every `n : ℕ`, then `f` is faithfully flat. -/
theorem faithfullyFlat_of_quotientPow_bijective [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (hbij : ∀ n : ℕ, Function.Bijective (quotientPowMap f (map_maximalIdeal_le f) n)) :
    f.FaithfullyFlat :=
  faithfullyFlat_of_mapCompletion_bijective f
    (mapCompletion_bijective_of_quotientPow_bijective f (map_maximalIdeal_le f) hbij)

/-- Under the hypotheses of Serre's criterion, `f : A →+* B` is injective and every ideal
`I` of `A` satisfies `(I.map f).comap f = I`. -/
theorem injective_and_comap_map_of_quotientPow_bijective [IsNoetherianRing A]
    [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (hbij : ∀ n : ℕ, Function.Bijective (quotientPowMap f (map_maximalIdeal_le f) n)) :
    Function.Injective f ∧ ∀ I : Ideal A, (I.map f).comap f = I := by
  have hf : f.FaithfullyFlat := faithfullyFlat_of_quotientPow_bijective f hbij
  refine ⟨hf.injective, fun I => le_antisymm ?_ Ideal.le_comap_map⟩
  let : Algebra A B := f.toAlgebra
  have : Module.FaithfullyFlat A B := hf
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hff : (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] B)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  apply hff.injective
  simp only [map_zero]
  change Ideal.Quotient.mk I x ⊗ₜ[A] (1 : B) = 0
  have h1 : Ideal.Quotient.mk I x ⊗ₜ[A] (1 : B) = (1 : A ⧸ I) ⊗ₜ[A] (f x) := by
    rw [show Ideal.Quotient.mk I x = x • (1 : A ⧸ I) by
      rw [Algebra.smul_def, mul_one]; rfl]
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  rw [h1]
  have hmem : f x ∈ Submodule.span B (f '' (I : Set A)) := hx
  refine Submodule.span_induction (p := fun b _ => (1 : A ⧸ I) ⊗ₜ[A] b = 0) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, ha, rfl⟩
    rw [show f a = a • (1 : B) by rw [Algebra.smul_def, mul_one]; rfl,
      ← TensorProduct.smul_tmul,
      show a • (1 : A ⧸ I) = Ideal.Quotient.mk I a by rw [Algebra.smul_def, mul_one]; rfl,
      Ideal.Quotient.eq_zero_iff_mem.2 ha, TensorProduct.zero_tmul]
  · simp only [TensorProduct.tmul_zero]
  · intro b₁ b₂ _ _ h₁ h₂
    rw [TensorProduct.tmul_add, h₁, h₂, add_zero]
  · intro r b _ hb
    calc (1 : A ⧸ I) ⊗ₜ[A] (r • b)
        = ((1 : A ⧸ I) * 1) ⊗ₜ[A] (r * b) := by rw [mul_one, smul_eq_mul]
      _ = ((1 : A ⧸ I) ⊗ₜ[A] r) * ((1 : A ⧸ I) ⊗ₜ[A] b) :=
          (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
      _ = 0 := by rw [hb, mul_zero]

end LocalCompletionComparison

/-! ### Part IV: Algebraic Local Ring of `ℂⁿ` at the Origin and Formal Power Series -/

section AffineOriginComparison

/-- The maximal ideal of polynomials in `ℂ[X₁, …, Xₙ]` vanishing at the origin `0 ∈ ℂⁿ`. -/
noncomputable def originIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.eval (0 : Fin n → ℂ))

/-- `originIdeal n` is a maximal ideal of `ℂ[X₁, …, Xₙ]`. -/
lemma originIdeal_isMaximal (n : ℕ) : (originIdeal n).IsMaximal := by
  exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨MvPolynomial.C c, by simp⟩

instance originIdeal_isPrime (n : ℕ) : (originIdeal n).IsPrime :=
  (originIdeal_isMaximal n).isPrime

/-- The algebraic local ring `𝒪_{𝔸ⁿ_ℂ, 0}` of complex affine `n`-space at the origin. -/
abbrev AlgebraicOriginLocalRing (n : ℕ) :=
  Localization.AtPrime (originIdeal n)

/-- Every polynomial not in `originIdeal n` maps to a unit in `ℂ⟦X₁, …, Xₙ⟧`. -/
lemma isUnit_coe_mvPowerSeries_of_not_mem_originIdeal (n : ℕ)
    {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ (originIdeal n).primeCompl) :
    IsUnit ((p : MvPowerSeries (Fin n) ℂ)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  have hcc : MvPowerSeries.constantCoeff (p : MvPowerSeries (Fin n) ℂ) =
      MvPolynomial.eval (0 : Fin n → ℂ) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp' hq' => simp [hp', hq']
    | mul_X p i _ => simp
  rw [hcc]
  exact hp

/-- The polynomial embedding `ℂ[X₁, …, Xₙ] → ℂ⟦X₁, …, Xₙ⟧` sends `originIdeal n` into the
maximal ideal of `ℂ⟦X₁, …, Xₙ⟧`. -/
lemma map_originIdeal_le_maximalIdeal (n : ℕ) :
    (originIdeal n).map
      (MvPolynomial.coeToMvPowerSeries.ringHom :
        MvPolynomial (Fin n) ℂ →+* MvPowerSeries (Fin n) ℂ) ≤
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  change ¬ IsUnit (p : MvPowerSeries (Fin n) ℂ)
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp only [originIdeal, RingHom.mem_ker, MvPolynomial.eval_zero] at hp
  simp only [isUnit_iff_ne_zero, not_not]
  exact hp

/-- Characterization of powers of `originIdeal n` by vanishing of low-degree coefficients. -/
lemma mem_originIdeal_pow_iff (n k : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    p ∈ originIdeal n ^ k ↔
      ∀ d : Fin n →₀ ℕ, d.sum (fun _ e => e) < k →
        MvPowerSeries.coeff d (p : MvPowerSeries (Fin n) ℂ) = 0 := by
  simp_rw [MvPolynomial.coeff_coe]
  constructor
  · intro hp
    induction k generalizing p with
    | zero =>
      intro d hd
      exact absurd hd (Nat.not_lt_zero _)
    | succ k ih =>
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro a ha b hb d hd
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hadd : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
        by_cases hx2 : x.2 = 0
        · rw [hx2]
          have hb0 : b.coeff 0 = 0 := by
            rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
            exact hb
          rw [hb0, mul_zero]
        · have hpos : 1 ≤ x.2.sum (fun _ e => e) := by
            obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx2
            have hi_pos : 1 ≤ x.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            exact hi_pos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
          have hsum : x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) =
              d.sum (fun _ e => e) := by
            rw [← hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          have hx1 : x.1.sum (fun _ e => e) < k := by omega
          rw [ih a ha x.1 hx1, zero_mul]
      · intro x y hx hy d hd
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx d hd, hy d hd, add_zero]
  · intro h
    rw [MvPolynomial.as_sum p]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdk : k ≤ d.sum (fun _ e => e) := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp hd) (h d (not_le.mp hlt))
    rw [MvPolynomial.monomial_eq]
    refine Ideal.mul_mem_left _ _ ?_
    have hprod : ∀ s : Finset (Fin n),
        (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ d i) ∈
          originIdeal n ^ (∑ i ∈ s, d i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp
      | @insert i s his ih =>
        rw [Finset.prod_insert his, Finset.sum_insert his, pow_add]
        refine Ideal.mul_mem_mul ?_ ih
        refine Ideal.pow_mem_pow ?_ (d i)
        change MvPolynomial.eval (0 : Fin n → ℂ) (MvPolynomial.X i) = 0
        simp
    exact Ideal.pow_le_pow_right hdk (hprod d.support)

/-- Characterization of powers of the maximal ideal of `ℂ⟦X₁, …, Xₙ⟧` by vanishing of
low-degree coefficients. -/
lemma mem_mvPowerSeries_maximalIdeal_pow_iff (n k : ℕ) (f : MvPowerSeries (Fin n) ℂ) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) ^ k ↔
      ∀ d : Fin n →₀ ℕ, d.sum (fun _ e => e) < k → MvPowerSeries.coeff d f = 0 := by
  have hmem_m : ∀ g : MvPowerSeries (Fin n) ℂ,
      g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) ↔
        MvPowerSeries.constantCoeff g = 0 := by
    intro g
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not]
  induction k generalizing f with
  | zero =>
    simp
  | succ k ih =>
    constructor
    · intro hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro g hg h hh d hd
        rw [MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp2 : p.2 = 0
        · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, (hmem_m h).mp hh, mul_zero]
        · have hpos : 0 < p.2.sum (fun _ e => e) := by
            obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hp2
            exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
          have hsum : p.1.sum (fun _ e => e) + p.2.sum (fun _ e => e) = d.sum (fun _ e => e) := by
            rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          rw [(ih g).mp hg p.1 (by omega), zero_mul]
      · intro g₁ g₂ hg₁ hg₂ d hd
        rw [map_add, hg₁ d hd, hg₂ d hd, add_zero]
    · intro hf
      let g : Fin n → MvPowerSeries (Fin n) ℂ := fun i d =>
        if ∀ j < i, d j = 0 then MvPowerSeries.coeff (d + Finsupp.single i 1) f else 0
      have hg : ∀ (i : Fin n) (d : Fin n →₀ ℕ),
          MvPowerSeries.coeff d (g i) =
            if ∀ j < i, d j = 0 then MvPowerSeries.coeff (d + Finsupp.single i 1) f else 0 :=
        fun _ _ => rfl
      have hXmul : ∀ (i : Fin n) (e : Fin n →₀ ℕ),
          MvPowerSeries.coeff e (MvPowerSeries.X i * g i) =
            if e i ≠ 0 ∧ ∀ j < i, e j = 0 then MvPowerSeries.coeff e f else 0 := by
        intro i e
        rw [MvPowerSeries.coeff_mul]
        by_cases hei : e i = 0
        · rw [ite_eq_right (by simp [hei])]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [MvPowerSeries.coeff_X]
          split_ifs with h1
          · rw [Finset.mem_antidiagonal] at hp
            have := congrArg (fun d : Fin n →₀ ℕ => d i) hp
            simp [h1, hei] at this
          · rw [zero_mul]
        · let e' : Fin n →₀ ℕ := e - Finsupp.single i 1
          have hadd : e' + Finsupp.single i 1 = e := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [e']; omega
            · simp [e', hji]
          rw [Finset.sum_eq_single (Finsupp.single i 1, e')]
          · rw [MvPowerSeries.coeff_X, ite_eq_left rfl, one_mul, hg, hadd]
            have hlt : (∀ j < i, e' j = 0) ↔ ∀ j < i, e j = 0 := by
              refine forall₂_congr fun j hj => ?_
              simp [e', ne_of_lt hj]
            simp [hei, hlt]
          · intro p hp hne
            rw [MvPowerSeries.coeff_X]
            split_ifs with h1
            · exfalso
              apply hne
              rw [Finset.mem_antidiagonal] at hp
              ext j
              · simp [h1]
              · have := congrArg (fun d : Fin n →₀ ℕ => d j) hp
                simp only [Finsupp.coe_add, Pi.add_apply] at this
                rw [h1] at this
                by_cases hji : j = i
                · subst hji; simp [e'] at this ⊢; omega
                · simpa [e', hji] using this
            · rw [zero_mul]
          · intro hnotmem
            exfalso
            apply hnotmem
            rw [Finset.mem_antidiagonal, add_comm, hadd]
      have hfeq : f = ∑ i : Fin n, g i * MvPowerSeries.X i := by
        ext e
        rw [map_sum]
        simp_rw [mul_comm (g _) (MvPowerSeries.X _), hXmul]
        by_cases he : e = 0
        · subst he
          rw [hf 0 (by simp)]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          simp
        · obtain ⟨i, hi, hmin⟩ : ∃ i : Fin n, e i ≠ 0 ∧ ∀ j < i, e j = 0 := by
            have hne : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr he
            refine ⟨e.support.min' hne, Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne), ?_⟩
            intro j hj
            by_contra hje
            exact absurd (Finset.min'_le _ j (Finsupp.mem_support_iff.mpr hje)) (not_le.mpr hj)
          rw [Finset.sum_eq_single i]
          · rw [ite_eq_left ⟨hi, hmin⟩]
          · intro j _ hji
            rw [ite_eq_right]
            rintro ⟨hj1, hj2⟩
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · exact hj1 (hmin j hlt)
            · exact hi (hj2 i hgt)
          · intro hi'
            exact absurd (Finset.mem_univ i) hi'
      rw [hfeq, pow_succ]
      refine Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ ?_
      · refine (ih (g i)).mpr fun d hd => ?_
        rw [hg]
        split_ifs with hlt
        · apply hf
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          simp only [Finsupp.sum_single_index]
          omega
        · rfl
      · rw [hmem_m]
        exact MvPowerSeries.constantCoeff_X i

/-- For every `k : ℕ`, the polynomial embedding induces a bijection
`ℂ[X₁, …, Xₙ] ⧸ (originIdeal n)^k ≃ ℂ⟦X₁, …, Xₙ⟧ ⧸ m^k`. -/
lemma mvPolynomialToPowerSeries_quotientPow_bijective (n k : ℕ) :
    Function.Bijective
      (quotientPowMap
        (MvPolynomial.coeToMvPowerSeries.ringHom :
          MvPolynomial (Fin n) ℂ →+* MvPowerSeries (Fin n) ℂ)
        (map_originIdeal_le_maximalIdeal n) k) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_originIdeal_pow_iff]
    rw [quotientPowMap, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      mem_mvPowerSeries_maximalIdeal_pow_iff] at hx
    exact hx
  · intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    let S : Finset (Fin n →₀ ℕ) :=
      Finset.univ.image (fun g : Fin n → Fin k =>
        Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ)))
    let p : MvPolynomial (Fin n) ℂ :=
      ∑ d ∈ S, MvPolynomial.monomial d (MvPowerSeries.coeff d f)
    refine ⟨Ideal.Quotient.mk _ p, ?_⟩
    rw [quotientPowMap, Ideal.quotientMap_mk, Ideal.Quotient.eq,
      mem_mvPowerSeries_maximalIdeal_pow_iff]
    intro d hd
    have hdS : d ∈ S := by
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨d i, ?_⟩, Finset.mem_univ _, ?_⟩
      · by_cases hi : i ∈ d.support
        · exact lt_of_le_of_lt
            (Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hi) hd
        · simp only [Finsupp.mem_support_iff, not_not] at hi
          omega
      · ext i
        simp
    rw [map_sub, sub_eq_zero]
    change p.coeff d = MvPowerSeries.coeff d f
    simp [p, hdS]

/-- The formal power series ring `ℂ⟦X₁, …, Xₙ⟧` is complete with respect to its maximal
ideal: the canonical completion map is bijective. -/
lemma mvPowerSeries_algebraMap_adicCompletion_bijective (n : ℕ) :
    Function.Bijective
      (algebraMap (MvPowerSeries (Fin n) ℂ)
        (AdicCompletion (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ))
          (MvPowerSeries (Fin n) ℂ))) := by
  set R := MvPowerSeries (Fin n) ℂ
  set m := IsLocalRing.maximalIdeal R
  constructor
  · intro f g hfg
    ext d
    have hk : d.sum (fun _ e => e) < d.sum (fun _ e => e) + 1 := Nat.lt_succ_self _
    have hq : Submodule.Quotient.mk (p := m ^ (d.sum (fun _ e => e) + 1) • (⊤ : Submodule R R)) f =
        Submodule.Quotient.mk g := congrArg (fun z => z.val (d.sum (fun _ e => e) + 1)) hfg
    rw [Submodule.Quotient.eq] at hq
    have hmem : f - g ∈ m ^ (d.sum (fun _ e => e) + 1) := by
      simpa [smul_eq_mul] using hq
    have hcoeff := (mem_mvPowerSeries_maximalIdeal_pow_iff n (d.sum (fun _ e => e) + 1) (f - g)).1
      hmem d hk
    rw [map_sub, sub_eq_zero] at hcoeff
    exact hcoeff
  · intro x
    choose g hg using fun k =>
      Submodule.Quotient.mk_surjective (m ^ k • (⊤ : Submodule R R)) (x.val k)
    have hcompat : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
        ∀ d : Fin n →₀ ℕ, d.sum (fun _ e => e) < k₁ →
          MvPowerSeries.coeff d (g k₂) = MvPowerSeries.coeff d (g k₁) := by
      intro k₁ k₂ hle d hd
      have htr : AdicCompletion.transitionMap m R hle (x.val k₂) = x.val k₁ := x.property hle
      rw [← hg k₂, ← hg k₁] at htr
      have hq : Submodule.Quotient.mk (p := m ^ k₁ • (⊤ : Submodule R R)) (g k₂) =
          Submodule.Quotient.mk (g k₁) := htr
      rw [Submodule.Quotient.eq] at hq
      have hmem : g k₂ - g k₁ ∈ m ^ k₁ := by
        simpa [smul_eq_mul] using hq
      have hcoeff := (mem_mvPowerSeries_maximalIdeal_pow_iff n k₁ (g k₂ - g k₁)).1 hmem d hd
      rw [map_sub, sub_eq_zero] at hcoeff
      exact hcoeff
    let f : R := fun d => MvPowerSeries.coeff d (g (d.sum (fun _ e => e) + 1))
    refine ⟨f, ?_⟩
    ext k
    change Submodule.Quotient.mk (p := m ^ k • (⊤ : Submodule R R)) _ = x.val k
    rw [← hg k, Submodule.Quotient.eq]
    have hmem : f - g k ∈ m ^ k := by
      rw [mem_mvPowerSeries_maximalIdeal_pow_iff]
      intro d hd
      rw [map_sub, sub_eq_zero]
      exact (hcompat hd d (Nat.lt_succ_self _)).symm
    simpa [smul_eq_mul] using hmem

/-- Canonical ring isomorphism identifying `ℂ⟦X₁, …, Xₙ⟧` with its own maximal-adic
completion. -/
noncomputable def mvPowerSeriesEquivCompletion (n : ℕ) :
    MvPowerSeries (Fin n) ℂ ≃+*
      AdicCompletion (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ))
        (MvPowerSeries (Fin n) ℂ) :=
  RingEquiv.ofBijective _ (mvPowerSeries_algebraMap_adicCompletion_bijective n)

/-- The `(originIdeal n)`-adic completion of `ℂ[X₁, …, Xₙ]` is isomorphic as a ring to
the formal power series ring `ℂ⟦X₁, …, Xₙ⟧`. -/
noncomputable def mvPolynomialCompletionEquivPowerSeries (n : ℕ) :
    AdicCompletion (originIdeal n) (MvPolynomial (Fin n) ℂ) ≃+* MvPowerSeries (Fin n) ℂ :=
  (completionRingEquivOfQuotientPowBijective
      (MvPolynomial.coeToMvPowerSeries.ringHom :
        MvPolynomial (Fin n) ℂ →+* MvPowerSeries (Fin n) ℂ)
      (map_originIdeal_le_maximalIdeal n)
      (mvPolynomialToPowerSeries_quotientPow_bijective n)).trans
    (mvPowerSeriesEquivCompletion n).symm

private lemma degree_eq_finite (n k : ℕ) :
    { d : Fin n →₀ ℕ | Finsupp.degree d = k }.Finite := by
  have hpi : (Set.pi (Set.univ : Set (Fin n)) fun _ : Fin n => Set.Iic k).Finite :=
    Set.Finite.pi fun _ => Set.finite_Iic k
  refine (hpi.image Finsupp.equivFunOnFinite.symm).subset ?_
  intro d hd
  refine ⟨d, ?_, by ext i; simp⟩
  intro i _
  change d i ≤ k
  by_cases hi : d i = 0
  · simp [hi]
  · rw [← hd, Finsupp.degree_apply]
    exact Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 hi)

private noncomputable def homPoly (n k : ℕ) (f : MvPowerSeries (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ d ∈ (degree_eq_finite n k).toFinset, MvPolynomial.monomial d (MvPowerSeries.coeff d f)

private lemma coeff_homPoly (n k : ℕ) (f : MvPowerSeries (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    (homPoly n k f).coeff d = if Finsupp.degree d = k then MvPowerSeries.coeff d f else 0 := by
  classical
  simp [homPoly, MvPolynomial.coeff_monomial]

/-- The formal power series ring `ℂ⟦X₁, …, Xₙ⟧` is Noetherian (via completeness and finite
generation of its maximal ideal, or transfer from `AdicCompletion`). -/
instance mvPowerSeries_isNoetherianRing (n : ℕ) :
    IsNoetherianRing (MvPowerSeries (Fin n) ℂ) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let S : Set (MvPolynomial (Fin n) ℂ) :=
    { p | ∃ (k : ℕ) (f : MvPowerSeries (Fin n) ℂ),
      f ∈ J ∧ (∀ d, Finsupp.degree d < k → MvPowerSeries.coeff d f = 0) ∧
        p = homPoly n k f }
  have hfg : (Submodule.span (MvPolynomial (Fin n) ℂ) S).FG :=
    IsNoetherian.noetherian _
  obtain ⟨s', hs'sub, hs'eq⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset S).1 hfg
  have hmem : ∀ a : s', ∃ (k : ℕ) (f : MvPowerSeries (Fin n) ℂ),
      f ∈ J ∧ (∀ d, Finsupp.degree d < k → MvPowerSeries.coeff d f = 0) ∧
        (a : MvPolynomial (Fin n) ℂ) = homPoly n k f :=
    fun a => hs'sub a.2
  choose k gen hgenJ hgenOrd hgenHom using hmem
  have hstep : ∀ (N : ℕ) (h : MvPowerSeries (Fin n) ℂ),
      h ∈ J → (∀ d, Finsupp.degree d < N → MvPowerSeries.coeff d h = 0) →
      ∃ p : s' → MvPolynomial (Fin n) ℂ,
        (∀ i d, Finsupp.degree d + k i ≠ N → (p i).coeff d = 0) ∧
        (∀ d, Finsupp.degree d < N + 1 →
          MvPowerSeries.coeff d
            (h - ∑ i : s', (p i : MvPowerSeries (Fin n) ℂ) * gen i) = 0) := by
    intro N h hhJ hhOrd
    have hhom_mem : homPoly n N h ∈ Submodule.span (MvPolynomial (Fin n) ℂ) (s' : Set _) := by
      rw [← hs'eq]
      exact Submodule.subset_span ⟨N, h, hhJ, hhOrd, rfl⟩
    obtain ⟨q, hq⟩ := Submodule.mem_span_finset'.1 hhom_mem
    let p : s' → MvPolynomial (Fin n) ℂ := fun i =>
      if k i ≤ N then MvPolynomial.homogeneousComponent (N - k i) (q i) else 0
    have hp_coeff : ∀ i d,
        (p i).coeff d = if Finsupp.degree d + k i = N then (q i).coeff d else 0 := by
      intro i d
      dsimp [p]
      split_ifs with h1 h2 h2
      · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by omega)]
      · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right (by omega)]
      · omega
      · simp
    have hcomp_mul : ∀ i : s',
        MvPolynomial.homogeneousComponent N (q i * (i : MvPolynomial (Fin n) ℂ)) =
          p i * homPoly n (k i) (gen i) := by
      intro i
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul, hgenHom i]
      by_cases hd : Finsupp.degree d = N
      · rw [ite_eq_left hd]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hdeg : Finsupp.degree x.1 + Finsupp.degree x.2 = N := by
          rw [← map_add, Finset.mem_antidiagonal.1 hx, hd]
        rw [coeff_homPoly, hp_coeff]
        by_cases hx2 : Finsupp.degree x.2 = k i
        · rw [ite_eq_left hx2, ite_eq_left (by omega)]
        · rw [ite_eq_right hx2, mul_zero, mul_zero]
      · rw [ite_eq_right hd]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        have hdeg : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree d := by
          rw [← map_add, Finset.mem_antidiagonal.1 hx]
        rw [coeff_homPoly, hp_coeff]
        by_cases hx2 : Finsupp.degree x.2 = k i
        · rw [ite_eq_left hx2, ite_eq_right (by omega), zero_mul]
        · rw [ite_eq_right hx2, mul_zero]
    have hhom_eq : homPoly n N h = ∑ i : s', p i * homPoly n (k i) (gen i) := by
      have h1 : MvPolynomial.homogeneousComponent N (homPoly n N h) = homPoly n N h := by
        ext d
        rw [MvPolynomial.coeff_homogeneousComponent, coeff_homPoly]
        split_ifs <;> rfl
      rw [← h1, ← hq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [smul_eq_mul] using hcomp_mul i
    refine ⟨p, fun i d hne => by rw [hp_coeff, ite_eq_right hne], ?_⟩
    intro d hd
    rw [map_sub, map_sum]
    by_cases hlt : Finsupp.degree d < N
    · rw [hhOrd d hlt, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hdeg : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree d := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [MvPolynomial.coeff_coe, hp_coeff]
      by_cases hx2 : Finsupp.degree x.2 < k i
      · rw [hgenOrd i x.2 hx2, mul_zero]
      · rw [ite_eq_right (by omega), zero_mul]
    · have heq : Finsupp.degree d = N := by omega
      have hterm : ∀ i : s',
          MvPowerSeries.coeff d ((p i : MvPowerSeries (Fin n) ℂ) * gen i) =
            (p i * homPoly n (k i) (gen i)).coeff d := by
        intro i
        rw [MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hdeg : Finsupp.degree x.1 + Finsupp.degree x.2 = N := by
          rw [← map_add, Finset.mem_antidiagonal.1 hx, heq]
        rw [MvPolynomial.coeff_coe, coeff_homPoly, hp_coeff]
        by_cases hx2 : Finsupp.degree x.2 < k i
        · simp [hgenOrd i x.2 hx2]
        · by_cases hx2' : Finsupp.degree x.2 = k i
          · rw [ite_eq_left hx2']
          · rw [ite_eq_right (by omega), zero_mul, ite_eq_right hx2', mul_zero]
      simp_rw [hterm]
      rw [← MvPolynomial.coeff_sum, ← hhom_eq, coeff_homPoly, ite_eq_left heq, sub_self]
  refine ⟨Finset.univ.image gen, ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨i, rfl⟩
    exact hgenJ i
  · intro g hg
    let State (N : ℕ) :=
      { h : MvPowerSeries (Fin n) ℂ //
        h ∈ J ∧ ∀ d, Finsupp.degree d < N → MvPowerSeries.coeff d h = 0 }
    let nextP (N : ℕ) (st : State N) : s' → MvPolynomial (Fin n) ℂ :=
      Classical.choose (hstep N st.1 st.2.1 st.2.2)
    have nextP_spec (N : ℕ) (st : State N) :=
      Classical.choose_spec (hstep N st.1 st.2.1 st.2.2)
    let seq : (N : ℕ) → State N :=
      Nat.rec
        ⟨g, hg, fun d hd => absurd hd (Nat.not_lt_zero _)⟩
        fun N st =>
          ⟨st.1 - ∑ i : s', ((nextP N st i : MvPowerSeries (Fin n) ℂ) * gen i),
            J.sub_mem st.2.1 (J.sum_mem fun i _ => J.mul_mem_left _ (hgenJ i)),
            (nextP_spec N st).2⟩
    let P (N : ℕ) : s' → MvPolynomial (Fin n) ℂ := nextP N (seq N)
    have hP_zero : ∀ N i d, Finsupp.degree d + k i ≠ N → (P N i).coeff d = 0 :=
      fun N => (nextP_spec N (seq N)).1
    have hseq_eq : ∀ M : ℕ,
        (seq M).1 =
          g - ∑ i : s',
            (∑ N ∈ Finset.range M, (P N i : MvPowerSeries (Fin n) ℂ)) * gen i := by
      intro M
      induction M with
      | zero => simp [seq]
      | succ M ih =>
        change (seq M).1 - ∑ i : s', (P M i : MvPowerSeries (Fin n) ℂ) * gen i = _
        rw [ih, sub_sub]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_range_succ, add_mul]
    let a : s' → MvPowerSeries (Fin n) ℂ :=
      fun i d => (P (Finsupp.degree d + k i) i).coeff d
    have hg_eq : g = ∑ i : s', a i * gen i := by
      ext d
      let M := Finsupp.degree d + 1
      have h0 : MvPowerSeries.coeff d (seq M).1 = 0 :=
        (seq M).2.2 d (Nat.lt_succ_self _)
      rw [hseq_eq M, map_sub, sub_eq_zero] at h0
      rw [h0, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hdeg : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree d := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      by_cases hx2 : Finsupp.degree x.2 < k i
      · rw [hgenOrd i x.2 hx2, mul_zero, mul_zero]
      · congr 1
        rw [map_sum, MvPowerSeries.coeff_apply]
        have hmemM : Finsupp.degree x.1 + k i ∈ Finset.range M := by
          rw [Finset.mem_range]
          omega
        rw [Finset.sum_eq_single (Finsupp.degree x.1 + k i)]
        · rw [MvPolynomial.coeff_coe]
        · intro N _ hN
          rw [MvPolynomial.coeff_coe]
          exact hP_zero N i x.1 (Ne.symm hN)
        · intro hnot
          exact absurd hmemM hnot
    rw [hg_eq]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
    exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem gen (Finset.mem_univ i)))

/-- The canonical ring homomorphism from the algebraic local ring `𝒪_{𝔸ⁿ_ℂ, 0}` to the
formal power series ring `ℂ⟦X₁, …, Xₙ⟧`. -/
noncomputable def algebraicToFormalPowerSeries (n : ℕ) :
    AlgebraicOriginLocalRing n →+* MvPowerSeries (Fin n) ℂ :=
  IsLocalization.lift (M := (originIdeal n).primeCompl)
    (g := (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial (Fin n) ℂ →+* MvPowerSeries (Fin n) ℂ))
    (fun y => isUnit_coe_mvPowerSeries_of_not_mem_originIdeal n y.2)

/-- `algebraicToFormalPowerSeries n` is a local homomorphism of local rings. -/
instance algebraicToFormalPowerSeries_isLocalHom (n : ℕ) :
    IsLocalHom (algebraicToFormalPowerSeries n) :=
  ⟨fun x hx => by
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (originIdeal n).primeCompl x
    have hmul :
        IsLocalization.mk' (AlgebraicOriginLocalRing n) p s *
            algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n) s =
          algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n) p :=
      IsLocalization.mk'_spec _ p s
    have hs : IsUnit (algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n) s) :=
      IsLocalization.map_units _ s
    have hp_unit :
        IsUnit ((MvPolynomial.coeToMvPowerSeries.ringHom :
          MvPolynomial (Fin n) ℂ →+* MvPowerSeries (Fin n) ℂ) p) := by
      have h := hx.mul (hs.map (algebraicToFormalPowerSeries n))
      rw [← map_mul, hmul] at h
      rwa [show algebraicToFormalPowerSeries n
          (algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n) p) =
          (MvPolynomial.coeToMvPowerSeries.ringHom :
            MvPolynomial (Fin n) ℂ →+* MvPowerSeries (Fin n) ℂ) p from
        IsLocalization.lift_eq _ p] at h
    have hp : p ∈ (originIdeal n).primeCompl := by
      intro hp_mem
      have hmem :
          (MvPolynomial.coeToMvPowerSeries.ringHom :
            MvPolynomial (Fin n) ℂ →+* MvPowerSeries (Fin n) ℂ) p ∈
            IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) :=
        map_originIdeal_le_maximalIdeal n (Ideal.mem_map_of_mem _ hp_mem)
      exact (IsLocalRing.mem_maximalIdeal _).1 hmem hp_unit
    have hp_loc :
        IsUnit (algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n) p) :=
      IsLocalization.map_units _ ⟨p, hp⟩
    rw [← hmul] at hp_loc
    exact isUnit_of_mul_isUnit_left hp_loc⟩

/-- The canonical map `𝒪_{𝔸ⁿ_ℂ, 0} ⧸ m^k → ℂ⟦X₁, …, Xₙ⟧ ⧸ m^k` is bijective for every
`k : ℕ`. -/
lemma algebraicToFormalPowerSeries_quotientPow_bijective (n k : ℕ) :
    Function.Bijective
      (quotientPowMap (algebraicToFormalPowerSeries n)
        (map_maximalIdeal_le (algebraicToFormalPowerSeries n)) k) := by
  have hlift : ∀ p : MvPolynomial (Fin n) ℂ,
      algebraicToFormalPowerSeries n
        (algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n) p) =
      (p : MvPowerSeries (Fin n) ℂ) := fun p =>
    IsLocalization.lift_eq (M := (originIdeal n).primeCompl)
      (fun y => isUnit_coe_mvPowerSeries_of_not_mem_originIdeal n y.2) p
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (originIdeal n).primeCompl a
    simp only [quotientPowMap, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    have hmul : (p : MvPowerSeries (Fin n) ℂ) =
        (s.1 : MvPowerSeries (Fin n) ℂ) *
          algebraicToFormalPowerSeries n (IsLocalization.mk' (AlgebraicOriginLocalRing n) p s) := by
      have hspec := congrArg (algebraicToFormalPowerSeries n)
        (IsLocalization.mk'_spec' (AlgebraicOriginLocalRing n) p s)
      rw [map_mul, hlift, hlift] at hspec
      exact hspec.symm
    have hp_mem : (p : MvPowerSeries (Fin n) ℂ) ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) ^ k := by
      rw [hmul]
      exact Ideal.mul_mem_left _ _ hx
    have hp : p ∈ originIdeal n ^ k := by
      rw [mem_originIdeal_pow_iff]
      exact (mem_mvPowerSeries_maximalIdeal_pow_iff n k _).1 hp_mem
    have hle : (originIdeal n).map
        (algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n)) ≤
        IsLocalRing.maximalIdeal (AlgebraicOriginLocalRing n) := by
      rw [Ideal.map_le_iff_le_comap]
      intro q hq
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hunit := hu.map (algebraicToFormalPowerSeries n)
      rw [hlift] at hunit
      exact (IsLocalRing.mem_maximalIdeal _).1
        (map_originIdeal_le_maximalIdeal n (Ideal.mem_map_of_mem _ hq)) hunit
    have hmap : algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n) p ∈
        IsLocalRing.maximalIdeal (AlgebraicOriginLocalRing n) ^ k := by
      have hpow : (originIdeal n ^ k).map
          (algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n)) ≤
          IsLocalRing.maximalIdeal (AlgebraicOriginLocalRing n) ^ k := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono hle k
      exact hpow (Ideal.mem_map_of_mem _ hp)
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ hmap
  · intro y
    obtain ⟨x, rfl⟩ := (mvPolynomialToPowerSeries_quotientPow_bijective n k).2 y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Ideal.Quotient.mk _
      (algebraMap (MvPolynomial (Fin n) ℂ) (AlgebraicOriginLocalRing n) p), ?_⟩
    simp only [quotientPowMap, Ideal.quotientMap_mk]
    rw [hlift]
    rfl

/-- The completion of the algebraic local ring `𝒪_{𝔸ⁿ_ℂ, 0}` is isomorphic to
`ℂ⟦X₁, …, Xₙ⟧`. -/
noncomputable def algebraicOriginCompletionEquivPowerSeries (n : ℕ) :
    AdicCompletion (IsLocalRing.maximalIdeal (AlgebraicOriginLocalRing n))
      (AlgebraicOriginLocalRing n) ≃+* MvPowerSeries (Fin n) ℂ :=
  (completionRingEquivOfQuotientPowBijective (algebraicToFormalPowerSeries n)
      (map_maximalIdeal_le (algebraicToFormalPowerSeries n))
      (algebraicToFormalPowerSeries_quotientPow_bijective n)).trans
    (mvPowerSeriesEquivCompletion n).symm

/-- The canonical embedding `𝒪_{𝔸ⁿ_ℂ, 0} → ℂ⟦X₁, …, Xₙ⟧` is faithfully flat. -/
theorem algebraicToFormalPowerSeries_faithfullyFlat (n : ℕ) :
    (algebraicToFormalPowerSeries n).FaithfullyFlat :=
  faithfullyFlat_of_quotientPow_bijective (algebraicToFormalPowerSeries n)
    (algebraicToFormalPowerSeries_quotientPow_bijective n)

end AffineOriginComparison

end PaperLib.AlgebraicGeometry.Cohomology.SerreGAGAFdn.AnalytificationFlat
