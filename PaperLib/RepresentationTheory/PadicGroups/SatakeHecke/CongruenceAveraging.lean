module

public import PaperLib.RepresentationTheory.PadicGroups.IwasawaConstantTransform
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Smooth Unramified Representations, Spherical Hecke Action, and Congruence Averaging

For a discrete valuation ring `𝒪` with finite residue field of cardinality `q ≥ 2` and fraction
field `F`, this module defines Laurent monomials and evaluation `laurentEval` at nonzero complex
parameters `z : Fin n → ℂˣ`, smooth, unramified, and irreducible `GL_n(F)`-representations over `ℂ`,
the `ℂ`-algebra representation `sphericalHeckeAction` of `SphericalHeckeAlgebra 𝒪 F n` on the
`GL_n(𝒪)`-fixed subspace `sphericalSubspace 𝒪 F n V`, and the canonical congruence
`GL_n(𝒪)`-averaging projection `sphericalProjection`, proving the double-coset averaging formula
`sphericalHeckeAction_doubleCosetIndicator` under standard Lean axioms.

## Main declarations

* `SphericalHecke.laurentMonomial`, `SphericalHecke.laurentEval`,
  `SphericalHecke.laurentEval_esymmLaurent`: Laurent evaluation at Satake parameters.
* `SphericalHecke.IsSmoothRep`, `SphericalHecke.sphericalSubspace`,
  `SphericalHecke.IsUnramifiedRep`, `SphericalHecke.IsGLInvariantSubmodule`,
  `SphericalHecke.IsIrreducibleRep`: smooth, unramified, and irreducible representation predicates.
* `SphericalHecke.sphericalHeckeAction`: `ℂ`-algebra action of `SphericalHeckeAlgebra` on `V^{K_n}`.
* `SphericalHecke.levelSphericalAverage`, `SphericalHecke.sphericalProjection`,
  `SphericalHecke.sphericalHeckeAction_doubleCosetIndicator`: congruence `GL_n(𝒪)`-averaging
  projection and double-coset averaging identity.
-/

@[expose] public section

noncomputable section

namespace SphericalHecke

/-! ### 1. Laurent Monomials and Evaluation at Nonzero Satake Parameters -/

/-- Laurent monomial `z^μ = ∏_{i=0}^{n-1} z_i^(μ_i) ∈ ℂ` at `z : Fin n → ℂˣ`. -/
def laurentMonomial {n : ℕ} (z : Fin n → ℂˣ) (μ : Fin n → ℤ) : ℂ :=
  ∏ i : Fin n, (z i : ℂ) ^ μ i

@[scoped simp]
theorem laurentMonomial_zero {n : ℕ} (z : Fin n → ℂˣ) :
    laurentMonomial z 0 = 1 := by
  simp [laurentMonomial]

/-- Multiplicativity of `laurentMonomial z` with respect to coweight addition. -/
theorem laurentMonomial_add {n : ℕ} (z : Fin n → ℂˣ) (μ ν : Fin n → ℤ) :
    laurentMonomial z (μ + ν) = laurentMonomial z μ * laurentMonomial z ν := by
  simp only [laurentMonomial, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact zpow_add₀ (Units.ne_zero (z i)) (μ i) (ν i)

/-- Every Laurent monomial at `z : Fin n → ℂˣ` is nonzero. -/
theorem laurentMonomial_ne_zero {n : ℕ} (z : Fin n → ℂˣ) (μ : Fin n → ℤ) :
    laurentMonomial z μ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero (μ i) (Units.ne_zero (z i))

/-- Evaluation `ℂ`-algebra homomorphism `AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] ℂ` at `z`. -/
def laurentEval {n : ℕ} (z : Fin n → ℂˣ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] ℂ where
  toFun P := P.coeff.sum fun μ c ↦ c * laurentMonomial z μ
  map_one' := by
    change (Finsupp.single (0 : Fin n → ℤ) (1 : ℂ)).sum (fun μ c ↦ c * laurentMonomial z μ) = 1
    rw [Finsupp.sum_single_index (zero_mul _), laurentMonomial_zero, mul_one]
  map_mul' P Q := by
    have hPQ :
        P * Q =
          P.coeff.sum fun a c₁ ↦
            Q.coeff.sum fun b c₂ ↦ AddMonoidAlgebra.single (a + b) (c₁ * c₂) := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P, ← AddMonoidAlgebra.sum_coeff_single Q]
      rw [Finsupp.sum_mul]
      refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [Finsupp.mul_sum]
      exact Finsupp.sum_congr fun b _ ↦ AddMonoidAlgebra.single_mul_single a b _ _
    change (P * Q).coeff.sum (fun μ c ↦ c * laurentMonomial z μ) =
      (P.coeff.sum fun a c₁ ↦ c₁ * laurentMonomial z a) *
        (Q.coeff.sum fun b c₂ ↦ c₂ * laurentMonomial z b)
    rw [hPQ, AddMonoidAlgebra.coeff_finsuppSum,
      Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_mul]
    refine Finsupp.sum_congr fun a _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_finsuppSum,
      Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.mul_sum]
    refine Finsupp.sum_congr fun b _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _),
      laurentMonomial_add]
    ring
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  commutes' c := by
    change (algebraMap ℂ (AddMonoidAlgebra ℂ (Fin n → ℤ)) c).coeff.sum
      (fun μ a ↦ a * laurentMonomial z μ) = algebraMap ℂ ℂ c
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (zero_mul _), laurentMonomial_zero, mul_one]

@[scoped simp]
theorem laurentEval_single {n : ℕ} (z : Fin n → ℂˣ) (μ : Fin n → ℤ) (c : ℂ) :
    laurentEval z (AddMonoidAlgebra.single μ c) = c * laurentMonomial z μ := by
  change (AddMonoidAlgebra.single μ c).coeff.sum (fun ν a ↦ a * laurentMonomial z ν) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

/-- Compatibility of `laurentEval` with coordinate permutations `laurentPermEquiv n σ`. -/
theorem laurentEval_laurentPermEquiv {n : ℕ} (z : Fin n → ℂˣ) (σ : Equiv.Perm (Fin n))
    (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentEval z (laurentPermEquiv n σ P) = laurentEval (z ∘ σ) P := by
  have hlhs :
      laurentEval z (laurentPermEquiv n σ P) =
        ∑ μ ∈ P.coeff.support,
          laurentEval z (laurentPermEquiv n σ (AddMonoidAlgebra.single μ (P.coeff μ))) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
    rw [Finsupp.sum, map_sum, map_sum]
  have hrhs :
      laurentEval (z ∘ σ) P =
        ∑ μ ∈ P.coeff.support,
          laurentEval (z ∘ σ) (AddMonoidAlgebra.single μ (P.coeff μ)) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
    rw [Finsupp.sum, map_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [laurentPermEquiv_single, laurentEval_single]
  congr 1
  unfold laurentMonomial
  symm
  rw [← Equiv.prod_comp σ (fun i ↦ (z i : ℂ) ^ μ (σ.symm i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Every `S_n`-symmetric Laurent polynomial evaluates identically along `S_n`-orbits of `z`. -/
theorem laurentEval_eq_of_mem_symmetric {n : ℕ} (z : Fin n → ℂˣ) (σ : Equiv.Perm (Fin n))
    {P : AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : P ∈ symmetricLaurentSubalgebra n) :
    laurentEval (z ∘ σ) P = laurentEval z P := by
  rw [← laurentEval_laurentPermEquiv z σ P, hP σ]

/-- Evaluating `esymmLaurent n k` at `z : Fin n → ℂˣ` recovers the `k`-th elementary symmetric
function of the multiset `Finset.univ.val.map (fun i ↦ (z i : ℂ))`. -/
theorem laurentEval_esymmLaurent {n : ℕ} (z : Fin n → ℂˣ) (k : ℕ) :
    laurentEval z (esymmLaurent n k) =
      (Finset.univ.val.map fun i : Fin n ↦ (z i : ℂ)).esymm k := by
  rw [esymmLaurent_def]
  rw [map_sum, Finset.esymm_map_val (fun i : Fin n ↦ (z i : ℂ)) Finset.univ k]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [laurentEval_single, one_mul]
  unfold laurentMonomial
  rw [indicatorCoweight_def]
  have hprod :
      (∏ i : Fin n, (z i : ℂ) ^ (if i ∈ S then (1 : ℤ) else 0)) =
        ∏ i : Fin n, if i ∈ S then (z i : ℂ) else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
  rw [hprod, ← Finset.prod_filter]
  congr 1
  ext i
  simp

/-! ### 2. Smooth, Unramified, and Irreducible `GL_n(F)`-Representations -/

/-- Normality of `(congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n)` inside `GL_n(𝒪)`. -/
theorem normal_congruenceGL_subgroupOf_integralGL {𝒪 F : Type*} [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] (ϖ : 𝒪) (n m : ℕ) :
    ((congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n)).Normal := by
  refine ⟨fun h hh g ↦ ?_⟩
  change (g * h * g⁻¹ : integralGL 𝒪 F n).1 ∈ congruenceGL 𝒪 F ϖ n m
  obtain ⟨k_g, hk_g⟩ := g.2
  obtain ⟨k_h, hk_h, hh_cong⟩ := hh
  refine ⟨k_g * k_h * k_g⁻¹, ?_, fun i j ↦ ?_⟩
  · simp [map_mul, map_inv, hk_g, hk_h]
  · let I : Ideal 𝒪 := Ideal.span {ϖ ^ m}
    have hmat_h : (k_h : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) = 1 := by
      ext a b
      simpa [Matrix.map_apply, Matrix.one_apply] using Ideal.Quotient.eq.mpr (hh_cong a b)
    have hmat_conj :
        ((k_g * k_h * k_g⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪).map
          (Ideal.Quotient.mk I) = 1 := by
      have hmul1 :
          ((k_g * k_h * k_g⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪).map
            (Ideal.Quotient.mk I) =
          (k_g : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) *
            (k_h : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) *
            ((k_g⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) := by
        simp [Units.val_mul, Matrix.map_mul]
      have hinv1 :
          (k_g : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) *
            ((k_g⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) = 1 := by
        rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        ext a b
        simp [Matrix.one_apply]
      rw [hmul1, hmat_h, mul_one, hinv1]
    have hij := congrFun (congrFun hmat_conj i) j
    exact Ideal.Quotient.eq.mp (by simpa [Matrix.map_apply, Matrix.one_apply] using hij)

/-- Uniformizer-independence of `congruenceGL 𝒪 F ϖ n m` across irreducible uniformizers of `𝒪`. -/
theorem congruenceGL_eq_of_irreducible {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F]
    {ϖ₁ ϖ₂ : 𝒪} (hϖ₁ : Irreducible ϖ₁) (hϖ₂ : Irreducible ϖ₂) (n m : ℕ) :
    congruenceGL 𝒪 F ϖ₁ n m = congruenceGL 𝒪 F ϖ₂ n m := by
  have hspan : Ideal.span {ϖ₁ ^ m} = Ideal.span {ϖ₂ ^ m} := by
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible 𝒪 hϖ₁ hϖ₂
    apply Ideal.span_singleton_eq_span_singleton.mpr
    refine ⟨u ^ m, ?_⟩
    rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]
  ext g
  simp [mem_congruenceGL_iff, hspan]

/-- Smoothness predicate on a `GL_n(F)`-module `V`: every vector is fixed by some principal
congruence subgroup `K_n(ϖ^m)` for every uniformizer `ϖ` of `𝒪`. -/
def IsSmoothRep (𝒪 F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] (n : ℕ)
    (V : Type*) [AddCommGroup V] [DistribMulAction (GL (Fin n) F) V] : Prop :=
  ∀ v : V, ∀ {ϖ : 𝒪}, Irreducible ϖ → ∃ m : ℕ, ∀ k ∈ congruenceGL 𝒪 F ϖ n m, k • v = v

/-- The spherical (`GL_n(𝒪)`-fixed) `ℂ`-subspace `V^{GL_n(𝒪)}` of a `GL_n(F)`-representation `V`. -/
def sphericalSubspace (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] (n : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] : Submodule ℂ V where
  carrier := {v | ∀ k ∈ integralGL 𝒪 F n, k • v = v}
  zero_mem' k _ := smul_zero k
  add_mem' hv hw k hk := by rw [smul_add, hv k hk, hw k hk]
  smul_mem' c _ hv k hk := by rw [← smul_comm c k, hv k hk]

@[scoped simp]
theorem mem_sphericalSubspace_iff {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] {v : V} :
    v ∈ sphericalSubspace 𝒪 F n V ↔ ∀ k ∈ integralGL 𝒪 F n, k • v = v :=
  Iff.rfl

/-- Unramified representation predicate: `V^{GL_n(𝒪)}` is nontrivial (`≠ 0`). -/
def IsUnramifiedRep (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] (n : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] : Prop :=
  Nontrivial (sphericalSubspace 𝒪 F n V)

/-- `GL_n(F)`-invariance of a `ℂ`-submodule `U ≤ V`. -/
def IsGLInvariantSubmodule (F : Type*) [CommRing F] (n : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    (U : Submodule ℂ V) : Prop :=
  ∀ g : GL (Fin n) F, ∀ u ∈ U, g • u ∈ U

/-- Irreducible `GL_n(F)`-representation predicate: `V` is nontrivial and has no proper nonzero
`GL_n(F)`-invariant `ℂ`-submodules. -/
def IsIrreducibleRep (F : Type*) [CommRing F] (n : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V] : Prop :=
  Nontrivial V ∧ ∀ U : Submodule ℂ V, IsGLInvariantSubmodule F n U → U = ⊥ ∨ U = ⊤

/-! ### 3. Spherical Hecke Algebra Action on `V^{GL_n(𝒪)}` -/

/-- Well-defined left-coset translation `q • v` for `v ∈ V^{GL_n(𝒪)}`. -/
def cosetSmulSpherical {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    {v : V} (_ : v ∈ sphericalSubspace 𝒪 F n V)
    (q : GL (Fin n) F ⧸ integralGL 𝒪 F n) : V :=
  Quotient.out q • v

/-- On any representative `g` of a left coset `g K_n`, `cosetSmulSpherical` equals `g • v`. -/
@[scoped simp]
theorem cosetSmulSpherical_mk {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    {v : V} (hv : v ∈ sphericalSubspace 𝒪 F n V) (g : GL (Fin n) F) :
    cosetSmulSpherical hv (QuotientGroup.mk g) = g • v := by
  let q : GL (Fin n) F ⧸ integralGL 𝒪 F n := QuotientGroup.mk g
  have hk : (Quotient.out q)⁻¹ * g ∈ integralGL 𝒪 F n :=
    QuotientGroup.eq.mp (Quotient.out_eq q)
  have hfix : ((Quotient.out q)⁻¹ * g) • v = v := hv _ hk
  calc
    Quotient.out q • v = Quotient.out q • (((Quotient.out q)⁻¹ * g) • v) := by rw [hfix]
    _ = g • v := by simp [smul_smul]

/-- Left `GL_n(F)`-equivariance of `cosetSmulSpherical`. -/
theorem smul_cosetSmulSpherical {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    {v : V} (hv : v ∈ sphericalSubspace 𝒪 F n V) (g : GL (Fin n) F)
    (q : GL (Fin n) F ⧸ integralGL 𝒪 F n) :
    g • cosetSmulSpherical hv q = cosetSmulSpherical hv (g • q) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [cosetSmulSpherical_mk, ← mul_smul]
  exact (cosetSmulSpherical_mk hv (g * x)).symm

/-- Coset convolution of a spherical Hecke element with `v ∈ V^{GL_n(𝒪)}` lands in `V^{GL_n(𝒪)}`. -/
theorem sphericalHeckeSum_mem {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F]
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (f : SphericalHeckeAlgebra 𝒪 F n) (v : sphericalSubspace 𝒪 F n V) :
    (f.toCosetFinsupp.sum fun q c ↦ c • cosetSmulSpherical v.2 q) ∈
      sphericalSubspace 𝒪 F n V := by
  intro k hk
  let g_fn : (GL (Fin n) F ⧸ integralGL 𝒪 F n) → ℂ → V :=
    fun q c ↦ c • cosetSmulSpherical v.2 q
  have hf_eq :
      Finsupp.equivMapDomain (MulAction.toPerm k) f.toCosetFinsupp = f.toCosetFinsupp := by
    ext q
    simp only [Finsupp.equivMapDomain_apply, MulAction.toPerm_symm_apply]
    exact f.left_invariant' k⁻¹ ((integralGL 𝒪 F n).inv_mem hk) q
  have hstep :
      (∑ x ∈ f.toCosetFinsupp.support, k • g_fn x (f.toCosetFinsupp x)) =
        f.toCosetFinsupp.sum fun x c ↦ g_fn ((MulAction.toPerm k) x) c := by
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [g_fn]
    rw [← smul_comm, smul_cosetSmulSpherical]
    rfl
  change k • f.toCosetFinsupp.sum g_fn = f.toCosetFinsupp.sum g_fn
  rw [Finsupp.sum, Finset.smul_sum, hstep, ← Finsupp.sum_equivMapDomain, hf_eq]
  rfl

/-- Canonical `ℂ`-algebra representation
`SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] Module.End ℂ (sphericalSubspace 𝒪 F n V)` by coset convolution
on `GL_n(𝒪)`-fixed vectors. -/
def sphericalHeckeAction (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] (n : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] :
    SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] Module.End ℂ (sphericalSubspace 𝒪 F n V) where
  toFun f :=
    { toFun := fun v ↦ ⟨f.toCosetFinsupp.sum fun q c ↦ c • cosetSmulSpherical v.2 q,
        sphericalHeckeSum_mem f v⟩
      map_add' := fun v w ↦ Subtype.ext <| by
        change (f.toCosetFinsupp.sum fun q c ↦ c • (Quotient.out q • (v.1 + w.1))) = _
        simp_rw [smul_add]
        exact Finsupp.sum_add
      map_smul' := fun a v ↦ Subtype.ext <| by
        change (f.toCosetFinsupp.sum fun q c ↦ c • (Quotient.out q • (a • v.1))) =
          a • (f.toCosetFinsupp.sum fun q c ↦ c • (Quotient.out q • v.1))
        rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← smul_comm a (Quotient.out q), smul_smul, mul_comm, ← smul_smul] }
  map_one' := LinearMap.ext fun v ↦ Subtype.ext <| by
    change (1 : SphericalHeckeAlgebra 𝒪 F n).toCosetFinsupp.sum
      (fun q c ↦ c • cosetSmulSpherical v.2 q) = v.1
    rw [SphericalHeckeAlgebra.toCosetFinsupp_one,
      Finsupp.sum_single_index (zero_smul ℂ (cosetSmulSpherical v.2 (QuotientGroup.mk 1))),
      one_smul, cosetSmulSpherical_mk, one_smul]
  map_mul' f₁ f₂ := LinearMap.ext fun v ↦ Subtype.ext <| by
    let g_v : (GL (Fin n) F ⧸ integralGL 𝒪 F n) → ℂ → V :=
      fun q c ↦ c • cosetSmulSpherical v.2 q
    change (f₁.toCosetFinsupp.sum fun p c₁ ↦
        c₁ • Finsupp.equivMapDomain (MulAction.toPerm (Quotient.out p))
          f₂.toCosetFinsupp).sum g_v =
      f₁.toCosetFinsupp.sum fun p c₁ ↦ c₁ • (Quotient.out p • f₂.toCosetFinsupp.sum g_v)
    rw [Finsupp.sum_sum_index (fun q ↦ zero_smul ℂ (cosetSmulSpherical v.2 q))
      (fun _ _ _ ↦ add_smul _ _ _)]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun q ↦ zero_smul ℂ (cosetSmulSpherical v.2 q))]
    dsimp only [g_v]
    simp_rw [smul_eq_mul, mul_smul]
    rw [← Finsupp.smul_sum]
    change f₁.toCosetFinsupp p •
        (Finsupp.equivMapDomain (MulAction.toPerm (Quotient.out p)) f₂.toCosetFinsupp).sum g_v =
      f₁.toCosetFinsupp p • (Quotient.out p • f₂.toCosetFinsupp.sum g_v)
    rw [Finsupp.sum_equivMapDomain]
    congr 1
    rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [g_v]
    rw [← smul_comm (f₂.toCosetFinsupp r) (Quotient.out p), smul_cosetSmulSpherical]
    rfl
  map_zero' := LinearMap.ext fun v ↦ Subtype.ext <| by
    change (0 : SphericalHeckeAlgebra 𝒪 F n).toCosetFinsupp.sum
      (fun q c ↦ c • cosetSmulSpherical v.2 q) = (0 : V)
    rw [SphericalHeckeAlgebra.toCosetFinsupp_zero, Finsupp.sum_zero_index]
  map_add' f₁ f₂ := LinearMap.ext fun v ↦ Subtype.ext <| by
    change (f₁ + f₂).toCosetFinsupp.sum (fun q c ↦ c • cosetSmulSpherical v.2 q) = _
    rw [SphericalHeckeAlgebra.toCosetFinsupp_add]
    exact Finsupp.sum_add_index' (fun q ↦ zero_smul ℂ (cosetSmulSpherical v.2 q))
      (fun _ _ _ ↦ add_smul _ _ _)
  commutes' c := LinearMap.ext fun v ↦ Subtype.ext <| by
    change ((algebraMap ℂ (SphericalHeckeAlgebra 𝒪 F n) c).toCosetFinsupp.sum
      fun q a ↦ a • cosetSmulSpherical v.2 q) = c • v.1
    rw [Algebra.algebraMap_eq_smul_one, SphericalHeckeAlgebra.toCosetFinsupp_smul,
      SphericalHeckeAlgebra.toCosetFinsupp_one, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.sum_single_index (zero_smul ℂ (cosetSmulSpherical v.2 (QuotientGroup.mk 1))),
      cosetSmulSpherical_mk, one_smul]

@[scoped simp]
theorem coe_sphericalHeckeAction_apply {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F]
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (f : SphericalHeckeAlgebra 𝒪 F n) (v : sphericalSubspace 𝒪 F n V) :
    (sphericalHeckeAction 𝒪 F n V f v : V) =
      f.toCosetFinsupp.sum fun q c ↦ c • (Quotient.out q • v.1) :=
  rfl

/-! ### 4. Congruence `GL_n(𝒪)`-Averaging Projection and Double-Coset Identity -/

/-- Level-`m` finite coset averaging operator on `V` over `GL_n(𝒪) ⧸ K_n(ϖ^m)`. -/
def levelSphericalAverage (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [Field F] [Algebra 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n m : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] : V →ₗ[ℂ] V :=
  let H_m := (congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n)
  let ftQ : Fintype (integralGL 𝒪 F n ⧸ H_m) :=
    @Fintype.ofFinite _ (finite_quotient_congruenceGL hϖ n m)
  { toFun := fun v ↦
      (@Fintype.card (integralGL 𝒪 F n ⧸ H_m) ftQ : ℂ)⁻¹ •
        (@Finset.univ (integralGL 𝒪 F n ⧸ H_m) ftQ).sum (fun q ↦ (Quotient.out q).1 • v)
    map_add' := fun v w ↦ by
      simp only [smul_add, Finset.sum_add_distrib]
    map_smul' := fun c v ↦ by
      simp only [RingHom.id_apply]
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr (M := V) rfl fun q _ ↦ ?_
      rw [← smul_comm c (Quotient.out q).1 v, smul_smul, smul_smul, mul_comm] }

/-- Pointwise evaluation formula for `levelSphericalAverage`. -/
theorem levelSphericalAverage_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n m : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] (v : V) :
    let H_m := (congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n)
    let ftQ : Fintype (integralGL 𝒪 F n ⧸ H_m) :=
      @Fintype.ofFinite _ (finite_quotient_congruenceGL hϖ n m)
    levelSphericalAverage 𝒪 F hϖ n m V v =
      (@Fintype.card (integralGL 𝒪 F n ⧸ H_m) ftQ : ℂ)⁻¹ •
        (@Finset.univ (integralGL 𝒪 F n ⧸ H_m) ftQ).sum (fun q ↦ (Quotient.out q).1 • v) :=
  rfl

/-- Key invariance and idempotence properties of `levelSphericalAverage`. -/
theorem levelSphericalAverage_properties (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n m : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] :
    (∀ w ∈ sphericalSubspace 𝒪 F n V, levelSphericalAverage 𝒪 F hϖ n m V w = w) ∧
    (∀ v : V, (∀ k ∈ congruenceGL 𝒪 F ϖ n m, k • v = v) →
      levelSphericalAverage 𝒪 F hϖ n m V v ∈ sphericalSubspace 𝒪 F n V ∧
      (∀ k₀ ∈ integralGL 𝒪 F n,
        levelSphericalAverage 𝒪 F hϖ n m V (k₀ • v) = levelSphericalAverage 𝒪 F hϖ n m V v) ∧
      (∀ U : Submodule ℂ V, IsGLInvariantSubmodule F n U → v ∈ U →
        levelSphericalAverage 𝒪 F hϖ n m V v ∈ U)) := by
  let H_m := (congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n)
  let hNorm : H_m.Normal := normal_congruenceGL_subgroupOf_integralGL ϖ n m
  let grpQ : Group (integralGL 𝒪 F n ⧸ H_m) := @QuotientGroup.Quotient.group _ _ H_m hNorm
  let ftQ : Fintype (integralGL 𝒪 F n ⧸ H_m) :=
    @Fintype.ofFinite _ (finite_quotient_congruenceGL hϖ n m)
  have hne0 : (@Fintype.card (integralGL 𝒪 F n ⧸ H_m) ftQ : ℂ) ≠ 0 := by
    have hpos : 0 < @Fintype.card (integralGL 𝒪 F n ⧸ H_m) ftQ :=
      @Fintype.card_pos _ ftQ ⟨QuotientGroup.mk 1⟩
    exact Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hpos)
  have hrep_eq : ∀ {u : V}, (∀ k ∈ congruenceGL 𝒪 F ϖ n m, k • u = u) →
      ∀ (x : integralGL 𝒪 F n) (q : integralGL 𝒪 F n ⧸ H_m),
        QuotientGroup.mk x = q → x.1 • u = (Quotient.out q).1 • u := by
    intro u hu x q hxq
    have hout : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq q
    have hrel : (Quotient.out q)⁻¹ * x ∈ H_m := QuotientGroup.eq.mp (hout.trans hxq.symm)
    have hfix : (((Quotient.out q).1)⁻¹ * x.1) • u = u := hu _ hrel
    calc
      x.1 • u = (Quotient.out q).1 • ((((Quotient.out q).1)⁻¹ * x.1) • u) := by simp [smul_smul]
      _ = (Quotient.out q).1 • u := by rw [hfix]
  refine ⟨fun w hw ↦ ?_, fun v hv ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [levelSphericalAverage_apply]
    have hconst : ∀ q : integralGL 𝒪 F n ⧸ H_m, (Quotient.out q).1 • w = w :=
      fun q ↦ hw _ (Quotient.out q).2
    simp_rw [hconst, Finset.sum_const, Finset.card_univ]
    change (@Fintype.card (integralGL 𝒪 F n ⧸ H_m) ftQ : ℂ)⁻¹ •
      ((@Fintype.card (integralGL 𝒪 F n ⧸ H_m) ftQ : ℕ) • w) = w
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hne0]
  · intro k₀ hk₀
    rw [levelSphericalAverage_apply]
    let k_sub : integralGL 𝒪 F n := ⟨k₀, hk₀⟩
    rw [← smul_comm _ k₀, Finset.smul_sum]
    congr 1
    have hterm : ∀ q : integralGL 𝒪 F n ⧸ H_m,
        k₀ • ((Quotient.out q).1 • v) =
          (Quotient.out (@HMul.hMul _ _ _ (@instHMul _ grpQ.toMul)
            (QuotientGroup.mk k_sub) q)).1 • v := by
      intro q
      rw [← mul_smul]
      have hmk : QuotientGroup.mk (k_sub * Quotient.out q) =
          @HMul.hMul _ _ _ (@instHMul _ grpQ.toMul) (QuotientGroup.mk k_sub) q := by
        change @HMul.hMul _ _ _ (@instHMul _ grpQ.toMul)
          (QuotientGroup.mk k_sub) (QuotientGroup.mk (Quotient.out q)) = _
        have hout : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq q
        rw [hout]
      exact hrep_eq hv (k_sub * Quotient.out q) _ hmk
    simp_rw [hterm]
    let e_left : (integralGL 𝒪 F n ⧸ H_m) ≃ (integralGL 𝒪 F n ⧸ H_m) :=
      { toFun := fun q ↦
          @HMul.hMul _ _ _ (@instHMul _ grpQ.toMul) (QuotientGroup.mk k_sub) q
        invFun := fun q ↦
          @HMul.hMul _ _ _ (@instHMul _ grpQ.toMul) (QuotientGroup.mk k_sub⁻¹) q
        left_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (k_sub⁻¹ * (k_sub * x)) = QuotientGroup.mk x
          simp [← mul_assoc]
        right_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (k_sub * (k_sub⁻¹ * x)) = QuotientGroup.mk x
          simp [← mul_assoc] }
    exact @Equiv.sum_comp _ _ V ftQ ftQ _ e_left
      (fun q : integralGL 𝒪 F n ⧸ H_m ↦ (Quotient.out q).1 • v)
  · intro k₀ hk₀
    rw [levelSphericalAverage_apply, levelSphericalAverage_apply]
    let k_sub : integralGL 𝒪 F n := ⟨k₀, hk₀⟩
    congr 1
    have hterm : ∀ q : integralGL 𝒪 F n ⧸ H_m,
        (Quotient.out q).1 • (k₀ • v) =
          (Quotient.out (@HMul.hMul _ _ _ (@instHMul _ grpQ.toMul)
            q (QuotientGroup.mk k_sub))).1 • v := by
      intro q
      rw [← mul_smul]
      have hmk : QuotientGroup.mk (Quotient.out q * k_sub) =
          @HMul.hMul _ _ _ (@instHMul _ grpQ.toMul) q (QuotientGroup.mk k_sub) := by
        change @HMul.hMul _ _ _ (@instHMul _ grpQ.toMul)
          (QuotientGroup.mk (Quotient.out q)) (QuotientGroup.mk k_sub) = _
        have hout : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq q
        rw [hout]
      exact hrep_eq hv (Quotient.out q * k_sub) _ hmk
    simp_rw [hterm]
    let e_right : (integralGL 𝒪 F n ⧸ H_m) ≃ (integralGL 𝒪 F n ⧸ H_m) :=
      { toFun := fun q ↦
          @HMul.hMul _ _ _ (@instHMul _ grpQ.toMul) q (QuotientGroup.mk k_sub)
        invFun := fun q ↦
          @HMul.hMul _ _ _ (@instHMul _ grpQ.toMul) q (QuotientGroup.mk k_sub⁻¹)
        left_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (x * k_sub * k_sub⁻¹) = QuotientGroup.mk x
          simp [mul_assoc]
        right_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (x * k_sub⁻¹ * k_sub) = QuotientGroup.mk x
          simp [mul_assoc] }
    exact @Equiv.sum_comp _ _ V ftQ ftQ _ e_right
      (fun q : integralGL 𝒪 F n ⧸ H_m ↦ (Quotient.out q).1 • v)
  · intro U hU hvU
    rw [levelSphericalAverage_apply]
    exact U.smul_mem _ (U.sum_mem fun q _ ↦ hU (Quotient.out q).1 v hvU)

/-- Level- and uniformizer-independence of `levelSphericalAverage` on fixed vectors. -/
theorem levelSphericalAverage_eq_of_fixed {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F]
    {ϖ₁ ϖ₂ : 𝒪} (hϖ₁ : Irreducible ϖ₁) (hϖ₂ : Irreducible ϖ₂) {n m₁ m₂ : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] {v : V}
    (hv₁ : ∀ k ∈ congruenceGL 𝒪 F ϖ₁ n m₁, k • v = v)
    (hv₂ : ∀ k ∈ congruenceGL 𝒪 F ϖ₂ n m₂, k • v = v) :
    levelSphericalAverage 𝒪 F hϖ₁ n m₁ V v = levelSphericalAverage 𝒪 F hϖ₂ n m₂ V v := by
  have hp₁ := levelSphericalAverage_properties 𝒪 F hϖ₁ n m₁ V
  have hp₂ := levelSphericalAverage_properties 𝒪 F hϖ₂ n m₂ V
  have hfix₁ : levelSphericalAverage 𝒪 F hϖ₂ n m₂ V (levelSphericalAverage 𝒪 F hϖ₁ n m₁ V v) =
      levelSphericalAverage 𝒪 F hϖ₁ n m₁ V v :=
    hp₂.1 _ (hp₁.2 v hv₁).1
  rw [← hfix₁]
  let H₁ := (congruenceGL 𝒪 F ϖ₁ n m₁).subgroupOf (integralGL 𝒪 F n)
  let ft₁ : Fintype (integralGL 𝒪 F n ⧸ H₁) :=
    @Fintype.ofFinite _ (finite_quotient_congruenceGL hϖ₁ n m₁)
  have hne₁ : (@Fintype.card (integralGL 𝒪 F n ⧸ H₁) ft₁ : ℂ) ≠ 0 := by
    have hpos : 0 < @Fintype.card (integralGL 𝒪 F n ⧸ H₁) ft₁ :=
      @Fintype.card_pos _ ft₁ ⟨QuotientGroup.mk 1⟩
    exact Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hpos)
  rw [levelSphericalAverage_apply hϖ₁ n m₁ V v, map_smul, map_sum]
  have hconst : ∀ q : integralGL 𝒪 F n ⧸ H₁,
      levelSphericalAverage 𝒪 F hϖ₂ n m₂ V ((Quotient.out q).1 • v) =
        levelSphericalAverage 𝒪 F hϖ₂ n m₂ V v :=
    fun q ↦ (hp₂.2 v hv₂).2.1 (Quotient.out q).1 (Quotient.out q).2
  simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hne₁]

/-- Canonical congruence `GL_n(𝒪)`-averaging linear projection `V →ₗ[ℂ] sphericalSubspace 𝒪 F n V`
for any smooth `GL_n(F)`-representation `V`. -/
def sphericalProjection (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [Field F] [Algebra 𝒪 F]
    (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] (hsmooth : IsSmoothRep 𝒪 F n V) :
    V →ₗ[ℂ] sphericalSubspace 𝒪 F n V :=
  let ϖ₀ : 𝒪 := Classical.choose (IsDiscreteValuationRing.exists_irreducible 𝒪)
  let hϖ₀ : Irreducible ϖ₀ := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible 𝒪)
  { toFun := fun v ↦
      let m := Classical.choose (hsmooth v hϖ₀)
      let hm := Classical.choose_spec (hsmooth v hϖ₀)
      ⟨levelSphericalAverage 𝒪 F hϖ₀ n m V v,
        (levelSphericalAverage_properties 𝒪 F hϖ₀ n m V).2 v hm |>.1⟩
    map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
      let m₁ := Classical.choose (hsmooth v₁ hϖ₀)
      let hm₁ := Classical.choose_spec (hsmooth v₁ hϖ₀)
      let m₂ := Classical.choose (hsmooth v₂ hϖ₀)
      let hm₂ := Classical.choose_spec (hsmooth v₂ hϖ₀)
      let m₁₂ := Classical.choose (hsmooth (v₁ + v₂) hϖ₀)
      let hm₁₂ := Classical.choose_spec (hsmooth (v₁ + v₂) hϖ₀)
      let M := max (max m₁ m₂) m₁₂
      have hv₁M : ∀ k ∈ congruenceGL 𝒪 F ϖ₀ n M, k • v₁ = v₁ := fun k hk ↦
        hm₁ k (congruenceGL_antitone ϖ₀ n
          (le_trans (le_max_left m₁ m₂) (le_max_left _ m₁₂)) hk)
      have hv₂M : ∀ k ∈ congruenceGL 𝒪 F ϖ₀ n M, k • v₂ = v₂ := fun k hk ↦
        hm₂ k (congruenceGL_antitone ϖ₀ n
          (le_trans (le_max_right m₁ m₂) (le_max_left _ m₁₂)) hk)
      have hv₁₂M : ∀ k ∈ congruenceGL 𝒪 F ϖ₀ n M, k • (v₁ + v₂) = v₁ + v₂ := fun k hk ↦
        hm₁₂ k (congruenceGL_antitone ϖ₀ n (le_max_right _ m₁₂) hk)
      change levelSphericalAverage 𝒪 F hϖ₀ n m₁₂ V (v₁ + v₂) =
        levelSphericalAverage 𝒪 F hϖ₀ n m₁ V v₁ + levelSphericalAverage 𝒪 F hϖ₀ n m₂ V v₂
      rw [levelSphericalAverage_eq_of_fixed hϖ₀ hϖ₀ hm₁₂ hv₁₂M,
        levelSphericalAverage_eq_of_fixed hϖ₀ hϖ₀ hm₁ hv₁M,
        levelSphericalAverage_eq_of_fixed hϖ₀ hϖ₀ hm₂ hv₂M, map_add]
    map_smul' := fun c v ↦ Subtype.ext <| by
      let m := Classical.choose (hsmooth v hϖ₀)
      let hm := Classical.choose_spec (hsmooth v hϖ₀)
      let mc := Classical.choose (hsmooth (c • v) hϖ₀)
      let hmc := Classical.choose_spec (hsmooth (c • v) hϖ₀)
      have hcv_m : ∀ k ∈ congruenceGL 𝒪 F ϖ₀ n m, k • (c • v) = c • v := fun k hk ↦ by
        rw [← smul_comm c k, hm k hk]
      change levelSphericalAverage 𝒪 F hϖ₀ n mc V (c • v) =
        c • levelSphericalAverage 𝒪 F hϖ₀ n m V v
      rw [levelSphericalAverage_eq_of_fixed hϖ₀ hϖ₀ hmc hcv_m, map_smul] }

/-- `sphericalProjection` agrees with `levelSphericalAverage` whenever `K_n(ϖ^m)` fixes `v`. -/
theorem coe_sphericalProjection_eq_level {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n m : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] (hsmooth : IsSmoothRep 𝒪 F n V) {v : V}
    (hv : ∀ k ∈ congruenceGL 𝒪 F ϖ n m, k • v = v) :
    (sphericalProjection 𝒪 F n V hsmooth v : V) = levelSphericalAverage 𝒪 F hϖ n m V v := by
  let hϖ₀ := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible 𝒪)
  let hm₀ := Classical.choose_spec (hsmooth v hϖ₀)
  exact levelSphericalAverage_eq_of_fixed hϖ₀ hϖ hm₀ hv

/-- `sphericalProjection` is the identity on `sphericalSubspace 𝒪 F n V`. -/
@[scoped simp]
theorem sphericalProjection_of_mem_spherical {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] (hsmooth : IsSmoothRep 𝒪 F n V)
    (v : sphericalSubspace 𝒪 F n V) :
    sphericalProjection 𝒪 F n V hsmooth v.1 = v := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  apply Subtype.ext
  have hv0 : ∀ k ∈ congruenceGL 𝒪 F ϖ n 0, k • v.1 = v.1 := by
    rw [congruenceGL_zero]
    exact v.2
  rw [coe_sphericalProjection_eq_level hϖ hsmooth hv0]
  exact (levelSphericalAverage_properties 𝒪 F hϖ n 0 V).1 v.1 v.2

/-- Left `GL_n(𝒪)`-invariance of `sphericalProjection`: `Π(k • v) = Π(v)` for all `k ∈ GL_n(𝒪)`. -/
theorem sphericalProjection_smul_of_mem_integralGL {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] (hsmooth : IsSmoothRep 𝒪 F n V)
    {k : GL (Fin n) F} (hk : k ∈ integralGL 𝒪 F n) (v : V) :
    sphericalProjection 𝒪 F n V hsmooth (k • v) = sphericalProjection 𝒪 F n V hsmooth v := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨m, hm⟩ := hsmooth v hϖ
  have hNorm := normal_congruenceGL_subgroupOf_integralGL (𝒪 := 𝒪) (F := F) ϖ n m
  have hkv : ∀ k₁ ∈ congruenceGL 𝒪 F ϖ n m, k₁ • (k • v) = k • v := by
    intro k₁ hk₁
    let k_sub : integralGL 𝒪 F n := ⟨k, hk⟩
    let k₁_sub : integralGL 𝒪 F n := ⟨k₁, congruenceGL_le_integralGL ϖ n m hk₁⟩
    have hconj_sub : (k_sub⁻¹ * k₁_sub * k_sub : integralGL 𝒪 F n) ∈
        (congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n) := by
      simpa [mul_assoc] using hNorm.conj_mem k₁_sub hk₁ k_sub⁻¹
    have hconj_val : k⁻¹ * k₁ * k ∈ congruenceGL 𝒪 F ϖ n m := hconj_sub
    have hmul_eq : k₁ * k = k * (k⁻¹ * k₁ * k) := by
      simp [mul_assoc]
    calc
      k₁ • (k • v) = (k₁ * k) • v := (mul_smul k₁ k v).symm
      _ = (k * (k⁻¹ * k₁ * k)) • v := by rw [hmul_eq]
      _ = k • ((k⁻¹ * k₁ * k) • v) := mul_smul k _ v
      _ = k • v := by rw [hm _ hconj_val]
  apply Subtype.ext
  rw [coe_sphericalProjection_eq_level hϖ hsmooth hkv,
    coe_sphericalProjection_eq_level hϖ hsmooth hm]
  exact (levelSphericalAverage_properties 𝒪 F hϖ n m V).2 v hm |>.2.1 k hk

/-- `sphericalProjection` preserves every `GL_n(F)`-invariant `ℂ`-submodule `U ≤ V`. -/
theorem sphericalProjection_mem_of_isGLInvariant {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] (hsmooth : IsSmoothRep 𝒪 F n V)
    {U : Submodule ℂ V} (hU : IsGLInvariantSubmodule F n U) {v : V} (hv : v ∈ U) :
    (sphericalProjection 𝒪 F n V hsmooth v : V) ∈ U := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨m, hm⟩ := hsmooth v hϖ
  rw [coe_sphericalProjection_eq_level hϖ hsmooth hm]
  exact (levelSphericalAverage_properties 𝒪 F hϖ n m V).2 v hm |>.2.2 U hU hv

/-- Double-coset averaging identity: for any `v ∈ V^{GL_n(𝒪)}` and `g ∈ GL_n(F)`,
`sphericalHeckeAction (doubleCosetIndicator g) v = d(g) • sphericalProjection (g • v)` where
`d(g) ≥ 1` is the number of left `GL_n(𝒪)`-cosets in `K_n g K_n`. -/
theorem sphericalHeckeAction_doubleCosetIndicator {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V] (hsmooth : IsSmoothRep 𝒪 F n V)
    (g : GL (Fin n) F) (v : sphericalSubspace 𝒪 F n V) :
    sphericalHeckeAction 𝒪 F n V (doubleCosetIndicator 𝒪 F g) v =
      ((doubleCosetIndicator 𝒪 F g).toCosetFinsupp.support.card : ℂ) •
        sphericalProjection 𝒪 F n V hsmooth (g • v.1) := by
  classical
  let ind_g := doubleCosetIndicator 𝒪 F g
  let lhs := sphericalHeckeAction 𝒪 F n V ind_g v
  have hproj_lhs : sphericalProjection 𝒪 F n V hsmooth lhs.1 = lhs :=
    sphericalProjection_of_mem_spherical hsmooth lhs
  change lhs =
    ((ind_g.toCosetFinsupp.support.card : ℕ) : ℂ) • sphericalProjection 𝒪 F n V hsmooth (g • v.1)
  rw [← hproj_lhs]
  have hlhs_val : lhs.1 = ∑ q ∈ ind_g.toCosetFinsupp.support, Quotient.out q • v.1 := by
    dsimp only [lhs]
    rw [coe_sphericalHeckeAction_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨x, hx_eq⟩ := QuotientGroup.mk_surjective q
    have hne : ind_g x ≠ 0 := by
      rw [SphericalHeckeAlgebra.apply_eq_toCosetFinsupp, hx_eq]
      exact Finsupp.mem_support_iff.mp hq
    have hone : ind_g.toCosetFinsupp q = 1 := by
      rw [← hx_eq, ← SphericalHeckeAlgebra.apply_eq_toCosetFinsupp, doubleCosetIndicator_apply]
      rw [doubleCosetIndicator_apply] at hne
      by_cases hx_dc : x ∈ glDoubleCoset 𝒪 F g
      · exact ite_eq_left hx_dc
      · exact False.elim (hne (ite_eq_right hx_dc))
    rw [hone, one_smul]
  rw [hlhs_val, map_sum]
  have hterm : ∀ q ∈ ind_g.toCosetFinsupp.support,
      sphericalProjection 𝒪 F n V hsmooth (Quotient.out q • v.1) =
        sphericalProjection 𝒪 F n V hsmooth (g • v.1) := by
    intro q hq
    have hout_ne : ind_g (Quotient.out q) ≠ 0 := by
      have hout : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq q
      rw [SphericalHeckeAlgebra.apply_eq_toCosetFinsupp, hout]
      exact Finsupp.mem_support_iff.mp hq
    rw [doubleCosetIndicator_apply] at hout_ne
    have hout_dc : Quotient.out q ∈ glDoubleCoset 𝒪 F g := by
      by_contra hnot
      exact hout_ne (ite_eq_right hnot)
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hout_dc
    have hsmul_eq : Quotient.out q • v.1 = k₁ • (g • v.1) := by
      rw [heq, mul_smul, mul_smul, v.2 k₂ hk₂]
    rw [hsmul_eq, sphericalProjection_smul_of_mem_integralGL hsmooth hk₁]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.cast_smul_eq_nsmul ℂ]

/-- Positivity of `(doubleCosetIndicator 𝒪 F g).toCosetFinsupp.support.card`. -/
theorem card_support_doubleCosetIndicator_ne_zero {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (g : GL (Fin n) F) :
    ((doubleCosetIndicator 𝒪 F g).toCosetFinsupp.support.card : ℂ) ≠ 0 := by
  classical
  have hself : g ∈ glDoubleCoset 𝒪 F g := DoubleCoset.mem_doubleCoset_self _ _ _
  have hmem : QuotientGroup.mk g ∈ (doubleCosetIndicator 𝒪 F g).toCosetFinsupp.support := by
    rw [Finsupp.mem_support_iff, ← SphericalHeckeAlgebra.apply_eq_toCosetFinsupp,
      doubleCosetIndicator_apply, ite_eq_left hself]
    exact one_ne_zero
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨QuotientGroup.mk g, hmem⟩)

/-! ### 5. Trivial One-Dimensional Representation Ground Producers -/

/-- Trivial `1`-dimensional complex representation carrier on which every `GL_n(F)` acts as the
identity. -/
def TrivialGLRep : Type := ℂ

/-- Additive commutative group structure on `TrivialGLRep`. -/
scoped instance instAddCommGroupTrivialGLRep :
    AddCommGroup TrivialGLRep :=
  inferInstanceAs (AddCommGroup ℂ)

/-- `ℂ`-vector space structure on `TrivialGLRep`. -/
scoped instance instModuleComplexTrivialGLRep :
    Module ℂ TrivialGLRep :=
  inferInstanceAs (Module ℂ ℂ)

/-- Trivial `GL_n(F)`-action `g • z = z` on `TrivialGLRep`. -/
scoped instance instDistribMulActionGLTrivialGLRep {F : Type*} [CommRing F] {n : ℕ} :
    DistribMulAction (GL (Fin n) F) TrivialGLRep where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Commutativity of `ℂ`-scalars and trivial `GL_n(F)`-action on `TrivialGLRep`. -/
scoped instance instSMulCommClassTrivialGLRep {F : Type*} [CommRing F] {n : ℕ} :
    SMulCommClass ℂ (GL (Fin n) F) TrivialGLRep where
  smul_comm _ _ _ := rfl

/-- Every element of `GL_n(F)` acts trivially on `TrivialGLRep`. -/
@[scoped simp]
theorem TrivialGLRep.smul_gl_eq {F : Type*} [CommRing F] {n : ℕ}
    (g : GL (Fin n) F) (z : TrivialGLRep) :
    g • z = z :=
  rfl

/-- `TrivialGLRep` is a smooth `GL_n(F)`-representation (fixed at level `m = 0`). -/
theorem isSmoothRep_trivialGLRep (𝒪 F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] (n : ℕ) :
    IsSmoothRep 𝒪 F n TrivialGLRep :=
  fun _ _ _ ↦ ⟨0, fun _ _ ↦ rfl⟩

/-- `TrivialGLRep` is an unramified `GL_n(F)`-representation (`1 ∈ V^{K_n}` is nonzero). -/
theorem isUnramifiedRep_trivialGLRep (𝒪 F : Type*) [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] (n : ℕ) :
    IsUnramifiedRep 𝒪 F n TrivialGLRep := by
  let eC : TrivialGLRep ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  have hv₁ : eC.symm 1 ≠ 0 := fun h0 ↦
    one_ne_zero (α := ℂ) ((eC.apply_symm_apply 1).symm.trans (by rw [h0, map_zero]))
  exact ⟨⟨eC.symm 1, fun _ _ ↦ rfl⟩, 0, fun h ↦ hv₁ (congrArg Subtype.val h)⟩

/-- `TrivialGLRep` is an irreducible `GL_n(F)`-representation over `ℂ`. -/
theorem isIrreducibleRep_trivialGLRep (F : Type*) [CommRing F] (n : ℕ) :
    IsIrreducibleRep F n TrivialGLRep := by
  let eC : TrivialGLRep ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  have hv₁ : eC.symm 1 ≠ 0 := fun h0 ↦
    one_ne_zero (α := ℂ) ((eC.apply_symm_apply 1).symm.trans (by rw [h0, map_zero]))
  refine ⟨⟨eC.symm 1, 0, hv₁⟩, fun U _ ↦ ?_⟩
  by_cases hU : ∃ u ∈ U, u ≠ 0
  · right
    obtain ⟨u, hu, hne⟩ := hU
    have huC : eC u ≠ 0 := fun h0 ↦ hne (eC.injective (h0.trans eC.map_zero.symm))
    rw [eq_top_iff]
    intro x _
    have hx : x = (eC x * (eC u)⁻¹) • u := by
      apply eC.injective
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ huC, mul_one]
    rw [hx]
    exact U.smul_mem (eC x * (eC u)⁻¹) hu
  · left
    push Not at hU
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact hU x hx

/-- Concrete `2`-adic rank-`2` smoothness ground witness for `TrivialGLRep`. -/
theorem padicTwo_isSmoothRep_trivialGLRep :
    IsSmoothRep ℤ_[2] ℚ_[2] 2 TrivialGLRep :=
  isSmoothRep_trivialGLRep ℤ_[2] ℚ_[2] 2

/-- Concrete `3`-adic rank-`2` smoothness ground witness for `TrivialGLRep`. -/
theorem padicThree_isSmoothRep_trivialGLRep :
    IsSmoothRep ℤ_[3] ℚ_[3] 2 TrivialGLRep :=
  isSmoothRep_trivialGLRep ℤ_[3] ℚ_[3] 2

end SphericalHecke
