module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.FrobeniusSatakeRamanujan
public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.EichlerShimuraCongruence
public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.BrauerNesbittReciprocity
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Unitary Eichler–Shimura Congruence, Local Langlands Matching, CM Reciprocity, and Purity

This module serves as the primary synthesis for the Blasius–Rogawski / Kottwitz / Harris–Taylor /
Clozel–Harris–Taylor unitary Eichler–Shimura framework built in
`SphericalMinusculeHecke`, `MinusculeSatakeTransform`, `HeckeSatakeCharpoly`,
`FrobeniusSatakeRamanujan`, `EichlerShimuraCongruence`, and `BrauerNesbittReciprocity`:

1. **Classical `n = 2` and `n = 3` spherical operator equations**: explicit recovery of
   $\mathrm{Frob}_w^2 - T_w^{(1)} \mathrm{Frob}_w + q_w T_w^{(2)} = 0$ and
   $\mathrm{Frob}_w^3 - T_w^{(1)} \mathrm{Frob}_w^2 + q_w T_w^{(2)} \mathrm{Frob}_w -
   q_w^3 T_w^{(3)} = 0$, plus the exact integer exponent check
   $\binom{j}{2} + \frac{j(3 - j)}{2} = j$ for $0 \le j \le 3$.
2. **Wedderburn block descent and Kottwitz–Local-Langlands 4-way equivalence**: equivalence between
   (i) the Kottwitz power-sum trace formula, (ii) the characteristic-polynomial identity
   $\chi_{\mathrm{Frob}_w} = H_w^m$, (iii) Eichler–Shimura annihilation $H_w(\mathrm{Frob}_w) = 0$
   with exact eigenspace dimensions, and (iv) explicit decomposition into $m$ copies of the
   unramified local Langlands Weil–Deligne constituent $\rho_0$ matching `weilDeligneInvLFactor`.
3. **Complex local `L`-factor weight shift**: exact equality of evaluations at $q_w^{-s}$ and
   $q_w^{-(s + (1 - n)/2)}$ between the Weil–Deligne inverse `L`-factor of $\rho_0$ and the
   automorphic inverse Satake `L`-factor.
4. **Geometric Frobenius cyclotomic evaluation and CM conjugate self-duality**: exact evaluation of
   `localCyclotomicPowChar` at geometric Frobenius lifts (`IsArithFrobeniusLift K_loc Φ⁻¹`) and
   conjugate-place Eichler–Shimura reciprocity for $\rho^c \simeq \rho^\vee \otimes
   \varepsilon_\ell^{1 - n}$ over split primes in CM fields.
5. **Clozel–Harris–Taylor Ramanujan–Petersson deduction**: equivalence between universal
   $\iota$-punctual purity of weight $n - 1 + w_\xi$ and Satake temperedness $|\iota(\alpha_i)| =
   1$,
   together with Weil power-sum trace bounds.
6. **Instantiated non-vacuity witnesses**: concrete `GL_2(ℚ_[5])` and `GL_3(ℚ_[5])` operator
   witnesses and a rank-3 conjugate-reciprocity witness over `Field.absoluteGaloisGroup ℚ_[5]`
   at $\ell = 2$.

All declarations are proved unconditionally from standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset Polynomial Matrix.GeneralLinearGroup ValuativeRel IsNonarchimedeanLocalField
  NumberField
open scoped HeckeCosetModule DirectSum

namespace AlgebraicGeometry.EichlerShimura

section ClassicalRankTwoAndThree

/-- Exact integer exponent check at `n = 3`: `j * (j - 1) / 2` takes values `0, 0, 1, 3` and
`j * (j - 1) / 2 + j * (3 - j) / 2 = j` for every `0 ≤ j ≤ 3`. -/
theorem satakeExponentIdentity_three_div_two :
    (∀ j : Fin 4, j.1 * (j.1 - 1) / 2 = (![0, 0, 1, 3] : Fin 4 → ℕ) j) ∧
      (∀ j : ℕ, j ≤ 3 → j * (j - 1) / 2 + j * (3 - j) / 2 = j) := by
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases j <;> rfl
  · interval_cases j <;> rfl

/-- **Classical `n = 2` spherical Eichler–Shimura congruence equation**: vanishing of
`(sphericalEichlerShimuraPoly F R (n := 2) ϖ).map φ` on `Frob : Module.End A V` is equivalent
to `Frob ^ 2 - φ(T_ϖ^{(1)}) • Frob + (q_F * φ(T_ϖ^{(2)})) • id = 0`. -/
theorem aeval_sphericalEichlerShimuraPoly_two_iff (F : Type*) [Field F] [ValuativeRel F]
    (R A : Type*) [CommRing R] [CommRing A] {V : Type*} [AddCommGroup V] [Module A V]
    (ϖ : Fˣ) [IsHeckeTriple (⊤ : Submonoid (GL (Fin 2) F))
      (integralSubgroup (Fin 2) (𝒪[F] : Subring F))
      (integralSubgroup (Fin 2) (𝒪[F] : Subring F))]
    (φ : 𝕋 (⊤ : Submonoid (GL (Fin 2) F))
      (integralSubgroup (Fin 2) (𝒪[F] : Subring F)) R →+* A)
    (Frob : Module.End A V) :
    Polynomial.aeval Frob
        ((Matrix.GeneralLinearGroup.sphericalEichlerShimuraPoly F R (n := 2) ϖ).map φ) = 0 ↔
      Frob ^ 2 -
          φ (Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := 2) ϖ 1) • Frob +
          ((Nat.card 𝓀[F] : A) *
            φ (Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := 2) ϖ 2)) •
            (LinearMap.id : Module.End A V) = 0 := by
  have hT0 : φ (Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := 2) ϖ 0) = 1 := by
    rw [Matrix.GeneralLinearGroup.minusculeHeckeElem_zero, map_one]
  rw [Matrix.GeneralLinearGroup.map_sphericalEichlerShimuraPoly,
    AlgebraicGeometry.eichlerShimuraPoly_two _ hT0]
  simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← smul_smul]
  simp only [map_natCast, Module.End.one_eq_id]

/-- **Classical `n = 3` spherical Eichler–Shimura congruence equation**: vanishing of
`(sphericalEichlerShimuraPoly F R (n := 3) ϖ).map φ` on `Frob : Module.End A V` is equivalent
to `Frob ^ 3 - φ(T_ϖ^{(1)}) • Frob ^ 2 + (q_F * φ(T_ϖ^{(2)})) • Frob -
(q_F ^ 3 * φ(T_ϖ^{(3)})) • id = 0`. -/
theorem aeval_sphericalEichlerShimuraPoly_three_iff (F : Type*) [Field F] [ValuativeRel F]
    (R A : Type*) [CommRing R] [CommRing A] {V : Type*} [AddCommGroup V] [Module A V]
    (ϖ : Fˣ) [IsHeckeTriple (⊤ : Submonoid (GL (Fin 3) F))
      (integralSubgroup (Fin 3) (𝒪[F] : Subring F))
      (integralSubgroup (Fin 3) (𝒪[F] : Subring F))]
    (φ : 𝕋 (⊤ : Submonoid (GL (Fin 3) F))
      (integralSubgroup (Fin 3) (𝒪[F] : Subring F)) R →+* A)
    (Frob : Module.End A V) :
    Polynomial.aeval Frob
        ((Matrix.GeneralLinearGroup.sphericalEichlerShimuraPoly F R (n := 3) ϖ).map φ) = 0 ↔
      Frob ^ 3 -
          φ (Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := 3) ϖ 1) • Frob ^ 2 +
          ((Nat.card 𝓀[F] : A) *
            φ (Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := 3) ϖ 2)) • Frob -
          ((Nat.card 𝓀[F] : A) ^ 3 *
            φ (Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := 3) ϖ 3)) •
            (LinearMap.id : Module.End A V) = 0 := by
  have hT0 : φ (Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := 3) ϖ 0) = 1 := by
    rw [Matrix.GeneralLinearGroup.minusculeHeckeElem_zero, map_one]
  rw [Matrix.GeneralLinearGroup.map_sphericalEichlerShimuraPoly,
    AlgebraicGeometry.eichlerShimuraPoly_three _ hT0]
  simp only [map_sub, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_pow, one_pow, smul_mul_assoc, one_mul, ← smul_smul]
  simp only [map_natCast, Module.End.one_eq_id]

end ClassicalRankTwoAndThree

section WedderburnAndKottwitzLocalLanglands

private lemma coe_aeval_restrict {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (F : Module.End K V) (hW : W ≤ W.comap F) (p : K[X]) (w : W) :
    (Polynomial.aeval (F.restrict hW) p w : V) = Polynomial.aeval F p (w : V) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul]
    congr 1
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      rw [LinearMap.coe_restrict_apply, ih]

/-- Annihilation by `p : K[X]` of an endomorphism preserving a spanning family of submodules
`W i` (`⨆ i, W i = ⊤`) holds iff `p` annihilates the restriction to every `W i`. -/
theorem aeval_eq_zero_of_iSupIndep_iSup_eq_top {K V ι : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (W : ι → Submodule K V) (htop : ⨆ i : ι, W i = ⊤) (F : Module.End K V)
    (hinv : ∀ i : ι, W i ≤ (W i).comap F) (p : K[X]) :
    Polynomial.aeval F p = 0 ↔ ∀ i : ι, Polynomial.aeval (F.restrict (hinv i)) p = 0 := by
  constructor
  · intro hF i
    refine LinearMap.ext fun w ↦ Subtype.ext ?_
    have hval := LinearMap.congr_fun hF (w : V)
    simp only [LinearMap.zero_apply] at hval ⊢
    simpa [coe_aeval_restrict F (hinv i) p w] using hval
  · intro hW
    rw [← LinearMap.ker_eq_top (f := Polynomial.aeval F p), ← top_le_iff, ← htop]
    refine iSup_le fun i w hw ↦ ?_
    rw [LinearMap.mem_ker, ← coe_aeval_restrict F (hinv i) p ⟨w, hw⟩, hW i]
    simp

/-- **Wedderburn block descent of Eichler–Shimura annihilation**: over a semisimple `K`-algebra
`A`, an `A`-linear endomorphism `F` is annihilated by `p : K[X]` iff its restriction to every
Wedderburn central-idempotent constituent `e_i V` is annihilated by `p`. -/
theorem aeval_wedderburnBlocks_iff {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [IsSemisimpleRing A] [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (F : Module.End A V) (p : K[X]) :
    let P := IsSemisimpleRing.wedderburnAlgebraPresentation K A
    Polynomial.aeval (F.restrictScalars K) p = 0 ↔
      ∀ i : Fin P.blockCount,
        Polynomial.aeval ((F.restrictScalars K).restrict
          (p := LinearMap.range (Algebra.lsmul K K V (wedderburnCentralIdempotent P i)))
          (q := LinearMap.range (Algebra.lsmul K K V (wedderburnCentralIdempotent P i)))
          (wedderburnBlock_invariant P F i)) p =
          0 := by
  intro P
  let e : Fin P.blockCount → A := wedderburnCentralIdempotent P
  let W : Fin P.blockCount → Submodule K V := fun i ↦ LinearMap.range (Algebra.lsmul K K V (e i))
  have he_sum : ∑ i : Fin P.blockCount, e i = 1 := P.equiv.injective (by
    simp only [e, wedderburnCentralIdempotent_def, map_sum, AlgEquiv.apply_symm_apply, map_one]
    ext k r c
    simp only [Finset.sum_apply, Pi.one_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk)
  have htop : ⨆ i : Fin P.blockCount, W i = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [show v = ∑ i : Fin P.blockCount, e i • v by rw [← Finset.sum_smul, he_sum, one_smul]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨v, rfl⟩
  exact aeval_eq_zero_of_iSupIndep_iSup_eq_top W htop (F.restrictScalars K)
    (wedderburnBlock_invariant P F) p

/-- **Wedderburn block Eichler–Shimura factorization & global annihilation**: if each Wedderburn
constituent `e_i V` satisfies `H`-annihilation and has characteristic polynomial `H ^ (m i)`,
then `(F.restrictScalars K).charpoly = H ^ (∑ i, m i)` and
`Polynomial.aeval (F.restrictScalars K) H = 0`. -/
theorem wedderburnBlocks_charpoly_eichlerShimura_pow {K A V : Type*} [Field K] [Ring A]
    [Algebra K A] [IsSemisimpleRing A] [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V] (F : Module.End A V) (H : K[X])
    (m : Fin (IsSemisimpleRing.wedderburnAlgebraPresentation K A).blockCount → ℕ)
    (hblock : ∀ i,
      Polynomial.aeval ((F.restrictScalars K).restrict
        (p := LinearMap.range (Algebra.lsmul K K V
          (wedderburnCentralIdempotent (IsSemisimpleRing.wedderburnAlgebraPresentation K A) i)))
        (q := LinearMap.range (Algebra.lsmul K K V
          (wedderburnCentralIdempotent (IsSemisimpleRing.wedderburnAlgebraPresentation K A) i)))
        (wedderburnBlock_invariant
          (IsSemisimpleRing.wedderburnAlgebraPresentation K A) F i)) H = 0 ∧
      ((F.restrictScalars K).restrict
        (p := LinearMap.range (Algebra.lsmul K K V
          (wedderburnCentralIdempotent (IsSemisimpleRing.wedderburnAlgebraPresentation K A) i)))
        (q := LinearMap.range (Algebra.lsmul K K V
          (wedderburnCentralIdempotent (IsSemisimpleRing.wedderburnAlgebraPresentation K A) i)))
        (wedderburnBlock_invariant
          (IsSemisimpleRing.wedderburnAlgebraPresentation K A) F i)).charpoly = H ^ (m i)) :
    (F.restrictScalars K).charpoly = H ^ (∑ i, m i) ∧
      Polynomial.aeval (F.restrictScalars K) H = 0 := by
  refine ⟨?_, (aeval_wedderburnBlocks_iff F H).mpr fun i ↦ (hblock i).1⟩
  rw [wedderburn_charpoly_block_prod F]
  trans ∏ i, H ^ (m i)
  · exact Finset.prod_congr rfl fun i _ ↦ (hblock i).2
  · rw [Finset.prod_pow_eq_pow_sum]

/-- **Full 4-way Kottwitz & unramified local Langlands equivalence**:
for a good non-Archimedean local field `F_loc` with residue cardinality `q_w = Nat.card 𝓀[F_loc]`,
distinct scaled Satake parameters `β_i = sqrtQ^{n-1} χ(e_i)`, `dim_K V = m * n`, and char-zero `K`,
the following are equivalent for `F : Module.End K V`:
1. Kottwitz power-sum trace formula: `F` is semisimple and
   `tr(F^r) = m * (q_w^{(n-1)/2})^r * ∑ i, χ(e_i)^r` for all `r ≥ 1`;
2. Characteristic-polynomial matching: `F` is semisimple and
   `F.charpoly = H_w^m`, where `H_w` is the specialized spherical Eichler–Shimura polynomial;
3. Eichler–Shimura congruence vanishing: `H_w(F) = 0` and every eigenspace `ker(F - β_i I)` has
   dimension `m`;
4. Unramified local Langlands matching: `F` is semisimple, `V` decomposes `F`-equivariantly as `m`
   copies of the `n`-dimensional unramified Satake constituent `ρ₀ Φ`, and the degree-`n` reflection
   of `weilDeligneInvLFactor` of `(ρ₀, 0)` at `Φ` equals `H_w`. -/
theorem unitaryEichlerShimura_kottwitz_localLanglands_tfae (F_loc : Type*) [Field F_loc]
    [ValuativeRel F_loc] [TopologicalSpace F_loc] [IsNonarchimedeanLocalField F_loc]
    (R K : Type*) [CommRing R] [Field K] [CharZero K] [Algebra R K] {n m : ℕ}
    {ϖ : F_locˣ} (hϖ : TauCeti.IsUniformizer F_loc ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F_loc] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F_loc))
      (integralSubgroup (Fin n) (𝒪[F_loc] : Subring F_loc))
      (integralSubgroup (Fin n) (𝒪[F_loc] : Subring F_loc))]
    {Γ : Type*} [Group Γ] {I₀ : Subgroup Γ} [I₀.Normal]
    {d : Γ →* Multiplicative ℤ} (hI₀ : I₀ ≤ d.ker) {Φ : Γ}
    (hΦ : d Φ = Multiplicative.ofAdd 1)
    (χ : Multiplicative (Fin n → ℤ) →* Kˣ) (ω : Γ →* Kˣ)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hdim : Module.finrank K V = m * n)
    (hβ : Function.Injective (fun i : Fin n ↦
      algebraMap R K ((sqrtQ : R) ^ (n - 1)) *
        (χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) : K)))
    (F : Module.End K V) :
    let μ : Fin n → Multiplicative (Fin n → ℤ) :=
      fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
    let α : Fin n → K := fun i ↦ (χ (μ i) : K)
    let sK : K := algebraMap R K ((sqrtQ : R) ^ (n - 1))
    let evS : 𝕋 (⊤ : Submonoid (GL (Fin n) F_loc))
        (integralSubgroup (Fin n) (𝒪[F_loc] : Subring F_loc)) R →+* K :=
      (MonoidAlgebra.lift R K (Multiplicative (Fin n → ℤ))
        ((Units.coeHom K).comp χ)).toRingHom.comp
        (Matrix.GeneralLinearGroup.glSphericalSatakeTransform F_loc R n sqrtQ).toRingHom
    let H : K[X] :=
      (Matrix.GeneralLinearGroup.sphericalEichlerShimuraPoly F_loc R (n := n) ϖ).map evS
    let χ' := Matrix.GeneralLinearGroup.sphericalSatakeScaledChar R K n sqrtQ χ
    let ρ₀ := HeckeCosetModule.unramifiedSatakeRep χ' μ d
    let _ : Module.Finite K (Representation.unramifiedMonodromySubmodule I₀ ρ₀ 0) :=
      HeckeCosetModule.moduleFinite_unramifiedSatakeRep hI₀ χ' μ
    let _ : Module.Projective K (Representation.unramifiedMonodromySubmodule I₀ ρ₀ 0) :=
      HeckeCosetModule.moduleProjective_unramifiedSatakeRep hI₀ χ' μ
    List.TFAE
      [ F.IsSemisimple ∧
          ∀ r : ℕ, 0 < r →
            LinearMap.trace K V (F ^ r) = (m : K) * sK ^ r * ∑ i : Fin n, α i ^ r
      , F.IsSemisimple ∧ F.charpoly = H ^ m
      , Polynomial.aeval F H = 0 ∧
          ∀ i : Fin n, Module.finrank K (F.eigenspace (sK * α i)) = m
      , F.IsSemisimple ∧
          (∃ e : V ≃ₗ[K] (Fin m → (Fin n → K)),
            ∀ (v : V) (j : Fin m), e (F v) j = ρ₀ Φ (e v j)) ∧
          (Representation.weilDeligneInvLFactor I₀
            (Representation.isMonodromy_zero ω ρ₀) Φ).reflect n = H ] := by
  intro μ α sK evS H χ' ρ₀ _ _
  let T : ℕ → K := fun j ↦ sK ^ 0 * 1
  let T' : ℕ → K := fun j ↦
    algebraMap R K (sqrtQ : R) ^ (j * (n - j)) * (Finset.univ.val.map α).esymm j
  have hT' : ∀ j ≤ n, T' j =
      algebraMap R K (sqrtQ : R) ^ (j * (n - j)) * (Finset.univ.val.map α).esymm j :=
    fun _ _ ↦ rfl
  have hH_eq : H = (eichlerShimuraPoly n (algebraMap R K (sqrtQ : R) ^ 2) T').map
      (RingHom.id K) := by
    rw [Polynomial.map_id]
    dsimp only [H]
    rw [Matrix.GeneralLinearGroup.eval_satakeTransform_sphericalEichlerShimuraPoly F_loc R K hϖ
      sqrtQ hsqrt χ,
      evalSatake_eichlerShimuraPoly n (algebraMap R K (sqrtQ : R)) α T' hT']
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [α, μ, map_pow]
  have hβ' : Function.Injective (fun i : Fin n ↦
      RingHom.id K (algebraMap R K (sqrtQ : R) ^ (n - 1) * α i)) := by
    simpa [sK, α, μ, map_pow] using hβ
  have hdt := kottwitz_eichlerShimura_distinct_tfae (RingHom.id K) n m
    (algebraMap R K (sqrtQ : R)) α T' hT' hdim hβ' F
  have hwd : (Representation.weilDeligneInvLFactor I₀
      (Representation.isMonodromy_zero ω ρ₀) Φ).reflect n = H :=
    Matrix.GeneralLinearGroup.weilDeligneInvLFactor_eq_satakeInvLPoly_spherical
      F_loc R K hϖ sqrtQ hsqrt hI₀ hΦ χ ω
  have hsK_eq : ∀ i : Fin n,
      (algebraMap R K (sqrtQ : R)) ^ (n - 1) * α i = sK * α i := fun i ↦ by
    simp only [sK, map_pow]
  have h12_sum : ∀ r : ℕ, (m : K) * sK ^ r * ∑ i : Fin n, α i ^ r =
      (m : K) * ∑ i : Fin n, (RingHom.id K (algebraMap R K (sqrtQ : R) ^ (n - 1) * α i)) ^ r := by
    intro r
    simp only [RingHom.id_apply, mul_pow, ← Finset.mul_sum, sK, map_pow, mul_assoc]
  tfae_have 1 ↔ 2 := by
    have h21 := hdt.out 1 2
    dsimp only at h21
    rw [← hH_eq] at h21
    constructor
    · rintro ⟨hss, htr⟩
      exact h21.mpr ⟨hss, fun r hr ↦ by rw [htr r hr, h12_sum r]⟩
    · rintro ⟨hss, hchar⟩
      refine ⟨hss, fun r hr ↦ ?_⟩
      rw [(h21.mp ⟨hss, hchar⟩).2 r hr, h12_sum r]
  tfae_have 2 ↔ 3 := by
    have h13 := hdt.out 1 3
    dsimp only at h13
    rw [← hH_eq] at h13
    exact h13.trans (and_congr_right fun _ ↦ forall_congr' fun i ↦
      iff_of_eq (congrArg (fun x ↦ Module.finrank K (F.eigenspace x) = m) (hsK_eq i)))
  tfae_have 2 → 4 := by
    rintro ⟨hss, hchar⟩
    have h4_iff := hdt.out 1 4
    dsimp only at h4_iff
    rw [← hH_eq] at h4_iff
    have h4 := h4_iff.mp ⟨hss, hchar⟩
    have hdim_eig : ∀ i : Fin n, Module.finrank K (F.eigenspace (sK * α i)) = m := fun i ↦ by
      have hi : Module.finrank K (F.eigenspace ((algebraMap R K (sqrtQ : R)) ^ (n - 1) * α i)) =
          m := h4.2.2 i
      rw [hsK_eq i] at hi
      exact hi
    have hβ_inj : Function.Injective (fun i : Fin n ↦ sK * α i) := hβ
    have hind : iSupIndep (fun i : Fin n ↦ F.eigenspace (sK * α i)) :=
      F.eigenspaces_iSupIndep.comp hβ_inj
    have hfin : Module.finrank K ↥(⨆ i : Fin n, F.eigenspace (sK * α i)) =
        Module.finrank K V := by
      rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind, hdim]
      simp [hdim_eig, mul_comm]
    have hsup : ⨆ i : Fin n, F.eigenspace (sK * α i) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hfin
    have hfin_eq : ∀ i : Fin n, Module.finrank K (F.eigenspace (sK * α i)) =
        Module.finrank K (Fin m → K) := fun i ↦ by
      rw [hdim_eig i, Module.finrank_pi, Fintype.card_fin]
    let eW : ∀ i : Fin n, F.eigenspace (sK * α i) ≃ₗ[K] (Fin m → K) := fun i ↦
      Classical.choice (FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.mpr (hfin_eq i))
    let hInt := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
    let eDS : (⨁ i : Fin n, F.eigenspace (sK * α i)) ≃ₗ[K] V :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt
    let eProd : (⨁ i : Fin n, F.eigenspace (sK * α i)) ≃ₗ[K] (Fin n → Fin m → K) :=
      (DirectSum.linearEquivFunOnFintype K (Fin n) (fun i ↦ F.eigenspace (sK * α i))).trans
        (LinearEquiv.piCongrRight eW)
    let eSwap : (Fin n → Fin m → K) ≃ₗ[K] (Fin m → Fin n → K) :=
      { toFun f j i := f i j
        invFun g i j := g j i
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    let e : V ≃ₗ[K] (Fin m → Fin n → K) := eDS.symm.trans (eProd.trans eSwap)
    refine ⟨hss, ⟨e, fun v j ↦ ?_⟩, hwd⟩
    let ds := eDS.symm v
    have hv : v = ∑ i : Fin n, ((ds i : F.eigenspace (sK * α i)) : V) := by
      have hcoe : eDS ds = v := eDS.apply_symm_apply v
      rw [← hcoe]
      change DirectSum.coeLinearMap _ ds = _
      conv_lhs => rw [← DirectSum.sum_univ_of ds, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have he_basis : ∀ (i : Fin n) (w : F.eigenspace (sK * α i)),
        e (F (w : V)) j i = ρ₀ Φ (e (w : V) j) i ∧
        ∀ k : Fin n, k ≠ i → e (F (w : V)) j k = 0 ∧ ρ₀ Φ (e (w : V) j) k = 0 := by
      intro i w
      have hFw : F (w : V) = (sK * α i) • (w : V) := Module.End.mem_eigenspace_iff.mp w.2
      have hds_w : eDS.symm (w : V) = DirectSum.of (fun k ↦ F.eigenspace (sK * α k)) i w := by
        have h1 : eDS (DirectSum.of (fun k ↦ F.eigenspace (sK * α k)) i w) = (w : V) :=
          DirectSum.coeLinearMap_of (fun k ↦ F.eigenspace (sK * α k)) i w
        rw [← h1, LinearEquiv.symm_apply_apply]
      have he_w : ∀ k : Fin n, e (w : V) j k = if k = i then eW i w j else 0 := fun k ↦ by
        change eSwap (eProd (eDS.symm (w : V))) j k = _
        rw [hds_w]
        by_cases hki : k = i
        · subst hki; simp [eSwap, eProd]
        · simp [eSwap, eProd,
            DirectSum.of_eq_of_ne (β := fun k ↦ ↥(F.eigenspace (sK * α k))) i k w hki, hki]
      have hρ_apply : ∀ (u : Fin n → K) (k : Fin n),
          ρ₀ Φ u k = (sK * α k) * u k := fun u k ↦ by
        rw [HeckeCosetModule.unramifiedSatakeRep_apply, hΦ]
        simp only [toAdd_ofAdd, zpow_one, χ',
          Matrix.GeneralLinearGroup.coe_sphericalSatakeScaledChar_single, μ, sK, α]
      refine ⟨?_, fun k hki ↦ ?_⟩
      · rw [hFw, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, hρ_apply, he_w i]
      · rw [hFw, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, he_w k, hρ_apply, he_w k]
        simp [hki]
    ext i
    rw [hv, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    have hL : (∑ k : Fin n, e (F ((ds k : F.eigenspace (sK * α k)) : V)) j i) =
        e (F ((ds i : F.eigenspace (sK * α i)) : V)) j i := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki; exact ((he_basis k (ds k)).2 i hki.symm).1
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hR : (∑ k : Fin n, ρ₀ Φ (e ((ds k : F.eigenspace (sK * α k)) : V) j) i) =
        ρ₀ Φ (e ((ds i : F.eigenspace (sK * α i)) : V) j) i := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki; exact ((he_basis k (ds k)).2 i hki.symm).2
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hmap : ρ₀ Φ (∑ k : Fin n, e ((ds k : F.eigenspace (sK * α k)) : V) j) i =
        ∑ k : Fin n, ρ₀ Φ (e ((ds k : F.eigenspace (sK * α k)) : V) j) i := by
      rw [map_sum, Finset.sum_apply]
    rw [hL, hmap, hR]
    exact (he_basis i (ds i)).1
  tfae_have 4 → 2 := by
    rintro ⟨hss, ⟨e, he⟩, _⟩
    refine ⟨hss, ?_⟩
    let F' : Module.End K (Fin m → Fin n → K) :=
      { toFun f j := ρ₀ Φ (f j)
        map_add' _ _ := funext fun j ↦ map_add (ρ₀ Φ) _ _
        map_smul' _ _ := funext fun j ↦ map_smul (ρ₀ Φ) _ _ }
    have hconj : e.conj F = F' := by
      refine LinearMap.ext fun f ↦ funext fun j ↦ ?_
      simpa [F'] using he (e.symm f) j
    rw [← e.charpoly_conj F, hconj]
    let b := Pi.basisFun K (Fin m × Fin n)
    let eP : (Fin m → Fin n → K) ≃ₗ[K] (Fin m × Fin n → K) :=
      { toFun f p := f p.1 p.2
        invFun g j i := g (j, i)
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hmat : LinearMap.toMatrix b b (eP.conj F') =
        Matrix.diagonal (fun p : Fin m × Fin n ↦ sK * α p.2) := by
      ext q p
      simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Matrix.diagonal_apply]
      change (ρ₀ Φ (fun i ↦ (Pi.single p (1 : K) : Fin m × Fin n → K) (q.1, i))) q.2 = _
      rw [HeckeCosetModule.unramifiedSatakeRep_apply, hΦ]
      simp only [toAdd_ofAdd, zpow_one, χ',
        Matrix.GeneralLinearGroup.coe_sphericalSatakeScaledChar_single, μ, sK, α]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    rw [← eP.charpoly_conj F', ← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_diagonal,
      Fintype.prod_prod_type]
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [hH_eq, Polynomial.map_id,
      evalSatake_eichlerShimuraPoly n (algebraMap R K (sqrtQ : R)) α T' hT']
    exact Finset.prod_congr rfl fun i _ ↦ by simp [sK, α, map_pow]
  tfae_finish

end WedderburnAndKottwitzLocalLanglands

section ComplexLFactorShift

/-- **Complex `L`-factor weight shift**: for `1 ≤ n` and `sqrtQ = √q_w`, evaluating the
Weil–Deligne inverse local `L`-factor of the scaled unramified Satake representation
`unramifiedSatakeRep (sphericalSatakeScaledChar ℂ ℂ n sqrtQ χ) μ d` at `q_w^{-s}` agrees
identically with evaluating `satakeInvLPoly χ μ` at `q_w^{-(s + (1 - n)/2)}`, giving exact equality
of local Euler factors `L_w(s, WD(ρ₀)) = L_w(s + (1 - n)/2, π_w)`. -/
theorem weilDeligneInvLFactor_eval_cpow_eq_satakeInvLPoly_shift (F_loc : Type*) [Field F_loc]
    [ValuativeRel F_loc] [TopologicalSpace F_loc] [IsNonarchimedeanLocalField F_loc]
    {n : ℕ} (hn : 1 ≤ n) (sqrtQ : ℂˣ)
    (hsqrt_eq : (sqrtQ : ℂ) = (Real.sqrt (Nat.card 𝓀[F_loc] : ℝ) : ℂ))
    {Γ : Type*} [Group Γ] {I₀ : Subgroup Γ} [I₀.Normal]
    {d : Γ →* Multiplicative ℤ} (hI₀ : I₀ ≤ d.ker) {Φ : Γ}
    (hΦ : d Φ = Multiplicative.ofAdd 1)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) (ω : Γ →* ℂˣ) (s : ℂ) :
    let μ : Fin n → Multiplicative (Fin n → ℤ) :=
      fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
    let χ' := Matrix.GeneralLinearGroup.sphericalSatakeScaledChar ℂ ℂ n sqrtQ χ
    let ρ₀ := HeckeCosetModule.unramifiedSatakeRep χ' μ d
    let _ : Module.Finite ℂ (Representation.unramifiedMonodromySubmodule I₀ ρ₀ 0) :=
      HeckeCosetModule.moduleFinite_unramifiedSatakeRep hI₀ χ' μ
    let _ : Module.Projective ℂ (Representation.unramifiedMonodromySubmodule I₀ ρ₀ 0) :=
      HeckeCosetModule.moduleProjective_unramifiedSatakeRep hI₀ χ' μ
    (Representation.weilDeligneInvLFactor I₀ (Representation.isMonodromy_zero ω ρ₀) Φ).eval
        ((Nat.card 𝓀[F_loc] : ℂ) ^ (-s)) =
      (HeckeCosetModule.satakeInvLPoly χ μ).eval
        ((Nat.card 𝓀[F_loc] : ℂ) ^ (-(s + (1 - (n : ℂ)) / 2))) ∧
    ((Representation.weilDeligneInvLFactor I₀ (Representation.isMonodromy_zero ω ρ₀) Φ).eval
        ((Nat.card 𝓀[F_loc] : ℂ) ^ (-s)))⁻¹ =
      ((HeckeCosetModule.satakeInvLPoly χ μ).eval
        ((Nat.card 𝓀[F_loc] : ℂ) ^ (-(s + (1 - (n : ℂ)) / 2))))⁻¹ := by
  intro μ χ' ρ₀ _ _
  let q : ℕ := Nat.card 𝓀[F_loc]
  have hq_pos : 0 < q := Nat.card_pos
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hsqrt_cpow : (sqrtQ : ℂ) ^ (n - 1) = (q : ℂ) ^ (((n : ℂ) - 1) / 2) := by
    have hreal : (Real.sqrt (q : ℝ)) ^ (n - 1) = (q : ℝ) ^ (((n : ℝ) - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) (n - 1),
        ← Real.rpow_mul (Nat.cast_nonneg q), Nat.cast_sub hn, Nat.cast_one]
      congr 1
      ring
    calc (sqrtQ : ℂ) ^ (n - 1)
        = ((Real.sqrt (q : ℝ) ^ (n - 1) : ℝ) : ℂ) := by rw [hsqrt_eq, ← Complex.ofReal_pow]
      _ = (((q : ℝ) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) := by rw [hreal]
      _ = (q : ℂ) ^ (((n : ℂ) - 1) / 2) := by
            rw [Complex.ofReal_cpow (Nat.cast_nonneg q)]
            push_cast
            rfl
  have hpow_mul : (sqrtQ : ℂ) ^ (n - 1) * (q : ℂ) ^ (-s) =
      (q : ℂ) ^ (-(s + (1 - (n : ℂ)) / 2)) := by
    rw [hsqrt_cpow, ← Complex.cpow_add _ _ hqC_ne]
    congr 1
    ring
  have heval :
      (Representation.weilDeligneInvLFactor I₀ (Representation.isMonodromy_zero ω ρ₀) Φ).eval
          ((q : ℂ) ^ (-s)) =
        (HeckeCosetModule.satakeInvLPoly χ μ).eval
          ((q : ℂ) ^ (-(s + (1 - (n : ℂ)) / 2))) := by
    rw [HeckeCosetModule.weilDeligneInvLFactor_unramifiedSatakeRep hI₀ hΦ χ' μ ω,
      HeckeCosetModule.satakeInvLPoly_def, HeckeCosetModule.satakeInvLPoly_def,
      Polynomial.eval_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, χ', Matrix.GeneralLinearGroup.coe_sphericalSatakeScaledChar_single,
      Algebra.algebraMap_self, RingHom.id_apply, μ]
    conv_lhs => arg 2; rw [mul_right_comm, hpow_mul, mul_comm]
  exact ⟨heval, congrArg Inv.inv heval⟩

end ComplexLFactorShift

section GeometricFrobeniusAndCMReciprocity

/-- **Geometric Frobenius evaluation of `localCyclotomicPowChar`**: for a prime `ℓ` coprime to the
residue characteristic of `K_loc` and a geometric Frobenius lift `Φ`
(`TauCeti.IsArithFrobeniusLift K_loc Φ⁻¹`), `localCyclotomicPowChar ℓ K_loc E (1 - n) Φ`
evaluates to `q_E ^ (n - 1)` when `q_E : Eˣ` lifts `Nat.card 𝓀[K_loc]`. -/
theorem localCyclotomicPowChar_geomFrob_eq (K_loc : Type*) [Field K_loc] [ValuativeRel K_loc]
    [TopologicalSpace K_loc] [IsNonarchimedeanLocalField K_loc] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ℓ.Coprime (ringChar 𝓀[K_loc])) (E : Type*) [CommRing E] [Algebra ℤ_[ℓ] E]
    {Φ : Field.absoluteGaloisGroup K_loc} (hΦ : TauCeti.IsArithFrobeniusLift K_loc Φ⁻¹)
    (qE : Eˣ) (hqE : (qE : E) = (Nat.card 𝓀[K_loc] : E)) {n : ℕ} (hn : 1 ≤ n) :
    Representation.localCyclotomicPowChar ℓ K_loc E (1 - (n : ℤ)) Φ = qE ^ (n - 1) := by
  have hcyc_inv : Units.map (algebraMap ℤ_[ℓ] E).toMonoidHom
      (TauCeti.localCyclotomicCharacter ℓ K_loc Φ⁻¹) = qE := by
    apply Units.ext
    rw [Units.coe_map, hqE]
    have hc := congrArg (algebraMap ℤ_[ℓ] E)
      (TauCeti.IsArithFrobeniusLift.coe_localCyclotomicCharacter ℓ hℓ hΦ)
    simpa using hc
  have hcyc : Units.map (algebraMap ℤ_[ℓ] E).toMonoidHom
      (TauCeti.localCyclotomicCharacter ℓ K_loc Φ) = qE⁻¹ := by
    rw [← inv_inv Φ, map_inv, map_inv, hcyc_inv]
  rw [Representation.localCyclotomicPowChar_apply, hcyc, inv_zpow, ← zpow_neg,
    show -(1 - (n : ℤ)) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]

/-- **CM conjugate-place RACSDC Eichler–Shimura compatibility**: over a CM field `K` in which a
rational prime `p` splits completely, for any local geometric Frobenius lift `Φ` at residue prime
coprime to `ℓ` and any family of representations `ρ v` satisfying conjugate self-duality
`ρ (v^c) ≃ (ρ v)^∨ ⊗ ε_ℓ^{1 - n}`, the split primes above `p` partition into conjugate pairs
`(u j, u_c j)` such that matching `(ρ (u j) Φ).charpoly = H_w ^ m` implies:
1. `(ρ (u_c j) Φ).charpoly = (H_w^∨) ^ m`, matching `sphericalDualEichlerShimuraPoly`;
2. `tr(ρ (u_c j) Φ) = q_w^{n - 1} tr(ρ (u j) Φ⁻¹)`;
3. every eigenvalue of `ρ (u_c j) Φ` equals `q_w^{n - 1} β⁻¹` for an eigenvalue `β` of `ρ (u j) Φ`.
-/
theorem unitaryCM_conjugateSelfDual_eichlerShimura (K K_loc F_loc : Type*) [Field K]
    [NumberField K] [NumberField.IsCMField K] [Field K_loc] [ValuativeRel K_loc]
    [TopologicalSpace K_loc] [IsNonarchimedeanLocalField K_loc] [Field F_loc]
    [ValuativeRel F_loc] [TopologicalSpace F_loc] [IsNonarchimedeanLocalField F_loc]
    (R E : Type*) [CommRing R] [Field E] [Algebra R E] (ℓ p f : ℕ) [Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] E] (hℓ : ℓ.Coprime (ringChar 𝓀[K_loc])) (hp : p.Prime)
    (hf : Module.finrank ℚ K = 2 * f) (hsplit : (NumberField.primesOverNat K p).card = 2 * f)
    {n m : ℕ} (hn : 1 ≤ n) {ϖ : F_locˣ} (hϖ : TauCeti.IsUniformizer F_loc ϖ)
    (sqrtQ : Rˣ) (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F_loc] : R))
    (hq_match : (Nat.card 𝓀[K_loc] : E) = algebraMap R E (Nat.card 𝓀[F_loc] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F_loc))
      (integralSubgroup (Fin n) (𝒪[F_loc] : Subring F_loc))
      (integralSubgroup (Fin n) (𝒪[F_loc] : Subring F_loc))]
    {Φ : Field.absoluteGaloisGroup K_loc} (hΦ : TauCeti.IsArithFrobeniusLift K_loc Φ⁻¹)
    (qE : Eˣ) (hqE : (qE : E) = (Nat.card 𝓀[K_loc] : E))
    {V : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module E (V v)] [∀ v, FiniteDimensional E (V v)]
    (ρ : ∀ v, Representation E (Field.absoluteGaloisGroup K_loc) (V v))
    (hrac : ∀ v, Nonempty ((ρ (NumberField.IsCMField.conjHeightOneSpectrum K v)).Equiv
      ((ρ v).dual.charTwist (Representation.localCyclotomicPowChar ℓ K_loc E (1 - (n : ℤ))))))
    (χ : Multiplicative (Fin n → ℤ) →* Eˣ) :
    let evS := (MonoidAlgebra.lift R E (Multiplicative (Fin n → ℤ))
      ((Units.coeHom E).comp χ)).toRingHom.comp
      (Matrix.GeneralLinearGroup.glSphericalSatakeTransform F_loc R n sqrtQ).toRingHom
    let Hw : E[X] :=
      (Matrix.GeneralLinearGroup.sphericalEichlerShimuraPoly F_loc R (n := n) ϖ).map evS
    let HwDual : E[X] :=
      (Matrix.GeneralLinearGroup.sphericalDualEichlerShimuraPoly F_loc R (n := n) ϖ).map evS
    ∃ u u_c : Fin f → IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ j, u j ∈ NumberField.primesOverNat K p) ∧
      (∀ j, u_c j = NumberField.IsCMField.conjHeightOneSpectrum K (u j)) ∧
      Function.Injective u ∧
      Function.Injective u_c ∧
      (∀ i j, u i ≠ u_c j) ∧
      (∀ v ∈ NumberField.primesOverNat K p, (∃ j, u j = v) ∨ (∃ j, u_c j = v)) ∧
      (∀ j, (ρ (u j) Φ).charpoly = Hw ^ m →
        (ρ (u_c j) Φ).charpoly = HwDual ^ m ∧
        (ρ (u_c j)).character Φ = (qE : E) ^ (n - 1) * (ρ (u j)).character Φ⁻¹ ∧
        ∀ μ : E, Module.End.HasEigenvalue (ρ (u_c j) Φ) μ →
          ∃ β : E, Module.End.HasEigenvalue (ρ (u j) Φ) β ∧
            μ = (qE : E) ^ (n - 1) * β⁻¹) := by
  intro evS Hw HwDual
  obtain ⟨u, u_c, hu_mem, huc_conj, hu_inj, huc_inj, hne, hcov⟩ :=
    NumberField.IsCMField.exists_conj_pair_primesOverNat hp hf (hf ▸ hsplit)
  refine ⟨u, u_c, hu_mem, huc_conj, hu_inj, huc_inj, hne, hcov, fun j hchar ↦ ?_⟩
  let ψ := Representation.localCyclotomicPowChar ℓ K_loc E (1 - (n : ℤ))
  have hψ : (ψ Φ : E) = (qE : E) ^ (n - 1) := by
    rw [localCyclotomicPowChar_geomFrob_eq K_loc ℓ hℓ E hΦ qE hqE hn, Units.val_pow_eq_pow_val]
  have hrac_j : Nonempty ((ρ (u_c j)).Equiv ((ρ (u j)).dual.charTwist ψ)) := by
    rw [huc_conj j]; exact hrac (u j)
  let x : Fin n → Eˣ := fun i ↦ χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  let sqrtQE : E := algebraMap R E (sqrtQ : R)
  let T : ℕ → E := fun k ↦ sqrtQE ^ (k * (n - k)) *
    (Finset.univ.val.map fun i : Fin n ↦ (x i : E)).esymm k
  let TtopInv : E := ∏ i : Fin n, (((x i)⁻¹ : Eˣ) : E)
  have hT : ∀ k ≤ n, T k = sqrtQE ^ (k * (n - k)) *
      (Finset.univ.val.map fun i : Fin n ↦ (x i : E)).esymm k := fun _ _ ↦ rfl
  have hsq : sqrtQE ^ 2 = (qE : E) := by
    rw [← map_pow, hsqrt, ← hq_match, hqE]
  have hHw_eq : Hw = (eichlerShimuraPoly n (sqrtQE ^ 2) T).map (RingHom.id E) := by
    rw [Polynomial.map_id]
    dsimp only [Hw]
    rw [Matrix.GeneralLinearGroup.eval_satakeTransform_sphericalEichlerShimuraPoly F_loc R E hϖ
      sqrtQ hsqrt χ,
      evalSatake_eichlerShimuraPoly n sqrtQE (fun i ↦ (x i : E)) T hT]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [sqrtQE, x, map_pow]
  have hHwDual_eq : HwDual =
      (dualEichlerShimuraPoly n (sqrtQE ^ 2) TtopInv T).map (RingHom.id E) := by
    rw [Polynomial.map_id]
    dsimp only [HwDual]
    rw [Matrix.GeneralLinearGroup.eval_satakeTransform_sphericalDualEichlerShimuraPoly F_loc R E hϖ
      sqrtQ hsqrt χ,
      evalSatake_dualEichlerShimuraPoly_of_units n sqrtQE x TtopInv T rfl hT]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [sqrtQE, x, map_pow]
  have hrec := charpoly_equiv_dual_charTwist_eq_dualEichlerShimuraPoly (A := E)
    (ρ (u j)) (ρ (u_c j)) ψ hrac_j
  have hchar' : (ρ (u j) Φ).charpoly =
      ((eichlerShimuraPoly n (sqrtQE ^ 2) T).map (RingHom.id E)) ^ m := by
    rw [← hHw_eq]; exact hchar
  have hψ' : (ψ Φ : E) = (RingHom.id E (sqrtQE ^ 2)) ^ (n - 1) := by
    rw [RingHom.id_apply, hsq, hψ]
  have hdual_char : (ρ (u_c j) Φ).charpoly = HwDual ^ m := by
    rw [hHwDual_eq]
    exact hrec.2.2 Φ (RingHom.id E) n m sqrtQE x T TtopInv rfl hT hchar' hψ'
  have hdual_tr : (ρ (u_c j)).character Φ = (qE : E) ^ (n - 1) * (ρ (u j)).character Φ⁻¹ := by
    rw [hrec.2.1 Φ, hψ]
  refine ⟨hdual_char, hdual_tr, fun μ hμ ↦ ?_⟩
  let F_u : V (u j) ≃ₗ[E] V (u j) :=
    { toLinearMap := ρ (u j) Φ
      invFun := ρ (u j) Φ⁻¹
      left_inv v := by
        change (ρ (u j) Φ⁻¹ * ρ (u j) Φ) v = v
        rw [← map_mul, inv_mul_cancel, map_one]; simp
      right_inv v := by
        change (ρ (u j) Φ * ρ (u j) Φ⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]; simp }
  have hsmul_char : (ρ (u_c j) Φ).charpoly =
      (((qE : E) ^ (n - 1)) • F_u.symm.toLinearMap.dualMap).charpoly := by
    rw [hrec.1 Φ, hψ]
    rfl
  have hroot_dual :
      ((dualEichlerShimuraPoly n (sqrtQE ^ 2) TtopInv T).map (RingHom.id E) ^ m).IsRoot μ := by
    rw [← hHwDual_eq, ← hdual_char]
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mp hμ
  have heig_smul : Module.End.HasEigenvalue
      (((qE : E) ^ (n - 1)) • F_u.symm.toLinearMap.dualMap) μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr (by
      rw [← hsmul_char, hdual_char, hHwDual_eq]; exact hroot_dual)
  exact (charpoly_smul_dualMap_symm_eq_dualEichlerShimuraPoly (RingHom.id E) n m sqrtQE x T
    TtopInv rfl hT F_u (qE : E) (by rw [RingHom.id_apply, hsq]) hchar').2 μ heig_smul

end GeometricFrobeniusAndCMReciprocity

section ClozelHarrisTaylorRamanujan

/-- **Clozel–Harris–Taylor Ramanujan–Petersson theorem**:
if `F₀ : Module.End E V` satisfies `F₀.charpoly = H_w ^ m` (`1 ≤ m`, `0 < n`) for the spherical
Eichler–Shimura polynomial `H_w` with Satake character `χ` and `c : E` is a central weight shift
satisfying `‖ι c‖ = q_w ^ (w_ξ / 2)` under every embedding `ι : E →+* ℂ`, then `F = c • F₀` is
`ι`-punctually pure of weight `n - 1 + w_ξ` under every `ι : E →+* ℂ` if and only if every Satake
parameter satisfies `‖ι (χ(e_i))‖ = 1` for all `ι` and `i`. Moreover, purity implies the Weil
power-sum trace bound `‖ι (tr(F ^ r))‖ ≤ m * n * q_w ^ (r * (n - 1 + w_ξ) / 2)`. -/
theorem cht_ramanujanPetersson_of_eichlerShimura (F_loc : Type*) [Field F_loc] [ValuativeRel F_loc]
    [TopologicalSpace F_loc] [IsNonarchimedeanLocalField F_loc] (R E : Type*) [CommRing R]
    [Field E] [Algebra R E] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {ϖ : F_locˣ}
    (hϖ : TauCeti.IsUniformizer F_loc ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F_loc] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F_loc))
      (integralSubgroup (Fin n) (𝒪[F_loc] : Subring F_loc))
      (integralSubgroup (Fin n) (𝒪[F_loc] : Subring F_loc))]
    (χ : Multiplicative (Fin n → ℤ) →* Eˣ) (wξ : ℤ) (c : E)
    (hc : ∀ ι : E →+* ℂ, ‖ι c‖ = (Nat.card 𝓀[F_loc] : ℝ) ^ ((wξ : ℝ) / 2))
    {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (F₀ : Module.End E V)
    (hchar : F₀.charpoly =
      ((Matrix.GeneralLinearGroup.sphericalEichlerShimuraPoly F_loc R (n := n) ϖ).map
        ((MonoidAlgebra.lift R E (Multiplicative (Fin n → ℤ))
          ((Units.coeHom E).comp χ)).toRingHom.comp
          (Matrix.GeneralLinearGroup.glSphericalSatakeTransform F_loc R n sqrtQ).toRingHom)) ^ m) :
    let q : ℕ := Nat.card 𝓀[F_loc]
    let μ : Fin n → Multiplicative (Fin n → ℤ) :=
      fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
    let F : Module.End E V := c • F₀
    ((∀ ι : E →+* ℂ, Module.End.IsIotaPunctuallyPure ι q 1 ((n : ℤ) - 1 + wξ) F) ↔
      ∀ (ι : E →+* ℂ) (i : Fin n), ‖ι (χ (μ i) : E)‖ = 1) ∧
    ((∀ ι : E →+* ℂ, Module.End.IsIotaPunctuallyPure ι q 1 ((n : ℤ) - 1 + wξ) F) →
      ∀ (ι : E →+* ℂ) (r : ℕ), 1 ≤ r →
        ‖ι (LinearMap.trace E V (F ^ r))‖ ≤
          (m * n : ℝ) * (q : ℝ) ^ ((r : ℝ) * (((n : ℤ) - 1 + wξ : ℤ) : ℝ) / 2)) := by
  intro q μ F
  have hq_pos : 0 < q := Nat.card_pos
  have hq_real_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  let sE : E := algebraMap R E ((sqrtQ : R) ^ (n - 1))
  let α : Fin n → E := fun i ↦ (χ (μ i) : E)
  let H : E[X] :=
    (Matrix.GeneralLinearGroup.sphericalEichlerShimuraPoly F_loc R (n := n) ϖ).map
      ((MonoidAlgebra.lift R E (Multiplicative (Fin n → ℤ))
        ((Units.coeHom E).comp χ)).toRingHom.comp
        (Matrix.GeneralLinearGroup.glSphericalSatakeTransform F_loc R n sqrtQ).toRingHom)
  have hH_prod : H = ∏ i : Fin n, (Polynomial.X - Polynomial.C (sE * α i)) :=
    Matrix.GeneralLinearGroup.eval_satakeTransform_sphericalEichlerShimuraPoly F_loc R E hϖ sqrtQ
      hsqrt χ
  have hsE_norm : ∀ ι : E →+* ℂ, ‖ι sE‖ = (q : ℝ) ^ (((n : ℝ) - 1) / 2) := fun ι ↦ by
    have hsq : (algebraMap R E (sqrtQ : R)) ^ 2 = (q : E) := by
      rw [← map_pow, hsqrt, map_natCast]
    dsimp only [sE]
    rw [map_pow]
    exact Module.End.norm_pow_sub_one_of_sq_eq ι hn hsq
  have hc_ne_of : ∀ ι : E →+* ℂ, c ≠ 0 := fun ι h0 ↦ by
    have hnorm := hc ι
    rw [h0, map_zero, norm_zero] at hnorm
    exact (Real.rpow_pos_of_pos hq_real_pos _).ne' hnorm.symm
  have heig₀ : ∀ β : E, Module.End.HasEigenvalue F₀ β ↔ ∃ i : Fin n, β = sE * α i := fun β ↦ by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar]
    change (H ^ m).eval β = 0 ↔ _
    rw [hH_prod, Polynomial.eval_pow, pow_eq_zero_iff (by omega : m ≠ 0),
      Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have heig_smul : ∀ {γ : E}, c ≠ 0 →
      (Module.End.HasEigenvalue F γ ↔ Module.End.HasEigenvalue F₀ (c⁻¹ * γ)) := by
    intro γ hc0
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff,
      Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    constructor
    · rintro ⟨v, hv, hne⟩
      refine ⟨v, Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
      have hFv := Module.End.mem_eigenspace_iff.mp hv
      change (c • F₀) v = γ • v at hFv
      rw [LinearMap.smul_apply] at hFv
      calc F₀ v = c⁻¹ • (c • F₀ v) := by rw [inv_smul_smul₀ hc0]
        _ = c⁻¹ • (γ • v) := by rw [hFv]
        _ = (c⁻¹ * γ) • v := smul_smul _ _ _
    · rintro ⟨v, hv, hne⟩
      refine ⟨v, Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
      have hFv := Module.End.mem_eigenspace_iff.mp hv
      change (c • F₀) v = γ • v
      rw [LinearMap.smul_apply, hFv, smul_smul, mul_inv_cancel_left₀ hc0]
  have heigF : ∀ ι : E →+* ℂ, ∀ γ : E,
      Module.End.HasEigenvalue F γ ↔ ∃ i : Fin n, γ = (c * sE) * α i := fun ι γ ↦ by
    have hc0 : c ≠ 0 := hc_ne_of ι
    rw [heig_smul hc0, heig₀]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      calc γ = c * (c⁻¹ * γ) := (mul_inv_cancel_left₀ hc0 γ).symm
        _ = c * (sE * α i) := by rw [hi]
        _ = (c * sE) * α i := (mul_assoc _ _ _).symm
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [mul_assoc, inv_mul_cancel_left₀ hc0]⟩
  have hnorm_cs : ∀ ι : E →+* ℂ,
      ‖ι (c * sE)‖ = (q : ℝ) ^ (((n : ℝ) - 1 + (wξ : ℝ)) / 2) := fun ι ↦ by
    rw [map_mul, norm_mul, hc ι, hsE_norm ι, ← Real.rpow_add hq_real_pos]
    congr 1
    ring
  refine ⟨forall_congr' fun ι ↦ ?_, ?_⟩
  · exact Module.End.isIotaPunctuallyPure_iff_satakeTempered_weight ι hq_pos n wξ
      (hnorm_cs ι) (heigF ι)
  · intro hpure ι r _
    have hc0 : c ≠ 0 := hc_ne_of ι
    have hF0_split : F₀.charpoly.Splits := by
      rw [show F₀.charpoly = H ^ m from hchar, hH_prod]
      exact (Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _).pow m
    have hH_monic : H.Monic := by
      rw [hH_prod]
      exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hH_deg : H.natDegree = n := by
      rw [hH_prod, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hroots_card : F₀.charpoly.roots.card = m * n := by
      rw [← hF0_split.natDegree_eq_card_roots, show F₀.charpoly = H ^ m from hchar,
        hH_monic.natDegree_pow, hH_deg]
    let p : E[X] := (Polynomial.C c * Polynomial.X) ^ r
    have hFr : F ^ r = Polynomial.aeval F₀ p := by
      change (c • F₀) ^ r = Polynomial.aeval F₀ ((Polynomial.C c * Polynomial.X) ^ r)
      rw [map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_one_mul]
    rw [hFr, trace_aeval hF0_split p, map_multiset_sum]
    refine (norm_multiset_sum_le _).trans ?_
    have hmap_norm : (F₀.charpoly.roots.map fun x ↦ p.eval x).map ((‖·‖) ∘ ι) =
        F₀.charpoly.roots.map fun _ ↦
          (q : ℝ) ^ ((r : ℝ) * (((n : ℤ) - 1 + wξ : ℤ) : ℝ) / 2) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun β hβ ↦ ?_
      have hF0_eig : Module.End.HasEigenvalue F₀ β :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly F₀ β).mpr
          ((Polynomial.mem_roots F₀.charpoly_monic.ne_zero).mp hβ)
      have hF_eig : Module.End.HasEigenvalue F (c * β) := by
        rw [heig_smul hc0, inv_mul_cancel_left₀ hc0]
        exact hF0_eig
      have hnorm_eig := hpure ι (c * β) hF_eig
      change ‖ι (((Polynomial.C c * Polynomial.X) ^ r).eval β)‖ = _
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        map_pow, norm_pow, hnorm_eig, ← Real.rpow_natCast, ← Real.rpow_mul hq_real_pos.le]
      congr 1
      simp only [Nat.cast_one, one_mul]
      ring
    rw [Multiset.map_map, hmap_norm, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      hroots_card, Nat.cast_mul]

end ClozelHarrisTaylorRamanujan

section Witnesses

open Matrix.GeneralLinearGroup ValuativeRel IsNonarchimedeanLocalField

private noncomputable def tupleUnitChar {n : ℕ} {A : Type*} [CommRing A] (u : Fin n → Aˣ) :
    Multiplicative (Fin n → ℤ) →* Aˣ where
  toFun lam := ∏ i : Fin n, u i ^ Multiplicative.toAdd lam i
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply]
    simp_rw [_root_.zpow_add, Finset.prod_mul_distrib]

private lemma tupleUnitChar_single {n : ℕ} {A : Type*} [CommRing A] (u : Fin n → Aˣ)
    (i : Fin n) :
    (tupleUnitChar u (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) : A) = u i := by
  simp only [tupleUnitChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

private def diagEndo {n : ℕ} {A : Type*} [CommRing A] (d : Fin n → A) :
    Module.End A (Fin n → A) where
  toFun v i := d i * v i
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]

private lemma diagEndo_charpoly {n : ℕ} {A : Type*} [CommRing A] (d : Fin n → A) :
    (diagEndo d).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) := by
  let b := Pi.basisFun A (Fin n)
  rw [← LinearMap.charpoly_toMatrix _ b]
  have hmat : LinearMap.toMatrix b b (diagEndo d) = Matrix.diagonal d := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Matrix.diagonal_apply, diagEndo,
      LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hij : i = j <;> simp [hij]
  rw [hmat, Matrix.charpoly_diagonal]

/-- **Concrete `GL_2(ℚ_[5])` and `GL_3(ℚ_[5])` Eichler–Shimura operator witnesses**:
exhibits a real `GL_2(ℚ_[5])` operator `F₂` satisfying
`F₂^2 - ev(T_5^{(1)}) F₂ + 5 ev(T_5^{(2)}) I = 0` (`F₂^2 - 5√5 F₂ + 30 I = 0`), together with
a complex `GL_3(ℚ_[5])` operator `F₀` with distinct Satake parameters `(1, i, -i)` satisfying
`F₀^3 - ev(T_5^{(1)}) F₀^2 + 5 ev(T_5^{(2)}) F₀ - 125 ev(T_5^{(3)}) I = 0`
(`F₀^3 - 5 F₀^2 + 25 F₀ - 125 I = 0`), all 4 conditions of
`unitaryEichlerShimura_kottwitz_localLanglands_tfae`, exact `weilDeligneInvLFactor` complex
`L`-factor weight shift at `s = 2`, universal Clozel–Harris–Taylor purity of weight `4` for
`F = 5 • F₀`, and the Weil trace bound `‖ι(tr(F^r))‖ ≤ 3 * 5^(2 r)`. -/
theorem exists_classical_eichlerShimura_gl2_gl3_operator_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ϖ5 : ℚ_[5]ˣ :=
      Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
    let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 2) ℚ_[5]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
      isHeckeTriple_integralSubgroup (F := ℚ_[5]) 2
    let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 3) ℚ_[5]))
        (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
        (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
      isHeckeTriple_integralSubgroup (F := ℚ_[5]) 3
    (∃ (sqrt5R : ℝˣ) (χ2 : Multiplicative (Fin 2 → ℤ) →* ℝˣ)
        (F2 : Module.End ℝ (Fin 2 → ℝ)),
      (sqrt5R : ℝ) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : ℝ) ∧
      let ev2 := (MonoidAlgebra.lift ℝ ℝ (Multiplicative (Fin 2 → ℤ))
        ((Units.coeHom ℝ).comp χ2)).toRingHom.comp
        (glSphericalSatakeTransform ℚ_[5] ℝ 2 sqrt5R).toRingHom
      ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 1) = 5 * Real.sqrt 5 ∧
      (Nat.card 𝓀[ℚ_[5]] : ℝ) * ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 2) = 30 ∧
      F2 ^ 2 - ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 1) • F2 +
        ((Nat.card 𝓀[ℚ_[5]] : ℝ) *
          ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 2)) •
          (LinearMap.id : Module.End ℝ (Fin 2 → ℝ)) = 0 ∧
      F2 ^ 2 - (5 * Real.sqrt 5) • F2 + (30 : ℝ) • (LinearMap.id : Module.End ℝ (Fin 2 → ℝ)) =
        0) ∧
    (∃ (sqrt5C : ℂˣ) (χ3 : Multiplicative (Fin 3 → ℤ) →* ℂˣ)
        (F0 : Module.End ℂ (Fin 3 → ℂ)),
      (sqrt5C : ℂ) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : ℂ) ∧
      let μ3 : Fin 3 → Multiplicative (Fin 3 → ℤ) :=
        fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
      let ev3 := (MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin 3 → ℤ))
        ((Units.coeHom ℂ).comp χ3)).toRingHom.comp
        (glSphericalSatakeTransform ℚ_[5] ℂ 3 sqrt5C).toRingHom
      let χ3' := sphericalSatakeScaledChar ℂ ℂ 3 sqrt5C χ3
      let ρ0 := HeckeCosetModule.unramifiedSatakeRep χ3' μ3 (MonoidHom.id (Multiplicative ℤ))
      let _ : Module.Finite ℂ (Representation.unramifiedMonodromySubmodule
          (⊥ : Subgroup (Multiplicative ℤ)) ρ0 0) :=
        HeckeCosetModule.moduleFinite_unramifiedSatakeRep bot_le χ3' μ3
      let _ : Module.Projective ℂ (Representation.unramifiedMonodromySubmodule
          (⊥ : Subgroup (Multiplicative ℤ)) ρ0 0) :=
        HeckeCosetModule.moduleProjective_unramifiedSatakeRep bot_le χ3' μ3
      ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 1) = 5 ∧
      (Nat.card 𝓀[ℚ_[5]] : ℂ) * ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 2) = 25 ∧
      (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ 3 * ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 3) = 125 ∧
      F0 ^ 3 - (5 : ℂ) • F0 ^ 2 + (25 : ℂ) • F0 -
        (125 : ℂ) • (LinearMap.id : Module.End ℂ (Fin 3 → ℂ)) = 0 ∧
      F0.IsSemisimple ∧
      (∃ e : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 1 → Fin 3 → ℂ),
        ∀ (v : Fin 3 → ℂ) (j : Fin 1), e (F0 v) j = ρ0 (Multiplicative.ofAdd 1) (e v j)) ∧
      (Representation.weilDeligneInvLFactor (⊥ : Subgroup (Multiplicative ℤ))
          (Representation.isMonodromy_zero 1 ρ0) (Multiplicative.ofAdd 1)).eval
          ((Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-(2 : ℂ))) =
        (HeckeCosetModule.satakeInvLPoly χ3 μ3).eval
          ((Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-(2 + (1 - (3 : ℂ)) / 2))) ∧
      (∀ ι : ℂ →+* ℂ, Module.End.IsIotaPunctuallyPure ι 5 1 4 ((5 : ℂ) • F0)) ∧
      (∀ (ι : ℂ →+* ℂ) (r : ℕ), 1 ≤ r →
        ‖ι (LinearMap.trace ℂ (Fin 3 → ℂ) (((5 : ℂ) • F0) ^ r))‖ ≤
          (3 : ℝ) * (5 : ℝ) ^ ((r : ℝ) * 4 / 2))) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ϖ5 : ℚ_[5]ˣ :=
    Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
  let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 2) ℚ_[5]))
      (integralSubgroup (Fin 2) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
      (integralSubgroup (Fin 2) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
    isHeckeTriple_integralSubgroup (F := ℚ_[5]) 2
  let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 3) ℚ_[5]))
      (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
      (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
    isHeckeTriple_integralSubgroup (F := ℚ_[5]) 3
  have hϖ5 : TauCeti.IsUniformizer ℚ_[5] ϖ5 :=
    @TauCeti.Padic.isUniformizer_natCast_self 5 ⟨by decide⟩
  have hqR : (Nat.card 𝓀[ℚ_[5]] : ℝ) = 5 := by rw [Padic.natCard_residueField]; norm_num
  have hqC : (Nat.card 𝓀[ℚ_[5]] : ℂ) = 5 := by rw [Padic.natCard_residueField]; norm_num
  have hr5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hr5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · let sqrt5R : ℝˣ := Units.mk0 (Real.sqrt 5) hr5_pos.ne'
    have hsqrt5R : (sqrt5R : ℝ) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : ℝ) := by rw [hqR]; exact hr5_sq
    let u2 : Fin 2 → ℝˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
    let χ2 := tupleUnitChar u2
    let F2 := diagEndo ![2 * Real.sqrt 5, 3 * Real.sqrt 5]
    let ev2 := (MonoidAlgebra.lift ℝ ℝ (Multiplicative (Fin 2 → ℤ))
      ((Units.coeHom ℝ).comp χ2)).toRingHom.comp
      (glSphericalSatakeTransform ℚ_[5] ℝ 2 sqrt5R).toRingHom
    have hH2_fact :
        (sphericalEichlerShimuraPoly ℚ_[5] ℝ (n := 2) ϖ5).map ev2 =
          (Polynomial.X - Polynomial.C (2 * Real.sqrt 5)) *
            (Polynomial.X - Polynomial.C (3 * Real.sqrt 5)) := by
      dsimp only [ev2]
      rw [eval_satakeTransform_sphericalEichlerShimuraPoly ℚ_[5] ℝ ℝ hϖ5 sqrt5R hsqrt5R χ2,
        Fin.prod_univ_two, tupleUnitChar_single, tupleUnitChar_single]
      simp [u2, sqrt5R, mul_comm (Real.sqrt 5)]
    have hT0 : ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 0) = 1 := by
      rw [minusculeHeckeElem_zero, map_one]
    have hH2_poly :
        (sphericalEichlerShimuraPoly ℚ_[5] ℝ (n := 2) ϖ5).map ev2 =
          Polynomial.X ^ 2 -
            Polynomial.C (ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 1)) * Polynomial.X +
            Polynomial.C ((Nat.card 𝓀[ℚ_[5]] : ℝ) *
              ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 2)) := by
      rw [map_sphericalEichlerShimuraPoly, AlgebraicGeometry.eichlerShimuraPoly_two _ hT0,
        map_natCast]
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) (hH2_poly.symm.trans hH2_fact)
    have hT1_eq : ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 1) = 5 * Real.sqrt 5 := by
      have hL : (Polynomial.X ^ 2 -
          Polynomial.C (ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 1)) * Polynomial.X +
          Polynomial.C ((Nat.card 𝓀[ℚ_[5]] : ℝ) *
            ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 2))).coeff 1 =
          -(ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 1)) := by
        simp
      have hR : ((Polynomial.X - Polynomial.C (2 * Real.sqrt 5)) *
          (Polynomial.X - Polynomial.C (3 * Real.sqrt 5))).coeff 1 = -(5 * Real.sqrt 5) := by
        have hx : (Polynomial.X - Polynomial.C (2 * Real.sqrt 5)) *
            (Polynomial.X - Polynomial.C (3 * Real.sqrt 5)) =
            Polynomial.X ^ 2 -
              Polynomial.C (2 * Real.sqrt 5 + 3 * Real.sqrt 5) * Polynomial.X +
              Polynomial.C (2 * Real.sqrt 5 * (3 * Real.sqrt 5)) := by
          simp only [Polynomial.C_add, Polynomial.C_mul]
          ring
        rw [hx]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
        ring
      rw [hL, hR] at hc1
      exact neg_inj.mp hc1
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) (hH2_poly.symm.trans hH2_fact)
    have hT2_eq :
        (Nat.card 𝓀[ℚ_[5]] : ℝ) * ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 2) = 30 := by
      have hL : (Polynomial.X ^ 2 -
          Polynomial.C (ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 1)) * Polynomial.X +
          Polynomial.C ((Nat.card 𝓀[ℚ_[5]] : ℝ) *
            ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 2))).coeff 0 =
          (Nat.card 𝓀[ℚ_[5]] : ℝ) * ev2 (minusculeHeckeElem ℚ_[5] ℝ (n := 2) ϖ5 2) := by
        simp
      have hR : ((Polynomial.X - Polynomial.C (2 * Real.sqrt 5)) *
          (Polynomial.X - Polynomial.C (3 * Real.sqrt 5))).coeff 0 = 30 := by
        simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_mul_neg]
        calc (2 * Real.sqrt 5) * (3 * Real.sqrt 5) = 6 * (Real.sqrt 5 ^ 2) := by ring
          _ = 30 := by rw [hr5_sq]; norm_num
      rw [hL, hR] at hc0
      exact hc0
    have haeval2 : Polynomial.aeval F2 ((sphericalEichlerShimuraPoly ℚ_[5] ℝ (n := 2) ϖ5).map ev2) =
        0 := by
      rw [hH2_fact, map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      change ((F2 - (2 * Real.sqrt 5) • (1 : Module.End ℝ (Fin 2 → ℝ)))
          ((F2 - (3 * Real.sqrt 5) • (1 : Module.End ℝ (Fin 2 → ℝ))) v)) i = 0
      fin_cases i <;> simp [F2, diagEndo]
    have hop := (aeval_sphericalEichlerShimuraPoly_two_iff ℚ_[5] ℝ ℝ ϖ5 ev2 F2).mp haeval2
    refine ⟨sqrt5R, χ2, F2, hsqrt5R, hT1_eq, hT2_eq, hop, ?_⟩
    rw [hT1_eq, hT2_eq] at hop
    exact hop
  · have hsqrt5C_ne : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr5_pos.ne'
    let sqrt5C : ℂˣ := Units.mk0 (Real.sqrt 5 : ℂ) hsqrt5C_ne
    have hsqrt5C : (sqrt5C : ℂ) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : ℂ) := by
      rw [hqC]
      change ((Real.sqrt 5 : ℂ)) ^ 2 = (5 : ℂ)
      rw [← Complex.ofReal_pow, hr5_sq]
      norm_num
    let u3 : Fin 3 → ℂˣ :=
      ![1, Units.mk0 Complex.I Complex.I_ne_zero,
        Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)]
    let χ3 := tupleUnitChar u3
    let F0 := diagEndo ![5, 5 * Complex.I, -5 * Complex.I]
    let μ3 : Fin 3 → Multiplicative (Fin 3 → ℤ) :=
      fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
    let ev3 := (MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin 3 → ℤ))
      ((Units.coeHom ℂ).comp χ3)).toRingHom.comp
      (glSphericalSatakeTransform ℚ_[5] ℂ 3 sqrt5C).toRingHom
    let χ3' := sphericalSatakeScaledChar ℂ ℂ 3 sqrt5C χ3
    let ρ0 := HeckeCosetModule.unramifiedSatakeRep χ3' μ3 (MonoidHom.id (Multiplicative ℤ))
    let _ : Module.Finite ℂ (Representation.unramifiedMonodromySubmodule
        (⊥ : Subgroup (Multiplicative ℤ)) ρ0 0) :=
      HeckeCosetModule.moduleFinite_unramifiedSatakeRep bot_le χ3' μ3
    let _ : Module.Projective ℂ (Representation.unramifiedMonodromySubmodule
        (⊥ : Subgroup (Multiplicative ℤ)) ρ0 0) :=
      HeckeCosetModule.moduleProjective_unramifiedSatakeRep bot_le χ3' μ3
    have hsq5 : (sqrt5C : ℂ) ^ (3 - 1) = (5 : ℂ) := by
      rw [show 3 - 1 = 2 from rfl, hsqrt5C, hqC]
    have hH3_fact :
        (sphericalEichlerShimuraPoly ℚ_[5] ℂ (n := 3) ϖ5).map ev3 =
          (Polynomial.X - Polynomial.C (5 : ℂ)) *
            (Polynomial.X - Polynomial.C (5 * Complex.I)) *
            (Polynomial.X - Polynomial.C (-5 * Complex.I)) := by
      dsimp only [ev3]
      rw [eval_satakeTransform_sphericalEichlerShimuraPoly ℚ_[5] ℂ ℂ hϖ5 sqrt5C hsqrt5C χ3,
        Fin.prod_univ_three, tupleUnitChar_single, tupleUnitChar_single, tupleUnitChar_single]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hsq5, u3]
      simp [mul_assoc]
    have hH3_exp :
        (sphericalEichlerShimuraPoly ℚ_[5] ℂ (n := 3) ϖ5).map ev3 =
          Polynomial.X ^ 3 - Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 +
            Polynomial.C (25 : ℂ) * Polynomial.X - Polynomial.C (125 : ℂ) := by
      have hi : Polynomial.C (5 * Complex.I) * Polynomial.C (-5 * Complex.I) =
          Polynomial.C (25 : ℂ) := by
        rw [← Polynomial.C_mul]; congr 1
        calc (5 * Complex.I) * (-5 * Complex.I) = -25 * Complex.I ^ 2 := by ring
          _ = 25 := by rw [Complex.I_sq]; ring
      have hadd : Polynomial.C (5 * Complex.I) + Polynomial.C (-5 * Complex.I) = 0 := by
        rw [← Polynomial.C_add, show 5 * Complex.I + -5 * Complex.I = 0 by ring, map_zero]
      have h125 : Polynomial.C (5 : ℂ) * Polynomial.C (25 : ℂ) = Polynomial.C (125 : ℂ) := by
        rw [← Polynomial.C_mul]; norm_num
      rw [hH3_fact, mul_assoc]
      calc (Polynomial.X - Polynomial.C (5 : ℂ)) * ((Polynomial.X - Polynomial.C (5 * Complex.I)) *
            (Polynomial.X - Polynomial.C (-5 * Complex.I)))
          = (Polynomial.X - Polynomial.C (5 : ℂ)) * (Polynomial.X ^ 2 -
              (Polynomial.C (5 * Complex.I) + Polynomial.C (-5 * Complex.I)) * Polynomial.X +
              Polynomial.C (5 * Complex.I) * Polynomial.C (-5 * Complex.I)) := by ring
        _ = Polynomial.X ^ 3 - Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 +
              Polynomial.C (25 : ℂ) * Polynomial.X -
              Polynomial.C (5 : ℂ) * Polynomial.C (25 : ℂ) := by rw [hadd, hi]; ring
        _ = _ := by rw [h125]
    have hT0 : ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 0) = 1 := by
      rw [minusculeHeckeElem_zero, map_one]
    have hH3_poly :
        (sphericalEichlerShimuraPoly ℚ_[5] ℂ (n := 3) ϖ5).map ev3 =
          Polynomial.X ^ 3 -
            Polynomial.C (ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 1)) * Polynomial.X ^ 2 +
            Polynomial.C ((Nat.card 𝓀[ℚ_[5]] : ℂ) *
              ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 2)) * Polynomial.X -
            Polynomial.C ((Nat.card 𝓀[ℚ_[5]] : ℂ) ^ 3 *
              ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 3)) := by
      rw [map_sphericalEichlerShimuraPoly, AlgebraicGeometry.eichlerShimuraPoly_three _ hT0,
        map_natCast]
    have hcoeff2 : ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 1) = 5 := by
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 2) (hH3_poly.symm.trans hH3_exp)
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
      norm_num at hc; exact hc
    have hcoeff1 :
        (Nat.card 𝓀[ℚ_[5]] : ℂ) * ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 2) = 25 := by
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 1) (hH3_poly.symm.trans hH3_exp)
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
      norm_num at hc; rw [hqC]; exact hc
    have hcoeff0 :
        (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ 3 * ev3 (minusculeHeckeElem ℚ_[5] ℂ (n := 3) ϖ5 3) = 125 := by
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 0) (hH3_poly.symm.trans hH3_exp)
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
      norm_num at hc; rw [hqC, hc]; norm_num
    have hcharF0 :
        F0.charpoly = (sphericalEichlerShimuraPoly ℚ_[5] ℂ (n := 3) ϖ5).map ev3 := by
      rw [diagEndo_charpoly, Fin.prod_univ_three, hH3_fact]; rfl
    have haeval3 :
        Polynomial.aeval F0 ((sphericalEichlerShimuraPoly ℚ_[5] ℂ (n := 3) ϖ5).map ev3) = 0 := by
      rw [← hcharF0]; exact LinearMap.aeval_self_charpoly F0
    have hop3 := (aeval_sphericalEichlerShimuraPoly_three_iff ℚ_[5] ℂ ℂ ϖ5 ev3 F0).mp haeval3
    rw [hcoeff2, hcoeff1, hcoeff0] at hop3
    have hdim3 : Module.finrank ℂ (Fin 3 → ℂ) = 1 * 3 := by simp
    have htri : Function.Injective (fun k : Fin 3 ↦ match k with
        | 0 => (1 : ℂ) | 1 => Complex.I | 2 => -Complex.I) := by
      have h1I : (1 : ℂ) ≠ Complex.I := fun h ↦ by
        have h0 := congrArg Complex.im h; rw [Complex.one_im, Complex.I_im] at h0
        exact absurd h0 (by norm_num)
      have h1nI : (1 : ℂ) ≠ -Complex.I := fun h ↦ by
        have h0 := congrArg Complex.im h; rw [Complex.one_im, Complex.neg_im, Complex.I_im] at h0
        exact absurd h0 (by norm_num)
      have hInI : Complex.I ≠ -Complex.I := fun h ↦ by
        have h0 := congrArg Complex.im h; rw [Complex.neg_im, Complex.I_im] at h0
        exact absurd h0 (by norm_num)
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only at hij <;>
        first | rfl | exact absurd hij h1I | exact absurd hij.symm h1I |
          exact absurd hij h1nI | exact absurd hij.symm h1nI |
          exact absurd hij hInI | exact absurd hij.symm hInI
    have hβ3 : Function.Injective (fun i : Fin 3 ↦
        algebraMap ℂ ℂ ((sqrt5C : ℂ) ^ (3 - 1)) * (χ3 (μ3 i) : ℂ)) := by
      intro i j hij
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hsq5, μ3, χ3,
        tupleUnitChar_single] at hij
      have hij' := mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0) hij
      have hu3 : ∀ k : Fin 3, (u3 k : ℂ) =
          (match k with | 0 => (1 : ℂ) | 1 => Complex.I | 2 => -Complex.I) := fun k ↦ by
        fin_cases k <;> rfl
      rw [hu3 i, hu3 j] at hij'
      exact htri hij'
    have hc_inj : Function.Injective (![5, 5 * Complex.I, -5 * Complex.I] : Fin 3 → ℂ) := by
      intro i j hij
      have h5 : ∀ k : Fin 3,
          (![5, 5 * Complex.I, -5 * Complex.I] : Fin 3 → ℂ) k =
            (5 : ℂ) * (match k with | 0 => 1 | 1 => Complex.I | 2 => -Complex.I) := fun k ↦ by
        fin_cases k
        · exact (mul_one 5).symm
        · rfl
        · dsimp; ring
      rw [h5 i, h5 j] at hij
      exact htri (mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0) hij)
    have hsqf : Squarefree ((Polynomial.X - Polynomial.C (5 : ℂ)) *
        (Polynomial.X - Polynomial.C (5 * Complex.I)) *
        (Polynomial.X - Polynomial.C (-5 * Complex.I))) := by
      have hprod : (Polynomial.X - Polynomial.C (5 : ℂ)) *
          (Polynomial.X - Polynomial.C (5 * Complex.I)) *
          (Polynomial.X - Polynomial.C (-5 * Complex.I)) =
          ∏ i : Fin 3, (Polynomial.X - Polynomial.C (![5, 5 * Complex.I, -5 * Complex.I] i)) := by
        rw [Fin.prod_univ_three]; rfl
      rw [hprod]
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij ↦ ?_)
        (fun i _ ↦ (Polynomial.irreducible_X_sub_C _).squarefree)
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (hc_inj.ne hij)))).isRelPrime
    have hss0 : F0.IsSemisimple :=
      Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsqf (by rwa [← hH3_fact])
    have htfae := unitaryEichlerShimura_kottwitz_localLanglands_tfae ℚ_[5] ℂ ℂ hϖ5 sqrt5C hsqrt5C
      (I₀ := (⊥ : Subgroup (Multiplicative ℤ))) (d := MonoidHom.id (Multiplicative ℤ))
      bot_le (Φ := Multiplicative.ofAdd (1 : ℤ)) rfl χ3 1 hdim3 hβ3 F0
    dsimp only at htfae
    have h24_iff := htfae.out 2 4
    have h24 := h24_iff.mp ⟨hss0, by
      dsimp only [ev3] at hcharF0
      rw [pow_one]
      exact hcharF0⟩
    have hwd := (weilDeligneInvLFactor_eval_cpow_eq_satakeInvLPoly_shift ℚ_[5] (by decide : 1 ≤ 3)
      sqrt5C (by change (Real.sqrt 5 : ℂ) = (Real.sqrt (Nat.card 𝓀[ℚ_[5]] : ℝ) : ℂ)
                 rw [Padic.natCard_residueField]; norm_num)
      (I₀ := (⊥ : Subgroup (Multiplicative ℤ))) (d := MonoidHom.id (Multiplicative ℤ))
      bot_le (Φ := Multiplicative.ofAdd (1 : ℤ)) rfl χ3 1 2).1
    have hc5 : ∀ ι : ℂ →+* ℂ, ‖ι (5 : ℂ)‖ = (Nat.card 𝓀[ℚ_[5]] : ℝ) ^ (((2 : ℤ) : ℝ) / 2) := by
      intro ι
      rw [show ι (5 : ℂ) = ((5 : ℕ) : ℂ) from map_ofNat ι 5, Complex.norm_natCast, hqR]
      norm_num
    have hcht := cht_ramanujanPetersson_of_eichlerShimura ℚ_[5] ℂ ℂ (n := 3) (m := 1)
      (by decide) (by decide) hϖ5 sqrt5C hsqrt5C χ3 2 (5 : ℂ) hc5 F0 (by
      dsimp only [ev3] at hcharF0
      rw [pow_one]
      exact hcharF0)
    have htemp : ∀ (ι : ℂ →+* ℂ) (i : Fin 3), ‖ι (χ3 (μ3 i) : ℂ)‖ = 1 := by
      intro ι i
      have hI_norm : ‖ι Complex.I‖ = 1 := by
        have hsq : ‖ι Complex.I‖ ^ 2 = 1 ^ 2 := by
          rw [← norm_pow, ← map_pow, Complex.I_sq, map_neg, map_one, norm_neg, norm_one, one_pow]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      simp only [μ3, χ3, tupleUnitChar_single]
      fin_cases i
      · simp [u3]
      · simpa [u3] using hI_norm
      · simp [u3, hI_norm]
    have hpure := hcht.1.mpr htemp
    have hbound : ∀ (ι : ℂ →+* ℂ) (r : ℕ), 1 ≤ r →
        ‖ι (LinearMap.trace ℂ (Fin 3 → ℂ) (((5 : ℂ) • F0) ^ r))‖ ≤
          (3 : ℝ) * (5 : ℝ) ^ ((r : ℝ) * 4 / 2) := by
      intro ι r hr
      have hb := hcht.2 hpure ι r hr
      rw [Padic.natCard_residueField] at hb
      simpa using hb
    refine ⟨sqrt5C, χ3, F0, hsqrt5C, hcoeff2, hcoeff1, hcoeff0, hop3, h24.1, h24.2.1, hwd,
      fun ι ↦ by simpa [Padic.natCard_residueField] using hpure ι, hbound⟩

private def diag3CyclotomicRep {E G : Type*} [CommRing E] [Group G] (η : G →* Eˣ) :
    Representation E G (Fin 3 → E) where
  toFun g :=
    { toFun v i := match i with
        | 0 => (η g ^ (-1 : ℤ) : Eˣ) * v 0
        | 1 => (η g ^ (-2 : ℤ) : Eˣ) * v 1
        | 2 => v 2
      map_add' _ _ := funext fun i ↦ by fin_cases i <;> simp [mul_add]
      map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp [mul_left_comm] }
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ funext fun i ↦ by
    fin_cases i
    · change ((η (g₁ * g₂) ^ (-1 : ℤ) : Eˣ) : E) * v 0 =
        ((η g₁ ^ (-1 : ℤ) : Eˣ) : E) * (((η g₂ ^ (-1 : ℤ) : Eˣ) : E) * v 0)
      simp only [map_mul, mul_zpow, Units.val_mul]; ring
    · change ((η (g₁ * g₂) ^ (-2 : ℤ) : Eˣ) : E) * v 1 =
        ((η g₁ ^ (-2 : ℤ) : Eˣ) : E) * (((η g₂ ^ (-2 : ℤ) : Eˣ) : E) * v 1)
      simp only [map_mul, mul_zpow, Units.val_mul]; ring
    · rfl

private lemma diag3CyclotomicRep_apply_zero {E G : Type*} [CommRing E] [Group G] (η : G →* Eˣ)
    (g : G) (v : Fin 3 → E) : diag3CyclotomicRep η g v 0 = (η g ^ (-1 : ℤ) : Eˣ) * v 0 := rfl

private lemma diag3CyclotomicRep_apply_one {E G : Type*} [CommRing E] [Group G] (η : G →* Eˣ)
    (g : G) (v : Fin 3 → E) : diag3CyclotomicRep η g v 1 = (η g ^ (-2 : ℤ) : Eˣ) * v 1 := rfl

private lemma diag3CyclotomicRep_apply_two {E G : Type*} [CommRing E] [Group G] (η : G →* Eˣ)
    (g : G) (v : Fin 3 → E) : diag3CyclotomicRep η g v 2 = v 2 := rfl

private def diag3CyclotomicRep_equiv_dual_charTwist {E G : Type*} [CommRing E] [Group G]
    (η ψ : G →* Eˣ) (hψ : ∀ g, ψ g = η g ^ (-2 : ℤ)) :
    (diag3CyclotomicRep η).Equiv ((diag3CyclotomicRep η).dual.charTwist ψ) := by
  let e : (Fin 3 → E) ≃ₗ[E] Module.Dual E (Fin 3 → E) :=
    { toFun u :=
        { toFun w := u 0 * w 0 + u 1 * w 2 + u 2 * w 1
          map_add' w₁ w₂ := by simp; ring
          map_smul' c w := by simp; ring }
      invFun f i := match i with
        | 0 => f (Pi.single 0 1)
        | 1 => f (Pi.single 2 1)
        | 2 => f (Pi.single 1 1)
      left_inv u := funext fun i ↦ by fin_cases i <;> simp
      right_inv f := LinearMap.ext fun w ↦ by
        have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 + w 2 • Pi.single 2 1 :=
          funext fun i ↦ by fin_cases i <;> simp
        conv_rhs => rw [hw]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul]; ring
      map_add' u₁ u₂ := by apply LinearMap.ext; intro w; simp; ring
      map_smul' c u := by apply LinearMap.ext; intro w; simp; ring }
  refine Representation.Equiv.mk e fun g ↦ LinearMap.ext fun u ↦ LinearMap.ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.charTwist_apply,
    Representation.dual_apply, LinearMap.smul_apply, smul_eq_mul]
  change e (diag3CyclotomicRep η g u) w = (ψ g : E) * e u (diag3CyclotomicRep η g⁻¹ w)
  have hψg : (ψ g : E) = (η g ^ (-2 : ℤ) : Eˣ) := congrArg Units.val (hψ g)
  have hη_neg1 : ((η g ^ (-1 : ℤ) : Eˣ) : E) =
      ((η g ^ (-2 : ℤ) : Eˣ) : E) * ((η g⁻¹ ^ (-1 : ℤ) : Eˣ) : E) := by
    rw [← Units.val_mul]; congr 1; rw [map_inv]
    have h1 : (η g)⁻¹ ^ (-1 : ℤ) = η g ^ (1 : ℤ) := by rw [inv_zpow, zpow_neg, inv_inv]
    rw [h1, ← _root_.zpow_add, show (-2 + 1 : ℤ) = -1 by norm_num]
  have hη_one : ((η g ^ (-2 : ℤ) : Eˣ) : E) * ((η g⁻¹ ^ (-2 : ℤ) : Eˣ) : E) = 1 := by
    have hu : η g ^ (-2 : ℤ) * η g⁻¹ ^ (-2 : ℤ) = 1 := by rw [map_inv, inv_zpow, mul_inv_cancel]
    rw [← Units.val_mul, hu, Units.val_one]
  have he_apply : ∀ a b : Fin 3 → E, e a b = a 0 * b 0 + a 1 * b 2 + a 2 * b 1 := fun _ _ ↦ rfl
  have hlhs : e (diag3CyclotomicRep η g u) w =
      (((η g ^ (-2 : ℤ) : Eˣ) : E) * ((η g⁻¹ ^ (-1 : ℤ) : Eˣ) : E)) * (u 0 * w 0) +
      ((η g ^ (-2 : ℤ) : Eˣ) : E) * (u 1 * w 2) + u 2 * w 1 := by
    rw [he_apply, diag3CyclotomicRep_apply_zero, diag3CyclotomicRep_apply_one,
      diag3CyclotomicRep_apply_two, hη_neg1]; ring
  have hrhs : (ψ g : E) * e u (diag3CyclotomicRep η g⁻¹ w) =
      ((η g ^ (-2 : ℤ) : Eˣ) : E) * (u 0 * (((η g⁻¹ ^ (-1 : ℤ) : Eˣ) : E) * w 0) +
        u 1 * w 2) +
      (((η g ^ (-2 : ℤ) : Eˣ) : E) * ((η g⁻¹ ^ (-2 : ℤ) : Eˣ) : E)) * (u 2 * w 1) := by
    rw [he_apply, diag3CyclotomicRep_apply_zero, diag3CyclotomicRep_apply_one,
      diag3CyclotomicRep_apply_two, hψg]; ring
  rw [hlhs, hrhs, hη_one, one_mul]; ring

/-- **Rank-3 CM conjugate-reciprocity witness at `ℓ = 2` over `Field.absoluteGaloisGroup ℚ_[5]`**:
exhibits a characteristic-zero `ℤ_[2]`-algebra field `E` (realized by `AlgebraicClosure ℚ_[2]`)
containing a square root of `5`, a genuine geometric Frobenius lift `Φ` of `ℚ_[5]`, the unique
conjugate prime pair `(u 0, u_c 0)` above `5` in `ℚ(i)`, and the rank-`3` $2$-adic Galois
representation `ε₂⁻¹ ⊕ ε₂⁻² ⊕ 1`, verifying conjugate self-duality `ρ(v^c) ≃ ρ(v)^∨ ⊗ ε₂^{-2}`,
`localCyclotomicPowChar 2 ℚ_[5] E (1 - 3) Φ = 25`, and all conclusions of
`unitaryCM_conjugateSelfDual_eichlerShimura` with eigenvalues `{5, 25, 1}`. -/
theorem exists_conjugate_reciprocity_n3_geomFrob_witness :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ϖ5 : ℚ_[5]ˣ :=
      Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
    let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 3) ℚ_[5]))
        (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
        (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
      isHeckeTriple_integralSubgroup (F := ℚ_[5]) 3
    ∃ (hcm : NumberField.IsCMField (CyclotomicField 4 ℚ))
      (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra ℤ_[2] E)
      (Φ : Field.absoluteGaloisGroup ℚ_[5]) (qE sqrt5 : Eˣ)
      (χ : Multiplicative (Fin 3 → ℤ) →* Eˣ)
      (ρ : ∀ _v : IsDedekindDomain.HeightOneSpectrum
          (NumberField.RingOfIntegers (CyclotomicField 4 ℚ)),
        Representation E (Field.absoluteGaloisGroup ℚ_[5]) (Fin 3 → E))
      (u u_c : Fin 1 → IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers (CyclotomicField 4 ℚ))),
      TauCeti.IsArithFrobeniusLift ℚ_[5] Φ⁻¹ ∧
      (qE : E) = (Nat.card 𝓀[ℚ_[5]] : E) ∧
      (qE : E) = (5 : E) ∧
      (sqrt5 : E) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : E) ∧
      Representation.localCyclotomicPowChar 2 ℚ_[5] E (1 - (3 : ℤ)) Φ = qE ^ 2 ∧
      (∀ v, Nonempty ((ρ (@NumberField.IsCMField.conjHeightOneSpectrum
          (CyclotomicField 4 ℚ) _ _ hcm v)).Equiv
        ((ρ v).dual.charTwist
          (Representation.localCyclotomicPowChar 2 ℚ_[5] E (1 - (3 : ℤ)))))) ∧
      u 0 ∈ NumberField.primesOverNat (CyclotomicField 4 ℚ) 5 ∧
      u_c 0 = @NumberField.IsCMField.conjHeightOneSpectrum
        (CyclotomicField 4 ℚ) _ _ hcm (u 0) ∧
      u 0 ≠ u_c 0 ∧
      (let evS := (MonoidAlgebra.lift E E (Multiplicative (Fin 3 → ℤ))
        ((Units.coeHom E).comp χ)).toRingHom.comp
        (glSphericalSatakeTransform ℚ_[5] E 3 sqrt5).toRingHom
      let Hw : E[X] := (sphericalEichlerShimuraPoly ℚ_[5] E (n := 3) ϖ5).map evS
      let HwDual : E[X] := (sphericalDualEichlerShimuraPoly ℚ_[5] E (n := 3) ϖ5).map evS
      (ρ (u 0) Φ).charpoly = Hw ∧
      (ρ (u_c 0) Φ).charpoly = HwDual ∧
      Hw = ((Polynomial.X : E[X]) - Polynomial.C (5 : E)) *
          ((Polynomial.X : E[X]) - Polynomial.C (25 : E)) *
          ((Polynomial.X : E[X]) - Polynomial.C (1 : E)) ∧
      (ρ (u_c 0)).character Φ = (25 : E) * (ρ (u 0)).character Φ⁻¹ ∧
      ∀ μ : E, Module.End.HasEigenvalue (ρ (u_c 0) Φ) μ →
        ∃ β : E, Module.End.HasEigenvalue (ρ (u 0) Φ) β ∧ μ = (25 : E) * β⁻¹) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ϖ5 : ℚ_[5]ˣ :=
    Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
  let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 3) ℚ_[5]))
      (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
      (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
    isHeckeTriple_integralSubgroup (F := ℚ_[5]) 3
  have hϖ5 : TauCeti.IsUniformizer ℚ_[5] ϖ5 :=
    @TauCeti.Padic.isUniformizer_natCast_self 5 ⟨by decide⟩
  let E := AlgebraicClosure ℚ_[2]
  let instAlg : Algebra ℤ_[2] E :=
    ((algebraMap ℚ_[2] E).comp (algebraMap ℤ_[2] ℚ_[2])).toAlgebra
  have hdeg_poly : (Polynomial.X ^ 2 - Polynomial.C (5 : E)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2) (5 : E)]
    decide
  obtain ⟨s5, hs5⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (5 : E)) hdeg_poly
  have hs5_sq : s5 ^ 2 = (5 : E) := by
    have h0 : s5 ^ 2 - 5 = 0 := by simpa [Polynomial.IsRoot.def] using hs5
    exact sub_eq_zero.mp h0
  have hs5_ne : s5 ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hs5_sq
    norm_num at hs5_sq
  let sqrt5 : Eˣ := Units.mk0 s5 hs5_ne
  have hsqrt5 : (sqrt5 : E) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : E) := by
    rw [Padic.natCard_residueField]; exact hs5_sq
  let qE : Eˣ := Units.mk0 (5 : E) (by norm_num)
  have hqE5 : (qE : E) = (5 : E) := Units.val_mk0 (by norm_num)
  have hqE : (qE : E) = (Nat.card 𝓀[ℚ_[5]] : E) := by
    rw [hqE5, Padic.natCard_residueField]; norm_num
  obtain ⟨σ, hσ⟩ := TauCeti.exists_isArithFrobeniusLift ℚ_[5]
  let Φ : Field.absoluteGaloisGroup ℚ_[5] := σ⁻¹
  have hΦ : TauCeti.IsArithFrobeniusLift ℚ_[5] Φ⁻¹ := by simpa [Φ] using hσ
  have hirr5 : Irreducible (5 : 𝒪[ℚ_[5]]) := @TauCeti.Padic.irreducible_natCast_self 5 ⟨by decide⟩
  have h5_zero : ((5 : ℕ) : 𝓀[ℚ_[5]]) = 0 := by
    rw [← map_natCast (IsLocalRing.residue 𝒪[ℚ_[5]]) 5]
    simpa using (IsLocalRing.residue_eq_zero_iff (5 : 𝒪[ℚ_[5]])).mpr
      ((IsLocalRing.mem_maximalIdeal (5 : 𝒪[ℚ_[5]])).mpr hirr5.not_isUnit)
  have hrc5 : ringChar 𝓀[ℚ_[5]] = 5 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (ringChar.dvd h5_zero)).resolve_left
      CharP.ringChar_ne_one
  have hℓ : (2 : ℕ).Coprime (ringChar 𝓀[ℚ_[5]]) := by rw [hrc5]; decide
  have hcyc_pow := localCyclotomicPowChar_geomFrob_eq ℚ_[5] 2 hℓ E hΦ qE hqE (n := 3) (by decide)
  let η : Field.absoluteGaloisGroup ℚ_[5] →* Eˣ :=
    (Units.map (algebraMap ℤ_[2] E).toMonoidHom).comp (TauCeti.localCyclotomicCharacter 2 ℚ_[5])
  have hη_Φ : η Φ = qE⁻¹ := by
    have h1 : η Φ⁻¹ = qE := by
      apply Units.ext
      change algebraMap ℤ_[2] E (TauCeti.localCyclotomicCharacter 2 ℚ_[5] Φ⁻¹ : ℤ_[2]) =
        (qE : E)
      rw [TauCeti.IsArithFrobeniusLift.coe_localCyclotomicCharacter 2 hℓ hΦ, map_natCast, hqE]
    rw [← inv_inv Φ, map_inv, h1]
  let ρ₀ : Representation E (Field.absoluteGaloisGroup ℚ_[5]) (Fin 3 → E) := diag3CyclotomicRep η
  let ρ : ∀ _v : IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers (CyclotomicField 4 ℚ)),
      Representation E (Field.absoluteGaloisGroup ℚ_[5]) (Fin 3 → E) := fun _ ↦ ρ₀
  let ψ := Representation.localCyclotomicPowChar 2 ℚ_[5] E (1 - (3 : ℤ))
  have hψ : ∀ g, ψ g = η g ^ (-2 : ℤ) := fun g ↦ by
    dsimp only [ψ]
    rw [Representation.localCyclotomicPowChar_apply, show (1 - (3 : ℤ)) = -2 by norm_num]
    rfl
  have heq₀ : ρ₀.Equiv (ρ₀.dual.charTwist ψ) :=
    diag3CyclotomicRep_equiv_dual_charTwist η ψ hψ
  let u3 : Fin 3 → Eˣ := ![1, qE, qE⁻¹]
  let χ := tupleUnitChar u3
  obtain ⟨hcm, _, hcmplx, _, _, _, _, _, hcard, _⟩ :=
    NumberField.IsCMField.exists_cm_splitting_witness_cyclotomicField_four
  let _ : NumberField.IsCMField (CyclotomicField 4 ℚ) := hcm
  have hdeg4 : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 * 1 := by
    rw [NumberField.IsTotallyComplex.finrank (CyclotomicField 4 ℚ), hcmplx]
  have hcm_res := unitaryCM_conjugateSelfDual_eichlerShimura (m := 1)
    (CyclotomicField 4 ℚ) ℚ_[5] ℚ_[5] E E 2 5 1 hℓ (by decide) hdeg4 hcard
    (by decide : 1 ≤ 3) hϖ5 sqrt5 hsqrt5 rfl hΦ qE hqE ρ (fun _ ↦ ⟨heq₀⟩) χ
  obtain ⟨u, u_c, hu_mem, huc_conj, _, _, hne, _, hrec⟩ := hcm_res
  let evS := (MonoidAlgebra.lift E E (Multiplicative (Fin 3 → ℤ))
    ((Units.coeHom E).comp χ)).toRingHom.comp
    (glSphericalSatakeTransform ℚ_[5] E 3 sqrt5).toRingHom
  let Hw : E[X] := (sphericalEichlerShimuraPoly ℚ_[5] E (n := 3) ϖ5).map evS
  let HwDual : E[X] := (sphericalDualEichlerShimuraPoly ℚ_[5] E (n := 3) ϖ5).map evS
  have hsq5 : (sqrt5 : E) ^ (3 - 1) = (5 : E) := by
    rw [show 3 - 1 = 2 from rfl, hsqrt5, Padic.natCard_residueField]; norm_num
  have hHw : Hw = (Polynomial.X - Polynomial.C (5 : E)) * (Polynomial.X - Polynomial.C (25 : E)) *
      (Polynomial.X - Polynomial.C (1 : E)) := by
    dsimp only [Hw, evS]
    rw [eval_satakeTransform_sphericalEichlerShimuraPoly ℚ_[5] E E hϖ5 sqrt5 hsqrt5 χ,
      Fin.prod_univ_three, tupleUnitChar_single, tupleUnitChar_single, tupleUnitChar_single]
    rw [show (u3 0 : E) = 1 from rfl, show (u3 1 : E) = 5 from hqE5,
      show (u3 2 : E) = (5 : E)⁻¹ by simp [u3, hqE5]]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, hsq5, mul_one]
    rw [show (5 : E) * 5 = 25 by norm_num, mul_inv_cancel₀ (by norm_num : (5 : E) ≠ 0)]
  have hchar_u0 : (ρ (u 0) Φ).charpoly = Hw := by
    let b := Pi.basisFun E (Fin 3)
    rw [← LinearMap.charpoly_toMatrix _ b]
    have hmat : LinearMap.toMatrix b b (ρ (u 0) Φ) = Matrix.diagonal ![5, 25, 1] := by
      have hη1 : ((η Φ ^ (-1 : ℤ) : Eˣ) : E) = 5 := by
        rw [hη_Φ, inv_zpow, zpow_neg, inv_inv, zpow_one, hqE5]
      have hη2 : ((η Φ ^ (-2 : ℤ) : Eˣ) : E) = 25 := by
        rw [hη_Φ, inv_zpow, zpow_neg, inv_inv, zpow_two, Units.val_mul, hqE5]; norm_num
      have hrow : ∀ (i j : Fin 3),
          diag3CyclotomicRep η Φ (Pi.single j (1 : E)) i =
            ![5, 25, 1] i * (Pi.single j (1 : E) : Fin 3 → E) i := fun i j ↦ by
        fin_cases i
        · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, diag3CyclotomicRep_apply_zero, hη1]; rfl
        · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, diag3CyclotomicRep_apply_one, hη2]; rfl
        · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, diag3CyclotomicRep_apply_two]; simp
      ext i j
      simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Matrix.diagonal_apply]
      change (diag3CyclotomicRep η Φ (Pi.single j (1 : E))) i = _
      rw [hrow i j]
      by_cases hij : i = j <;> simp [hij]
    rw [hmat, Matrix.charpoly_diagonal, Fin.prod_univ_three, hHw]
    simp
  have hout := hrec 0 (by simpa only [pow_one] using hchar_u0)
  have h25 : (qE : E) ^ (3 - 1) = (25 : E) := by
    rw [show 3 - 1 = 2 from rfl, hqE5]; norm_num
  rw [h25] at hout
  refine ⟨hcm, E, inferInstance, inferInstance, instAlg, Φ, qE, sqrt5, χ, ρ, u, u_c,
    hΦ, hqE, hqE5, hsqrt5, hcyc_pow, fun _ ↦ ⟨heq₀⟩, hu_mem 0, huc_conj 0, hne 0 0,
    hchar_u0, by simpa only [pow_one] using hout.1, hHw, hout.2.1, hout.2.2⟩

end Witnesses

end AlgebraicGeometry.EichlerShimura
