module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.CoweightInvariants
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Bernstein's Center Theorem and the Spherical Hecke Corner Isomorphism

Building on `PadicGroups.wInvariantCoweightSubalgebra` and `PadicGroups.coweightDemazureOp` from
`CoweightInvariants`, this module establishes the Bernstein–Lusztig center theorem and the
Bernstein–Satake spherical corner isomorphism for the Iwahori–Matsumoto Hecke algebra of
$\mathrm{GL}_n(F)$:

1. **Finite inversion count and Bernstein–Lusztig presentation**: inversion count
   `PadicGroups.permInvCount`, the decoupled presentation
   `PadicGroups.BernsteinLusztigPresentation K q n A`, and concrete unconditional witnesses
   `PadicGroups.groupAlgebraBernsteinPresentation` (at `q = 1` for every `n : ℕ`) and
   `PadicGroups.rankOneBernsteinPresentation` / `PadicGroups.lowRankBernsteinPresentation` (for
   arbitrary `q : K` when `n ≤ 1`).
2. **Bernstein's center theorem**: the `K`-algebra isomorphism
   `PadicGroups.BernsteinLusztigPresentation.bernsteinCenterAlgEquiv` identifying `Z(A)` with
   `K[X_*(T_n)]^{S_n}` unconditionally for every parameter `q : K` (including `q = 1` and all
   prime powers `q ≥ 2`).
3. **Bernstein–Satake center-to-corner isomorphism**: the Poincaré sum `PadicGroups.poincareSum`,
   the normalized spherical idempotent
   `PadicGroups.BernsteinLusztigPresentation.sphericalIdem`, and the `K`-algebra isomorphism
   `PadicGroups.BernsteinLusztigPresentation.centerToSphericalCornerAlgEquiv` identifying `Z(A)`
   with `e_K A e_K` whenever `q ≠ 0` and `poincareSum q n ≠ 0`, together with unconditional
   specializations over `ℂ` for all natural `m ≥ 1` and positive reals `r > 0`.

## Main declarations

* `PadicGroups.permInvCount`, `PadicGroups.permInvCount_adjacent_swap`
* `PadicGroups.BernsteinLusztigPresentation`,
  `PadicGroups.groupAlgebraBernsteinPresentation`, `PadicGroups.lowRankBernsteinPresentation`,
  `PadicGroups.rankOneBernsteinPresentation`
* `PadicGroups.BernsteinLusztigPresentation.bernsteinCenterAlgEquiv`,
  `PadicGroups.groupAlgebraBernsteinCenterAlgEquiv`, `PadicGroups.rankOneBernsteinCenterAlgEquiv`
* `PadicGroups.poincareSum`, `PadicGroups.poincareSum_natCast_ne_zero`,
  `PadicGroups.poincareSum_complex_ofReal_ne_zero`
* `PadicGroups.BernsteinLusztigPresentation.heckeSphericalIdem`,
  `PadicGroups.BernsteinLusztigPresentation.sphericalIdem`,
  `PadicGroups.BernsteinLusztigPresentation.isIdempotentElem_sphericalIdem`,
  `PadicGroups.BernsteinLusztigPresentation.centerToSphericalCornerAlgEquiv`,
  `PadicGroups.BernsteinLusztigPresentation.sphericalCornerToWInvariantAlgEquiv`,
  `PadicGroups.BernsteinLusztigPresentation.sphericalCorner_mul_comm`

## References

* G. Lusztig (1989), *Affine Hecke algebras and their graded version*, J. Amer. Math. Soc. 2,
  599–635.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
* D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press,
  Sections 4.6–4.7.
* T. J. Haines, R. E. Kottwitz, and A. Prasad (2010), *Iwahori–Hecke algebras*, J. Ramanujan Math.
  Soc. 25, 113–145.
-/

@[expose] public section

namespace PadicGroups

/-! ### 1. Finite Inversion Count, Bernstein–Lusztig Presentation, and Unconditional Producers -/

/-- Number of inversions `|{(a, b) | a < b ∧ σ(b) < σ(a)}|` of a permutation `σ ∈ S_n`. -/
def permInvCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((upperPairs n).filter (fun p ↦ σ p.2 < σ p.1)).card

@[simp]
theorem permInvCount_one (n : ℕ) : permInvCount (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold permInvCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  exact not_lt_of_gt (mem_upperPairs_iff.mp hp)

/-- `permInvCount σ` coincides with the Iwahori–Matsumoto length of `finiteWeylElem σ`. -/
theorem permInvCount_eq_iwahoriLength_finiteWeylElem {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permInvCount σ = iwahoriLength (finiteWeylElem σ) := by
  unfold permInvCount
  rw [Finset.card_filter]
  change (∑ p ∈ upperPairs n, if σ p.2 < σ p.1 then 1 else 0) =
    ∑ p ∈ upperPairs n,
      if σ p.1 < σ p.2 then ((0 : ℤ) - 0).natAbs else ((0 : ℤ) - 0 + 1).natAbs
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hab : p.1 < p.2 := mem_upperPairs_iff.mp hp
  by_cases h1 : σ p.2 < σ p.1
  · have h2 : ¬ σ p.1 < σ p.2 := not_lt_of_gt h1
    simp [h1, h2]
  · have hne : σ p.1 ≠ σ p.2 := fun heq ↦ (ne_of_lt hab) (σ.injective heq)
    have h2 : σ p.1 < σ p.2 := lt_of_le_of_ne (not_lt.mp h1) hne
    simp [h1, h2]

/-- Every adjacent transposition `s_i = (i, i + 1)` has inversion count `1`. -/
theorem permInvCount_adjacent_swap {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    permInvCount (Equiv.swap i ⟨i.val + 1, hi⟩) = 1 := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  have hij : i < j := by
    change i.val < i.val + 1
    omega
  have hval_i : (s i).val = i.val + 1 := by
    change (Equiv.swap i j i).val = i.val + 1
    rw [Equiv.swap_apply_left]
  have hval_j : (s j).val = i.val := by
    change (Equiv.swap i j j).val = i.val
    rw [Equiv.swap_apply_right]
  have hval_other : ∀ k : Fin n, k ≠ i → k ≠ j → (s k).val = k.val := by
    intro k hki hkj
    change (Equiv.swap i j k).val = k.val
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hfilter : (upperPairs n).filter (fun p ↦ s p.2 < s p.1) = {(i, j)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_upperPairs_iff, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨hab, hsba⟩ ↦ ?_, ?_⟩
    · have habv : a.val < b.val := hab
      have hsbav : (s b).val < (s a).val := hsba
      by_cases hai : a = i
      · by_cases hbj : b = j
        · exact ⟨hai, hbj⟩
        · exfalso
          have hbi : b ≠ i := fun h ↦ by
            rw [hai, h] at habv
            omega
          have hbv_ne : b.val ≠ i.val + 1 := fun hv ↦ hbj (Fin.ext hv)
          rw [hai] at habv hsbav
          rw [hval_i, hval_other b hbi hbj] at hsbav
          omega
      · exfalso
        by_cases haj : a = j
        · have hajv : a.val = i.val + 1 := congrArg Fin.val haj
          have hbi : b ≠ i := fun h ↦ by
            have hbv : b.val = i.val := congrArg Fin.val h
            omega
          have hbj : b ≠ j := fun h ↦ by
            have hbv : b.val = i.val + 1 := congrArg Fin.val h
            omega
          rw [haj] at hsbav
          rw [hval_j, hval_other b hbi hbj] at hsbav
          omega
        · have hav_ne_i : a.val ≠ i.val := fun hv ↦ hai (Fin.ext hv)
          rw [hval_other a hai haj] at hsbav
          by_cases hbi : b = i
          · have hbv : b.val = i.val := congrArg Fin.val hbi
            rw [hbi, hval_i] at hsbav
            omega
          · by_cases hbj : b = j
            · have hbv : b.val = i.val + 1 := congrArg Fin.val hbj
              rw [hbj, hval_j] at hsbav
              omega
            · rw [hval_other b hbi hbj] at hsbav
              omega
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      refine ⟨hij, ?_⟩
      change (s j).val < (s i).val
      rw [hval_j, hval_i]
      omega
  unfold permInvCount
  change ((upperPairs n).filter (fun p ↦ s p.2 < s p.1)).card = 1
  rw [hfilter, Finset.card_singleton]

/-- Decoupled Bernstein–Lusztig presentation of an Iwahori–Hecke `K`-algebra `A` of `GL_n` at
parameter `q : K`. Both the group algebra `K[W̃_n]` (`q = 1`, all `n`), the low-rank algebras
(`n ≤ 1`, all `q`), and the Iwahori–Matsumoto Hecke algebra `ℋ_K(GL_n(F), I)` (`q = |𝓀_F|`)
instantiate this structure. -/
structure BernsteinLusztigPresentation (K : Type*) [Field K] (q : K) (n : ℕ)
    (A : Type*) [Ring A] [Algebra K A] where
  /-- Embedding `θ : K[X_*(T_n)] →ₐ[K] A` of the commutative Bernstein coweight subalgebra. -/
  thetaHom : MonoidAlgebra K (Multiplicative (CoweightLattice n)) →ₐ[K] A
  /-- Finite Weyl Hecke basis elements `σ ↦ T_σ` (`σ ∈ S_n`). -/
  heckeT : Equiv.Perm (Fin n) → A
  /-- Unit normalization `T_1 = 1`. -/
  heckeT_one : heckeT 1 = 1
  /-- Bernstein left `K`-basis `(λ, σ) ↦ θ_λ T_σ` of `A`. -/
  leftBasis : Module.Basis (CoweightLattice n × Equiv.Perm (Fin n)) K A
  /-- Identification `leftBasis (λ, σ) = θ(e^λ) * T_σ`. -/
  leftBasis_apply :
    ∀ (μ : CoweightLattice n) (σ : Equiv.Perm (Fin n)),
      leftBasis (μ, σ) =
        thetaHom (MonoidAlgebra.single (Multiplicative.ofAdd μ) 1) * heckeT σ
  /-- `A` is generated as a `K`-algebra by `θ(K[X_*(T_n)])` and the simple reflections `T_{s_i}`. -/
  adjoin_theta_and_swaps :
    Algebra.adjoin K
      (Set.range thetaHom ∪
        {a : A | ∃ (i : Fin n) (hi : i.val + 1 < n),
          a = heckeT (Equiv.swap i ⟨i.val + 1, hi⟩)}) = ⊤
  /-- Quadratic relation `T_{s_i}^2 = (q - 1) T_{s_i} + q` for adjacent swaps `s_i`. -/
  quadratic_swap :
    ∀ (i : Fin n) (hi : i.val + 1 < n),
      heckeT (Equiv.swap i ⟨i.val + 1, hi⟩) * heckeT (Equiv.swap i ⟨i.val + 1, hi⟩) =
        algebraMap K A (q - 1) * heckeT (Equiv.swap i ⟨i.val + 1, hi⟩) + algebraMap K A q
  /-- Length-triangularity of `T_σ θ(f) - θ(σ • f) T_σ` in the Bernstein basis. -/
  heckeT_mul_theta_sub_mem_lower :
    ∀ (σ : Equiv.Perm (Fin n)) (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))),
      heckeT σ * thetaHom f - thetaHom (coweightGroupAlgAct K n σ f) * heckeT σ ∈
        Submodule.span K
          {x : A | ∃ p : CoweightLattice n × Equiv.Perm (Fin n),
            permInvCount p.2 < permInvCount σ ∧ x = leftBasis p}
  /-- Divided-difference operator `Δ_i` associated to the `i`-th simple coroot. -/
  demazureOp :
    (i : Fin n) → (hi : i.val + 1 < n) →
      MonoidAlgebra K (Multiplicative (CoweightLattice n)) →
        MonoidAlgebra K (Multiplicative (CoweightLattice n))
  /-- Defining relation `(1 - e^{-α_i^∨}) Δ_i(f) = f - s_i(f)` for `demazureOp`. -/
  demazureOp_spec :
    ∀ (i : Fin n) (hi : i.val + 1 < n)
      (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))),
      (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-simpleCoroot i hi)) 1) *
          demazureOp i hi f =
        f - coweightGroupAlgAct K n (Equiv.swap i ⟨i.val + 1, hi⟩) f
  /-- Exact Bernstein–Lusztig commutation law for adjacent transpositions `s_i`. -/
  swap_mul_theta_sub :
    ∀ (i : Fin n) (hi : i.val + 1 < n)
      (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))),
      heckeT (Equiv.swap i ⟨i.val + 1, hi⟩) * thetaHom f -
          thetaHom (coweightGroupAlgAct K n (Equiv.swap i ⟨i.val + 1, hi⟩) f) *
            heckeT (Equiv.swap i ⟨i.val + 1, hi⟩) =
        algebraMap K A (q - 1) * thetaHom (demazureOp i hi f)
  /-- Left eigenrelation `T_σ (∑_τ T_τ) = q^{ℓ(σ)} (∑_τ T_τ)` on the finite Weyl symmetrizer. -/
  heckeT_mul_symSum :
    ∀ σ : Equiv.Perm (Fin n),
      heckeT σ * (∑ τ : Equiv.Perm (Fin n), heckeT τ) =
        algebraMap K A (q ^ permInvCount σ) * (∑ τ : Equiv.Perm (Fin n), heckeT τ)
  /-- Right eigenrelation `(∑_τ T_τ) T_σ = q^{ℓ(σ)} (∑_τ T_τ)` on the finite Weyl symmetrizer. -/
  symSum_mul_heckeT :
    ∀ σ : Equiv.Perm (Fin n),
      (∑ τ : Equiv.Perm (Fin n), heckeT τ) * heckeT σ =
        algebraMap K A (q ^ permInvCount σ) * (∑ τ : Equiv.Perm (Fin n), heckeT τ)

namespace BernsteinLusztigPresentation

/-- By torsion-freeness of `1 - e^{-α_i^∨}`, `P.demazureOp` necessarily coincides with the
explicit divided-difference operator `coweightDemazureOp`. -/
theorem demazureOp_eq_coweightDemazureOp
    {K : Type*} [Field K] {q : K} {n : ℕ} {A : Type*} [Ring A] [Algebra K A]
    (P : BernsteinLusztigPresentation K q n A) (i : Fin n) (hi : i.val + 1 < n)
    (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))) :
    P.demazureOp i hi f = coweightDemazureOp K i hi f := by
  rw [← sub_eq_zero,
    ← one_sub_single_mul_eq_zero_iff (neg_simpleCoroot_ne_zero i hi) one_ne_zero,
    mul_sub, P.demazureOp_spec i hi f, coweightDemazureOp_spec K i hi f, sub_self]

end BernsteinLusztigPresentation

/-- Multiplicative embedding of `Multiplicative (CoweightLattice n)` into `ExtendedAffineWeyl n`
via `coweightElem`. -/
def coweightToExtendedAffineMulHom (n : ℕ) :
    Multiplicative (CoweightLattice n) →* ExtendedAffineWeyl n where
  toFun m := coweightElem (Multiplicative.toAdd m)
  map_one' := coweightElem_zero n
  map_mul' m₁ m₂ := coweightElem_add (Multiplicative.toAdd m₁) (Multiplicative.toAdd m₂)

/-- Bijection between `CoweightLattice n × Equiv.Perm (Fin n)` and `ExtendedAffineWeyl n`. -/
def coweightPermEquivExtendedAffine (n : ℕ) :
    CoweightLattice n × Equiv.Perm (Fin n) ≃ ExtendedAffineWeyl n where
  toFun p := ⟨p.1, p.2⟩
  invFun w := (w.coweight, w.perm)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finiteWeylElem_mul_coweightElem {n : ℕ} (σ : Equiv.Perm (Fin n))
    (μ : CoweightLattice n) :
    finiteWeylElem σ * coweightElem μ =
      coweightElem (coweightPermAct σ μ) * finiteWeylElem σ := by
  have hf : finiteWeylElem σ = ⟨0, σ⟩ := by
    rw [← one_mul (finiteWeylElem σ), ← coweightElem_zero n, coweightElem_mul_finiteWeylElem]
  have hc : coweightElem μ = ⟨μ, 1⟩ := by
    rw [← mul_one (coweightElem μ), ← finiteWeylElem_one n, coweightElem_mul_finiteWeylElem]
  rw [coweightElem_mul_finiteWeylElem, hf, hc]
  ext k
  · simp
  · simp

private theorem single_finiteWeylElem_mul_mapDomain_coweight (K : Type*) [Field K] {n : ℕ}
    (σ : Equiv.Perm (Fin n))
    (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))) :
    MonoidAlgebra.single (finiteWeylElem σ) (1 : K) *
        MonoidAlgebra.mapDomainAlgHom K K (coweightToExtendedAffineMulHom n) f =
      MonoidAlgebra.mapDomainAlgHom K K (coweightToExtendedAffineMulHom n)
          (coweightGroupAlgAct K n σ f) *
        MonoidAlgebra.single (finiteWeylElem σ) (1 : K) := by
  let θ := MonoidAlgebra.mapDomainAlgHom K K (coweightToExtendedAffineMulHom n)
  let tσ : MonoidAlgebra K (ExtendedAffineWeyl n) :=
    MonoidAlgebra.single (finiteWeylElem σ) 1
  let lhsMap :
      MonoidAlgebra K (Multiplicative (CoweightLattice n)) →ₗ[K]
        MonoidAlgebra K (ExtendedAffineWeyl n) :=
    (LinearMap.mulLeft K tσ).comp θ.toLinearMap
  let rhsMap :
      MonoidAlgebra K (Multiplicative (CoweightLattice n)) →ₗ[K]
        MonoidAlgebra K (ExtendedAffineWeyl n) :=
    (LinearMap.mulRight K tσ).comp
      (θ.toLinearMap.comp (coweightGroupAlgAct K n σ).toLinearMap)
  have heq : lhsMap = rhsMap := by
    refine (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) K).ext fun m ↦ ?_
    obtain ⟨μ, rfl⟩ : ∃ μ : CoweightLattice n, Multiplicative.ofAdd μ = m :=
      ⟨Multiplicative.toAdd m, rfl⟩
    simp only [lhsMap, rhsMap, θ, tσ, MonoidAlgebra.basis_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
      AlgEquiv.toLinearMap_apply, coweightGroupAlgAct_single,
      MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.single_mul_single, mul_one, coweightToExtendedAffineMulHom,
      MonoidHom.coe_mk, OneHom.coe_mk]
    change MonoidAlgebra.single (finiteWeylElem σ * coweightElem μ) 1 =
      MonoidAlgebra.single (coweightElem (coweightPermAct σ μ) * finiteWeylElem σ) 1
    rw [finiteWeylElem_mul_coweightElem]
  exact LinearMap.congr_fun heq f

/-- **Unconditional Producer 1 (`q = 1`, all `n : ℕ`)**: the group algebra
`MonoidAlgebra K (ExtendedAffineWeyl n)` carries a canonical `BernsteinLusztigPresentation` at
`q = 1`. -/
noncomputable def groupAlgebraBernsteinPresentation (K : Type*) [Field K] (n : ℕ) :
    BernsteinLusztigPresentation K 1 n (MonoidAlgebra K (ExtendedAffineWeyl n)) where
  thetaHom := MonoidAlgebra.mapDomainAlgHom K K (coweightToExtendedAffineMulHom n)
  heckeT σ := MonoidAlgebra.single (finiteWeylElem σ) 1
  heckeT_one := by rw [finiteWeylElem_one, MonoidAlgebra.one_def]
  leftBasis :=
    (MonoidAlgebra.basis (ExtendedAffineWeyl n) K).reindex
      (coweightPermEquivExtendedAffine n).symm
  leftBasis_apply μ σ := by
    simp [coweightPermEquivExtendedAffine, coweightToExtendedAffineMulHom,
      MonoidAlgebra.single_mul_single]
  adjoin_theta_and_swaps := by
    let genSet : Set (MonoidAlgebra K (ExtendedAffineWeyl n)) :=
      Set.range (MonoidAlgebra.mapDomainAlgHom K K (coweightToExtendedAffineMulHom n)) ∪
        {a | ∃ (i : Fin n) (hi : i.val + 1 < n),
          a = MonoidAlgebra.single (finiteWeylElem (Equiv.swap i ⟨i.val + 1, hi⟩)) 1}
    let S : Subalgebra K (MonoidAlgebra K (ExtendedAffineWeyl n)) := Algebra.adjoin K genSet
    have hperm : ∀ σ : Equiv.Perm (Fin n),
        MonoidAlgebra.single (finiteWeylElem σ) (1 : K) ∈ S := by
      let M : Submonoid (Equiv.Perm (Fin n)) :=
        { carrier := {σ | MonoidAlgebra.single (finiteWeylElem σ) (1 : K) ∈ S}
          one_mem' := by
            change MonoidAlgebra.single (finiteWeylElem 1) (1 : K) ∈ S
            rw [finiteWeylElem_one, ← MonoidAlgebra.one_def]
            exact S.one_mem
          mul_mem' := fun {σ τ} hσ hτ ↦ by
            have hmul_s :
                MonoidAlgebra.single (finiteWeylElem (σ * τ)) (1 : K) =
                  MonoidAlgebra.single (finiteWeylElem σ) 1 *
                    MonoidAlgebra.single (finiteWeylElem τ) 1 := by
              rw [finiteWeylElem_mul, MonoidAlgebra.single_mul_single, mul_one]
            change MonoidAlgebra.single (finiteWeylElem (σ * τ)) (1 : K) ∈ S
            rw [hmul_s]
            exact S.mul_mem hσ hτ }
      have hM : M = ⊤ := by
        rw [eq_top_iff, ← perm_mclosure_adjacent_swaps n, Submonoid.closure_le]
        rintro σ ⟨i, hi, rfl⟩
        exact Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)
      intro σ
      have hmem : σ ∈ M := by
        rw [hM]
        trivial
      exact hmem
    rw [eq_top_iff]
    intro x _
    have hspan : x ∈ (⊤ : Submodule K (MonoidAlgebra K (ExtendedAffineWeyl n))) := trivial
    rw [← (MonoidAlgebra.basis (ExtendedAffineWeyl n) K).span_eq] at hspan
    refine Submodule.span_induction ?_ S.zero_mem (fun _ _ _ _ ↦ S.add_mem)
      (fun c _ _ hx ↦ S.smul_mem hx c) hspan
    rintro _ ⟨w, rfl⟩
    have hfact :
        MonoidAlgebra.basis (ExtendedAffineWeyl n) K w =
          MonoidAlgebra.single (coweightElem w.coweight) (1 : K) *
            MonoidAlgebra.single (finiteWeylElem w.perm) (1 : K) := by
      rw [MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single, mul_one,
        coweightElem_mul_finiteWeylElem]
    change MonoidAlgebra.basis (ExtendedAffineWeyl n) K w ∈ S
    rw [hfact]
    refine S.mul_mem ?_ (hperm w.perm)
    refine Algebra.subset_adjoin
      (Or.inl ⟨MonoidAlgebra.single (Multiplicative.ofAdd w.coweight) 1, ?_⟩)
    simp [coweightToExtendedAffineMulHom]
  quadratic_swap i hi := by
    have hrefl : finiteWeylElem (Equiv.swap i ⟨i.val + 1, hi⟩) = simpleFiniteRefl i hi := rfl
    rw [hrefl, MonoidAlgebra.single_mul_single, mul_one, simpleFiniteRefl_mul_self, sub_self,
      map_zero, zero_mul, zero_add, map_one, MonoidAlgebra.one_def]
  heckeT_mul_theta_sub_mem_lower σ f := by
    rw [single_finiteWeylElem_mul_mapDomain_coweight, sub_self]
    exact Submodule.zero_mem _
  demazureOp i hi := coweightDemazureOp K i hi
  demazureOp_spec i hi := coweightDemazureOp_spec K i hi
  swap_mul_theta_sub i hi f := by
    rw [single_finiteWeylElem_mul_mapDomain_coweight, sub_self, sub_self, map_zero, zero_mul]
  heckeT_mul_symSum σ := by
    rw [one_pow, map_one, one_mul, Finset.mul_sum]
    have hmul : ∀ τ : Equiv.Perm (Fin n),
        MonoidAlgebra.single (finiteWeylElem σ) (1 : K) *
            MonoidAlgebra.single (finiteWeylElem τ) (1 : K) =
          MonoidAlgebra.single (finiteWeylElem (σ * τ)) (1 : K) := by
      intro τ
      rw [MonoidAlgebra.single_mul_single, mul_one, ← finiteWeylElem_mul]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl
  symSum_mul_heckeT σ := by
    rw [one_pow, map_one, one_mul, Finset.sum_mul]
    have hmul : ∀ τ : Equiv.Perm (Fin n),
        MonoidAlgebra.single (finiteWeylElem τ) (1 : K) *
            MonoidAlgebra.single (finiteWeylElem σ) (1 : K) =
          MonoidAlgebra.single (finiteWeylElem (τ * σ)) (1 : K) := by
      intro τ
      rw [MonoidAlgebra.single_mul_single, mul_one, ← finiteWeylElem_mul]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ ↦ rfl

/-- Bijection `(CoweightLattice n × S_n) ≃ Multiplicative (CoweightLattice n)` when `n ≤ 1`. -/
def lowRankPairEquiv {n : ℕ} (hn : n ≤ 1) :
    CoweightLattice n × Equiv.Perm (Fin n) ≃ Multiplicative (CoweightLattice n) where
  toFun p := Multiplicative.ofAdd p.1
  invFun m := (Multiplicative.toAdd m, 1)
  left_inv p := by
    have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    ext1
    · rfl
    · exact Subsingleton.elim _ _
  right_inv _ := rfl

/-- **Unconditional Producer 2 (`n ≤ 1`, arbitrary `q : K`)**: when `n ≤ 1`, the coweight Laurent
algebra `MonoidAlgebra K (Multiplicative (CoweightLattice n))` carries a canonical
`BernsteinLusztigPresentation` at every parameter `q : K`. -/
noncomputable def lowRankBernsteinPresentation (K : Type*) [Field K] (q : K) {n : ℕ}
    (hn : n ≤ 1) :
    BernsteinLusztigPresentation K q n
      (MonoidAlgebra K (Multiplicative (CoweightLattice n))) where
  thetaHom := AlgHom.id K _
  heckeT _ := 1
  heckeT_one := rfl
  leftBasis :=
    (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) K).reindex (lowRankPairEquiv hn).symm
  leftBasis_apply μ σ := by
    simp [lowRankPairEquiv]
  adjoin_theta_and_swaps := by
    rw [eq_top_iff]
    intro f _
    exact Algebra.subset_adjoin (Or.inl ⟨f, rfl⟩)
  quadratic_swap i hi := by
    exfalso
    have hi_lt := i.isLt
    omega
  heckeT_mul_theta_sub_mem_lower σ f := by
    have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    rw [Subsingleton.elim σ 1, coweightGroupAlgAct_one, one_mul, mul_one, sub_self]
    exact Submodule.zero_mem _
  demazureOp i hi := coweightDemazureOp K i hi
  demazureOp_spec i hi := coweightDemazureOp_spec K i hi
  swap_mul_theta_sub i hi _ := by
    exfalso
    have hi_lt := i.isLt
    omega
  heckeT_mul_symSum σ := by
    have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    rw [Subsingleton.elim σ 1, permInvCount_one, pow_zero, map_one]
  symSum_mul_heckeT σ := by
    have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    rw [Subsingleton.elim σ 1, permInvCount_one, pow_zero, map_one, mul_one, one_mul]

/-- **Concrete Rank-1 Producer (`GL_1`, arbitrary `q : K`)**: `K[X_*(T_1)] ≃ K[t, t⁻¹]` carries
a canonical `BernsteinLusztigPresentation K q 1 _` for every `q : K`. -/
noncomputable def rankOneBernsteinPresentation (K : Type*) [Field K] (q : K) :
    BernsteinLusztigPresentation K q 1
      (MonoidAlgebra K (Multiplicative (CoweightLattice 1))) :=
  lowRankBernsteinPresentation K q le_rfl

/-! ### 2. Bernstein's Center Theorem for Arbitrary Parameter `q` -/

/-- The regular staircase coweight `i ↦ (i : ℤ)`, whose `S_n`-stabilizer is trivial. -/
def staircaseCoweight (n : ℕ) : CoweightLattice n :=
  fun i ↦ (i.val : ℤ)

theorem staircaseCoweight_ne_coweightPermAct_of_ne_one {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    staircaseCoweight n ≠ coweightPermAct σ (staircaseCoweight n) := by
  intro heq
  apply hσ
  have hinv : σ⁻¹ = 1 := by
    ext i
    have hi := congrFun heq i
    rw [coweightPermAct_apply] at hi
    dsimp [staircaseCoweight] at hi
    exact (Int.ofNat.inj hi).symm
  exact inv_eq_one.mp hinv

namespace BernsteinLusztigPresentation

section CenterTheorem

variable {K : Type*} [Field K] {q : K} {n : ℕ} {A : Type*} [Ring A] [Algebra K A]
variable (P : BernsteinLusztigPresentation K q n A)

/-- `K`-linear projection extracting the coweight polynomial `P_σ ∈ K[X_*(T_n)]` in the expansion
`x = ∑_σ θ(P_σ) T_σ`. -/
noncomputable def coeffPoly (σ : Equiv.Perm (Fin n)) :
    A →ₗ[K] MonoidAlgebra K (Multiplicative (CoweightLattice n)) :=
  P.leftBasis.constr K fun p ↦
    if p.2 = σ then MonoidAlgebra.single (Multiplicative.ofAdd p.1) 1 else 0

@[simp]
theorem coeffPoly_leftBasis (σ : Equiv.Perm (Fin n)) (μ : CoweightLattice n)
    (τ : Equiv.Perm (Fin n)) :
    P.coeffPoly σ (P.leftBasis (μ, τ)) =
      if τ = σ then MonoidAlgebra.single (Multiplicative.ofAdd μ) 1 else 0 := by
  unfold coeffPoly
  rw [Module.Basis.constr_basis]

theorem coeffPoly_thetaHom_mul_heckeT (σ τ : Equiv.Perm (Fin n))
    (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))) :
    P.coeffPoly σ (P.thetaHom f * P.heckeT τ) = if τ = σ then f else 0 := by
  let lhsMap :
      MonoidAlgebra K (Multiplicative (CoweightLattice n)) →ₗ[K]
        MonoidAlgebra K (Multiplicative (CoweightLattice n)) :=
    (P.coeffPoly σ).comp ((LinearMap.mulRight K (P.heckeT τ)).comp P.thetaHom.toLinearMap)
  let rhsMap :
      MonoidAlgebra K (Multiplicative (CoweightLattice n)) →ₗ[K]
        MonoidAlgebra K (Multiplicative (CoweightLattice n)) :=
    if τ = σ then LinearMap.id else 0
  have heq : lhsMap = rhsMap := by
    refine (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) K).ext fun m ↦ ?_
    obtain ⟨μ, rfl⟩ : ∃ μ : CoweightLattice n, Multiplicative.ofAdd μ = m :=
      ⟨Multiplicative.toAdd m, rfl⟩
    simp only [lhsMap, rhsMap, MonoidAlgebra.basis_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, ← P.leftBasis_apply,
      coeffPoly_leftBasis]
    split_ifs
    · simp
    · simp
  have hval := LinearMap.congr_fun heq f
  by_cases hτσ : τ = σ
  · simpa [lhsMap, rhsMap, hτσ] using hval
  · simpa [lhsMap, rhsMap, hτσ] using hval

@[simp]
theorem coeffPoly_thetaHom_mul_heckeT_self (σ : Equiv.Perm (Fin n))
    (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))) :
    P.coeffPoly σ (P.thetaHom f * P.heckeT σ) = f := by
  rw [P.coeffPoly_thetaHom_mul_heckeT]
  simp

theorem coeffPoly_thetaHom (σ : Equiv.Perm (Fin n))
    (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))) :
    P.coeffPoly σ (P.thetaHom f) = if 1 = σ then f else 0 := by
  have h1 : P.thetaHom f = P.thetaHom f * P.heckeT 1 := by rw [P.heckeT_one, mul_one]
  rw [h1, P.coeffPoly_thetaHom_mul_heckeT]

/-- The Bernstein embedding `thetaHom : K[X_*(T_n)] →ₐ[K] A` is injective. -/
theorem thetaHom_injective : Function.Injective P.thetaHom := by
  intro f₁ f₂ hf
  have h := congrArg (P.coeffPoly 1) hf
  rw [P.coeffPoly_thetaHom, P.coeffPoly_thetaHom] at h
  simpa using h

/-- Canonical left Bernstein decomposition `x = ∑_{σ ∈ S_n} θ(coeffPoly σ x) * T_σ`. -/
theorem sum_thetaHom_coeffPoly_mul_heckeT (x : A) :
    (∑ σ : Equiv.Perm (Fin n), P.thetaHom (P.coeffPoly σ x) * P.heckeT σ) = x := by
  let sumMap : A →ₗ[K] A :=
    ∑ σ : Equiv.Perm (Fin n),
      (LinearMap.mulRight K (P.heckeT σ)).comp (P.thetaHom.toLinearMap.comp (P.coeffPoly σ))
  have heq : sumMap = LinearMap.id := by
    refine P.leftBasis.ext fun ⟨μ, τ⟩ ↦ ?_
    simp only [sumMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, LinearMap.id_apply, coeffPoly_leftBasis]
    rw [Finset.sum_eq_single τ]
    · simp [P.leftBasis_apply]
    · intro σ _ hστ
      have hτσ : τ ≠ σ := hστ.symm
      simp [hτσ]
    · intro hnot
      exact absurd (Finset.mem_univ τ) hnot
  simpa [sumMap] using LinearMap.congr_fun heq x

/-- Filtration `K`-submodule spanned by `leftBasis (μ, ρ)` with `permInvCount ρ < m`. -/
noncomputable def lowerInvSubmodule (m : ℕ) : Submodule K A :=
  Submodule.span K
    {x : A | ∃ p : CoweightLattice n × Equiv.Perm (Fin n),
      permInvCount p.2 < m ∧ x = P.leftBasis p}

theorem lowerInvSubmodule_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    P.lowerInvSubmodule m₁ ≤ P.lowerInvSubmodule m₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, lt_of_lt_of_le hp hm, rfl⟩

/-- `lowerInvSubmodule m` is stable under left multiplication by `thetaHom g` for every
`g ∈ K[X_*(T_n)]`. -/
theorem thetaHom_mul_mem_lowerInvSubmodule (m : ℕ)
    (g : MonoidAlgebra K (Multiplicative (CoweightLattice n))) {y : A}
    (hy : y ∈ P.lowerInvSubmodule m) :
    P.thetaHom g * y ∈ P.lowerInvSubmodule m := by
  have hsingle : ∀ (μ : CoweightLattice n) (p : CoweightLattice n × Equiv.Perm (Fin n)),
      permInvCount p.2 < m →
        P.thetaHom (MonoidAlgebra.single (Multiplicative.ofAdd μ) 1) * P.leftBasis p ∈
          P.lowerInvSubmodule m := by
    intro μ ⟨ν, ρ⟩ hρ
    rw [P.leftBasis_apply, ← mul_assoc, ← map_mul P.thetaHom, MonoidAlgebra.single_mul_single,
      mul_one, ← ofAdd_add, ← P.leftBasis_apply]
    exact Submodule.subset_span ⟨(μ + ν, ρ), hρ, rfl⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨p, hp, rfl⟩
    have hg_mem : g ∈ (⊤ : Submodule K (MonoidAlgebra K (Multiplicative (CoweightLattice n)))) :=
      trivial
    rw [← (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) K).span_eq] at hg_mem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg_mem
    · rintro _ ⟨x, rfl⟩
      obtain ⟨μ, rfl⟩ : ∃ μ : CoweightLattice n, Multiplicative.ofAdd μ = x :=
        ⟨Multiplicative.toAdd x, rfl⟩
      exact hsingle μ p hp
    · rw [map_zero, zero_mul]
      exact Submodule.zero_mem _
    · intro f₁ f₂ _ _ h₁ h₂
      rw [map_add, add_mul]
      exact Submodule.add_mem _ h₁ h₂
    · intro c f₁ _ h₁
      rw [map_smul, smul_mul_assoc]
      exact Submodule.smul_mem _ c h₁
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [mul_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ha

/-- `coeffPoly σ` vanishes on `lowerInvSubmodule m` whenever `m ≤ permInvCount σ`. -/
theorem coeffPoly_eq_zero_of_mem_lowerInvSubmodule {m : ℕ} {σ : Equiv.Perm (Fin n)}
    (hm : m ≤ permInvCount σ) {y : A} (hy : y ∈ P.lowerInvSubmodule m) :
    P.coeffPoly σ y = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
  rintro _ ⟨⟨μ, ρ⟩, hρ, rfl⟩
  dsimp only at hρ
  have hne : ρ ≠ σ := fun heq ↦ by
    rw [heq] at hρ
    omega
  simp [hne]

/-- **Step (i) of Bernstein's Center Theorem**: every central element `z ∈ Z(A)` has vanishing
`T_σ`-coefficient `coeffPoly σ z = 0` for all `σ ≠ 1`. -/
theorem coeffPoly_eq_zero_of_mem_center_of_ne_one {z : A} (hz : z ∈ Subalgebra.center K A)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    P.coeffPoly σ z = 0 := by
  classical
  by_contra hne0
  let badSet : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun τ ↦ P.coeffPoly τ z ≠ 0 ∧ τ ≠ 1
  have hbad_nonempty : badSet.Nonempty :=
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hne0, hσ⟩⟩
  obtain ⟨σ₀, hσ₀_mem, hσ₀_max⟩ := Finset.exists_max_image badSet permInvCount hbad_nonempty
  obtain ⟨_, hP₀_ne, hσ₀_ne⟩ := Finset.mem_filter.mp hσ₀_mem
  have hvanish_gt : ∀ τ : Equiv.Perm (Fin n),
      permInvCount σ₀ < permInvCount τ → P.coeffPoly τ z = 0 := by
    intro τ hgt
    by_contra hτ_ne
    have hτ1 : τ ≠ 1 := fun h1 ↦ by
      rw [h1, permInvCount_one] at hgt
      omega
    have hle := hσ₀_max τ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ_ne, hτ1⟩)
    omega
  let μ : CoweightLattice n := staircaseCoweight n
  let fμ : MonoidAlgebra K (Multiplicative (CoweightLattice n)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd μ) 1
  have hcomm : P.thetaHom fμ * z = z * P.thetaHom fμ := Subalgebra.mem_center_iff.mp hz _
  have hlhs : P.coeffPoly σ₀ (P.thetaHom fμ * z) = fμ * P.coeffPoly σ₀ z := by
    conv_lhs => rw [← P.sum_thetaHom_coeffPoly_mul_heckeT z, Finset.mul_sum]
    have hterm : ∀ τ : Equiv.Perm (Fin n),
        P.thetaHom fμ * (P.thetaHom (P.coeffPoly τ z) * P.heckeT τ) =
          P.thetaHom (fμ * P.coeffPoly τ z) * P.heckeT τ := by
      intro τ
      rw [← mul_assoc, ← map_mul P.thetaHom]
    simp_rw [hterm, map_sum, P.coeffPoly_thetaHom_mul_heckeT]
    rw [Finset.sum_eq_single σ₀]
    · simp
    · intro τ _ hτ
      simp [hτ]
    · intro hnot
      exact absurd (Finset.mem_univ σ₀) hnot
  have hrhs :
      P.coeffPoly σ₀ (z * P.thetaHom fμ) =
        coweightGroupAlgAct K n σ₀ fμ * P.coeffPoly σ₀ z := by
    conv_lhs => rw [← P.sum_thetaHom_coeffPoly_mul_heckeT z, Finset.sum_mul]
    rw [map_sum]
    have hsummand : ∀ τ : Equiv.Perm (Fin n),
        P.coeffPoly σ₀ (P.thetaHom (P.coeffPoly τ z) * P.heckeT τ * P.thetaHom fμ) =
          if τ = σ₀ then P.coeffPoly σ₀ z * coweightGroupAlgAct K n σ₀ fμ else 0 := by
      intro τ
      by_cases hgt : permInvCount σ₀ < permInvCount τ
      · have hτ0 : P.coeffPoly τ z = 0 := hvanish_gt τ hgt
        have hne : τ ≠ σ₀ := fun heq ↦ by
          rw [heq] at hgt
          omega
        simp [hτ0, hne]
      · have hle : permInvCount τ ≤ permInvCount σ₀ := not_lt.mp hgt
        let err : A :=
          P.heckeT τ * P.thetaHom fμ -
            P.thetaHom (coweightGroupAlgAct K n τ fμ) * P.heckeT τ
        have herr_mem : P.thetaHom (P.coeffPoly τ z) * err ∈
            P.lowerInvSubmodule (permInvCount σ₀) :=
          P.thetaHom_mul_mem_lowerInvSubmodule (permInvCount σ₀) (P.coeffPoly τ z)
            (P.lowerInvSubmodule_mono hle (P.heckeT_mul_theta_sub_mem_lower τ fμ))
        have herr_zero : P.coeffPoly σ₀ (P.thetaHom (P.coeffPoly τ z) * err) = 0 :=
          P.coeffPoly_eq_zero_of_mem_lowerInvSubmodule le_rfl herr_mem
        have hdecomp :
            P.thetaHom (P.coeffPoly τ z) * P.heckeT τ * P.thetaHom fμ =
              P.thetaHom (P.coeffPoly τ z * coweightGroupAlgAct K n τ fμ) * P.heckeT τ +
                P.thetaHom (P.coeffPoly τ z) * err := by
          dsimp [err]
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul P.thetaHom, mul_assoc]
          abel
        rw [hdecomp, map_add, herr_zero, add_zero, P.coeffPoly_thetaHom_mul_heckeT]
        split_ifs with hτσ₀
        · subst hτσ₀
          rfl
        · rfl
    simp_rw [hsummand]
    rw [Finset.sum_eq_single σ₀]
    · simp [mul_comm]
    · intro τ _ hτ
      simp [hτ]
    · intro hnot
      exact absurd (Finset.mem_univ σ₀) hnot
  have heq_poly : (fμ - coweightGroupAlgAct K n σ₀ fμ) * P.coeffPoly σ₀ z = 0 := by
    rw [sub_mul, ← hlhs, ← hrhs, hcomm, sub_self]
  dsimp [fμ] at heq_poly
  rw [coweightGroupAlgAct_single] at heq_poly
  have hμ_ne : μ ≠ coweightPermAct σ₀ μ :=
    staircaseCoweight_ne_coweightPermAct_of_ne_one hσ₀_ne
  exact hP₀_ne ((single_sub_single_mul_eq_zero_iff hμ_ne (P.coeffPoly σ₀ z)).mp heq_poly)

/-- Every central element `z ∈ Z(A)` lies in `thetaHom(K[X_*(T_n)])` and equals
`thetaHom (coeffPoly 1 z)`. -/
theorem eq_thetaHom_coeffPoly_one_of_mem_center {z : A} (hz : z ∈ Subalgebra.center K A) :
    z = P.thetaHom (P.coeffPoly 1 z) := by
  conv_lhs => rw [← P.sum_thetaHom_coeffPoly_mul_heckeT z]
  rw [Finset.sum_eq_single 1]
  · rw [P.heckeT_one, mul_one]
  · intro σ _ hσ
    rw [P.coeffPoly_eq_zero_of_mem_center_of_ne_one hz hσ, map_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ 1) hnot

/-- **Step (ii) of Bernstein's Center Theorem**: `thetaHom f` is central in `A` if and only if
`f` is `S_n`-invariant (`f ∈ wInvariantCoweightSubalgebra K n`), for every parameter `q : K`. -/
theorem thetaHom_mem_center_iff
    (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))) :
    P.thetaHom f ∈ Subalgebra.center K A ↔ f ∈ wInvariantCoweightSubalgebra K n := by
  rw [mem_wInvariantCoweightSubalgebra_iff_adjacent]
  refine ⟨fun hz i hi ↦ ?_, fun hadj ↦ ?_⟩
  · let s_i : Equiv.Perm (Fin n) := Equiv.swap i ⟨i.val + 1, hi⟩
    have hs_ne : (1 : Equiv.Perm (Fin n)) ≠ s_i := by
      intro heq
      have hval := congrArg (fun τ : Equiv.Perm (Fin n) ↦ (τ i).val) heq
      simp only [Equiv.Perm.one_apply, s_i, Equiv.swap_apply_left] at hval
      omega
    have hcomm : P.heckeT s_i * P.thetaHom f - P.thetaHom f * P.heckeT s_i = 0 :=
      sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp hz (P.heckeT s_i))
    have hrel := P.swap_mul_theta_sub i hi f
    change P.heckeT s_i * P.thetaHom f -
        P.thetaHom (coweightGroupAlgAct K n s_i f) * P.heckeT s_i =
      algebraMap K A (q - 1) * P.thetaHom (P.demazureOp i hi f) at hrel
    have hsplit :
        P.thetaHom (coweightGroupAlgAct K n s_i f - f) * P.heckeT s_i +
          P.thetaHom ((q - 1) • P.demazureOp i hi f) = 0 := by
      rw [map_sub, sub_mul, map_smul, Algebra.smul_def]
      calc
        (P.thetaHom (coweightGroupAlgAct K n s_i f) * P.heckeT s_i -
            P.thetaHom f * P.heckeT s_i) +
            algebraMap K A (q - 1) * P.thetaHom (P.demazureOp i hi f)
          = (P.thetaHom (coweightGroupAlgAct K n s_i f) * P.heckeT s_i +
              (P.heckeT s_i * P.thetaHom f -
                P.thetaHom (coweightGroupAlgAct K n s_i f) * P.heckeT s_i)) -
              P.thetaHom f * P.heckeT s_i := by
              rw [← hrel]
              abel
        _ = P.heckeT s_i * P.thetaHom f - P.thetaHom f * P.heckeT s_i := by abel
        _ = 0 := hcomm
    have hproj := congrArg (P.coeffPoly s_i) hsplit
    rw [map_zero, map_add, P.coeffPoly_thetaHom_mul_heckeT_self, P.coeffPoly_thetaHom] at hproj
    simp only [hs_ne, ↓reduceIte, add_zero] at hproj
    exact sub_eq_zero.mp hproj
  · let C : Subalgebra K A :=
      { carrier := {a : A | a * P.thetaHom f = P.thetaHom f * a}
        mul_mem' := fun {x y} hx hy ↦ by
          change (x * y) * P.thetaHom f = P.thetaHom f * (x * y)
          rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
        one_mem' := by
          change 1 * P.thetaHom f = P.thetaHom f * 1
          simp
        add_mem' := fun {x y} hx hy ↦ by
          change (x + y) * P.thetaHom f = P.thetaHom f * (x + y)
          rw [add_mul, mul_add, hx, hy]
        zero_mem' := by
          change 0 * P.thetaHom f = P.thetaHom f * 0
          simp
        algebraMap_mem' := fun r ↦ Algebra.commutes r (P.thetaHom f) }
    have hC_top : C = ⊤ := by
      rw [eq_top_iff, ← P.adjoin_theta_and_swaps, Algebra.adjoin_le_iff]
      rintro a (⟨g, rfl⟩ | ⟨i, hi, rfl⟩)
      · change P.thetaHom g * P.thetaHom f = P.thetaHom f * P.thetaHom g
        rw [← map_mul P.thetaHom, ← map_mul P.thetaHom, mul_comm]
      · change P.heckeT (Equiv.swap i ⟨i.val + 1, hi⟩) * P.thetaHom f =
          P.thetaHom f * P.heckeT (Equiv.swap i ⟨i.val + 1, hi⟩)
        have hdem0 : P.demazureOp i hi f = 0 := by
          rw [P.demazureOp_eq_coweightDemazureOp i hi f, coweightDemazureOp_eq_zero_iff]
          exact hadj i hi
        have hrel := P.swap_mul_theta_sub i hi f
        rw [hadj i hi, hdem0, map_zero, mul_zero, sub_eq_zero] at hrel
        exact hrel
    rw [Subalgebra.mem_center_iff]
    intro a
    have ha : a ∈ C := by
      rw [hC_top]
      trivial
    exact ha

/-- **Bernstein's Center Theorem (`bernsteinCenterAlgEquiv`)**: for any
`BernsteinLusztigPresentation K q n A` and any parameter `q : K`, the center `Z(A)` is
canonically isomorphic as a `K`-algebra to `K[X_*(T_n)]^{S_n}`. -/
noncomputable def bernsteinCenterAlgEquiv :
    Subalgebra.center K A ≃ₐ[K] wInvariantCoweightSubalgebra K n :=
  (AlgEquiv.ofBijective
    { toFun := fun f : wInvariantCoweightSubalgebra K n ↦
        ⟨P.thetaHom f.1, (P.thetaHom_mem_center_iff f.1).mpr f.2⟩
      map_one' := Subtype.ext P.thetaHom.map_one
      map_mul' := fun x y ↦ Subtype.ext (P.thetaHom.map_mul x.1 y.1)
      map_zero' := Subtype.ext P.thetaHom.map_zero
      map_add' := fun x y ↦ Subtype.ext (P.thetaHom.map_add x.1 y.1)
      commutes' := fun r ↦ Subtype.ext (P.thetaHom.commutes r) }
    ⟨fun x y hxy ↦ Subtype.ext (P.thetaHom_injective (congrArg Subtype.val hxy)),
      fun z ↦ by
        have hz_eq : z.1 = P.thetaHom (P.coeffPoly 1 z.1) :=
          P.eq_thetaHom_coeffPoly_one_of_mem_center z.2
        have hinv : P.coeffPoly 1 z.1 ∈ wInvariantCoweightSubalgebra K n :=
          (P.thetaHom_mem_center_iff (P.coeffPoly 1 z.1)).mp (hz_eq ▸ z.2)
        exact ⟨⟨P.coeffPoly 1 z.1, hinv⟩, Subtype.ext hz_eq.symm⟩⟩).symm

@[simp]
theorem bernsteinCenterAlgEquiv_symm_coe (f : wInvariantCoweightSubalgebra K n) :
    ((P.bernsteinCenterAlgEquiv.symm f : Subalgebra.center K A) : A) = P.thetaHom f.1 :=
  rfl

theorem thetaHom_bernsteinCenterAlgEquiv (z : Subalgebra.center K A) :
    P.thetaHom (P.bernsteinCenterAlgEquiv z).1 = z.1 :=
  congrArg Subtype.val (P.bernsteinCenterAlgEquiv.symm_apply_apply z)

@[simp]
theorem bernsteinCenterAlgEquiv_apply_val (z : Subalgebra.center K A) :
    (P.bernsteinCenterAlgEquiv z).1 = P.coeffPoly 1 z.1 := by
  have h := congrArg (P.coeffPoly 1) (P.thetaHom_bernsteinCenterAlgEquiv z)
  rw [P.coeffPoly_thetaHom] at h
  simpa using h

end CenterTheorem

end BernsteinLusztigPresentation

/-- Concrete unconditional application of Bernstein's Center Theorem to `K[W̃_n]` (`q = 1`, all
`n : ℕ`): `Z(K[W̃_n]) ≃ₐ[K] K[X_*(T_n)]^{S_n}`. -/
noncomputable def groupAlgebraBernsteinCenterAlgEquiv (K : Type*) [Field K] (n : ℕ) :
    Subalgebra.center K (MonoidAlgebra K (ExtendedAffineWeyl n)) ≃ₐ[K]
      wInvariantCoweightSubalgebra K n :=
  (groupAlgebraBernsteinPresentation K n).bernsteinCenterAlgEquiv

/-- Concrete unconditional application of Bernstein's Center Theorem to `GL_1` at arbitrary
parameter `q : K`. -/
noncomputable def rankOneBernsteinCenterAlgEquiv (K : Type*) [Field K] (q : K) :
    Subalgebra.center K (MonoidAlgebra K (Multiplicative (CoweightLattice 1))) ≃ₐ[K]
      wInvariantCoweightSubalgebra K 1 :=
  (rankOneBernsteinPresentation K q).bernsteinCenterAlgEquiv

/-! ### 3. Spherical Symmetrizer Idempotent and the Bernstein–Satake Corner Isomorphism -/

/-- Poincaré polynomial `P_{S_n}(q) = ∑_{σ ∈ S_n} q^{permInvCount σ}` of the finite Weyl group. -/
def poincareSum {R : Type*} [Semiring R] (q : R) (n : ℕ) : R :=
  ∑ σ : Equiv.Perm (Fin n), q ^ permInvCount σ

@[simp]
theorem poincareSum_rank_one {R : Type*} [Semiring R] (q : R) :
    poincareSum q 1 = 1 := by
  unfold poincareSum
  rw [Finset.sum_eq_single 1]
  · rw [permInvCount_one, pow_zero]
  · intro σ _ hσ
    exact absurd (Subsingleton.elim σ 1) hσ
  · intro hnot
    exact absurd (Finset.mem_univ 1) hnot

/-- Over any characteristic-zero field `K` (in particular `ℚ`, `ℝ`, `ℂ`), `poincareSum (m : K) n`
is nonzero for every natural number `m ≥ 1` (including prime-power residue cardinalities). -/
theorem poincareSum_natCast_ne_zero (K : Type*) [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) (n : ℕ) :
    poincareSum (m : K) n ≠ 0 := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hpos_nat : 0 < poincareSum m n :=
    Finset.sum_pos (fun σ _ ↦ Nat.pow_pos hm_pos) ⟨1, Finset.mem_univ 1⟩
  have hcast : ((poincareSum m n : ℕ) : K) = poincareSum (m : K) n := by
    unfold poincareSum
    push_cast
    rfl
  rw [← hcast]
  exact (Nat.cast_ne_zero (R := K)).mpr (Nat.ne_of_gt hpos_nat)

/-- Over `ℂ`, `poincareSum (r : ℂ) n ≠ 0` for every positive real parameter `r > 0`. -/
theorem poincareSum_complex_ofReal_ne_zero {r : ℝ} (hr : 0 < r) (n : ℕ) :
    poincareSum (r : ℂ) n ≠ 0 := by
  have hpos : 0 < poincareSum r n :=
    Finset.sum_pos (fun σ _ ↦ pow_pos hr (permInvCount σ)) ⟨1, Finset.mem_univ 1⟩
  intro h0
  have hre := congrArg Complex.re h0
  have hre_eq : (poincareSum (r : ℂ) n).re = poincareSum r n := by
    unfold poincareSum
    rw [← Complex.coe_reAddGroupHom, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (((r : ℂ) ^ permInvCount σ).re) = r ^ permInvCount σ
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre_eq, Complex.zero_re] at hre
  exact ne_of_gt hpos hre

namespace BernsteinLusztigPresentation

section SphericalCorner

variable {K : Type*} [Field K] {q : K} {n : ℕ} {A : Type*} [Ring A] [Algebra K A]
variable (P : BernsteinLusztigPresentation K q n A)

/-- Unnormalized finite-Weyl symmetrizer `∑_{σ ∈ S_n} T_σ`. -/
noncomputable def heckeSymSum : A :=
  ∑ σ : Equiv.Perm (Fin n), P.heckeT σ

/-- Normalized spherical Hecke idempotent `e_K = P_{S_n}(q)⁻¹ • ∑_{σ ∈ S_n} T_σ`. -/
noncomputable def heckeSphericalIdem : A :=
  (poincareSum q n)⁻¹ • P.heckeSymSum

/-- Alias `P.sphericalIdem` for the normalized spherical Hecke idempotent `e_K`. -/
noncomputable abbrev sphericalIdem : A :=
  P.heckeSphericalIdem

theorem heckeT_mul_heckeSphericalIdem (σ : Equiv.Perm (Fin n)) :
    P.heckeT σ * P.heckeSphericalIdem =
      algebraMap K A (q ^ permInvCount σ) * P.heckeSphericalIdem := by
  unfold heckeSphericalIdem heckeSymSum
  rw [mul_smul_comm, P.heckeT_mul_symSum σ, Algebra.smul_def, Algebra.smul_def,
    ← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc]

theorem heckeSphericalIdem_mul_heckeT (σ : Equiv.Perm (Fin n)) :
    P.heckeSphericalIdem * P.heckeT σ =
      algebraMap K A (q ^ permInvCount σ) * P.heckeSphericalIdem := by
  unfold heckeSphericalIdem heckeSymSum
  rw [smul_mul_assoc, P.symSum_mul_heckeT σ, Algebra.smul_def, Algebra.smul_def,
    ← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc]

/-- Whenever `poincareSum q n ≠ 0`, `P.sphericalIdem` is an idempotent in `A`. -/
theorem isIdempotentElem_sphericalIdem (hP : poincareSum q n ≠ 0) :
    IsIdempotentElem P.sphericalIdem := by
  change P.heckeSphericalIdem * P.heckeSphericalIdem = P.heckeSphericalIdem
  have hsym : P.heckeSymSum * P.heckeSphericalIdem =
      algebraMap K A (poincareSum q n) * P.heckeSphericalIdem := by
    unfold heckeSymSum poincareSum
    rw [Finset.sum_mul, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ P.heckeT_mul_heckeSphericalIdem σ
  nth_rw 1 [heckeSphericalIdem]
  rw [smul_mul_assoc, hsym, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hP, one_smul]

/-- Every element `a * P.sphericalIdem` of the left spherical module `A e_K` has the form
`thetaHom f * P.sphericalIdem` for an explicit coweight polynomial `f ∈ K[X_*(T_n)]`. -/
theorem exists_thetaHom_mul_sphericalIdem (a : A) :
    ∃ f : MonoidAlgebra K (Multiplicative (CoweightLattice n)),
      a * P.sphericalIdem = P.thetaHom f * P.sphericalIdem := by
  refine ⟨∑ σ : Equiv.Perm (Fin n), (q ^ permInvCount σ) • P.coeffPoly σ a, ?_⟩
  conv_lhs => rw [← P.sum_thetaHom_coeffPoly_mul_heckeT a, Finset.sum_mul]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mul_assoc, P.heckeT_mul_heckeSphericalIdem σ, ← mul_assoc, map_smul, Algebra.smul_def,
    Algebra.commutes]

/-- Right multiplication by `P.sphericalIdem` is injective on `thetaHom(K[X_*(T_n)])` whenever
`poincareSum q n ≠ 0`. -/
theorem thetaHom_mul_sphericalIdem_injective (hP : poincareSum q n ≠ 0) :
    Function.Injective fun f ↦ P.thetaHom f * P.sphericalIdem := by
  have hcoeff1 : ∀ f : MonoidAlgebra K (Multiplicative (CoweightLattice n)),
      P.coeffPoly 1 (P.thetaHom f * P.sphericalIdem) = (poincareSum q n)⁻¹ • f := by
    intro f
    unfold sphericalIdem heckeSphericalIdem heckeSymSum
    rw [mul_smul_comm, map_smul, Finset.mul_sum, map_sum]
    simp_rw [P.coeffPoly_thetaHom_mul_heckeT]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro σ _ hσ
      simp [hσ]
    · intro hnot
      exact absurd (Finset.mem_univ 1) hnot
  intro f₁ f₂ hf
  have h := congrArg (P.coeffPoly 1) hf
  rw [hcoeff1 f₁, hcoeff1 f₂] at h
  exact (smul_right_inj (inv_ne_zero hP)).mp h

/-- Core invariance lemma: if `q ≠ 0`, `poincareSum q n ≠ 0`, and `thetaHom f * e_K` is fixed on
the left by `e_K`, then `f ∈ wInvariantCoweightSubalgebra K n`. -/
theorem mem_wInvariant_of_sphericalIdem_mul_eq (hq : q ≠ 0) (hP : poincareSum q n ≠ 0)
    {f : MonoidAlgebra K (Multiplicative (CoweightLattice n))}
    (hfix : P.sphericalIdem * (P.thetaHom f * P.sphericalIdem) =
      P.thetaHom f * P.sphericalIdem) :
    f ∈ wInvariantCoweightSubalgebra K n := by
  rw [mem_wInvariantCoweightSubalgebra_iff_adjacent]
  intro i hi
  let s_i : Equiv.Perm (Fin n) := Equiv.swap i ⟨i.val + 1, hi⟩
  have hsi_idem : P.heckeT s_i * P.sphericalIdem = algebraMap K A q * P.sphericalIdem := by
    rw [P.heckeT_mul_heckeSphericalIdem s_i, permInvCount_adjacent_swap i hi, pow_one]
  have hlhs :
      P.heckeT s_i * (P.thetaHom f * P.sphericalIdem) =
        P.thetaHom (q • f) * P.sphericalIdem := by
    calc
      P.heckeT s_i * (P.thetaHom f * P.sphericalIdem)
        = (P.heckeT s_i * P.sphericalIdem) * (P.thetaHom f * P.sphericalIdem) := by
            nth_rw 1 [← hfix]
            rw [mul_assoc]
      _ = algebraMap K A q * (P.thetaHom f * P.sphericalIdem) := by
            rw [hsi_idem, mul_assoc, hfix]
      _ = P.thetaHom (q • f) * P.sphericalIdem := by
            rw [map_smul, Algebra.smul_def, mul_assoc]
  have hrhs :
      P.heckeT s_i * (P.thetaHom f * P.sphericalIdem) =
        P.thetaHom (q • coweightGroupAlgAct K n s_i f + (q - 1) • P.demazureOp i hi f) *
          P.sphericalIdem := by
    have hts :
        P.heckeT s_i * P.thetaHom f =
          P.thetaHom (coweightGroupAlgAct K n s_i f) * P.heckeT s_i +
            algebraMap K A (q - 1) * P.thetaHom (P.demazureOp i hi f) :=
      sub_eq_iff_eq_add'.mp (P.swap_mul_theta_sub i hi f)
    have ht1 :
        P.thetaHom (coweightGroupAlgAct K n s_i f) * (P.heckeT s_i * P.sphericalIdem) =
          P.thetaHom (q • coweightGroupAlgAct K n s_i f) * P.sphericalIdem := by
      rw [hsi_idem, ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, ← map_smul]
    have ht2 :
        algebraMap K A (q - 1) * P.thetaHom (P.demazureOp i hi f) * P.sphericalIdem =
          P.thetaHom ((q - 1) • P.demazureOp i hi f) * P.sphericalIdem := by
      rw [← Algebra.smul_def, ← map_smul]
    calc
      P.heckeT s_i * (P.thetaHom f * P.sphericalIdem)
        = P.thetaHom (coweightGroupAlgAct K n s_i f) * (P.heckeT s_i * P.sphericalIdem) +
            algebraMap K A (q - 1) * P.thetaHom (P.demazureOp i hi f) * P.sphericalIdem := by
            rw [← mul_assoc, hts, add_mul, mul_assoc]
      _ = P.thetaHom (q • coweightGroupAlgAct K n s_i f + (q - 1) • P.demazureOp i hi f) *
            P.sphericalIdem := by
            rw [ht1, ht2, ← add_mul, ← map_add P.thetaHom]
  have hpoly_eq :
      q • f = q • coweightGroupAlgAct K n s_i f + (q - 1) • P.demazureOp i hi f :=
    P.thetaHom_mul_sphericalIdem_injective hP (hlhs.symm.trans hrhs)
  have hdiff :
      algebraMap K (MonoidAlgebra K (Multiplicative (CoweightLattice n))) q *
          (f - coweightGroupAlgAct K n s_i f) =
        algebraMap K (MonoidAlgebra K (Multiplicative (CoweightLattice n))) (q - 1) *
          P.demazureOp i hi f := by
    rw [← Algebra.smul_def, ← Algebra.smul_def, smul_sub, sub_eq_iff_eq_add']
    exact hpoly_eq
  let X : MonoidAlgebra K (Multiplicative (CoweightLattice n)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (-simpleCoroot i hi)) 1
  let Δf : MonoidAlgebra K (Multiplicative (CoweightLattice n)) :=
    f - coweightGroupAlgAct K n s_i f
  have hspec : (1 - X) * P.demazureOp i hi f = Δf := P.demazureOp_spec i hi f
  have hbinom :
      (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-simpleCoroot i hi)) q) * Δf = 0 := by
    have hqX :
        MonoidAlgebra.single (Multiplicative.ofAdd (-simpleCoroot i hi)) q =
          algebraMap K (MonoidAlgebra K (Multiplicative (CoweightLattice n))) q * X := by
      simp [X]
    rw [hqX]
    calc
      (1 - algebraMap K _ q * X) * Δf
        = (1 - X) * (algebraMap K _ q * Δf) - algebraMap K _ (q - 1) * Δf := by
            rw [map_sub, map_one]
            ring
      _ = (1 - X) * (algebraMap K _ (q - 1) * P.demazureOp i hi f) -
            algebraMap K _ (q - 1) * ((1 - X) * P.demazureOp i hi f) := by
            rw [hdiff, ← hspec]
      _ = 0 := by ring
  have hΔ0 : Δf = 0 :=
    (one_sub_single_mul_eq_zero_iff (neg_simpleCoroot_ne_zero i hi) hq Δf).mp hbinom
  exact (sub_eq_zero.mp hΔ0).symm

/-- Canonical `K`-algebra homomorphism `Z(A) →ₐ[K] e_K A e_K` sending `z ↦ z * e_K`. -/
noncomputable def centerToCornerAlgHom (hP : poincareSum q n ≠ 0) :
    Subalgebra.center K A →ₐ[K] (P.isIdempotentElem_sphericalIdem hP).Corner where
  toFun z :=
    ⟨z.1 * P.sphericalIdem, by
      rw [Subsemigroup.mem_corner_iff (P.isIdempotentElem_sphericalIdem hP)]
      refine ⟨?_, ?_⟩
      · rw [← Subalgebra.mem_center_iff.mp z.2 P.sphericalIdem, ← mul_assoc,
          (P.isIdempotentElem_sphericalIdem hP).eq]
      · rw [mul_assoc, (P.isIdempotentElem_sphericalIdem hP).eq]⟩
  map_one' := Subtype.ext (one_mul P.sphericalIdem)
  map_mul' z₁ z₂ := Subtype.ext <| by
    change (z₁.1 * z₂.1) * P.sphericalIdem =
      (z₁.1 * P.sphericalIdem) * (z₂.1 * P.sphericalIdem)
    calc
      (z₁.1 * z₂.1) * P.sphericalIdem
        = z₁.1 * (z₂.1 * (P.sphericalIdem * P.sphericalIdem)) := by
            rw [(P.isIdempotentElem_sphericalIdem hP).eq, mul_assoc]
      _ = z₁.1 * ((P.sphericalIdem * z₂.1) * P.sphericalIdem) := by
            rw [← mul_assoc z₂.1, Subalgebra.mem_center_iff.mp z₂.2 P.sphericalIdem]
      _ = (z₁.1 * P.sphericalIdem) * (z₂.1 * P.sphericalIdem) := by
            simp only [mul_assoc]
  map_zero' := Subtype.ext (zero_mul P.sphericalIdem)
  map_add' z₁ z₂ := Subtype.ext (add_mul z₁.1 z₂.1 P.sphericalIdem)
  commutes' r := Subtype.ext <| by
    change algebraMap K A r * P.sphericalIdem = r • P.sphericalIdem
    rw [Algebra.smul_def]

/-- **Bernstein–Satake Center-to-Spherical-Corner Isomorphism (`centerToSphericalCornerAlgEquiv`)**:
whenever `q ≠ 0` and `poincareSum q n ≠ 0`, multiplication by `P.sphericalIdem` defines a
`K`-algebra isomorphism `Z(A) ≃ₐ[K] e_K A e_K`. -/
noncomputable def centerToSphericalCornerAlgEquiv (hq : q ≠ 0) (hP : poincareSum q n ≠ 0) :
    Subalgebra.center K A ≃ₐ[K] (P.isIdempotentElem_sphericalIdem hP).Corner :=
  AlgEquiv.ofBijective (P.centerToCornerAlgHom hP)
    ⟨fun z₁ z₂ hz ↦ by
      have hval : z₁.1 * P.sphericalIdem = z₂.1 * P.sphericalIdem := congrArg Subtype.val hz
      rw [P.eq_thetaHom_coeffPoly_one_of_mem_center z₁.2,
        P.eq_thetaHom_coeffPoly_one_of_mem_center z₂.2] at hval
      have hpoly := P.thetaHom_mul_sphericalIdem_injective hP hval
      exact Subtype.ext <| by
        rw [P.eq_thetaHom_coeffPoly_one_of_mem_center z₁.2,
          P.eq_thetaHom_coeffPoly_one_of_mem_center z₂.2, hpoly],
      fun b ↦ by
        have hb_right : b.1 * P.sphericalIdem = b.1 :=
          (P.isIdempotentElem_sphericalIdem hP).corner_val_mul b
        have hb_left : P.sphericalIdem * b.1 = b.1 :=
          (P.isIdempotentElem_sphericalIdem hP).mul_corner_val b
        obtain ⟨f, hf⟩ := P.exists_thetaHom_mul_sphericalIdem b.1
        have hbf : P.thetaHom f * P.sphericalIdem = b.1 := hf.symm.trans hb_right
        have hfix : P.sphericalIdem * (P.thetaHom f * P.sphericalIdem) =
            P.thetaHom f * P.sphericalIdem := by rw [hbf, hb_left]
        have hf_inv : f ∈ wInvariantCoweightSubalgebra K n :=
          P.mem_wInvariant_of_sphericalIdem_mul_eq hq hP hfix
        have hz_mem : P.thetaHom f ∈ Subalgebra.center K A :=
          (P.thetaHom_mem_center_iff f).mpr hf_inv
        exact ⟨⟨P.thetaHom f, hz_mem⟩, Subtype.ext hbf⟩⟩

@[simp]
theorem centerToSphericalCornerAlgEquiv_val (hq : q ≠ 0) (hP : poincareSum q n ≠ 0)
    (z : Subalgebra.center K A) :
    (P.centerToSphericalCornerAlgEquiv hq hP z).1 = z.1 * P.sphericalIdem :=
  rfl

/-- Composite algebraic Satake isomorphism `e_K A e_K ≃ₐ[K] K[X_*(T_n)]^{S_n}`. -/
noncomputable def sphericalCornerToWInvariantAlgEquiv (hq : q ≠ 0)
    (hP : poincareSum q n ≠ 0) :
    (P.isIdempotentElem_sphericalIdem hP).Corner ≃ₐ[K] wInvariantCoweightSubalgebra K n :=
  (P.centerToSphericalCornerAlgEquiv hq hP).symm.trans P.bernsteinCenterAlgEquiv

/-- Commutativity of the spherical Hecke algebra `e_K A e_K`. -/
theorem sphericalCorner_mul_comm (hq : q ≠ 0) (hP : poincareSum q n ≠ 0)
    (x y : (P.isIdempotentElem_sphericalIdem hP).Corner) :
    x * y = y * x := by
  let φ := P.sphericalCornerToWInvariantAlgEquiv hq hP
  exact φ.injective (by rw [map_mul, map_mul, mul_comm])

end SphericalCorner

/-- Unconditional complex specialization of `centerToSphericalCornerAlgEquiv` at any natural
parameter `m ≥ 1` (in particular any finite residue-field cardinality `q = |𝓀_F| ≥ 2`). -/
noncomputable def centerToSphericalCornerAlgEquivOfNat {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    {A : Type*} [Ring A] [Algebra ℂ A] (P : BernsteinLusztigPresentation ℂ (m : ℂ) n A) :
    Subalgebra.center ℂ A ≃ₐ[ℂ]
      (P.isIdempotentElem_sphericalIdem (poincareSum_natCast_ne_zero ℂ hm n)).Corner :=
  P.centerToSphericalCornerAlgEquiv
    (Nat.cast_ne_zero.mpr (by omega))
    (poincareSum_natCast_ne_zero ℂ hm n)

/-- Unconditional complex specialization of `centerToSphericalCornerAlgEquiv` at any positive real
parameter `r > 0`. -/
noncomputable def centerToSphericalCornerAlgEquivOfPosReal {r : ℝ} (hr : 0 < r) {n : ℕ}
    {A : Type*} [Ring A] [Algebra ℂ A] (P : BernsteinLusztigPresentation ℂ (r : ℂ) n A) :
    Subalgebra.center ℂ A ≃ₐ[ℂ]
      (P.isIdempotentElem_sphericalIdem (poincareSum_complex_ofReal_ne_zero hr n)).Corner :=
  P.centerToSphericalCornerAlgEquiv
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
    (poincareSum_complex_ofReal_ne_zero hr n)

end BernsteinLusztigPresentation

end PadicGroups
