module

public import PaperLib.RingTheory.FinitisticDimension.RaynaudGrusonDevissage
public import PaperLib.RingTheory.Flat.Lazard
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.RingTheory.FinitisticDimension.FlatDimension
import Mathlib.Data.Rat.Encodable
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.SetTheory.Cardinal.Finsupp
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Raynaud–Gruson Mittag–Leffler Factorization and $\aleph_1$-Bound on Projective Dimension

This module develops the general finite-free-presentation Mittag–Leffler factorization theory of
Raynaud and Gruson (`Invent. Math.` 13 (1971), Seconde partie; Stacks Project Tags `059E`, `059F`,
`059K`) over arbitrary commutative rings and commutative Noetherian rings in Lean with standard
axioms:

1. **Flat tensor relation lifting**:
   `Module.Flat.exists_finiteFreePresentation_factor_of_tensor_eq_zero` shows that whenever a
   finite relation $\sum_i P(e_i) \otimes q_i = 0$ holds in $M \otimes_R N$ for a flat $R$-module
   $M$ and finite free presentation $P$, there exists a factorization $u : P \to P_1$ in
   `Module.FiniteFreePresentation R M` such that $\sum_i u(e_i) \otimes q_i = 0$ already in
   $F_{P_1} \otimes_R N$.
2. **Presentation-category Mittag–Leffler factorization**:
   `Module.FiniteFreePresentation.exists_retract_of_tensorPiMap_injective` shows that if `M` is
   flat and `Module.tensorPiMap M Q` is injective on all families `Q` indexed by `Type (max u v)`
   with fibers in `Type u`, then every finite free presentation `P` admits `u₀ : P ⟶ P₁` satisfying
   the Raynaud–Gruson retraction property along every further morphism `w : P₁ ⟶ Q`.
3. **Countable pure projective closure**: over a commutative Noetherian ring `R`,
   `Module.exists_countable_pure_projective_submodule_of_flat_of_tensorPiMap_injective` embeds any
   countable subset `A ⊆ M` of a flat Mittag–Leffler `R`-module `M` into a countably generated
   projective submodule `K ≤ M` with `M ⧸ K` flat.
4. **Countable base case and $\aleph_1$-cardinality projective-dimension bound**:
   `Module.projective_of_countable_of_flat_of_tensorPiMap_injective` and
   `ModuleCat.hasProjectiveDimensionLE_zero_of_countable_of_flat_of_tensorPiMap_injective` show that
   every countable flat Mittag–Leffler module over a commutative Noetherian ring is projective
   (`pd ≤ 0`), and
   `ModuleCat.hasProjectiveDimensionLE_one_of_card_le_aleph_one_of_flat_of_tensorPiMap_injective`
   builds a continuous $\omega_1$-filtration of countable pure projective submodules to deduce
   `HasProjectiveDimensionLE (ModuleCat.of R M) 1` whenever `#M ≤ ℵ₁`.
5. **Sharpness and non-vacuity witnesses**: `ModuleCat.hasProjectiveDimensionLE_int_rat_one`,
   `ModuleCat.not_hasProjectiveDimensionLE_int_rat_zero`, and
   `Module.exists_not_injective_tensorPiMap_int_rat` show that `ℚ` over `ℤ` has projective
   dimension `1` and fails `tensorPiMap` injectivity (so the Mittag–Leffler hypothesis in the
   countable `pd = 0` theorem is sharp), while
   `ModuleCat.hasProjectiveDimensionLE_int_omega_one_finsupp_one` verifies all hypotheses on the
   uncountable free module `ω₁.ToType →₀ ℤ` of cardinality `ℵ₁`.

## Main declarations

* `Module.Flat.exists_finiteFreePresentation_factor_of_tensor_eq_zero`: tensor relation lifting
  along a morphism in `Module.FiniteFreePresentation R M`.
* `Module.FiniteFreePresentation.exists_retract_of_tensorPiMap_injective`: universal
  Mittag–Leffler retraction property in `Module.FiniteFreePresentation R M`.
* `Module.exists_countable_pure_projective_submodule_of_flat_of_tensorPiMap_injective`: countable
  pure projective submodule enclosure over Noetherian rings.
* `Module.projective_of_countable_of_flat_of_tensorPiMap_injective`,
  `ModuleCat.hasProjectiveDimensionLE_zero_of_countable_of_flat_of_tensorPiMap_injective`: countable
  base case (`pd = 0`).
* `ModuleCat.hasProjectiveDimensionLE_one_of_card_le_aleph_one_of_flat_of_tensorPiMap_injective`:
  the `pd ≤ 1` bound for flat Mittag–Leffler modules of cardinality at most `ℵ₁`.
* `ModuleCat.hasProjectiveDimensionLE_int_rat_one`,
  `ModuleCat.not_hasProjectiveDimensionLE_int_rat_zero`,
  `Module.exists_not_injective_tensorPiMap_int_rat`,
  `ModuleCat.hasProjectiveDimensionLE_int_omega_one_finsupp_one`: sharpness and non-vacuity
  witnesses.

## Source correspondence

* Stacks Project, Tags `059E`, `059F`, `059K`.
* Laurent Gruson and Michel Raynaud, *Critères de platitude et de projectivité*, Invent. Math. 13
  (1971), Seconde partie, §2.
-/

@[expose] public section

open CategoryTheory TensorProduct LinearMap Submodule

/-! ### 1. Tensor relation lifting in `Module.FiniteFreePresentation` -/

section TensorRelationLifting

universe u v w

variable {R : Type u} [CommRing R]

/-- **Flat tensor relation lifting**: if `M` is a flat `R`-module and `P` is a finite free
presentation of `M` such that `∑ i, P.hom (Finsupp.single i 1) ⊗ₜ[R] q i = 0` in `M ⊗[R] N`,
then there exist a finite free presentation `P₁` and a morphism `u : P ⟶ P₁` such that already
`∑ i, u.linearMap (Finsupp.single i 1) ⊗ₜ[R] q i = 0` in `(Fin P₁.rank →₀ R) ⊗[R] N`. -/
theorem Module.Flat.exists_finiteFreePresentation_factor_of_tensor_eq_zero
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]
    (P : Module.FiniteFreePresentation R M) {N : Type w} [AddCommGroup N] [Module R N]
    (q : Fin P.rank → N)
    (hz : ∑ i : Fin P.rank, P.hom (Finsupp.single i 1) ⊗ₜ[R] q i = (0 : M ⊗[R] N)) :
    ∃ (P₁ : Module.FiniteFreePresentation R M) (u : P ⟶ P₁),
      ∑ i : Fin P.rank, u.linearMap (Finsupp.single i 1) ⊗ₜ[R] q i =
        (0 : (Fin P₁.rank →₀ R) ⊗[R] N) := by
  let L := Fin P.rank →₀ R
  let g : L →ₗ[R] N := Finsupp.linearCombination R q
  let g₀ : L →ₗ[R] LinearMap.range g := g.rangeRestrict
  let z₀ : M ⊗[R] L :=
    ∑ i : Fin P.rank, P.hom (Finsupp.single i 1) ⊗ₜ[R] Finsupp.single i (1 : R)
  have hgz₀ : (g₀.lTensor M) z₀ = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := M)
      (LinearMap.range g).subtype (LinearMap.range g).injective_subtype
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    change (g.lTensor M) z₀ = 0
    simp only [z₀, map_sum, LinearMap.lTensor_tmul]
    have hsingle (i : Fin P.rank) : g (Finsupp.single i 1) = q i := by
      rw [show g = Finsupp.linearCombination R q from rfl,
        Finsupp.linearCombination_single, one_smul]
    simp_rw [hsingle]
    exact hz
  have hmem : z₀ ∈ LinearMap.range ((LinearMap.ker g₀).subtype.lTensor M) := by
    have hker := Module.Flat.ker_lTensor_eq R M g₀
    change LinearMap.ker (g₀.lTensor M) =
      LinearMap.range ((LinearMap.ker g₀).subtype.lTensor M) at hker
    rw [← hker, LinearMap.mem_ker]
    exact hgz₀
  obtain ⟨w, hw⟩ := hmem
  obtain ⟨k, y, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq w
  have hsum_eq :
      (∑ j : Fin k, y j ⊗ₜ[R] (v j : L)) =
        ∑ i : Fin P.rank, P.hom (Finsupp.single i 1) ⊗ₜ[R] Finsupp.single i (1 : R) := by
    simpa [z₀, map_sum, LinearMap.lTensor_tmul] using hw
  have hcoord : ∀ i : Fin P.rank,
      ∑ j : Fin k, ((v j : L) i) • y j = P.hom (Finsupp.single i 1) := fun i ↦ by
    let ψ : (M ⊗[R] L) →ₗ[R] M :=
      (TensorProduct.rid R M).toLinearMap.comp ((Finsupp.lapply (R := R) i).lTensor M)
    have hψ := congrArg ψ hsum_eq
    have hL : ψ (∑ j : Fin k, y j ⊗ₜ[R] (v j : L)) = ∑ j : Fin k, ((v j : L) i) • y j := by
      simp [ψ, map_sum]
    have hR : ψ (∑ i' : Fin P.rank, P.hom (Finsupp.single i' 1) ⊗ₜ[R] Finsupp.single i' (1 : R)) =
        P.hom (Finsupp.single i 1) := by
      simp [ψ, map_sum, Finsupp.single_apply]
    rw [hL, hR] at hψ
    exact hψ
  let P₁ : Module.FiniteFreePresentation R M := ⟨k, Finsupp.linearCombination R y⟩
  let uLin : L →ₗ[R] (Fin k →₀ R) :=
    Finsupp.linearCombination R fun i : Fin P.rank ↦
      ∑ j : Fin k, ((v j : L) i) • Finsupp.single j (1 : R)
  have hcomm : P₁.hom.comp uLin = P.hom := by
    apply Finsupp.lhom_ext'; intro i; apply LinearMap.ext_ring
    rw [LinearMap.comp_apply, Finsupp.lsingle_apply]
    change P₁.hom (uLin (Finsupp.single i 1)) = P.hom (Finsupp.single i 1)
    dsimp only [uLin, P₁]
    rw [Finsupp.linearCombination_single, one_smul, map_sum]
    simp_rw [map_smul, Finsupp.linearCombination_single, one_smul]
    exact hcoord i
  refine ⟨P₁, ⟨uLin, hcomm⟩, ?_⟩
  have hu_single (i : Fin P.rank) :
      uLin (Finsupp.single i 1) = ∑ j : Fin k, ((v j : L) i) • Finsupp.single j (1 : R) := by
    dsimp only [uLin]; rw [Finsupp.linearCombination_single, one_smul]
  calc ∑ i : Fin P.rank, uLin (Finsupp.single i 1) ⊗ₜ[R] q i
      = ∑ i : Fin P.rank, ∑ j : Fin k,
          (Finsupp.single j (1 : R)) ⊗ₜ[R] (((v j : L) i) • q i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hu_single i, TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
    _ = ∑ j : Fin k, (Finsupp.single j (1 : R)) ⊗ₜ[R]
          (∑ i : Fin P.rank, ((v j : L) i) • q i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.tmul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hgj : (∑ i : Fin P.rank, ((v j : L) i) • q i) = 0 := by
          have hg_eq : g (v j : L) = ∑ i : Fin P.rank, ((v j : L) i) • q i := by
            change Finsupp.linearCombination R q (v j : L) = _
            rw [Finsupp.linearCombination_apply]
            exact Finsupp.sum_fintype _ _ fun _ ↦ zero_smul R _
          have hg0 : g (v j : L) = 0 := by
            change ((g₀ (v j : L) : LinearMap.range g) : N) = 0
            rw [LinearMap.mem_ker.mp (v j).2, ZeroMemClass.coe_zero]
          exact hg_eq.symm.trans hg0
        rw [hgj, TensorProduct.tmul_zero]

end TensorRelationLifting

/-! ### 2. Mittag–Leffler factorization in `Module.FiniteFreePresentation` -/

section PresentationRetract

universe u v

variable {R : Type u} [CommRing R]

/-- **Raynaud–Gruson / Stacks Project Tag `059E` (presentation-category form)**: if `M` is a flat
`R`-module and `Module.tensorPiMap M Q` is injective for every family `Q : ι → Type u` indexed by
`ι : Type (max u v)`, then every finite free presentation `P` admits a morphism `u₀ : P ⟶ P₁`
such that for every further morphism `w : P₁ ⟶ Q`, `(u₀ ≫ w).linearMap` factors through
`u₀.linearMap`. -/
theorem Module.FiniteFreePresentation.exists_retract_of_tensorPiMap_injective
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hinj : ∀ (ι : Type (max u v)) (Q : ι → Type u) [∀ i, AddCommGroup (Q i)]
      [∀ i, Module R (Q i)], Function.Injective (Module.tensorPiMap (R := R) M Q))
    (P : Module.FiniteFreePresentation R M) :
    ∃ (P₁ : Module.FiniteFreePresentation R M) (u₀ : P ⟶ P₁),
      ∀ (Q : Module.FiniteFreePresentation R M) (w : P₁ ⟶ Q),
        ∃ ρ : (Fin Q.rank →₀ R) →ₗ[R] (Fin P₁.rank →₀ R),
          ρ.comp (u₀ ≫ w).linearMap = u₀.linearMap := by
  classical
  let ι : Type (max u v) := Σ Q : Module.FiniteFreePresentation R M, (P ⟶ Q)
  let RSub (k : ι) : Submodule R (Module.Dual R (Fin P.rank →₀ R)) :=
    LinearMap.range (LinearMap.dualMap k.2.linearMap)
  let Q_mod (k : ι) : Type u := Module.Dual R (Fin P.rank →₀ R) ⧸ RSub k
  let _ (k : ι) : AddCommGroup (Q_mod k) := Submodule.Quotient.addCommGroup (RSub k)
  let _ (k : ι) : Module R (Q_mod k) := Submodule.Quotient.module (RSub k)
  let q (i : Fin P.rank) : ∀ k : ι, Q_mod k := fun k ↦ (RSub k).mkQ (Finsupp.lapply i)
  have hdual_sum : ∀ {Q : Module.FiniteFreePresentation R M} (u : P ⟶ Q) (j : Fin Q.rank),
      (∑ i : Fin P.rank, (u.linearMap (Finsupp.single i 1) j) •
        (Finsupp.lapply (R := R) i : Module.Dual R (Fin P.rank →₀ R))) =
        LinearMap.dualMap u.linearMap (Finsupp.lapply j) := fun u j ↦ by
    apply Finsupp.lhom_ext'; intro i₀; apply LinearMap.ext_ring
    simp [Finset.sum_apply, LinearMap.dualMap_apply, Finsupp.single_apply]
  have hsum_zero_k : ∀ k : ι,
      (∑ i : Fin P.rank, (k.2.linearMap (Finsupp.single i 1)) ⊗ₜ[R] q i k) =
        (0 : (Fin k.1.rank →₀ R) ⊗[R] Q_mod k) := fun ⟨Q, u⟩ ↦ by
    have hexp (i : Fin P.rank) : u.linearMap (Finsupp.single i 1) =
        ∑ j : Fin Q.rank, (u.linearMap (Finsupp.single i 1) j) • Finsupp.single j (1 : R) := by
      ext j
      change u.linearMap (Finsupp.single i 1) j = Finsupp.lapply (R := R) j _
      rw [map_sum]; simp [Finsupp.single_apply]
    calc ∑ i : Fin P.rank, (u.linearMap (Finsupp.single i 1)) ⊗ₜ[R] q i ⟨Q, u⟩
        = ∑ i : Fin P.rank, ∑ j : Fin Q.rank,
            (Finsupp.single j (1 : R)) ⊗ₜ[R]
              ((u.linearMap (Finsupp.single i 1) j) • q i ⟨Q, u⟩) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [hexp i]
          rw [TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
      _ = ∑ j : Fin Q.rank, (Finsupp.single j (1 : R)) ⊗ₜ[R]
            (∑ i : Fin P.rank, (u.linearMap (Finsupp.single i 1) j) • q i ⟨Q, u⟩) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.tmul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have hq0 : (∑ i : Fin P.rank, (u.linearMap (Finsupp.single i 1) j) • q i ⟨Q, u⟩) = 0 := by
            dsimp only [q]; simp only [← map_smul, ← map_sum]
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hdual_sum u j]
            exact LinearMap.mem_range_self _ _
          rw [hq0, TensorProduct.tmul_zero]
  let z : M ⊗[R] (∀ k : ι, Q_mod k) :=
    ∑ i : Fin P.rank, (P.hom (Finsupp.single i 1)) ⊗ₜ[R] q i
  have hz_pi : Module.tensorPiMap (R := R) M Q_mod z = 0 := by
    ext k; rw [Pi.zero_apply]
    have hz_app : Module.tensorPiMap (R := R) M Q_mod z k =
        ∑ i : Fin P.rank, (P.hom (Finsupp.single i 1)) ⊗ₜ[R] q i k := by
      simp [z, map_sum, Finset.sum_apply]
    rw [hz_app]
    calc ∑ i : Fin P.rank, (P.hom (Finsupp.single i 1)) ⊗ₜ[R] q i k
        = (k.1.hom.rTensor (Q_mod k)) (∑ i : Fin P.rank,
            (k.2.linearMap (Finsupp.single i 1)) ⊗ₜ[R] q i k) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [LinearMap.rTensor_tmul, Module.FiniteFreePresentation.hom_comp_linearMap_apply]
      _ = 0 := by rw [hsum_zero_k k, map_zero]
  have hz0 : (∑ i : Fin P.rank, (P.hom (Finsupp.single i 1)) ⊗ₜ[R] q i) = 0 :=
    hinj ι Q_mod (hz_pi.trans (map_zero _).symm)
  obtain ⟨P₁, u₀, hu₀⟩ :=
    Module.Flat.exists_finiteFreePresentation_factor_of_tensor_eq_zero
      (N := ∀ k : ι, Q_mod k) P q hz0
  refine ⟨P₁, u₀, fun Q w ↦ ?_⟩
  let k : ι := ⟨Q, u₀ ≫ w⟩
  have hmem_range : ∀ j : Fin P₁.rank,
      LinearMap.dualMap u₀.linearMap (Finsupp.lapply j) ∈ RSub k := fun j ↦ by
    let evalJ : ((Fin P₁.rank →₀ R) ⊗[R] (∀ l : ι, Q_mod l)) →ₗ[R] (∀ l : ι, Q_mod l) :=
      (Finsupp.lapply (R := R) j).comp
        (TensorProduct.finsuppScalarLeft R (∀ l : ι, Q_mod l) (Fin P₁.rank)).toLinearMap
    have hj0 := congrArg (fun t ↦ evalJ t k) hu₀
    rw [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply] at hj0
    have hterm (i : Fin P.rank) :
        evalJ (u₀.linearMap (Finsupp.single i 1) ⊗ₜ[R] q i) k =
          (u₀.linearMap (Finsupp.single i 1) j) • q i k := by
      dsimp only [evalJ]
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        TensorProduct.finsuppScalarLeft_apply_tmul_apply, Pi.smul_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i] at hj0
    dsimp only [q] at hj0; simp only [← map_smul, ← map_sum] at hj0
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hdual_sum u₀ j] at hj0
  choose φ hφ using hmem_range
  let ρ : (Fin Q.rank →₀ R) →ₗ[R] (Fin P₁.rank →₀ R) :=
    ∑ j : Fin P₁.rank, (Finsupp.lsingle j).comp (φ j)
  refine ⟨ρ, LinearMap.ext fun x ↦ ?_⟩
  ext j
  change Finsupp.lapply (R := R) j (ρ ((u₀ ≫ w).linearMap x)) = u₀.linearMap x j
  simp only [ρ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum,
    Finsupp.lapply_apply, Finsupp.lsingle_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simpa [k, LinearMap.dualMap_apply] using LinearMap.congr_fun (hφ j) x

end PresentationRetract

/-! ### 3. Pure-projective closure and countable base case -/

section CountablePureProjective

universe u v

section Helpers

variable {R : Type u} [CommRing R]

private lemma tensorPiMap_injective_nat_of_ulift
    {M : Type v} [AddCommGroup M] [Module R M]
    (hinj : ∀ (ι : Type (max u v)) (Q : ι → Type u) [∀ i, AddCommGroup (Q i)]
      [∀ i, Module R (Q i)], Function.Injective (Module.tensorPiMap (R := R) M Q))
    (Q : ℕ → Type u) [∀ m, AddCommGroup (Q m)] [∀ m, Module R (Q m)] :
    Function.Injective (Module.tensorPiMap (R := R) M Q) := by
  let ι : Type (max u v) := ULift.{max u v, 0} ℕ
  let Q' : ι → Type u := fun i ↦ Q i.down
  let ePi : (∀ i : ι, Q' i) ≃ₗ[R] (∀ n : ℕ, Q n) :=
    { toFun := fun f n ↦ f (ULift.up n)
      invFun := fun g i ↦ g i.down
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomm : ∀ (z : M ⊗[R] (∀ n, Q n)) (i : ι),
      Module.tensorPiMap (R := R) M Q' ((ePi.symm.toLinearMap.lTensor M) z) i =
        Module.tensorPiMap (R := R) M Q z i.down := fun z i ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m g => rfl
    | add x y hx hy => simp [map_add, Pi.add_apply, hx, hy]
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz' : (ePi.symm.toLinearMap.lTensor M) z = 0 := by
    apply (injective_iff_map_eq_zero _).mp (hinj ι Q')
    ext i
    rw [hcomm z i, hz, Pi.zero_apply, Pi.zero_apply]
  exact (ePi.symm.lTensor M).injective (hz'.trans (map_zero _).symm)

private lemma flat_quotient_of_pure_criterion {G : Type v} [AddCommGroup G] [Module R G]
    [Module.Flat R G] (Q : Submodule R G)
    (hpure : ∀ (n : ℕ) (c : Fin n → R) (q : Q),
      (∃ x : Fin n → G, (q : G) = ∑ i, c i • x i) →
      ∃ y : Fin n → Q, (q : G) = ∑ i, c i • (y i : G)) :
    Module.Flat R (G ⧸ Q) := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {xbar} hrel ↦ ?_
  choose x hx using fun i ↦ Submodule.Quotient.mk_surjective Q (xbar i)
  have hmem : ∑ i, f i • x i ∈ Q := by
    rw [← Submodule.Quotient.mk_eq_zero Q]
    change Q.mkQ (∑ i, f i • x i) = 0
    simp only [map_sum, map_smul]
    simpa [Submodule.mkQ_apply, hx] using hrel
  obtain ⟨y, hy⟩ := hpure l f ⟨∑ i, f i • x i, hmem⟩ ⟨x, rfl⟩
  let x' : Fin l → G := fun i ↦ x i - (y i : G)
  have hx'_sum : ∑ i, f i • x' i = 0 := by
    simp only [x', smul_sub, Finset.sum_sub_distrib, ← hy, sub_self]
  obtain ⟨k, b, z, hxz, hfb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hx'_sum
  refine ⟨k, b, fun t ↦ Q.mkQ (z t), fun i ↦ ?_, hfb⟩
  have hmk : Q.mkQ (x' i) = xbar i := by
    change Submodule.Quotient.mk (x i - (y i : G)) = xbar i
    rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero Q).mpr (y i).2, sub_zero, hx i]
  rw [← hmk, hxz i, map_sum]
  simp only [map_smul]

private lemma flat_quotient_iSup_of_directed {F : Type v} [AddCommGroup F] [Module R F]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (P : ι → Submodule R F) (hmono : Monotone P)
    (hflat : ∀ i : ι, Module.Flat R (F ⧸ P i)) :
    Module.Flat R (F ⧸ ⨆ i : ι, P i) := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {xbar} hrel ↦ ?_
  choose x hx using fun j ↦ Submodule.Quotient.mk_surjective (⨆ i, P i) (xbar j)
  have hmem : ∑ j, f j • x j ∈ ⨆ i, P i := by
    rw [← Submodule.Quotient.mk_eq_zero (⨆ i, P i)]
    change (⨆ i, P i).mkQ (∑ j, f j • x j) = 0
    simp only [map_sum, map_smul]
    simpa [Submodule.mkQ_apply, hx] using hrel
  obtain ⟨i₀, hi₀⟩ := (Submodule.mem_iSup_of_directed P hmono.directed_le).mp hmem
  have hrel_i₀ : ∑ j : Fin l, f j • (P i₀).mkQ (x j) = 0 := by
    have hsum : (∑ j : Fin l, f j • (P i₀).mkQ (x j)) =
        (P i₀).mkQ (∑ j : Fin l, f j • x j) := by
      simp [map_sum, map_smul]
    rw [hsum]
    exact (Submodule.Quotient.mk_eq_zero (P i₀)).mpr hi₀
  have _ : Module.Flat R (F ⧸ P i₀) := hflat i₀
  obtain ⟨k, b, zbar, hxz, hfb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel_i₀
  choose z hz using fun t ↦ Submodule.Quotient.mk_surjective (P i₀) (zbar t)
  refine ⟨k, b, fun t ↦ (⨆ i, P i).mkQ (z t), fun j ↦ ?_, hfb⟩
  have hdiff : x j - ∑ t, b j t • z t ∈ P i₀ := by
    rw [← Submodule.Quotient.mk_eq_zero (P i₀)]
    change (P i₀).mkQ (x j - ∑ t, b j t • z t) = 0
    rw [map_sub, map_sum]
    simp only [map_smul, Submodule.mkQ_apply, hz, ← hxz j, sub_self]
  have hle : P i₀ ≤ ⨆ i, P i := le_iSup P i₀
  have hmk : (⨆ i, P i).mkQ (x j) = (⨆ i, P i).mkQ (∑ t, b j t • z t) := by
    change Submodule.Quotient.mk (x j) = Submodule.Quotient.mk (∑ t, b j t • z t)
    exact (Submodule.Quotient.eq _).mpr (hle hdiff)
  rw [← hx j, ← Submodule.mkQ_apply, hmk, map_sum]
  simp only [map_smul]

private noncomputable def seqTransition {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    [∀ n, Module R (G n)] (f : ∀ n, G n →ₗ[R] G (n + 1)) :
    ∀ (n m : ℕ), n ≤ m → G n →ₗ[R] G m :=
  fun n m h ↦ match m with
    | 0 => (Nat.eq_zero_of_le_zero h) ▸ LinearMap.id
    | k + 1 =>
      if heq : n = k + 1 then heq ▸ LinearMap.id
      else (f k).comp (seqTransition f n k (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

private lemma seqTransition_self {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    [∀ n, Module R (G n)] (f : ∀ n, G n →ₗ[R] G (n + 1)) (n : ℕ) :
    seqTransition f n n le_rfl = LinearMap.id := by
  cases n with | zero => rfl | succ k => simp [seqTransition]

private lemma seqTransition_succ {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    [∀ n, Module R (G n)] (f : ∀ n, G n →ₗ[R] G (n + 1)) {n m : ℕ} (h : n ≤ m) :
    seqTransition f n (m + 1) (h.trans m.le_succ) = (f m).comp (seqTransition f n m h) := by
  have hne : n ≠ m + 1 := by omega
  simp [seqTransition, hne]

private lemma seqTransition_comp {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    [∀ n, Module R (G n)] (f : ∀ n, G n →ₗ[R] G (n + 1)) {n m k : ℕ}
    (h₁ : n ≤ m) (h₂ : m ≤ k) :
    (seqTransition f m k h₂).comp (seqTransition f n m h₁) =
      seqTransition f n k (h₁.trans h₂) := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h₂; obtain rfl := Nat.eq_zero_of_le_zero h₁
    simp [seqTransition_self]
  | succ k ih =>
    rcases eq_or_lt_of_le h₂ with rfl | hlt
    · simp [seqTransition_self]
    · have hmk : m ≤ k := Nat.le_of_lt_succ hlt
      rw [seqTransition_succ f hmk, seqTransition_succ f (h₁.trans hmk), LinearMap.comp_assoc,
        ih hmk]

private theorem instDirectedSystemSeqTransition {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    [∀ n, Module R (G n)] (f : ∀ n, G n →ₗ[R] G (n + 1)) :
    DirectedSystem G (seqTransition f · · ·) where
  map_self n x := by rw [seqTransition_self]; rfl
  map_map n m k h₁ h₂ x := by rw [← LinearMap.comp_apply, seqTransition_comp]

private lemma seqTransition_cocone_comp {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    [∀ n, Module R (G n)] {K : Type*} [AddCommGroup K] [Module R K]
    (f : ∀ n, G n →ₗ[R] G (n + 1)) (h : ∀ n, G n →ₗ[R] K)
    (hstep : ∀ n, (h (n + 1)).comp (f n) = h n) {n m : ℕ} (hnm : n ≤ m) :
    (h m).comp (seqTransition f n m hnm) = h n := by
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hnm; simp [seqTransition_self]
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp [seqTransition_self]
    · have hle : n ≤ m := Nat.le_of_lt_succ hlt
      rw [seqTransition_succ f hle, ← LinearMap.comp_assoc, hstep m, ih hle]

private lemma small_of_countable_span {K : Type v} [AddCommGroup K] [Module R K]
    (hcount : ∃ S : Set K, S.Countable ∧ Submodule.span R S = ⊤) : Small.{u} K := by
  obtain ⟨S, hS_cnt, hS_span⟩ := hcount
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Submodule.span_empty, eq_comm, eq_bot_iff] at hS_span
    have hsub : Subsingleton K := ⟨fun a b ↦ by
      have ha : a = 0 := hS_span trivial
      have hb : b = 0 := hS_span trivial
      exact ha.trans hb.symm⟩
    exact small_of_surjective (f := fun _ : R ↦ (0 : K)) fun x ↦ ⟨0, Subsingleton.elim _ x⟩
  · obtain ⟨g, hg⟩ := hS_cnt.exists_eq_range hne
    have hsurj : Function.Surjective (Finsupp.linearCombination R g) := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, ← hg]
      exact hS_span
    exact small_of_surjective hsurj

private lemma projective_of_countable_pure_submodule
    {M : Type v} [AddCommGroup M] [Module R M] [IsNoetherianRing R]
    (hinj : ∀ (ι : Type (max u v)) (Q : ι → Type u) [∀ i, AddCommGroup (Q i)]
      [∀ i, Module R (Q i)], Function.Injective (Module.tensorPiMap (R := R) M Q))
    (K : Submodule R M)
    (hcount : ∃ S : Set K, S.Countable ∧ Submodule.span R S = ⊤)
    (hflatK : Module.Flat R K)
    (hflatQuot : Module.Flat R (M ⧸ K)) :
    Module.Projective R K := by
  have _ : Small.{u} K := small_of_countable_span hcount
  let e : Shrink.{u} K ≃ₗ[R] K := Shrink.linearEquiv.{u} R K
  have _ : Module.Flat R (Shrink.{u} K) := Module.Flat.of_linearEquiv e
  obtain ⟨S, hS_cnt, hS_span⟩ := hcount
  have hcount' : ∃ s : Set (Shrink.{u} K), s.Countable ∧ Submodule.span R s = ⊤ := by
    refine ⟨e.symm '' S, hS_cnt.image e.symm, ?_⟩
    change Submodule.span R (e.symm.toLinearMap '' S) = ⊤
    rw [← Submodule.map_span, hS_span, Submodule.map_top, LinearEquiv.range]
  have hinj' : ∀ Q : ℕ → Type u, [∀ m, AddCommGroup (Q m)] → [∀ m, Module R (Q m)] →
      Function.Injective (Module.tensorPiMap (R := R) (Shrink.{u} K) Q) := by
    intro Q _ _
    let f : Shrink.{u} K →ₗ[R] M := K.subtype.comp e.toLinearMap
    have hfinj_l : Function.Injective (K.subtype.lTensor (∀ m, Q m)) :=
      LinearMap.lTensor_injective_of_exact_of_flat K.mkQ K.mkQ_surjective K.subtype
        K.injective_subtype (LinearMap.exact_subtype_mkQ K) (∀ m, Q m)
    have hfinj_r : Function.Injective (K.subtype.rTensor (∀ m, Q m)) :=
      (K.subtype.lTensor_inj_iff_rTensor_inj (∀ m, Q m)).mp hfinj_l
    have hf_r : Function.Injective (f.rTensor (∀ m, Q m)) := by
      rw [show f = K.subtype.comp e.toLinearMap from rfl, LinearMap.rTensor_comp]
      exact hfinj_r.comp (LinearEquiv.rTensor (∀ m, Q m) e).injective
    intro z₁ z₂ hz
    apply hf_r
    apply tensorPiMap_injective_nat_of_ulift hinj Q
    ext m
    rw [Module.tensorPiMap_rTensor, Module.tensorPiMap_rTensor, hz]
  have _ : Module.Projective R (Shrink.{u} K) :=
    Module.projective_of_countable_flat_of_tensorPiMap_injective hcount' hinj'
  exact Module.Projective.of_equiv' e

private lemma exists_pure_presentation_step [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hinj : ∀ (ι : Type (max u v)) (Q : ι → Type u) [∀ i, AddCommGroup (Q i)]
      [∀ i, Module R (Q i)], Function.Injective (Module.tensorPiMap (R := R) M Q))
    (m : M) (P : Module.FiniteFreePresentation R M) :
    ∃ (P₁ : Module.FiniteFreePresentation R M) (u : P ⟶ P₁),
      (∃ x, P₁.hom x = m) ∧
      (∀ y, P.hom y = 0 → u.linearMap y = 0) ∧
      (∀ (z : Fin P.rank →₀ R) {d : ℕ} (c : Fin d → R) (x : Fin d → M),
        P.hom z = ∑ i, c i • x i →
        ∃ y : Fin d → Fin P₁.rank →₀ R, ∑ i, c i • P₁.hom (y i) = P.hom z) := by
  classical
  let Ps := Module.FiniteFreePresentation.single R m
  let P' := P.coprod Ps
  have hfg : (LinearMap.ker P'.hom).FG := IsNoetherian.noetherian _
  let S := hfg.choose
  have hS : Submodule.span R (S : Set _) = LinearMap.ker P'.hom := hfg.choose_spec
  let eS := S.equivFin
  let Z := Module.FiniteFreePresentation.zero R M S.card
  let v₁ : Z ⟶ P' :=
    { linearMap := 0
      comm := LinearMap.ext fun _ ↦ by
        rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
          Module.FiniteFreePresentation.zero_hom, LinearMap.zero_apply] }
  let v₂ : Z ⟶ P' :=
    { linearMap := Finsupp.linearCombination R fun i : Fin Z.rank ↦ (eS.symm i).1
      comm := Finsupp.lhom_ext fun i r ↦ by
        have hmem : (eS.symm i).1 ∈ LinearMap.ker P'.hom :=
          hS ▸ Submodule.subset_span (eS.symm i).2
        rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
          LinearMap.mem_ker.mp hmem, smul_zero, Module.FiniteFreePresentation.zero_hom,
          LinearMap.zero_apply] }
  let P'' := IsFiltered.coeq v₁ v₂
  let w₁ : P' ⟶ P'' := IsFiltered.coeqHom v₁ v₂
  have hw₁ : v₁ ≫ w₁ = v₂ ≫ w₁ := IsFiltered.coeq_condition v₁ v₂
  have hker_w₁ : ∀ z ∈ LinearMap.ker P'.hom, w₁.linearMap z = 0 := fun z hz ↦ by
    rw [← hS] at hz
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hz
    let j : Fin Z.rank := eS ⟨x, hx⟩
    have h1 := LinearMap.congr_fun (congrArg Module.FiniteFreePresentation.Hom.linearMap hw₁)
      (Finsupp.single j 1)
    change w₁.linearMap 0 = w₁.linearMap
      (Finsupp.linearCombination R (fun i : Fin Z.rank ↦ (eS.symm i).1)
        (Finsupp.single j 1)) at h1
    rw [map_zero, Finsupp.linearCombination_single, one_smul,
      congrArg Subtype.val (eS.symm_apply_apply ⟨x, hx⟩)] at h1
    exact h1.symm
  obtain ⟨P₁, u₀, hu₀_ret⟩ :=
    Module.FiniteFreePresentation.exists_retract_of_tensorPiMap_injective hinj P''
  let u : P ⟶ P₁ := (P.inl Ps) ≫ w₁ ≫ u₀
  refine ⟨P₁, u, ?_, ?_, ?_⟩
  · refine ⟨(w₁ ≫ u₀).linearMap
      ((P.inr Ps).linearMap (Module.FiniteFreePresentation.singleGen R m)), ?_⟩
    rw [Module.FiniteFreePresentation.hom_comp_linearMap_apply,
      Module.FiniteFreePresentation.hom_comp_linearMap_apply,
      Module.FiniteFreePresentation.single_hom_singleGen]
  · intro y hy
    have hwy : w₁.linearMap ((P.inl Ps).linearMap y) = 0 := by
      apply hker_w₁
      rw [LinearMap.mem_ker, Module.FiniteFreePresentation.hom_comp_linearMap_apply]
      exact hy
    change u₀.linearMap (w₁.linearMap ((P.inl Ps).linearMap y)) = 0
    rw [hwy, map_zero]
  · intro z d c x hz
    let Px : Module.FiniteFreePresentation R M := ⟨d, Finsupp.linearCombination R x⟩
    let Q : Module.FiniteFreePresentation R M := P₁.coprod Px
    let f : Fin Q.rank →₀ R :=
      (P₁.inl Px).linearMap (u.linearMap z) -
        (P₁.inr Px).linearMap (∑ i : Fin d, c i • Finsupp.single i (1 : R))
    have hQf : Q.hom f = 0 := by
      change Q.hom ((P₁.inl Px).linearMap (u.linearMap z) -
        (P₁.inr Px).linearMap (∑ i : Fin d, c i • Finsupp.single i (1 : R))) = 0
      rw [map_sub, Module.FiniteFreePresentation.hom_comp_linearMap_apply,
        Module.FiniteFreePresentation.hom_comp_linearMap_apply,
        Module.FiniteFreePresentation.hom_comp_linearMap_apply, map_sum]
      have hPx (i : Fin d) : Px.hom (c i • Finsupp.single i (1 : R)) = c i • x i := by
        rw [map_smul]
        change c i • Finsupp.linearCombination R x (Finsupp.single i 1) = c i • x i
        rw [Finsupp.linearCombination_single, one_smul]
      simp_rw [hPx, ← hz, sub_self]
    obtain ⟨k, a, g, hga, haf⟩ :=
      Module.Flat.iff_forall_exists_factorization.mp ‹Module.Flat R M› (f := f) (x := Q.hom) hQf
    let Q' : Module.FiniteFreePresentation R M := ⟨k, g⟩
    let w' : Q ⟶ Q' := ⟨a, hga.symm⟩
    have hwf : w'.linearMap f = 0 := haf
    have hw_eq : w'.linearMap ((P₁.inl Px).linearMap (u.linearMap z)) =
        ∑ i : Fin d, c i • w'.linearMap ((P₁.inr Px).linearMap (Finsupp.single i 1)) := by
      have h0 : w'.linearMap ((P₁.inl Px).linearMap (u.linearMap z)) -
          w'.linearMap ((P₁.inr Px).linearMap (∑ i : Fin d, c i • Finsupp.single i 1)) = 0 := by
        simpa only [f, map_sub] using hwf
      rw [sub_eq_zero, map_sum, map_sum] at h0
      simpa only [map_smul] using h0
    obtain ⟨ρ, hρ⟩ := hu₀_ret Q' ((P₁.inl Px) ≫ w')
    let v : Fin P''.rank →₀ R := w₁.linearMap ((P.inl Ps).linearMap z)
    have hv_u₀ : u₀.linearMap v = u.linearMap z := rfl
    have huz_eq : u.linearMap z =
        ∑ i : Fin d,
          c i • ρ (w'.linearMap ((P₁.inr Px).linearMap (Finsupp.single i 1))) := by
      have hcomp : (u₀ ≫ ((P₁.inl Px) ≫ w')).linearMap v =
          w'.linearMap ((P₁.inl Px).linearMap (u.linearMap z)) := by
        change w'.linearMap ((P₁.inl Px).linearMap (u₀.linearMap v)) = _
        rw [hv_u₀]
      have hρv := LinearMap.congr_fun hρ v
      rw [LinearMap.comp_apply, hcomp, hw_eq, hv_u₀, map_sum] at hρv
      simpa [map_smul] using hρv.symm
    refine ⟨fun i ↦ ρ (w'.linearMap ((P₁.inr Px).linearMap (Finsupp.single i 1))), ?_⟩
    have hhom_eq := congrArg P₁.hom huz_eq
    rw [Module.FiniteFreePresentation.hom_comp_linearMap_apply] at hhom_eq
    simpa [map_sum, map_smul] using hhom_eq.symm

end Helpers

variable {R : Type u} [CommRing R]

/-- **Countable pure-projective submodule enclosure (Stacks Project Tag `059F`)**: over a
commutative Noetherian ring `R`, if `M` is flat and `Module.tensorPiMap M Q` is injective on all
families `Q : ι → Type u` (`ι : Type (max u v)`), then any countable subset `A ⊆ M` is contained
in a countably generated projective submodule `K ≤ M` such that `M ⧸ K` is flat. -/
theorem Module.exists_countable_pure_projective_submodule_of_flat_of_tensorPiMap_injective
    [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hinj : ∀ (ι : Type (max u v)) (Q : ι → Type u) [∀ i, AddCommGroup (Q i)]
      [∀ i, Module R (Q i)], Function.Injective (Module.tensorPiMap (R := R) M Q))
    {A : Set M} (hA : A.Countable) :
    ∃ K : Submodule R M,
      A ⊆ K ∧ (∃ S : Set K, S.Countable ∧ Submodule.span R S = ⊤) ∧
      Module.Projective R K ∧ Module.Flat R (M ⧸ K) := by
  classical
  obtain ⟨gen, hgen⟩ : ∃ gen : ℕ → M, A ⊆ Set.range gen := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ 0, Set.empty_subset _⟩
    · exact ⟨(hA.exists_eq_range hne).choose, (hA.exists_eq_range hne).choose_spec.le⟩
  let StepData (n : ℕ) (P : Module.FiniteFreePresentation R M) :=
    Σ P₁ : Module.FiniteFreePresentation R M,
      { u : P ⟶ P₁ //
        (∃ x, P₁.hom x = gen n) ∧
        (∀ y, P.hom y = 0 → u.linearMap y = 0) ∧
        (∀ (z : Fin P.rank →₀ R) {d : ℕ} (c : Fin d → R) (x : Fin d → M),
          P.hom z = ∑ i, c i • x i →
          ∃ y : Fin d → Fin P₁.rank →₀ R, ∑ i, c i • P₁.hom (y i) = P.hom z) }
  let nextPres (n : ℕ) (P : Module.FiniteFreePresentation R M) : StepData n P :=
    let hstep := exists_pure_presentation_step hinj (gen n) P
    ⟨hstep.choose, hstep.choose_spec.choose, hstep.choose_spec.choose_spec⟩
  let seqP : ℕ → Module.FiniteFreePresentation R M :=
    Nat.rec (Module.FiniteFreePresentation.zero R M 0) fun n P ↦ (nextPres n P).1
  let fStep (n : ℕ) : (Fin (seqP n).rank →₀ R) →ₗ[R] (Fin (seqP (n + 1)).rank →₀ R) :=
    (nextPres n (seqP n)).2.1.linearMap
  let h (n : ℕ) : (Fin (seqP n).rank →₀ R) →ₗ[R] M := (seqP n).hom
  have hcomm : ∀ n, (h (n + 1)).comp (fStep n) = h n := fun n ↦ (nextPres n (seqP n)).2.1.comm
  let L (n : ℕ) : Type u := Fin (seqP n).rank →₀ R
  have _ : DirectedSystem L (seqTransition fStep · · ·) :=
    instDirectedSystemSeqTransition fStep
  let P_lim := Module.DirectLimit L (seqTransition fStep)
  have _ : ∀ n : ℕ, Module.Flat R (L n) := fun n ↦ Module.Flat.finsupp (Fin (seqP n).rank)
  have hP_lim_flat : Module.Flat R P_lim := Module.Flat.directLimit (seqTransition fStep)
  let φ : P_lim →ₗ[R] M :=
    Module.DirectLimit.lift R ℕ L (seqTransition fStep) h fun i j hij x ↦ by
      rw [← LinearMap.comp_apply, seqTransition_cocone_comp fStep h hcomm hij]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨n, y, rfl⟩ := Module.DirectLimit.exists_of w
    have hny : h n y = 0 := by
      dsimp only [φ] at hw
      rwa [Module.DirectLimit.lift_of] at hw
    have hf0 : fStep n y = 0 := (nextPres n (seqP n)).2.2.2.1 y hny
    rw [← Module.DirectLimit.of_f (hij := n.le_succ)]
    have hstep : seqTransition fStep n (n + 1) n.le_succ y = 0 := by
      rw [seqTransition_succ fStep le_rfl, seqTransition_self]
      simpa using hf0
    rw [hstep, map_zero]
  let K : Submodule R M := LinearMap.range φ
  let ePK : P_lim ≃ₗ[R] K := LinearEquiv.ofInjective φ hφ_inj
  have hA_sub : A ⊆ K := fun a ha ↦ by
    obtain ⟨n, rfl⟩ := hgen ha
    obtain ⟨x, hx⟩ := (nextPres n (seqP n)).2.2.1
    refine ⟨Module.DirectLimit.of R ℕ L (seqTransition fStep) (n + 1) x, ?_⟩
    dsimp only [φ]
    rw [Module.DirectLimit.lift_of]
    exact hx
  have hK_count : ∃ S : Set K, S.Countable ∧ Submodule.span R S = ⊤ := by
    let S₀ : Set P_lim :=
      Set.range fun p : Σ n : ℕ, Fin (seqP n).rank ↦
        Module.DirectLimit.of R ℕ L (seqTransition fStep) p.1 (Finsupp.single p.2 1)
    have hS₀_span : Submodule.span R S₀ = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨n, y, rfl⟩ := Module.DirectLimit.exists_of w
      have hy : y ∈ Submodule.span R (Set.range fun i : Fin (seqP n).rank ↦
          (Finsupp.single i (1 : R) : L n)) := by
        rw [← Finsupp.univ_sum_single y]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [← Finsupp.smul_single_one]
        exact Submodule.smul_mem _ (y i) (Submodule.subset_span ⟨i, rfl⟩)
      have hmap := Submodule.apply_mem_span_image_of_mem_span
        (Module.DirectLimit.of R ℕ L (seqTransition fStep) n) hy
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨⟨n, i⟩, rfl⟩
    refine ⟨ePK '' S₀, (Set.countable_range _).image ePK, ?_⟩
    change Submodule.span R (ePK.toLinearMap '' S₀) = ⊤
    rw [← Submodule.map_span, hS₀_span, Submodule.map_top, LinearEquiv.range]
  have hQuot_flat : Module.Flat R (M ⧸ K) := by
    refine flat_quotient_of_pure_criterion K fun d c q hsol ↦ ?_
    obtain ⟨w, hw⟩ := q.2
    obtain ⟨n, z, rfl⟩ := Module.DirectLimit.exists_of w
    have hq_eq : (q : M) = (seqP n).hom z := by
      rw [← hw]; dsimp only [φ]; rw [Module.DirectLimit.lift_of]
    rw [hq_eq] at hsol
    obtain ⟨x, hx⟩ := hsol
    obtain ⟨y, hy⟩ := (nextPres n (seqP n)).2.2.2.2 z c x hx
    have hy_mem (i : Fin d) : (seqP (n + 1)).hom (y i) ∈ K :=
      ⟨Module.DirectLimit.of R ℕ L (seqTransition fStep) (n + 1) (y i), by
        dsimp only [φ]; rw [Module.DirectLimit.lift_of]⟩
    refine ⟨fun i ↦ ⟨(seqP (n + 1)).hom (y i), hy_mem i⟩, ?_⟩
    exact hq_eq.trans hy.symm
  have hK_flat : Module.Flat R K := Module.Flat.of_linearEquiv ePK.symm
  have hK_proj : Module.Projective R K :=
    projective_of_countable_pure_submodule hinj K hK_count hK_flat hQuot_flat
  exact ⟨K, hA_sub, hK_count, hK_proj, hQuot_flat⟩

/-- **Countable flat Mittag–Leffler modules are projective**: over a commutative Noetherian ring
`R`, every countable flat `R`-module `M` for which `Module.tensorPiMap M Q` is injective on all
families `Q : ι → Type u` (`ι : Type (max u v)`) is projective over `R`. -/
theorem Module.projective_of_countable_of_flat_of_tensorPiMap_injective [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Countable M] [Module.Flat R M]
    (hinj : ∀ (ι : Type (max u v)) (Q : ι → Type u) [∀ i, AddCommGroup (Q i)]
      [∀ i, Module R (Q i)], Function.Injective (Module.tensorPiMap (R := R) M Q)) :
    Module.Projective R M := by
  obtain ⟨K, hA, _, hK_proj, _⟩ :=
    Module.exists_countable_pure_projective_submodule_of_flat_of_tensorPiMap_injective
      hinj (A := (Set.univ : Set M)) Set.countable_univ
  have hK_top : K = ⊤ := eq_top_iff.mpr fun x _ ↦ hA trivial
  let e : K ≃ₗ[R] M := (LinearEquiv.ofEq K ⊤ hK_top).trans Submodule.topEquiv
  exact Module.Projective.of_equiv' e

/-- **Countable flat Mittag–Leffler base case (`pd = 0`)**: over a commutative Noetherian ring `R`,
every countable flat `R`-module `M` for which `Module.tensorPiMap M Q` is injective on all families
`Q : ι → Type u` (`ι : Type (max u v)`) satisfies
`HasProjectiveDimensionLE (ModuleCat.of R M) 0`. -/
theorem ModuleCat.hasProjectiveDimensionLE_zero_of_countable_of_flat_of_tensorPiMap_injective
    [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Countable M] [Module.Flat R M]
    (hinj : ∀ (ι : Type (max u v)) (Q : ι → Type u) [∀ i, AddCommGroup (Q i)]
      [∀ i, Module R (Q i)], Function.Injective (Module.tensorPiMap (R := R) M Q)) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 0 := by
  have _ : Module.Projective R M :=
    Module.projective_of_countable_of_flat_of_tensorPiMap_injective hinj
  have _ : Projective (ModuleCat.of R M) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R M)
  exact (projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of R M)).mp inferInstance

end CountablePureProjective

/-! ### 4. $\aleph_1$-cardinality projective dimension bound -/

section AlephOneBound

open Cardinal
open scoped Ordinal

universe u v

/-- **Raynaud–Gruson $\aleph_1$-bound for flat Mittag–Leffler modules**: over a `v`-small
commutative Noetherian ring `R : Type u`, every flat `R`-module `M : Type v` of cardinality at most
`ℵ₁` for which `Module.tensorPiMap M Q` is injective on all families `Q : ι → Type u`
(`ι : Type (max u v)`) has projective dimension at most `1`. -/
theorem ModuleCat.hasProjectiveDimensionLE_one_of_card_le_aleph_one_of_flat_of_tensorPiMap_injective
    {R : Type u} [CommRing R] [IsNoetherianRing R] [Small.{v} R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hcard : #M ≤ Cardinal.aleph 1)
    (hinj : ∀ (ι : Type (max u v)) (Q : ι → Type u) [∀ i, AddCommGroup (Q i)]
      [∀ i, Module R (Q i)], Function.Injective (Module.tensorPiMap (R := R) M Q)) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  classical
  let κ : Ordinal.{v} := (#M).ord
  have hκ_le : κ ≤ ω₁ := by
    rw [← Cardinal.ord_aleph 1]
    exact Cardinal.ord_le_ord.mpr hcard
  have ⟨enumM, henumM⟩ : ∃ enumM : κ.ToType → M, Function.Surjective enumM := by
    have hcard_ord : #κ.ToType = #M := by rw [Cardinal.mk_toType, Cardinal.card_ord]
    obtain ⟨e⟩ := Cardinal.eq.mp hcard_ord
    exact ⟨e, e.surjective⟩
  let stepSub (β : Ordinal.{v}) (hβ : β < κ) (U : Submodule R M)
      (hU_cnt : ∃ S : Set U, S.Countable ∧ Submodule.span R S = ⊤) :
      { U' : Submodule R M //
        U ≤ U' ∧ enumM (Ordinal.ToType.mk ⟨β, hβ⟩) ∈ U' ∧
        (∃ S' : Set U', S'.Countable ∧ Submodule.span R S' = ⊤) ∧
        Module.Projective R U' ∧ Module.Flat R (M ⧸ U') } := by
    let S := hU_cnt.choose
    have hS_cnt : S.Countable := hU_cnt.choose_spec.1
    have hS_span : Submodule.span R S = ⊤ := hU_cnt.choose_spec.2
    let A : Set M := (Subtype.val '' S) ∪ {enumM (Ordinal.ToType.mk ⟨β, hβ⟩)}
    have hA_cnt : A.Countable := (hS_cnt.image _).union (Set.countable_singleton _)
    have hex := Module.exists_countable_pure_projective_submodule_of_flat_of_tensorPiMap_injective
      hinj hA_cnt
    let U' : Submodule R M := hex.choose
    have hAU' : A ⊆ U' := hex.choose_spec.1
    have hUU' : U ≤ U' := by
      intro x hx
      have hx_top : (⟨x, hx⟩ : U) ∈ Submodule.span R S := hS_span ▸ Submodule.mem_top
      have hx_span : x ∈ Submodule.span R (Subtype.val '' S) :=
        Submodule.apply_mem_span_image_of_mem_span U.subtype hx_top
      exact (Submodule.span_le.mpr (Set.subset_union_left.trans hAU')) hx_span
    exact ⟨U', hUU', hAU' (Set.mem_union_right _ (Set.mem_singleton _)), hex.choose_spec.2⟩
  let F (α : Ordinal.{v}) : Submodule R M :=
    Ordinal.limitRecOn α ⊥
      (fun β Fβ ↦ if hβ : β < κ then
        if hcnt : ∃ S : Set Fβ, S.Countable ∧ Submodule.span R S = ⊤ then
          (stepSub β hβ Fβ hcnt).1
        else Fβ else Fβ)
      (fun α _ ih ↦ ⨆ (β : Ordinal.{v}) (hβ : β < α), ih β hβ)
  have hF_mono : Monotone F := fun α β hab ↦ by
    induction β using Ordinal.limitRecOn generalizing α with
    | zero => rw [nonpos_iff_eq_zero.mp hab]
    | add_one β ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · refine (ih α (Order.le_of_lt_succ (Order.succ_eq_add_one β ▸ hlt))).trans ?_
        dsimp only [F]; rw [Ordinal.limitRecOn_add_one]
        split_ifs with h1 h2
        · exact (stepSub β h1 (F β) h2).2.1
        · exact le_rfl
        · exact le_rfl
    | limit β hlim _ =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · dsimp only [F]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
        exact le_iSup₂_of_le α hlt le_rfl
  have hF0 : F 0 = ⊥ := by dsimp only [F]; rw [Ordinal.limitRecOn_zero]
  have hFlim : ∀ ⦃α : Ordinal.{v}⦄, α ≤ κ → Order.IsSuccLimit α → F α = ⨆ β < α, F β :=
    fun α _ hlim ↦ by dsimp only [F]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
  have hFgood (α : Ordinal.{v}) : α < κ →
      (∃ S : Set (F α), S.Countable ∧ Submodule.span R S = ⊤) ∧
      Module.Projective R (F α) ∧ Module.Flat R (M ⧸ F α) := by
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro _
      rw [hF0]
      have hsub : Subsingleton (⊥ : Submodule R M) :=
        ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
      refine ⟨⟨∅, Set.countable_empty, eq_top_iff.mpr fun x _ ↦ by
          rw [Subsingleton.elim x 0]; exact zero_mem _⟩,
        Module.Projective.of_split (0 : (⊥ : Submodule R M) →ₗ[R] R) 0
          (LinearMap.ext fun _ ↦ Subsingleton.elim _ _),
        Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl)⟩
    | add_one β ih =>
      intro hβ1
      have hβ : β < κ := (Order.succ_eq_add_one β ▸ Order.lt_succ β).trans hβ1
      have hcntβ := (ih hβ).1
      have hFβ1 : F (β + 1) = (stepSub β hβ (F β) hcntβ).1 := by
        dsimp only [F]; rw [Ordinal.limitRecOn_add_one]
        change (if h : β < κ then
          if hc : ∃ S : Set (F β), S.Countable ∧ Submodule.span R S = ⊤ then
            (stepSub β h (F β) hc).1 else F β else F β) = _
        simp only [hβ, hcntβ, dite_true]; rfl
      rw [hFβ1]
      exact (stepSub β hβ (F β) hcntβ).2.2.2
    | limit α hlim ih =>
      intro hα
      have hα_ω1 : α < ω₁ := lt_of_lt_of_le hα hκ_le
      have _ : Countable {β : Ordinal.{v} // β < α} :=
        (Cardinal.countable_Iio_of_lt_omega_one hα_ω1).to_subtype
      have hFα_eq : F α = ⨆ β < α, F β := hFlim hα.le hlim
      have _ : Nonempty {β : Ordinal.{v} // β < α} := ⟨⟨0, hlim.pos⟩⟩
      have hquot_flat : Module.Flat R (M ⧸ F α) := by
        rw [hFα_eq, show (⨆ β < α, F β) = ⨆ x : {β : Ordinal.{v} // β < α}, F x.1 by
          simp [iSup_subtype]]
        exact flat_quotient_iSup_of_directed (fun x : {β : Ordinal.{v} // β < α} ↦ F x.1)
          (fun a b hab ↦ hF_mono hab) fun x ↦ (ih x.1 x.2 (x.2.trans hα)).2.2
      have hFα_cnt : ∃ S : Set (F α), S.Countable ∧ Submodule.span R S = ⊤ := by
        choose Sβ hSβ_cnt hSβ_span using
          fun x : {β : Ordinal.{v} // β < α} ↦ (ih x.1 x.2 (x.2.trans hα)).1
        let incl (x : {β : Ordinal.{v} // β < α}) : F x.1 →ₗ[R] F α :=
          Submodule.inclusion (hFα_eq ▸ le_iSup₂_of_le x.1 x.2 le_rfl)
        let S : Set (F α) := ⋃ x : {β : Ordinal.{v} // β < α}, incl x '' Sβ x
        have hS_cnt : S.Countable :=
          Set.countable_iUnion fun x ↦ (hSβ_cnt x).image (incl x)
        have hS_span : Submodule.span R S = ⊤ := by
          rw [eq_top_iff]
          intro ⟨m, hm⟩ _
          have hm_map : m ∈ (Submodule.span R S).map (F α).subtype := by
            have hm' : m ∈ ⨆ β < α, F β := hFα_eq ▸ hm
            refine IsConcreteLE.le_iff.mp (iSup₂_le fun β hβ ↦ ?_) hm'
            intro y hy
            let x : {β : Ordinal.{v} // β < α} := ⟨β, hβ⟩
            have hy_top : (⟨y, hy⟩ : F x.1) ∈ Submodule.span R (Sβ x) :=
              hSβ_span x ▸ Submodule.mem_top
            have hy_map := Submodule.apply_mem_span_image_of_mem_span
              ((F α).subtype.comp (incl x)) hy_top
            change y ∈ Submodule.span R (((F α).subtype.comp (incl x)) '' Sβ x) at hy_map
            rw [Submodule.map_span]
            refine Submodule.span_mono ?_ hy_map
            rintro _ ⟨z, hz, rfl⟩
            exact ⟨incl x z, Set.mem_iUnion.mpr ⟨x, z, hz, rfl⟩, rfl⟩
          obtain ⟨⟨m', hm'⟩, hm'_span, hmm'⟩ := hm_map
          obtain rfl : m' = m := hmm'
          exact hm'_span
        exact ⟨S, hS_cnt, hS_span⟩
      have hFα_flat : Module.Flat R (F α) :=
        Module.HasFlatDimensionLE.of_exact_left (n := 0) (F α).injective_subtype
          (F α).mkQ_surjective (LinearMap.exact_subtype_mkQ (F α))
          (Module.hasFlatDimensionLE_zero_of_flat (R := R))
          (Module.hasFlatDimensionLE_of_le (Nat.zero_le 1)
            (Module.hasFlatDimensionLE_zero_of_flat (R := R) (M := M ⧸ F α)))
      have hFα_proj : Module.Projective R (F α) :=
        projective_of_countable_pure_submodule hinj (F α) hFα_cnt hFα_flat hquot_flat
      exact ⟨hFα_cnt, hFα_proj, hquot_flat⟩
  have hFtop : F κ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨x, rfl⟩ := henumM z
    have hβ : (Ordinal.ToType.toOrd x).1 < κ := (Ordinal.ToType.toOrd x).2
    have hβ1 : (Ordinal.ToType.toOrd x).1 + 1 ≤ κ :=
      Order.succ_eq_add_one (Ordinal.ToType.toOrd x).1 ▸ Order.succ_le_of_lt hβ
    have hcntβ := (hFgood _ hβ).1
    have hFβ1 : F ((Ordinal.ToType.toOrd x).1 + 1) = (stepSub _ hβ _ hcntβ).1 := by
      dsimp only [F]; rw [Ordinal.limitRecOn_add_one]
      change (if h : (Ordinal.ToType.toOrd x).1 < κ then
        if hc : ∃ S : Set (F (Ordinal.ToType.toOrd x).1),
            S.Countable ∧ Submodule.span R S = ⊤ then
          (stepSub _ h _ hc).1 else _ else _) = _
      simp only [hβ, hcntβ, dite_true]; rfl
    have hmem : enumM x ∈ F ((Ordinal.ToType.toOrd x).1 + 1) := by
      have hx_eq : enumM x = enumM (Ordinal.ToType.mk (Ordinal.ToType.toOrd x)) := by
        rw [OrderIso.apply_symm_apply]
      rw [hx_eq, hFβ1]
      exact (stepSub _ hβ _ hcntβ).2.2.1
    exact hF_mono hβ1 hmem
  refine ModuleCat.hasProjectiveDimensionLE_of_smooth_filtration F hF_mono hF0 hFlim hFtop 1
    fun α hα ↦ ?_
  have hcntα := (hFgood α hα).1
  have hprojα : Module.Projective R (F α) := (hFgood α hα).2.1
  have hFα1 : F (α + 1) = (stepSub α hα (F α) hcntα).1 := by
    dsimp only [F]; rw [Ordinal.limitRecOn_add_one]
    change (if h : α < κ then
      if hc : ∃ S : Set (F α), S.Countable ∧ Submodule.span R S = ⊤ then
        (stepSub α h (F α) hc).1 else F α else F α) = _
    simp only [hα, hcntα, dite_true]; rfl
  have _ : Module.Projective R (F (α + 1)) := hFα1 ▸ (stepSub α hα (F α) hcntα).2.2.2.2.1
  let Ksub := (F α).comap (F (α + 1)).subtype
  let π : F (α + 1) →ₗ[R] (F (α + 1) ⧸ Ksub) := Ksub.mkQ
  rw [π.hasProjectiveDimensionLE_succ_iff_ker Ksub.mkQ_surjective 0]
  have hle : F α ≤ F (α + 1) := hF_mono (Order.succ_eq_add_one α ▸ Order.le_succ α)
  let eKer : F α ≃ₗ[R] LinearMap.ker π :=
    { toFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, (Submodule.Quotient.mk_eq_zero Ksub).mpr y.2⟩
      invFun := fun z ↦ ⟨z.1.1, (Submodule.Quotient.mk_eq_zero Ksub).mp z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : Module.Projective R (LinearMap.ker π) := Module.Projective.of_equiv' eKer
  have _ : Projective (ModuleCat.of R (LinearMap.ker π)) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R (LinearMap.ker π))
  exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance

end AlephOneBound

/-! ### 5. Sharpness and non-vacuity witnesses -/

section NonVacuity

open Cardinal
open scoped Ordinal

/-- Over `ℤ`, the countable flat module `ℚ` has projective dimension at most `1`. -/
theorem ModuleCat.hasProjectiveDimensionLE_int_rat_one :
    HasProjectiveDimensionLE (ModuleCat.of ℤ ℚ) 1 :=
  inferInstance

/-- Over `ℤ`, the countable flat module `ℚ` does not have projective dimension `0`. -/
theorem ModuleCat.not_hasProjectiveDimensionLE_int_rat_zero :
    ¬ HasProjectiveDimensionLE (ModuleCat.of ℤ ℚ) 0 := by
  intro h0
  have hproj : Projective (ModuleCat.of ℤ ℚ) :=
    (projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of ℤ ℚ)).mpr h0
  have hmod : Module.Projective ℤ ℚ :=
    (IsProjective.iff_projective (R := ℤ) ℚ).mpr hproj
  exact Module.not_projective_int_rat hmod

/-- **Sharpness witness**: although `ℚ` is a countable flat `ℤ`-module, `Module.tensorPiMap ℚ Q`
fails to be injective for some family `Q : ι → Type` (`ι : Type`), showing that the Mittag–Leffler
hypothesis in
`ModuleCat.hasProjectiveDimensionLE_zero_of_countable_of_flat_of_tensorPiMap_injective` cannot be
omitted. -/
theorem Module.exists_not_injective_tensorPiMap_int_rat :
    ∃ (ι : Type) (Q : ι → Type) (_ : ∀ i, AddCommGroup (Q i)) (_ : ∀ i, Module ℤ (Q i)),
      ¬ Function.Injective (Module.tensorPiMap (R := ℤ) ℚ Q) := by
  by_contra h
  push Not at h
  have _ : Module.Flat ℤ ℚ := Module.flat_int_rat
  exact ModuleCat.not_hasProjectiveDimensionLE_int_rat_zero
    (ModuleCat.hasProjectiveDimensionLE_zero_of_countable_of_flat_of_tensorPiMap_injective
      fun ι Q _ _ ↦ h ι Q _ _)

/-- **Uncountable non-vacuity witness**: the free `ℤ`-module `(ω₁ : Ordinal.{0}).ToType →₀ ℤ`
has cardinality `ℵ₁`, is flat, satisfies `Module.tensorPiMap` injectivity for every family `Q`,
and satisfies `HasProjectiveDimensionLE ... 1` via
`ModuleCat.hasProjectiveDimensionLE_one_of_card_le_aleph_one_of_flat_of_tensorPiMap_injective`. -/
theorem ModuleCat.hasProjectiveDimensionLE_int_omega_one_finsupp_one :
    HasProjectiveDimensionLE (ModuleCat.of ℤ ((ω₁ : Ordinal.{0}).ToType →₀ ℤ)) 1 := by
  have hinf : Infinite (ω₁ : Ordinal.{0}).ToType := by
    rw [← Cardinal.aleph0_le_mk_iff, Cardinal.mk_toType, Ordinal.card_omega]
    exact Cardinal.aleph0_le_aleph 1
  have hcard : #((ω₁ : Ordinal.{0}).ToType →₀ ℤ) ≤ Cardinal.aleph 1 := by
    rw [Cardinal.mk_finsupp_of_infinite, Cardinal.mk_toType, Ordinal.card_omega, Cardinal.mk_int]
    exact max_le le_rfl (Cardinal.aleph0_le_aleph 1)
  have _ : Module.Flat ℤ ((ω₁ : Ordinal.{0}).ToType →₀ ℤ) :=
    Module.Flat.finsupp (ω₁ : Ordinal.{0}).ToType
  exact ModuleCat.hasProjectiveDimensionLE_one_of_card_le_aleph_one_of_flat_of_tensorPiMap_injective
    hcard fun ι Q _ _ ↦ Module.tensorPiMap_injective_of_finsupp Q

end NonVacuity
