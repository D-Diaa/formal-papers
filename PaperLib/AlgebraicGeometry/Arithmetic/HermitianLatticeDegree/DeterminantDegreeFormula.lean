/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ExactCovolumeScaling
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.HermitianTensorExterior

import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.LatticeEulerDegree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Determinant Line Bundle Degree, Steinitz Splitting, and Tensor Product Formulas

This module develops the rank, Steinitz normal form, determinant line bundle covolume and degree,
and tensor product degree and slope formulas for adelic Hermitian lattices over number fields,
under standard Lean axioms:

* **Ranks of multilinear operations**: `rank_tensorProd`, `rank_exteriorPower`, and
  `rank_detBundle` (valid in all ranks including rank zero).
* **Steinitz direct-sum-of-ideals normal form**: `exists_equiv_smulFractionalIdeal_lattice`
  identifies any `HermitianLattice K V` with a direct sum of invertible fractional ideals in
  `Fin E.rank → K`.
* **Determinant line bundle degree formula**: `covolume_detBundle`, `chiHat_detBundle`, and
  `arakelovDeg_detBundle`.
* **Tensor product degree and slope formulas**: `covolume_tensorProd`, `chiHat_tensorProd`,
  `arakelovDeg_tensorProd`, and `muHat_tensorProd`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.rank_tensorProd`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.rank_exteriorPower`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.rank_detBundle`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.exists_equiv_smulFractionalIdeal_lattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.exists_equiv_pi_lattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_of_lattice_eq_pi`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_detBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.chiHat_detBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_detBundle`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_tensorProd`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_tensorProd`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.chiHat_tensorProd`, and
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.muHat_tensorProd`.

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

noncomputable section

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped ComplexConjugate Kronecker Pointwise RealInnerProductSpace TensorProduct
open scoped nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian

namespace HermitianLattice

section RankFormulas

variable {K V V₁ V₂ : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
variable [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]

/-- Rank of the tensor product of two adelic Hermitian lattices:
$\mathrm{rk}(\overline{E}_1 \otimes \overline{E}_2) =
\mathrm{rk}(\overline{E}_1) \cdot \mathrm{rk}(\overline{E}_2)$. -/
@[simp]
theorem rank_tensorProd (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.tensorProd E₂).rank = E₁.rank * E₂.rank := by
  have _ : FiniteDimensional K V₁ := Module.Finite.of_isFullLattice E₁.lattice
  have _ : FiniteDimensional K V₂ := Module.Finite.of_isFullLattice E₂.lattice
  rw [rank_def, rank_def, rank_def, Module.finrank_tensorProduct]

/-- Rank of the $k$-th exterior power of an adelic Hermitian lattice:
$\mathrm{rk}(\bigwedge^k \overline{E}) = \binom{\mathrm{rk}(\overline{E})}{k}$. -/
@[simp]
theorem rank_exteriorPower (E : HermitianLattice K V) (k : ℕ) :
    (E.exteriorPower k).rank = Nat.choose E.rank k := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [rank_def, rank_def, _root_.exteriorPower.finrank_eq]

/-- Rank of the determinant line bundle $\det \overline{E}$:
$\mathrm{rk}(\det \overline{E}) = 1$ in all ranks, including rank $0$. -/
@[simp]
theorem rank_detBundle (E : HermitianLattice K V) :
    E.detBundle.rank = 1 := by
  rw [detBundle_def, rank_exteriorPower, rank_def, Nat.choose_self]

end RankFormulas

section MetricHelpers

variable {K V V₁ V₂ : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

private lemma exteriorPower_placeNorm_ιMulti_of_isReal [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) (n : ℕ)
    {w : InfinitePlace K} (hw : w.IsReal) (v : Fin n → V) :
    (E.exteriorPower n).placeNorm w (_root_.exteriorPower.ιMulti K n v) ^ 2 =
      (Matrix.gram ℝ (fun i ↦
        ArchRealFiber.of (M := E.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] v i))).det := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [placeNorm_of_isReal _ hw, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
    ArchRealFiber.inner_of_eq, exteriorPower_metric, HermitianMetric.exteriorPower_realCore_inner,
    placeFiberExteriorPower_tmul_ιMulti, ScalarLift.val_one, one_smul,
    LinearEquiv.exteriorPower_apply_ιMulti]
  simp only [Function.comp_def, ArchRealFiber.linearEquiv_symm_apply]
  rw [_root_.exteriorPower.inner_ιMulti_self]

private lemma exteriorPower_placeNorm_ιMulti_of_isComplex [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) (n : ℕ)
    {w : InfinitePlace K} (hw : w.IsComplex) (v : Fin n → V) :
    (E.exteriorPower n).placeNorm w (_root_.exteriorPower.ιMulti K n v) ^ 2 =
      RCLike.re (Matrix.gram ℂ (fun i ↦
        ArchComplexFiber.of (M := E.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] v i))).det := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [placeNorm_of_isComplex _ hw, norm_sq_eq_re_inner (𝕜 := ℂ),
    ArchComplexFiber.inner_of_eq, exteriorPower_metric,
    HermitianMetric.exteriorPower_complexCore_inner, placeFiberExteriorPower_tmul_ιMulti,
    ScalarLift.val_one, one_smul, LinearEquiv.exteriorPower_apply_ιMulti]
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), _root_.exteriorPower.norm_ιMulti_sq_complex]
  simp only [RCLike.re_to_complex]
  congr 2; ext i j
  simp only [Matrix.gram_apply, Function.comp_apply]
  rw [ArchComplexFiber.linearEquiv_symm_apply, ArchComplexFiber.linearEquiv_symm_apply]

end MetricHelpers

section SteinitzNormalForm

variable {K : Type*} [Field K] [NumberField K]

private lemma exists_fractionalIdeal_eq_lattice (L : Submodule (𝓞 K) K) [L.IsFullLattice K] :
    ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (J : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule = L := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : L.IsFullLattice K).fg
  have hrep : ∀ x : K, ∃ a : 𝓞 K, ∃ b : (𝓞 K)⁰,
      (b : 𝓞 K) • x = algebraMap (𝓞 K) K a := fun x ↦ by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    refine ⟨a, ⟨b, hb⟩, ?_⟩
    have hb_ne : algebraMap (𝓞 K) K b ≠ 0 :=
      (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    rw [Algebra.smul_def, ← hab, mul_div_cancel₀ _ hb_ne]
  choose a b hab using hrep
  let d : (𝓞 K)⁰ := ∏ x ∈ s, b x
  have hd : ∀ x ∈ L, ∃ c : 𝓞 K, algebraMap (𝓞 K) K c = (d : 𝓞 K) • x := by
    intro x hx; rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      let q : (𝓞 K)⁰ := ∏ z ∈ s.erase y, b z
      have hd_eq : d = q * b y := (Finset.prod_erase_mul s b hy).symm
      refine ⟨q.1 * a y, ?_⟩
      rw [map_mul, ← hab y, hd_eq, Submonoid.coe_mul, mul_smul, Algebra.smul_def, Algebra.smul_def]
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ hx' hy' =>
      obtain ⟨cx, hcx⟩ := hx'; obtain ⟨cy, hcy⟩ := hy'
      exact ⟨cx + cy, by rw [map_add, smul_add, hcx, hcy]⟩
    | smul r _ _ hx' =>
      obtain ⟨cx, hcx⟩ := hx'
      exact ⟨r * cx, by rw [map_mul, smul_comm, hcx, Algebra.smul_def, Algebra.smul_def]⟩
  let J0 : FractionalIdeal (𝓞 K)⁰ K :=
    ⟨L, (d : 𝓞 K), d.2, fun x hx ↦ let ⟨c, hc⟩ := hd x hx; ⟨c, by rw [hc, Algebra.smul_def]⟩⟩
  have hJ0_ne : J0 ≠ 0 := fun h0 ↦ by
    have hLbot : L = ⊥ :=
      (congrArg FractionalIdeal.coeToSubmodule h0).trans FractionalIdeal.coeToSubmodule_zero
    have h1mem : (1 : K) ∈ Submodule.span K (L : Set K) :=
      (inferInstance : L.IsFullLattice K).span_eq_top ▸ Submodule.mem_top
    have hbot1 : (1 : K) ∈ (⊥ : Submodule K K) :=
      (Submodule.span_le.mpr fun x hx ↦ by
        rw [hLbot, SetLike.mem_coe, Submodule.mem_bot] at hx
        exact hx ▸ SetLike.mem_coe.mpr (Submodule.zero_mem _)) h1mem
    rw [Submodule.mem_bot] at hbot1; exact one_ne_zero hbot1
  exact ⟨Units.mk0 J0 hJ0_ne, rfl⟩

private lemma exists_equiv_smulFractionalIdeal_lattice_aux :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
      [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V),
      E.rank = n →
      ∃ (e : (Fin n → K) ≃ₗ[K] V) (J : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ),
        ∀ x : Fin n → K, e x ∈ E.lattice ↔ ∀ i, x i ∈ (J i : FractionalIdeal (𝓞 K)⁰ K)
  | 0, V, _, _, _, _, E, hrk => by
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have _ : Subsingleton V := (Module.finrank_zero_iff (R := K)).mp (by rwa [rank_def] at hrk)
    let e : (Fin 0 → K) ≃ₗ[K] V :=
      { toFun := 0, invFun := 0, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp, left_inv := fun _ ↦ Subsingleton.elim _ _,
        right_inv := fun _ ↦ Subsingleton.elim _ _ }
    refine ⟨e, Fin.elim0, fun x ↦ ?_⟩
    simp only [Fin.forall_fin_zero]
    exact ⟨fun _ ↦ True.intro, fun _ ↦ by rw [Subsingleton.elim (e x) 0]; exact E.lattice.zero_mem⟩
  | n + 1, V, _, _, _, _, E, hrk => by
    classical
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have hdim : Module.finrank K V = n + 1 := by rwa [rank_def] at hrk
    let b := Module.finBasisOfFinrankEq K V hdim; let v₀ : V := b 0
    have hv₀ : v₀ ≠ 0 := b.ne_zero 0
    let U : Submodule K V := K ∙ v₀
    have hQ_rk : (E.quotient U).rank = n := by
      have hU_dim : Module.finrank K U = 1 := finrank_span_singleton hv₀
      have hadd := Submodule.finrank_quotient_add_finrank U
      rw [rank_def]; omega
    obtain ⟨eQ, JQ, hQ_iff⟩ := exists_equiv_smulFractionalIdeal_lattice_aux n (E.quotient U) hQ_rk
    let eU : K ≃ₗ[K] U := LinearEquiv.toSpanNonzeroSingleton K V v₀ hv₀
    let LU : Submodule (𝓞 K) K :=
      (E.subspace U).lattice.comap (eU.toLinearMap.restrictScalars (𝓞 K))
    have _ : LU.IsFullLattice K :=
      Submodule.isFullLattice_comap (E.subspace U).lattice eU.toLinearMap eU.injective
    obtain ⟨J₀, hJ₀⟩ := exists_fractionalIdeal_eq_lattice LU
    obtain ⟨π, hπu, hπL⟩ := E.exists_subspace_retraction U
    let s₀ : V →ₗ[K] V := LinearMap.id - U.subtype.comp π
    have hs₀_ker : U ≤ LinearMap.ker s₀ := fun u hu ↦ by
      rw [LinearMap.mem_ker]; simp [s₀, hπu ⟨u, hu⟩]
    let s : (V ⧸ U) →ₗ[K] V := U.liftQ s₀ hs₀_ker
    have hs_mkQ (q : V ⧸ U) : U.mkQ (s q) = q := by
      induction q using Submodule.Quotient.induction_on with | H _ => simp [s, s₀]
    have hπ_s (q : V ⧸ U) : π (s q) = 0 := by
      induction q using Submodule.Quotient.induction_on with | H _ => simp [s, s₀, hπu]
    have hs_mem (q : V ⧸ U) (hq : q ∈ (E.quotient U).lattice) : s q ∈ E.lattice := by
      obtain ⟨v, hv, rfl⟩ := (E.mem_quotient_lattice U q).mp hq
      exact E.lattice.sub_mem hv ((E.mem_subspace_lattice U _).mp (hπL v hv))
    let ψ : (U × (V ⧸ U)) ≃ₗ[K] V :=
      { toFun := fun p ↦ (p.1 : V) + s p.2, invFun := fun v ↦ (π v, U.mkQ v)
        map_add' := fun _ _ ↦ by simp [map_add]; abel
        map_smul' := fun _ _ ↦ by simp [map_smul]
        left_inv := fun ⟨u, _⟩ ↦ Prod.ext (by simp [map_add, hπu, hπ_s]) (by
          dsimp only; rw [map_add, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero U).mpr u.2, zero_add, hs_mkQ])
        right_inv := fun v ↦ by simp [s, s₀] }
    let eSplit : (Fin (n + 1) → K) ≃ₗ[K] (K × (Fin n → K)) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let e : (Fin (n + 1) → K) ≃ₗ[K] V := (eSplit.trans (eU.prodCongr eQ)).trans ψ
    let J : Fin (n + 1) → (FractionalIdeal (𝓞 K)⁰ K)ˣ := Fin.cons J₀ JQ
    refine ⟨e, J, fun x ↦ ?_⟩
    rw [Fin.forall_fin_succ]
    have h0_iff : x 0 ∈ (J 0 : FractionalIdeal (𝓞 K)⁰ K) ↔ eU (x 0) ∈ (E.subspace U).lattice := by
      change x 0 ∈ (J₀ : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule ↔ _; rw [hJ₀]; rfl
    have hsucc_iff : (∀ i : Fin n, x i.succ ∈ (J i.succ : FractionalIdeal (𝓞 K)⁰ K)) ↔
        eQ (fun i ↦ x i.succ) ∈ (E.quotient U).lattice := by
      simpa [J] using (hQ_iff (fun i ↦ x i.succ)).symm
    rw [h0_iff, hsucc_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨hU, hQ⟩ ↦ ?_⟩
    · have hpair : ψ.symm (e x) = (eU (x 0), eQ (fun i ↦ x i.succ)) := ψ.symm_apply_apply _
      have h1 : π (e x) = eU (x 0) := congrArg Prod.fst hpair
      have h2 : U.mkQ (e x) = eQ (fun i ↦ x i.succ) := congrArg Prod.snd hpair
      exact ⟨h1 ▸ hπL _ hx, h2 ▸ (E.mem_quotient_lattice U _).mpr ⟨e x, hx, rfl⟩⟩
    · exact E.lattice.add_mem ((E.mem_subspace_lattice U _).mp hU) (hs_mem _ hQ)

/-- **Steinitz direct-sum-of-ideals normal form**: every adelic Hermitian lattice
$\overline{E}$ of rank $n$ admits a $K$-linear equivalence
$e : K^n \xrightarrow{\sim} V$ and invertible fractional ideals $J_1, \dots, J_n$ identifying
$\Lambda = e(\bigoplus_{i=1}^n J_i)$. -/
theorem exists_equiv_smulFractionalIdeal_lattice {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) :
    ∃ (e : (Fin E.rank → K) ≃ₗ[K] V) (J : Fin E.rank → (FractionalIdeal (𝓞 K)⁰ K)ˣ),
      ∀ x : Fin E.rank → K, e x ∈ E.lattice ↔ ∀ i, x i ∈ (J i : FractionalIdeal (𝓞 K)⁰ K) :=
  exists_equiv_smulFractionalIdeal_lattice_aux E.rank E rfl

/-- Equivalent formulation of `exists_equiv_smulFractionalIdeal_lattice` as a submodule equality
$(e^*\overline{E}).\mathrm{lattice} = \prod_i J_i$. -/
theorem exists_equiv_pi_lattice {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) :
    ∃ (e : (Fin E.rank → K) ≃ₗ[K] V) (J : Fin E.rank → (FractionalIdeal (𝓞 K)⁰ K)ˣ),
      (E.comapEquiv e).lattice =
        Submodule.pi Set.univ (fun i ↦ (J i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule) := by
  obtain ⟨e, J, h⟩ := E.exists_equiv_smulFractionalIdeal_lattice
  refine ⟨e, J, ?_⟩
  ext x; rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, Submodule.mem_pi]
  simp only [Set.mem_univ, forall_const, FractionalIdeal.mem_coeToSubmodule]; exact h x

end SteinitzNormalForm

section MasterCovolume

variable {K : Type*} [Field K] [NumberField K]

private lemma finrank_archComplexFiber {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (M : HermitianMetric K V)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    Module.finrank ℂ (ArchComplexFiber M w) = Module.finrank K V :=
  (ArchComplexFiber.linearEquiv M w).finrank_eq.trans (finrank_placeFiber (φ := w.1.embedding))

private noncomputable def weightedComplexToArch {V : Type*} [AddCommGroup V] [Module K V]
    (M : HermitianMetric K V) (w : {w : InfinitePlace K // w.IsComplex}) :
    WeightedComplexFiber M w ≃ₗ[ℝ] ArchComplexFiber M w where
  toFun x := ArchComplexFiber.of x.val; invFun x := WeightedComplexFiber.of x.val
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' r x := by
    have h := (LinearEquiv.restrictScalars ℝ (ArchComplexFiber.linearEquiv M w).symm).map_smul r
      x.val
    simp only [LinearEquiv.restrictScalars_apply, ArchComplexFiber.linearEquiv_symm_apply] at h
    exact h

private lemma weightedComplexToArch_of {V : Type*} [AddCommGroup V] [Module K V]
    (M : HermitianMetric K V) (w : {w : InfinitePlace K // w.IsComplex})
    (z : PlaceFiber w.1.embedding V) :
    weightedComplexToArch M w (WeightedComplexFiber.of z) = ArchComplexFiber.of z := rfl

private lemma weightedComplexToArch_symm_of {V : Type*} [AddCommGroup V] [Module K V]
    (M : HermitianMetric K V) (w : {w : InfinitePlace K // w.IsComplex})
    (z : PlaceFiber w.1.embedding V) :
    (weightedComplexToArch M w).symm (ArchComplexFiber.of z) = WeightedComplexFiber.of z := rfl

private lemma covolume_mul_detBundle_placeNorm_eq {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E₁ E₂ : HermitianLattice K V)
    (hl : E₁.lattice = E₂.lattice) (b : Basis (Fin (Module.finrank K V)) K V) :
    E₂.covolume * (∏ w : InfinitePlace K, E₁.detBundle.placeNorm w
        (_root_.exteriorPower.ιMulti K (Module.finrank K V) b) ^ w.mult) =
      E₁.covolume * (∏ w : InfinitePlace K, E₂.detBundle.placeNorm w
        (_root_.exteriorPower.ιMulti K (Module.finrank K V) b) ^ w.mult) := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E₁.lattice
  let _ : Fintype {w : InfinitePlace K // w.IsReal} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let n : ℕ := Module.finrank K V
  let u₁ (w) : OrthonormalBasis (Fin n) ℝ (ArchRealFiber E₁.metric w) :=
    (stdOrthonormalBasis ℝ _).reindex (finCongr
      ((ArchRealFiber.linearEquiv E₁.metric w).finrank_eq.trans
        (finrank_placeFiber (φ := w.1.embedding_of_isReal w.2))))
  let u₂ (w) : OrthonormalBasis (Fin n) ℝ (ArchRealFiber E₂.metric w) :=
    (stdOrthonormalBasis ℝ _).reindex (finCongr
      ((ArchRealFiber.linearEquiv E₂.metric w).finrank_eq.trans
        (finrank_placeFiber (φ := w.1.embedding_of_isReal w.2))))
  let v₁ (w) : OrthonormalBasis (Fin n) ℂ (ArchComplexFiber E₁.metric w) :=
    (stdOrthonormalBasis ℂ _).reindex (finCongr (finrank_archComplexFiber E₁.metric w))
  let v₂ (w) : OrthonormalBasis (Fin n) ℂ (ArchComplexFiber E₂.metric w) :=
    (stdOrthonormalBasis ℂ _).reindex (finCongr (finrank_archComplexFiber E₂.metric w))
  let T_real (w) := (u₁ w).equiv (u₂ w) (Equiv.refl (Fin n))
  let T_cplx (w) := (v₁ w).equiv (v₂ w) (Equiv.refl (Fin n))
  let T_wc (w : {w : InfinitePlace K // w.IsComplex}) :
      WeightedComplexFiber E₁.metric w ≃ₗᵢ[ℝ] WeightedComplexFiber E₂.metric w :=
    let lin := (weightedComplexToArch E₁.metric w).trans
      ((LinearEquiv.restrictScalars ℝ (T_cplx w).toLinearEquiv).trans
        (weightedComplexToArch E₂.metric w).symm)
    { toLinearEquiv := lin
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WeightedComplexFiber.norm_of_sq_eq,
          WeightedComplexFiber.norm_of_sq_eq]
        change 2 * ‖T_cplx w (weightedComplexToArch E₁.metric w x)‖ ^ 2 =
          2 * ‖weightedComplexToArch E₁.metric w x‖ ^ 2
        rw [(T_cplx w).norm_map] }
  let D_real (w) := ((ArchRealFiber.linearEquiv E₁.metric w).trans
    (ArchRealFiber.linearEquiv E₂.metric w).symm).trans (T_real w).symm.toLinearEquiv
  let D_cplx (w) := ((ArchComplexFiber.linearEquiv E₁.metric w).trans
    (ArchComplexFiber.linearEquiv E₂.metric w).symm).trans (T_cplx w).symm.toLinearEquiv
  let D_wc (w) := (weightedComplexToArch E₁.metric w).trans
    ((LinearEquiv.restrictScalars ℝ (D_cplx w)).trans (weightedComplexToArch E₁.metric w).symm)
  let Ψ : ambientArchSpace E₁.metric ≃ₗᵢ[ℝ] ambientArchSpace E₂.metric :=
    { toFun := fun z ↦ ⟨fun w ↦ T_real w (z.realPart w), fun w ↦ T_wc w (z.complexPart w)⟩
      invFun := fun z ↦
        ⟨fun w ↦ (T_real w).symm (z.realPart w), fun w ↦ (T_wc w).symm (z.complexPart w)⟩
      map_add' := fun _ _ ↦ ambientArchSpace.ext
        (funext fun _ ↦ map_add _ _ _) (funext fun _ ↦ map_add _ _ _)
      map_smul' := fun _ _ ↦ ambientArchSpace.ext
        (funext fun w ↦ (T_real w).map_smul _ _) (funext fun w ↦ (T_wc w).map_smul _ _)
      left_inv := fun _ ↦ ambientArchSpace.ext
        (funext fun w ↦ (T_real w).symm_apply_apply _) (funext fun w ↦ (T_wc w).symm_apply_apply _)
      right_inv := fun _ ↦ ambientArchSpace.ext
        (funext fun w ↦ (T_real w).apply_symm_apply _) (funext fun w ↦ (T_wc w).apply_symm_apply _)
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq,
          ambientArchSpace.norm_sq_eq]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ ↦ by simp [(T_real w).norm_map])
          (Finset.sum_congr rfl fun w _ ↦ by simp [(T_wc w).norm_map]) }
  let D_lin : ambientArchSpace E₁.metric ≃ₗ[ℝ] ambientArchSpace E₁.metric :=
    { toFun := fun z ↦ ⟨fun w ↦ D_real w (z.realPart w), fun w ↦ D_wc w (z.complexPart w)⟩
      invFun := fun z ↦
        ⟨fun w ↦ (D_real w).symm (z.realPart w), fun w ↦ (D_wc w).symm (z.complexPart w)⟩
      map_add' := fun _ _ ↦ ambientArchSpace.ext
        (funext fun _ ↦ map_add _ _ _) (funext fun _ ↦ map_add _ _ _)
      map_smul' := fun _ _ ↦ ambientArchSpace.ext
        (funext fun w ↦ (D_real w).map_smul _ _) (funext fun w ↦ (D_wc w).map_smul _ _)
      left_inv := fun _ ↦ ambientArchSpace.ext
        (funext fun w ↦ (D_real w).symm_apply_apply _) (funext fun w ↦ (D_wc w).symm_apply_apply _)
      right_inv := fun _ ↦ ambientArchSpace.ext
        (funext fun w ↦ (D_real w).apply_symm_apply _)
        (funext fun w ↦ (D_wc w).apply_symm_apply _) }
  let D : ambientArchSpace E₁.metric ≃L[ℝ] ambientArchSpace E₁.metric :=
    { toLinearEquiv := D_lin
      continuous_toFun := D_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := D_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hΨD : ∀ v : V, Ψ (D (E₁.archEmbed v)) = E₂.archEmbed v := fun v ↦ by
    refine ambientArchSpace.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
    · change T_real w (D_real w ((E₁.archEmbed v).realPart w)) = (E₂.archEmbed v).realPart w
      rw [archEmbed_realPart, archEmbed_realPart]; dsimp only [D_real]
      simp only [LinearEquiv.trans_apply, ArchRealFiber.linearEquiv_apply,
        ArchRealFiber.linearEquiv_symm_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.apply_symm_apply]
    · change T_wc w (D_wc w ((E₁.archEmbed v).complexPart w)) = (E₂.archEmbed v).complexPart w
      rw [archEmbed_complexPart, archEmbed_complexPart]
      have hD_wc : D_wc w (WeightedComplexFiber.of ((1 : _) ⊗ₜ[K] v)) =
          (weightedComplexToArch E₁.metric w).symm
            ((T_cplx w).symm (ArchComplexFiber.of ((1 : _) ⊗ₜ[K] v))) := by
        dsimp only [D_wc, D_cplx]
        simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
          weightedComplexToArch_of, ArchComplexFiber.linearEquiv_apply,
          ArchComplexFiber.linearEquiv_symm_apply]; rfl
      rw [hD_wc]; dsimp only [T_wc]
      simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.restrictScalars_apply,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
        weightedComplexToArch_symm_of]
  have hlat_comap : E₁.realLattice = ZLattice.comap ℝ (ZLattice.comap ℝ E₂.realLattice
      Ψ.toContinuousLinearEquiv.toLinearMap) D.toLinearMap := by
    ext z; rw [mem_realLattice, ← SetLike.mem_coe, ZLattice.coe_comap, ZLattice.coe_comap,
      Set.mem_preimage, Set.mem_preimage, SetLike.mem_coe, mem_realLattice]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hl ▸ hv, h ▸ (hΨD v).symm⟩,
      fun ⟨v, hv, h⟩ ↦ ⟨v, hl.symm ▸ hv, D.injective (Ψ.injective ((hΨD v).trans h))⟩⟩
  have hcov_rel : E₁.covolume = |LinearMap.det D.toLinearMap|⁻¹ * E₂.covolume := by
    rw [covolume_def, covolume_def, hlat_comap, ambientVolume_def, ambientVolume_def,
      ZLattice.covolume_comap_continuousLinearEquiv
        (ZLattice.comap ℝ E₂.realLattice Ψ.toContinuousLinearEquiv.toLinearMap) D volume,
      ZLattice.covolume_comap _ volume volume Ψ.measurePreserving]
  have hdet_D_ne : LinearMap.det D.toLinearMap ≠ 0 := (LinearMap.isUnit_det _
    ⟨⟨D_lin.toLinearMap, D_lin.symm.toLinearMap, D_lin.comp_symm, D_lin.symm_comp⟩, rfl⟩).ne_zero
  have hcov_eq : E₂.covolume = |LinearMap.det D.toLinearMap| * E₁.covolume := by
    rw [hcov_rel, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hdet_D_ne), one_mul]
  have hdet_D_prod : |LinearMap.det D.toLinearMap| =
      (∏ w : {w : InfinitePlace K // w.IsReal}, |LinearMap.det (D_real w).toLinearMap|) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, |LinearMap.det (D_wc w).toLinearMap|) := by
    let oType := {w : InfinitePlace K // w.IsReal} ⊕ {w : InfinitePlace K // w.IsComplex}
    let fib : oType → Type _ := fun o ↦ match o with
      | .inl w => ArchRealFiber E₁.metric w | .inr w => WeightedComplexFiber E₁.metric w
    let _ : (o : oType) → AddCommGroup (fib o) := fun o ↦ by cases o <;> exact inferInstance
    let _ : (o : oType) → Module ℝ (fib o) := fun o ↦ by cases o <;> exact inferInstance
    let _ : (o : oType) → FiniteDimensional ℝ (fib o) :=
      fun o ↦ by cases o <;> exact inferInstance
    let _ : (o : oType) → Fintype (Free.ChooseBasisIndex ℝ (fib o)) :=
      fun o ↦ by cases o <;> exact inferInstance
    let e0 : ambientArchSpace E₁.metric ≃ₗ[ℝ] (∀ o : oType, fib o) :=
      { toFun := fun z o ↦ match o with | .inl w => z.realPart w | .inr w => z.complexPart w
        invFun := fun f ↦ ⟨fun w ↦ f (.inl w), fun w ↦ f (.inr w)⟩
        map_add' := fun _ _ ↦ funext fun o ↦ by cases o <;> rfl
        map_smul' := fun _ _ ↦ funext fun o ↦ by cases o <;> rfl
        left_inv := fun _ ↦ ambientArchSpace.ext rfl rfl
        right_inv := fun _ ↦ funext fun o ↦ by cases o <;> rfl }
    let b_fib (o : oType) := Free.chooseBasis ℝ (fib o); let b_tot := (Pi.basis b_fib).map e0.symm
    let D_fib : (o : oType) → fib o →ₗ[ℝ] fib o := fun o ↦ match o with
      | .inl w => (D_real w).toLinearMap | .inr w => (D_wc w).toLinearMap
    let M_fib (o : oType) := LinearMap.toMatrix (b_fib o) (b_fib o) (D_fib o)
    have hmat : LinearMap.toMatrix b_tot b_tot D.toLinearMap = Matrix.blockDiagonal' M_fib := by
      ext ⟨o₁, i₁⟩ ⟨o₂, i₂⟩; rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal'_apply]
      have hD_apply : e0 (D.toLinearMap (b_tot ⟨o₂, i₂⟩)) =
          Pi.single o₂ (D_fib o₂ (b_fib o₂ i₂)) := by
        ext o; rcases o₂ with w₂ | w₂ <;> rcases o with w | w
        · by_cases hw : w = w₂
          · subst hw; simp [b_tot, e0, D, D_lin, D_fib, Pi.basis_apply]
          · simp [b_tot, e0, D, D_lin, D_fib, Pi.basis_apply, Pi.single_eq_of_ne
              (show (Sum.inl w : oType) ≠ .inl w₂ from fun h ↦ hw (Sum.inl.inj h))]
        · simp [b_tot, e0, D, D_lin, D_fib, Pi.basis_apply]
        · simp [b_tot, e0, D, D_lin, D_fib, Pi.basis_apply]
        · by_cases hw : w = w₂
          · subst hw; simp [b_tot, e0, D, D_lin, D_fib, Pi.basis_apply]
          · simp [b_tot, e0, D, D_lin, D_fib, Pi.basis_apply, Pi.single_eq_of_ne
              (show (Sum.inr w : oType) ≠ .inr w₂ from fun h ↦ hw (Sum.inr.inj h))]
      have hrepr : b_tot.repr (D.toLinearMap (b_tot ⟨o₂, i₂⟩)) ⟨o₁, i₁⟩ =
          (Pi.basis b_fib).repr (e0 (D.toLinearMap (b_tot ⟨o₂, i₂⟩))) ⟨o₁, i₁⟩ := rfl
      rw [hrepr, hD_apply, Pi.basis_repr]; dsimp only
      split_ifs with h12
      · subst h12; simp [M_fib, LinearMap.toMatrix_apply]
      · simp [Pi.single_eq_of_ne h12]
    have hdet_eq : LinearMap.det D.toLinearMap =
        (∏ w : {w : InfinitePlace K // w.IsReal}, LinearMap.det (D_real w).toLinearMap) *
          (∏ w : {w : InfinitePlace K // w.IsComplex}, LinearMap.det (D_wc w).toLinearMap) := by
      rw [← LinearMap.det_toMatrix b_tot, hmat, Matrix.det_blockDiagonal', Fintype.prod_sum_type]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun w _ ↦ LinearMap.det_toMatrix (b_fib (.inl w)) _)
        (Finset.prod_congr rfl fun w _ ↦ LinearMap.det_toMatrix (b_fib (.inr w)) _)
    rw [hdet_eq, abs_mul, Finset.abs_prod, Finset.abs_prod]
  have hreal_w : ∀ w : {w : InfinitePlace K // w.IsReal}, |LinearMap.det (D_real w).toLinearMap| *
      E₁.detBundle.placeNorm w.1 (_root_.exteriorPower.ιMulti K n b) =
      E₂.detBundle.placeNorm w.1 (_root_.exteriorPower.ιMulti K n b) := fun w ↦ by
    let B₁ (i : Fin n) := ArchRealFiber.of (M := E₁.metric) (w := w) ((1 : _) ⊗ₜ[K] b i)
    let B₂ (i : Fin n) := ArchRealFiber.of (M := E₂.metric) (w := w) ((1 : _) ⊗ₜ[K] b i)
    have hcomp : (D_real w).toLinearMap ∘ B₁ = (T_real w).symm ∘ B₂ := by
      ext1 i; change D_real w (B₁ i) = (T_real w).symm (B₂ i); dsimp only [D_real, B₁, B₂]
      simp only [LinearEquiv.trans_apply, ArchRealFiber.linearEquiv_apply,
        ArchRealFiber.linearEquiv_symm_apply, LinearIsometryEquiv.coe_toLinearEquiv]
    have hnorm_sq := congrArg (fun x : ℝ ↦ ‖x‖ ^ 2)
      (hcomp ▸ (u₁ w).toBasis.det_comp (D_real w).toLinearMap B₁)
    rw [norm_mul, mul_pow] at hnorm_sq
    have hgram₂ : (Matrix.gram ℝ ((T_real w).symm ∘ B₂)).det = (Matrix.gram ℝ B₂).det := by
      congr 1; ext i j; simp [Matrix.gram_apply, (T_real w).symm.inner_map_map]
    have h1 : ‖(u₁ w).toBasis.det B₁‖ ^ 2 =
        E₁.detBundle.placeNorm w.1 (_root_.exteriorPower.ιMulti K n b) ^ 2 := by
      have hg : (Matrix.gram ℝ B₁).det = ‖(u₁ w).toBasis.det B₁‖ ^ 2 := by
        simpa using (u₁ w).det_gram_eq_norm_det_sq B₁
      rw [← hg, detBundle_def]; exact (exteriorPower_placeNorm_ιMulti_of_isReal E₁ n w.2 b).symm
    have h2 : ‖(u₁ w).toBasis.det ((T_real w).symm ∘ B₂)‖ ^ 2 =
        E₂.detBundle.placeNorm w.1 (_root_.exteriorPower.ιMulti K n b) ^ 2 := by
      have hg : (Matrix.gram ℝ ((T_real w).symm ∘ B₂)).det =
          ‖(u₁ w).toBasis.det ((T_real w).symm ∘ B₂)‖ ^ 2 := by
        simpa using (u₁ w).det_gram_eq_norm_det_sq ((T_real w).symm ∘ B₂)
      rw [← hg, hgram₂, detBundle_def]
      exact (exteriorPower_placeNorm_ιMulti_of_isReal E₂ n w.2 b).symm
    rw [h1, h2, Real.norm_eq_abs, ← mul_pow] at hnorm_sq
    exact (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) (placeNorm_nonneg _ _ _))
      (placeNorm_nonneg _ _ _)).mp hnorm_sq.symm
  have hcplx_w : ∀ w : {w : InfinitePlace K // w.IsComplex}, |LinearMap.det (D_wc w).toLinearMap| *
      E₁.detBundle.placeNorm w.1 (_root_.exteriorPower.ιMulti K n b) ^ 2 =
      E₂.detBundle.placeNorm w.1 (_root_.exteriorPower.ιMulti K n b) ^ 2 := fun w ↦ by
    let B₁ (i : Fin n) := ArchComplexFiber.of (M := E₁.metric) (w := w) ((1 : _) ⊗ₜ[K] b i)
    let B₂ (i : Fin n) := ArchComplexFiber.of (M := E₂.metric) (w := w) ((1 : _) ⊗ₜ[K] b i)
    have hcomp : (D_cplx w).toLinearMap ∘ B₁ = (T_cplx w).symm ∘ B₂ := by
      ext1 i; change D_cplx w (B₁ i) = (T_cplx w).symm (B₂ i); dsimp only [D_cplx, B₁, B₂]
      simp only [LinearEquiv.trans_apply, ArchComplexFiber.linearEquiv_apply,
        ArchComplexFiber.linearEquiv_symm_apply, LinearIsometryEquiv.coe_toLinearEquiv]
    have hnorm_sq := congrArg (fun x : ℂ ↦ ‖x‖ ^ 2)
      (hcomp ▸ (v₁ w).toBasis.det_comp (D_cplx w).toLinearMap B₁)
    rw [norm_mul, mul_pow] at hnorm_sq
    have hre1 : RCLike.re (Matrix.gram ℂ B₁).det = ‖(v₁ w).toBasis.det B₁‖ ^ 2 := by
      rw [(v₁ w).det_gram_eq_norm_det_sq B₁]; norm_cast
    have hre2 : RCLike.re (Matrix.gram ℂ ((T_cplx w).symm ∘ B₂)).det =
        ‖(v₁ w).toBasis.det ((T_cplx w).symm ∘ B₂)‖ ^ 2 := by
      rw [(v₁ w).det_gram_eq_norm_det_sq ((T_cplx w).symm ∘ B₂)]; norm_cast
    have hgram₂ : (Matrix.gram ℂ ((T_cplx w).symm ∘ B₂)).det = (Matrix.gram ℂ B₂).det := by
      congr 1; ext i j; simp [Matrix.gram_apply, (T_cplx w).symm.inner_map_map]
    have h1 : ‖(v₁ w).toBasis.det B₁‖ ^ 2 =
        E₁.detBundle.placeNorm w.1 (_root_.exteriorPower.ιMulti K n b) ^ 2 := by
      rw [← hre1, detBundle_def]
      exact (exteriorPower_placeNorm_ιMulti_of_isComplex E₁ n w.2 b).symm
    have h2 : ‖(v₁ w).toBasis.det ((T_cplx w).symm ∘ B₂)‖ ^ 2 =
        E₂.detBundle.placeNorm w.1 (_root_.exteriorPower.ιMulti K n b) ^ 2 := by
      rw [← hre2, hgram₂, detBundle_def]
      exact (exteriorPower_placeNorm_ιMulti_of_isComplex E₂ n w.2 b).symm
    rw [h1, h2] at hnorm_sq
    have hdet_wc : LinearMap.det (D_wc w).toLinearMap =
        ‖LinearMap.det (D_cplx w).toLinearMap‖ ^ 2 := by
      have hlin : (D_wc w).toLinearMap = (weightedComplexToArch E₁.metric w).symm.toLinearMap ∘ₗ
          ((D_cplx w).toLinearMap.restrictScalars ℝ) ∘ₗ
          (weightedComplexToArch E₁.metric w).symm.symm.toLinearMap := by ext x; rfl
      rw [hlin, LinearMap.det_conj ((D_cplx w).toLinearMap.restrictScalars ℝ)
        (weightedComplexToArch E₁.metric w).symm, LinearMap.det_restrictScalars_eq_normSq,
        Complex.normSq_eq_norm_sq]
    rw [hdet_wc, abs_of_nonneg (sq_nonneg _), ← hnorm_sq]
  have hprod_split (f : InfinitePlace K → ℝ) : (∏ w : InfinitePlace K, f w ^ w.mult) =
      (∏ w : {w : InfinitePlace K // w.IsReal}, f w.1) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, f w.1 ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (InfinitePlace K))
      (fun w ↦ w.IsReal)]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Finset.prod_subtype (p := fun w : InfinitePlace K ↦ w.IsReal)
        (Finset.univ.filter _) (fun _ ↦ by simp) (fun w ↦ f w ^ w.mult)]
      exact Finset.prod_congr rfl fun w _ ↦ by rw [InfinitePlace.mult_isReal w, pow_one]
    · rw [Finset.prod_subtype (p := fun w : InfinitePlace K ↦ w.IsComplex)
        (Finset.univ.filter _) (fun _ ↦ by simp [InfinitePlace.not_isReal_iff_isComplex])
        (fun w ↦ f w ^ w.mult)]
      exact Finset.prod_congr rfl fun w _ ↦ by rw [InfinitePlace.mult_isComplex w]
  rw [hcov_eq, mul_assoc, hprod_split, hprod_split, hdet_D_prod]
  let p₁ : InfinitePlace K → ℝ :=
    fun w ↦ E₁.detBundle.placeNorm w (_root_.exteriorPower.ιMulti K n b)
  have hL : ((∏ w : {w : InfinitePlace K // w.IsReal}, |LinearMap.det (D_real w).toLinearMap|) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, |LinearMap.det (D_wc w).toLinearMap|)) *
      (E₁.covolume * ((∏ w : {w : InfinitePlace K // w.IsReal}, p₁ w.1) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, p₁ w.1 ^ 2))) =
      E₁.covolume * ((∏ w : {w : InfinitePlace K // w.IsReal},
          |LinearMap.det (D_real w).toLinearMap| * p₁ w.1) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          |LinearMap.det (D_wc w).toLinearMap| * p₁ w.1 ^ 2)) := by
    simp only [Finset.prod_mul_distrib]; ring
  rw [hL]; exact congrArg (E₁.covolume * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun w _ ↦ hreal_w w) (Finset.prod_congr rfl fun w _ ↦ hcplx_w w))

end MasterCovolume

section PiStandardCovolume

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def finSuccFunEquivProd (n : ℕ) (R : Type*) [Semiring R] :
    (Fin (n + 1) → R) ≃ₗ[R] (R × (Fin n → R)) where
  toFun x := (x 0, fun i ↦ x i.succ)
  invFun p := Fin.cons p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl rfl

private noncomputable def piStandardLattice :
    ∀ (n : ℕ), (Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ) → HermitianLattice K (Fin n → K)
  | 0, _ =>
    let e0 : (Fin 0 → K) ≃ₗ[K] (⊥ : Submodule K K) :=
      { toFun := 0, invFun := 0,
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp,
        left_inv := fun _ ↦ Subsingleton.elim _ _,
        right_inv := fun _ ↦ Subsingleton.elim _ _ }
    ((HermitianLattice.trivial K).subspace (⊥ : Submodule K K)).comapEquiv e0
  | n + 1, J =>
    (((HermitianLattice.trivial K).smulFractionalIdeal (J 0)).orthSum
      (piStandardLattice n (fun i ↦ J i.succ))).comapEquiv (finSuccFunEquivProd n K)

private lemma piStandardLattice_lattice :
    ∀ (n : ℕ) (J : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ),
      (piStandardLattice n J).lattice =
        Submodule.pi Set.univ (fun i ↦ (J i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule)
  | 0, J => by
    ext x; rw [Submodule.mem_pi]
    simp only [Set.mem_univ, forall_const, Fin.forall_fin_zero, iff_true]
    rw [Subsingleton.elim x 0]; exact (piStandardLattice 0 J).lattice.zero_mem
  | n + 1, J => by
    ext x; rw [piStandardLattice, comapEquiv_lattice, Submodule.mem_comap,
      LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, orthSum_lattice, Submodule.mem_prod,
      smulFractionalIdeal_lattice, trivial_def, ofArakelovDivisor_lattice,
      ArakelovDivisor.fractionalIdeal_zero, Units.val_one, coeToSubmodule_smul_eq_mul, mul_one,
      piStandardLattice_lattice n, Submodule.mem_pi, Submodule.mem_pi]
    simp only [Set.mem_univ, forall_const, FractionalIdeal.mem_coeToSubmodule]
    rw [Fin.forall_fin_succ]; rfl

private lemma piStandardLattice_covolume :
    ∀ (n : ℕ) (J : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ),
      (piStandardLattice n J).covolume =
        (∏ i, (FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) *
          Real.sqrt |(NumberField.discr K : ℝ)| ^ n
  | 0, J => by
    rw [covolume_of_rank_zero (piStandardLattice 0 J) (by rw [rank_def, Module.finrank_fin_fun])]
    simp
  | n + 1, J => by
    rw [piStandardLattice, covolume_comapEquiv, covolume_orthSum, covolume_smulFractionalIdeal,
      covolume_trivial, piStandardLattice_covolume n, Fin.prod_univ_succ,
      show (HermitianLattice.trivial K).rank = 1 by rw [rank_def, Module.finrank_self], pow_one,
      pow_succ]; ring

private lemma core_inner_zero_left {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (y : F) : c.inner 0 y = 0 := by
  have h := c.smul_left 0 y 0; rw [zero_smul, map_zero, zero_mul] at h; exact h

private lemma core_inner_zero_right {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (x : F) : c.inner x 0 = 0 := by
  rw [← c.conj_inner_symm, core_inner_zero_left, map_zero]

omit [NumberField K] in
private lemma finSuccFunEquivProd_single_zero (n : ℕ) :
    finSuccFunEquivProd n K (Pi.single 0 (1 : K)) = (1, 0) := by ext <;> simp [finSuccFunEquivProd]

omit [NumberField K] in
private lemma finSuccFunEquivProd_single_succ (n : ℕ) (a : Fin n) :
    finSuccFunEquivProd n K (Pi.single a.succ (1 : K)) = (0, Pi.single a (1 : K)) := by
  ext <;> simp [finSuccFunEquivProd, Pi.single_apply]

private lemma piStandardLattice_realCore_inner :
    ∀ (n : ℕ) (J : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
      (w : {w : InfinitePlace K // w.IsReal}) (i j : Fin n),
      ((piStandardLattice n J).metric.realCore w).inner
          ((1 : _) ⊗ₜ[K] Pi.single i (1 : K)) ((1 : _) ⊗ₜ[K] Pi.single j (1 : K)) =
        if i = j then 1 else 0
  | 0, _, _, i, _ => Fin.elim0 i
  | n + 1, J, w, i, j => by
    rw [piStandardLattice, comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner,
      placeFiberEquiv_tmul, placeFiberEquiv_tmul, orthSum_metric,
      HermitianMetric.orthSum_realCore_inner, placeFiberProd_tmul, placeFiberProd_tmul,
      smulFractionalIdeal_metric, trivial_def, ofArakelovDivisor_metric,
      HermitianMetric.ofArakelovDivisor_realCore_inner, ArakelovDivisor.zero_infPart,
      Pi.zero_apply, neg_zero, Real.exp_zero, one_pow, one_mul,
      placeFiberSelf_tmul, placeFiberSelf_tmul, ScalarLift.val_one, one_mul, one_mul]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [finSuccFunEquivProd_single_zero, TensorProduct.tmul_zero, core_inner_zero_left]; simp
    · rw [finSuccFunEquivProd_single_zero, finSuccFunEquivProd_single_succ]; dsimp only
      rw [TensorProduct.tmul_zero, core_inner_zero_left]
      simp only [map_zero, inner_zero_right, add_zero, (Fin.succ_ne_zero j').symm, ↓reduceIte]
    · rw [finSuccFunEquivProd_single_zero, finSuccFunEquivProd_single_succ]; dsimp only
      rw [TensorProduct.tmul_zero, core_inner_zero_right]
      simp only [map_zero, inner_zero_left, add_zero, Fin.succ_ne_zero, ↓reduceIte]
    · rw [finSuccFunEquivProd_single_succ, finSuccFunEquivProd_single_succ]
      simp only [map_zero, inner_zero_left, zero_add, Fin.succ_inj]
      exact piStandardLattice_realCore_inner n (fun k ↦ J k.succ) w i' j'

private lemma piStandardLattice_complexCore_inner :
    ∀ (n : ℕ) (J : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
      (w : {w : InfinitePlace K // w.IsComplex}) (i j : Fin n),
      ((piStandardLattice n J).metric.complexCore w).inner
          ((1 : _) ⊗ₜ[K] Pi.single i (1 : K)) ((1 : _) ⊗ₜ[K] Pi.single j (1 : K)) =
        if i = j then 1 else 0
  | 0, _, _, i, _ => Fin.elim0 i
  | n + 1, J, w, i, j => by
    rw [piStandardLattice, comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner,
      placeFiberEquiv_tmul, placeFiberEquiv_tmul, orthSum_metric,
      HermitianMetric.orthSum_complexCore_inner, placeFiberProd_tmul, placeFiberProd_tmul,
      smulFractionalIdeal_metric, trivial_def, ofArakelovDivisor_metric,
      HermitianMetric.ofArakelovDivisor_complexCore_inner, ArakelovDivisor.zero_infPart,
      Pi.zero_apply, neg_zero, Real.exp_zero, one_pow, Complex.ofReal_one, one_mul,
      placeFiberSelf_tmul, placeFiberSelf_tmul, ScalarLift.val_one, one_mul, one_mul]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [finSuccFunEquivProd_single_zero, TensorProduct.tmul_zero, core_inner_zero_left]; simp
    · rw [finSuccFunEquivProd_single_zero, finSuccFunEquivProd_single_succ]; dsimp only
      rw [TensorProduct.tmul_zero, core_inner_zero_left]
      simp only [map_zero, inner_zero_right, add_zero, (Fin.succ_ne_zero j').symm, ↓reduceIte]
    · rw [finSuccFunEquivProd_single_zero, finSuccFunEquivProd_single_succ]; dsimp only
      rw [TensorProduct.tmul_zero, core_inner_zero_right]
      simp only [map_zero, inner_zero_left, add_zero, Fin.succ_ne_zero, ↓reduceIte]
    · rw [finSuccFunEquivProd_single_succ, finSuccFunEquivProd_single_succ]
      simp only [map_zero, inner_zero_left, zero_add, Fin.succ_inj]
      exact piStandardLattice_complexCore_inner n (fun k ↦ J k.succ) w i' j'

private lemma piStandardLattice_detBundle_placeNorm (n : ℕ)
    (J : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (w : InfinitePlace K)
    (b : Basis (Fin (Module.finrank K (Fin n → K))) K (Fin n → K))
    (hb : ∃ e : Fin (Module.finrank K (Fin n → K)) ≃ Fin n, ∀ i, b i = Pi.single (e i) (1 : K)) :
    (piStandardLattice n J).detBundle.placeNorm w
        (_root_.exteriorPower.ιMulti K (Module.finrank K (Fin n → K)) b) = 1 := by
  obtain ⟨e, he⟩ := hb
  have hsq : (piStandardLattice n J).detBundle.placeNorm w
      (_root_.exteriorPower.ιMulti K (Module.finrank K (Fin n → K)) b) ^ 2 = 1 := by
    rw [detBundle_def]
    by_cases hw : w.IsReal
    · rw [exteriorPower_placeNorm_ιMulti_of_isReal _ _ hw]
      have hgram : Matrix.gram ℝ (fun i ↦ ArchRealFiber.of
          (M := (piStandardLattice n J).metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] b i)) = 1 := by
        ext i j; rw [Matrix.gram_apply, ArchRealFiber.inner_of_eq, he i, he j,
          piStandardLattice_realCore_inner]; simp [Matrix.one_apply, e.apply_eq_iff_eq]
      rw [hgram, Matrix.det_one]
    · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [exteriorPower_placeNorm_ιMulti_of_isComplex _ _ hc]
      have hgram : Matrix.gram ℂ (fun i ↦ ArchComplexFiber.of
          (M := (piStandardLattice n J).metric) (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] b i)) = 1 := by
        ext i j; rw [Matrix.gram_apply, ArchComplexFiber.inner_of_eq, he i, he j,
          piStandardLattice_complexCore_inner]; simp [Matrix.one_apply, e.apply_eq_iff_eq]
      rw [hgram, Matrix.det_one, RCLike.one_re]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by
    linarith [placeNorm_nonneg (piStandardLattice n J).detBundle w
      (_root_.exteriorPower.ιMulti K (Module.finrank K (Fin n → K)) b)])

/-- Covolume of an arbitrary Hermitian lattice on `Fin n → K` whose underlying
$\mathcal{O}_K$-lattice is a product of invertible fractional ideals $\prod_i J_i$. -/
theorem covolume_of_lattice_eq_pi {n : ℕ} (E : HermitianLattice K (Fin n → K))
    (J : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hl : E.lattice =
      Submodule.pi Set.univ (fun i ↦ (J i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule)) :
    let eFin : Fin (Module.finrank K (Fin n → K)) ≃ Fin n := finCongr (by simp)
    let b : Basis (Fin (Module.finrank K (Fin n → K))) K (Fin n → K) :=
      (Pi.basisFun K (Fin n)).reindex eFin.symm
    E.covolume =
      (∏ i, (FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) *
        Real.sqrt |(NumberField.discr K : ℝ)| ^ n *
        (∏ w : InfinitePlace K, E.detBundle.placeNorm w
            (_root_.exteriorPower.ιMulti K (Module.finrank K (Fin n → K)) b) ^ w.mult) := by
  intro eFin b
  have hmaster := covolume_mul_detBundle_placeNorm_eq (piStandardLattice n J) E
    ((piStandardLattice_lattice n J).trans hl.symm) b
  have h1 (w : InfinitePlace K) : (piStandardLattice n J).detBundle.placeNorm w
      (_root_.exteriorPower.ιMulti K (Module.finrank K (Fin n → K)) b) ^ w.mult = 1 := by
    rw [piStandardLattice_detBundle_placeNorm n J w b ⟨eFin, fun i ↦ by
      simp [b, Module.Basis.reindex_apply, Pi.basisFun_apply]⟩, one_pow]
  simp only [h1, Finset.prod_const_one, mul_one, piStandardLattice_covolume] at hmaster
  exact hmaster

end PiStandardCovolume

section DeterminantDegree

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private lemma prod_mem_prod_fractionalIdeal {ι : Type*}
    (J : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∀ (s : Finset ι) (x : ι → K),
      (∀ i ∈ s, x i ∈ (J i : FractionalIdeal (𝓞 K)⁰ K)) →
      (∏ i ∈ s, x i) ∈ ((∏ i ∈ s, J i : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro _ _; simp
  | @insert a s ha ih =>
    intro x hx; rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul]
    exact FractionalIdeal.mul_mem_mul (hx a (Finset.mem_insert_self a s))
      (ih x fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))

omit [NumberField K] in
private lemma prod_fractionalIdeal_coeToSubmodule_le_span {ι : Type*}
    (J : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∀ (s : Finset ι),
      ((∏ i ∈ s, J i : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule ≤
        Submodule.span (𝓞 K) {c : K | ∃ x : ι → K,
          (∀ i ∈ s, x i ∈ (J i : FractionalIdeal (𝓞 K)⁰ K)) ∧ c = ∏ i ∈ s, x i} := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    intro c hc
    rw [Finset.prod_empty, Units.val_one, FractionalIdeal.coeToSubmodule_one,
      Submodule.mem_one] at hc
    obtain ⟨r, rfl⟩ := hc
    rw [← mul_one (algebraMap (𝓞 K) K r), ← Algebra.smul_def]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, fun _ hi ↦ by simp at hi, by simp⟩)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Units.val_mul, ← coeToSubmodule_smul_eq_mul, Submodule.smul_le]
    intro y hy z hz; have hz_span := ih hz; clear hz
    induction hz_span using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      rw [Algebra.smul_def, ← Algebra.smul_def, smul_eq_mul]
      refine Submodule.subset_span ⟨Function.update x a y, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using hy
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem his ha)] using hx i his
      · rw [Finset.prod_insert ha, Function.update_self]
        exact congrArg (y * ·) (Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)])
    | zero => simp
    | add u v _ _ hu hv => rw [smul_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ r hu

private lemma smul_basis_mem_of_comap_pi {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V)
    (e : (Fin (Module.finrank K V) → K) ≃ₗ[K] V)
    (J : Fin (Module.finrank K V) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hl : (E.comapEquiv e).lattice =
      Submodule.pi Set.univ (fun i ↦ (J i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule))
    {i : Fin (Module.finrank K V)} {a : K} (ha : a ∈ (J i : FractionalIdeal (𝓞 K)⁰ K)) :
    a • ((Pi.basisFun K (Fin (Module.finrank K V))).map e) i ∈ E.lattice := by
  classical
  have hpi : Pi.single i a ∈ (E.comapEquiv e).lattice := by
    rw [hl, Submodule.mem_pi]; intro j _
    by_cases hj : j = i
    · subst hj; simpa [FractionalIdeal.mem_coeToSubmodule] using ha
    · simp [Pi.single_eq_of_ne hj]
  rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe] at hpi
  rwa [show e (Pi.single i a) =
      a • ((Pi.basisFun K (Fin (Module.finrank K V))).map e) i by
    rw [← mul_one a, ← smul_eq_mul, Pi.single_smul, e.map_smul]
    simp [Module.Basis.map_apply, Pi.basisFun_apply]] at hpi

private lemma detBundle_comap_lattice_eq_prod {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V)
    (e : (Fin (Module.finrank K V) → K) ≃ₗ[K] V)
    (J : Fin (Module.finrank K V) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hl : (E.comapEquiv e).lattice =
      Submodule.pi Set.univ (fun i ↦ (J i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule)) :
    let b : Basis (Fin (Module.finrank K V)) K V :=
      (Pi.basisFun K (Fin (Module.finrank K V))).map e
    (E.detBundle.comapEquiv b.exteriorPowerTopEquiv.symm).lattice =
      ((∏ i, J i : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
  intro b; ext c
  rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, FractionalIdeal.mem_coeToSubmodule]
  constructor
  · intro hc; rw [detBundle_def, exteriorPower_lattice, exteriorPowerLattice_def] at hc
    have hspan : ∀ z ∈ Submodule.span (𝓞 K) {z : ⋀[K]^(Module.finrank K V) V |
        ∃ v : Fin (Module.finrank K V) → V,
          (∀ i, v i ∈ E.lattice) ∧ _root_.exteriorPower.ιMulti K (Module.finrank K V) v = z},
        b.exteriorPowerTopEquiv z ∈
          ((∏ i, J i : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
      intro z hz; induction hz using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v, hv, rfl⟩ := hw
        rw [b.exteriorPowerTopEquiv_apply_ιMulti, b.det_apply, ← Matrix.det_transpose,
          Matrix.det_apply]
        refine Submodule.sum_mem _ fun σ _ ↦ ?_
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul (𝓞 K)]
        refine Submodule.smul_mem _ (σ.sign : 𝓞 K)
          (prod_mem_prod_fractionalIdeal J Finset.univ _ fun i _ ↦ ?_)
        rw [Matrix.transpose_apply, b.toMatrix_apply]
        have hvi : e.symm (v (σ i)) ∈ (E.comapEquiv e).lattice := by
          rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
            LinearEquiv.coe_coe, e.apply_symm_apply]; exact hv (σ i)
        rw [hl, Submodule.mem_pi] at hvi
        have hmem := FractionalIdeal.mem_coeToSubmodule.mp (hvi i (Set.mem_univ i))
        rw [show b.repr (v (σ i)) =
            (Pi.basisFun K (Fin (Module.finrank K V))).repr (e.symm (v (σ i))) by
            simp [b, Module.Basis.map_repr], Pi.basisFun_repr]; exact hmem
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [← algebraMap_smul K r x, map_smul, algebraMap_smul]; exact Submodule.smul_mem _ r hx
    have hres := hspan (b.exteriorPowerTopEquiv.symm c) hc
    rwa [b.exteriorPowerTopEquiv.apply_symm_apply] at hres
  · intro hc
    have hc' : c ∈ Submodule.span (𝓞 K) {d : K | ∃ x : Fin (Module.finrank K V) → K,
        (∀ i ∈ Finset.univ, x i ∈ (J i : FractionalIdeal (𝓞 K)⁰ K)) ∧ d = ∏ i, x i} :=
      prod_fractionalIdeal_coeToSubmodule_le_span J Finset.univ hc
    clear hc; induction hc' using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨x, hx, rfl⟩ := hd
      have hι : _root_.exteriorPower.ιMulti K (Module.finrank K V) (fun i ↦ x i • b i) ∈
          E.detBundle.lattice := by
        rw [detBundle_def]; exact E.ιMulti_mem_exteriorPower_lattice
          fun i ↦ smul_basis_mem_of_comap_pi E e J hl (hx i (Finset.mem_univ i))
      have hι_eq : _root_.exteriorPower.ιMulti K (Module.finrank K V) (fun i ↦ x i • b i) =
          b.exteriorPowerTopEquiv.symm (∏ i, x i) := by
        rw [b.exteriorPowerTopEquiv_symm_apply]
        change (_root_.exteriorPower.ιMulti K (Module.finrank K V)).toMultilinearMap
            (fun i ↦ x i • b i) = _
        rw [MultilinearMap.map_smul_univ]; simp
      rwa [← hι_eq]
    | zero => simp [E.detBundle.lattice.zero_mem]
    | add _ _ _ _ hu hv => rw [map_add]; exact E.detBundle.lattice.add_mem hu hv
    | smul r u _ hu =>
      rw [← algebraMap_smul K r u, map_smul, algebraMap_smul]
      exact E.detBundle.lattice.smul_mem r hu

private lemma exists_equiv_pi_lattice_finrank {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) :
    ∃ (e : (Fin (Module.finrank K V) → K) ≃ₗ[K] V)
      (J : Fin (Module.finrank K V) → (FractionalIdeal (𝓞 K)⁰ K)ˣ),
      (E.comapEquiv e).lattice =
        Submodule.pi Set.univ (fun i ↦ (J i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule) := by
  obtain ⟨e₀, J₀, he₀⟩ := E.exists_equiv_pi_lattice
  let m : ℕ := Module.finrank K V; let eFin : Fin E.rank ≃ Fin m := finCongr E.rank_def
  let e : (Fin m → K) ≃ₗ[K] V := (LinearEquiv.funCongrLeft K K eFin).trans e₀
  let J : Fin m → (FractionalIdeal (𝓞 K)⁰ K)ˣ := fun i ↦ J₀ (eFin.symm i)
  refine ⟨e, J, ?_⟩
  ext x; rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, Submodule.mem_pi]
  have hx0 : e₀ ((LinearEquiv.funCongrLeft K K eFin) x) ∈ E.lattice ↔
      ((LinearEquiv.funCongrLeft K K eFin) x) ∈ (E.comapEquiv e₀).lattice := by
    rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
  change e₀ ((LinearEquiv.funCongrLeft K K eFin) x) ∈ E.lattice ↔ _
  rw [hx0, he₀, Submodule.mem_pi]
  exact ⟨fun h i _ ↦ by simpa [J] using h (eFin.symm i) (Set.mem_univ _),
    fun h j _ ↦ by simpa [J, eFin] using h (eFin j) (Set.mem_univ _)⟩

private lemma exp_neg_arakelovDeg_eq_prod_absNorm_mul_detBundle_placeNorm
    {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (E : HermitianLattice K V) (e : (Fin (Module.finrank K V) → K) ≃ₗ[K] V)
    (J : Fin (Module.finrank K V) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hl : (E.comapEquiv e).lattice =
      Submodule.pi Set.univ (fun i ↦ (J i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule)) :
    let bV : Basis (Fin (Module.finrank K V)) K V :=
      (Pi.basisFun K (Fin (Module.finrank K V))).map e
    Real.exp (-E.arakelovDeg) =
      (∏ i, (FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) *
        (∏ w : InfinitePlace K,
          E.detBundle.placeNorm w
            (_root_.exteriorPower.ιMulti K (Module.finrank K V) bV) ^ w.mult) := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let m : ℕ := Module.finrank K V
  let ePi : Fin (Module.finrank K (Fin m → K)) ≃ Fin m := finCongr (by simp)
  let bPi := (Pi.basisFun K (Fin m)).reindex ePi.symm
  let bV := (Pi.basisFun K (Fin m)).map e
  have hcov_E := covolume_of_lattice_eq_pi (E.comapEquiv e) J hl
  dsimp only at hcov_E; rw [covolume_comapEquiv] at hcov_E
  have hdetNorm_eq : ∀ w : InfinitePlace K, (E.comapEquiv e).detBundle.placeNorm w
      (_root_.exteriorPower.ιMulti K (Module.finrank K (Fin m → K)) bPi) =
      E.detBundle.placeNorm w (_root_.exteriorPower.ιMulti K m bV) := fun w ↦ by
    refine (sq_eq_sq₀ (placeNorm_nonneg _ _ _) (placeNorm_nonneg _ _ _)).mp ?_
    rw [detBundle_def, detBundle_def]
    have hpt : ∀ i, e (bPi i) = bV (ePi i) := fun i ↦ by
      simp [bPi, bV, Module.Basis.reindex_apply, Module.Basis.map_apply]
    by_cases hw : w.IsReal
    · rw [exteriorPower_placeNorm_ιMulti_of_isReal _ _ hw,
        exteriorPower_placeNorm_ιMulti_of_isReal _ _ hw]
      have hgram : Matrix.gram ℝ (fun i ↦ ArchRealFiber.of (M := (E.comapEquiv e).metric)
          (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] bPi i)) = (Matrix.gram ℝ (fun j ↦ ArchRealFiber.of
            (M := E.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] bV j))).submatrix ePi ePi := by
        ext i j; rw [Matrix.gram_apply, Matrix.submatrix_apply, Matrix.gram_apply,
          ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq, comapEquiv_metric,
          HermitianMetric.comapLinearEquiv_realCore_inner, placeFiberEquiv_tmul,
          placeFiberEquiv_tmul, hpt i, hpt j]
      rw [hgram, Matrix.det_submatrix_equiv_self]
    · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [exteriorPower_placeNorm_ιMulti_of_isComplex _ _ hc,
        exteriorPower_placeNorm_ιMulti_of_isComplex _ _ hc]
      have hgram : Matrix.gram ℂ (fun i ↦ ArchComplexFiber.of (M := (E.comapEquiv e).metric)
          (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] bPi i)) = (Matrix.gram ℂ (fun j ↦ ArchComplexFiber.of
            (M := E.metric) (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] bV j))).submatrix ePi ePi := by
        ext i j; rw [Matrix.gram_apply, Matrix.submatrix_apply, Matrix.gram_apply,
          ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq, comapEquiv_metric,
          HermitianMetric.comapLinearEquiv_complexCore_inner, placeFiberEquiv_tmul,
          placeFiberEquiv_tmul, hpt i, hpt j]
      rw [hgram, Matrix.det_submatrix_equiv_self]
  dsimp only [bPi, ePi, m] at hdetNorm_eq; simp_rw [hdetNorm_eq] at hcov_E
  have hcov_E_exp : E.covolume =
      Real.exp (-E.arakelovDeg) * Real.sqrt |(NumberField.discr K : ℝ)| ^ m := by
    rw [covolume_eq_exp_neg_arakelovDeg, E.rank_def]
  have hΔ_pos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
  have h_eq : Real.exp (-E.arakelovDeg) * Real.sqrt |(NumberField.discr K : ℝ)| ^ m =
      ((∏ i, (FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) *
        (∏ w : InfinitePlace K, E.detBundle.placeNorm w
          (_root_.exteriorPower.ιMulti K m bV) ^ w.mult)) *
        Real.sqrt |(NumberField.discr K : ℝ)| ^ m := by rw [← hcov_E_exp, hcov_E]; ring
  exact mul_right_cancel₀ (pow_ne_zero m hΔ_pos.ne') h_eq

/-- **Determinant line bundle covolume formula**: for any adelic Hermitian lattice
$\overline{E}$ over a number field $K$ (including rank $0$),
$\mathrm{covol}(\det \overline{E}) = \exp(-\widehat{\deg}\,\overline{E})
\sqrt{\lvert \Delta_K \rvert}$. -/
theorem covolume_detBundle {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) :
    E.detBundle.covolume =
      Real.exp (-E.arakelovDeg) * Real.sqrt |(NumberField.discr K : ℝ)| := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  obtain ⟨e, J, hl⟩ := exists_equiv_pi_lattice_finrank E
  let m : ℕ := Module.finrank K V; let bV := (Pi.basisFun K (Fin m)).map e
  have hprod_eq := exp_neg_arakelovDeg_eq_prod_absNorm_mul_detBundle_placeNorm E e J hl
  dsimp only at hprod_eq
  let Jprod : (FractionalIdeal (𝓞 K)⁰ K)ˣ := ∏ i, J i
  let Edet := E.detBundle.comapEquiv bV.exteriorPowerTopEquiv.symm
  have hlat_det : Edet.lattice = (Jprod : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule :=
    detBundle_comap_lattice_eq_prod E e J hl
  let Ebase := (HermitianLattice.trivial K).smulFractionalIdeal Jprod
  have hlat_base : Ebase.lattice = Edet.lattice := by
    rw [hlat_det, smulFractionalIdeal_lattice, trivial_def, ofArakelovDivisor_lattice,
      ArakelovDivisor.fractionalIdeal_zero, Units.val_one, coeToSubmodule_smul_eq_mul, mul_one]
  let eK : Fin (Module.finrank K K) ≃ Fin 1 := finCongr (Module.finrank_self K)
  let bK := (Module.Basis.singleton (Fin 1) K).reindex eK.symm
  have hbK : ∀ i, bK i = 1 := fun i ↦ by simp [bK]
  have hmaster_det := covolume_mul_detBundle_placeNorm_eq Ebase Edet hlat_base bK
  have hbase_cov : Ebase.covolume = (∏ i, (FractionalIdeal.absNorm
      (J i : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) * Real.sqrt |(NumberField.discr K : ℝ)| := by
    rw [covolume_smulFractionalIdeal, covolume_trivial,
      show (HermitianLattice.trivial K).rank = 1 by rw [rank_def, Module.finrank_self], pow_one]
    congr 1; dsimp only [Jprod]
    rw [Units.coe_prod, map_prod FractionalIdeal.absNorm]; push_cast; rfl
  have hbase_norm : ∀ w : InfinitePlace K, Ebase.detBundle.placeNorm w
      (_root_.exteriorPower.ιMulti K (Module.finrank K K) bK) ^ w.mult = 1 := fun w ↦ by
    have hnn := placeNorm_nonneg Ebase.detBundle w
      (_root_.exteriorPower.ιMulti K (Module.finrank K K) bK)
    have h1 : Ebase.detBundle.placeNorm w
        (_root_.exteriorPower.ιMulti K (Module.finrank K K) bK) = 1 := by
      refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith); rw [detBundle_def]
      by_cases hw : w.IsReal
      · rw [exteriorPower_placeNorm_ιMulti_of_isReal _ _ hw,
          ← Matrix.det_reindex_self eK (Matrix.gram ℝ _), Matrix.det_fin_one,
          Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.gram_apply,
          ArchRealFiber.inner_of_eq, hbK _, smulFractionalIdeal_metric, trivial_def,
          ofArakelovDivisor_metric, HermitianMetric.ofArakelovDivisor_realCore_inner,
          ArakelovDivisor.zero_infPart, Pi.zero_apply, neg_zero, Real.exp_zero, one_pow,
          one_mul, placeFiberSelf_tmul, ScalarLift.val_one, map_one, mul_one]; simp
      · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
        rw [exteriorPower_placeNorm_ιMulti_of_isComplex _ _ hc,
          ← Matrix.det_reindex_self eK (Matrix.gram ℂ _), Matrix.det_fin_one,
          Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.gram_apply,
          ArchComplexFiber.inner_of_eq, hbK _, smulFractionalIdeal_metric, trivial_def,
          ofArakelovDivisor_metric, HermitianMetric.ofArakelovDivisor_complexCore_inner,
          ArakelovDivisor.zero_infPart, Pi.zero_apply, neg_zero, Real.exp_zero, one_pow,
          Complex.ofReal_one, one_mul, placeFiberSelf_tmul, ScalarLift.val_one, map_one,
          mul_one]; simp
    rw [h1, one_pow]
  have hdet_norm : ∀ w : InfinitePlace K,
      Edet.detBundle.placeNorm w (_root_.exteriorPower.ιMulti K (Module.finrank K K) bK) =
        E.detBundle.placeNorm w (_root_.exteriorPower.ιMulti K m bV) := fun w ↦ by
    refine (sq_eq_sq₀ (placeNorm_nonneg _ _ _) (placeNorm_nonneg _ _ _)).mp ?_; rw [detBundle_def]
    by_cases hw : w.IsReal
    · rw [exteriorPower_placeNorm_ιMulti_of_isReal _ _ hw, E.detBundle.placeNorm_of_isReal hw,
        norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, ArchRealFiber.inner_of_eq,
        ← Matrix.det_reindex_self eK (Matrix.gram ℝ _), Matrix.det_fin_one, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.gram_apply, ArchRealFiber.inner_of_eq]
      dsimp only [Edet]; rw [comapEquiv_metric]
      change ((E.detBundle.metric.comapLinearEquiv bV.exteriorPowerTopEquiv.symm).realCore
        ⟨w, hw⟩).inner ((1 : _) ⊗ₜ[K] bK (eK.symm 0)) ((1 : _) ⊗ₜ[K] bK (eK.symm 0)) = _
      rw [HermitianMetric.comapLinearEquiv_realCore_inner, placeFiberEquiv_tmul,
        hbK (eK.symm 0), bV.exteriorPowerTopEquiv_symm_apply, one_smul]
    · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [exteriorPower_placeNorm_ιMulti_of_isComplex _ _ hc, E.detBundle.placeNorm_of_isComplex hc,
        norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq,
        ← Matrix.det_reindex_self eK (Matrix.gram ℂ _), Matrix.det_fin_one, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.gram_apply, ArchComplexFiber.inner_of_eq]
      dsimp only [Edet]; rw [comapEquiv_metric]; congr 1
      change ((E.detBundle.metric.comapLinearEquiv bV.exteriorPowerTopEquiv.symm).complexCore
        ⟨w, hc⟩).inner ((1 : _) ⊗ₜ[K] bK (eK.symm 0)) ((1 : _) ⊗ₜ[K] bK (eK.symm 0)) = _
      rw [HermitianMetric.comapLinearEquiv_complexCore_inner, placeFiberEquiv_tmul,
        hbK (eK.symm 0), bV.exteriorPowerTopEquiv_symm_apply, one_smul]
  simp only [hbase_norm, Finset.prod_const_one, mul_one, hbase_cov] at hmaster_det
  simp_rw [hdet_norm] at hmaster_det
  rw [(covolume_comapEquiv E.detBundle bV.exteriorPowerTopEquiv.symm).symm, hmaster_det, mul_assoc,
    mul_comm (Real.sqrt |(NumberField.discr K : ℝ)|), ← mul_assoc, ← hprod_eq]

/-- Normalized Euler characteristic of the determinant line bundle $\det \overline{E}$:
$\widehat{\chi}(\det \overline{E}) = \widehat{\deg}\,\overline{E} -
\frac{1}{2}\log\lvert\Delta_K\rvert$. -/
@[simp]
theorem chiHat_detBundle {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) :
    E.detBundle.chiHat =
      E.arakelovDeg - (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| := by
  have hΔ : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  rw [chiHat_def, covolume_detBundle, Real.log_mul (Real.exp_pos _).ne'
    (Real.sqrt_pos.mpr hΔ).ne', Real.log_exp, Real.log_sqrt hΔ.le]; ring

/-- **Determinant line bundle Arakelov degree formula**:
$\widehat{\deg}(\det \overline{E}) = \widehat{\deg}\,\overline{E}$
in all ranks (including rank $0$). -/
@[simp]
theorem arakelovDeg_detBundle {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) :
    E.detBundle.arakelovDeg = E.arakelovDeg := by
  rw [arakelovDeg_def, rank_detBundle, Nat.cast_one, one_mul, chiHat_detBundle]; ring

end DeterminantDegree

section TensorProductDegree

variable {K : Type*} [Field K] [NumberField K]

private lemma tensorProd_comap_lattice_eq_pi {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂)
    (e₁ : (Fin (Module.finrank K V₁) → K) ≃ₗ[K] V₁)
    (J₁ : Fin (Module.finrank K V₁) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hl₁ : (E₁.comapEquiv e₁).lattice =
      Submodule.pi Set.univ (fun i ↦ (J₁ i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule))
    (e₂ : (Fin (Module.finrank K V₂) → K) ≃ₗ[K] V₂)
    (J₂ : Fin (Module.finrank K V₂) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hl₂ : (E₂.comapEquiv e₂).lattice =
      Submodule.pi Set.univ (fun j ↦ (J₂ j : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule)) :
    let b₁ := (Pi.basisFun K (Fin (Module.finrank K V₁))).map e₁
    let b₂ := (Pi.basisFun K (Fin (Module.finrank K V₂))).map e₂
    let eIdx : Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂) ≃
        Fin (Module.finrank K (V₁ ⊗[K] V₂)) :=
      finProdFinEquiv.trans (finCongr Module.finrank_tensorProduct.symm)
    let bT := (b₁.tensorProduct b₂).reindex eIdx
    let J : Fin (Module.finrank K (V₁ ⊗[K] V₂)) → (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
      fun k ↦ J₁ (eIdx.symm k).1 * J₂ (eIdx.symm k).2
    ((E₁.tensorProd E₂).comapEquiv bT.equivFun.symm).lattice =
      Submodule.pi Set.univ (fun k ↦ (J k : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule) := by
  classical
  have _ : FiniteDimensional K V₁ := Module.Finite.of_isFullLattice E₁.lattice
  have _ : FiniteDimensional K V₂ := Module.Finite.of_isFullLattice E₂.lattice
  intro b₁ b₂ eIdx bT J
  let L : Submodule (𝓞 K) (Fin (Module.finrank K (V₁ ⊗[K] V₂)) → K) :=
    Submodule.pi Set.univ (fun k ↦ (J k : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule)
  ext x; rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe]
  change bT.equivFun.symm x ∈ (E₁.tensorProd E₂).lattice ↔ x ∈ L
  constructor
  · intro hx
    have hspan : ∀ v ∈ (E₁.tensorProd E₂).lattice, bT.equivFun v ∈ L := by
      intro v hv; rw [tensorProd_lattice, tensorLattice_def] at hv
      induction hv using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hw; rw [Submodule.mem_pi]; intro k _
        rw [FractionalIdeal.mem_coeToSubmodule, Module.Basis.equivFun_apply,
          Module.Basis.repr_reindex_apply, Module.Basis.tensorProduct_repr_tmul_apply,
          smul_eq_mul, mul_comm]
        have h1 : e₁.symm v₁ ∈ (E₁.comapEquiv e₁).lattice := by
          rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
            LinearEquiv.coe_coe, e₁.apply_symm_apply]; exact hv₁
        have h2 : e₂.symm v₂ ∈ (E₂.comapEquiv e₂).lattice := by
          rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
            LinearEquiv.coe_coe, e₂.apply_symm_apply]; exact hv₂
        rw [hl₁, Submodule.mem_pi] at h1; rw [hl₂, Submodule.mem_pi] at h2
        rw [show b₁.repr v₁ = (Pi.basisFun K _).repr (e₁.symm v₁) by
            simp [b₁, Module.Basis.map_repr], Pi.basisFun_repr,
          show b₂.repr v₂ = (Pi.basisFun K _).repr (e₂.symm v₂) by
            simp [b₂, Module.Basis.map_repr], Pi.basisFun_repr]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeToSubmodule.mp
          (h1 _ (Set.mem_univ _))) (FractionalIdeal.mem_coeToSubmodule.mp (h2 _ (Set.mem_univ _)))
      | zero => rw [map_zero]; exact L.zero_mem
      | add _ _ _ _ hu hv => rw [map_add]; exact L.add_mem hu hv
      | smul r _ _ hu =>
        rw [← algebraMap_smul K r _, map_smul, algebraMap_smul]; exact L.smul_mem r hu
    have hres := hspan (bT.equivFun.symm x) hx; rwa [bT.equivFun.apply_symm_apply] at hres
  · intro hx; rw [Module.Basis.equivFun_symm_apply]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hk : x k ∈ (J₁ (eIdx.symm k).1 : FractionalIdeal (𝓞 K)⁰ K) *
        (J₂ (eIdx.symm k).2 : FractionalIdeal (𝓞 K)⁰ K) := by
      have h := (Submodule.mem_pi (R := 𝓞 K)).mp hx k (Set.mem_univ k)
      rwa [FractionalIdeal.mem_coeToSubmodule] at h
    rw [Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply]
    refine FractionalIdeal.mul_induction_on hk (fun a ha b hb ↦ ?_)
      (fun _ _ hu hv ↦ by rw [add_smul]; exact (E₁.tensorProd E₂).lattice.add_mem hu hv)
    rw [show (a * b) • (b₁ (eIdx.symm k).1 ⊗ₜ[K] b₂ (eIdx.symm k).2) =
        (a • b₁ (eIdx.symm k).1) ⊗ₜ[K] (b • b₂ (eIdx.symm k).2) by
      rw [mul_comm a b, mul_smul, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul]]
    exact tmul_mem_tensorProd_lattice E₁ E₂
      (smul_basis_mem_of_comap_pi E₁ e₁ J₁ hl₁ ha) (smul_basis_mem_of_comap_pi E₂ e₂ J₂ hl₂ hb)

private lemma tensorProd_detBundle_placeNorm {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂)
    (b₁ : Basis (Fin (Module.finrank K V₁)) K V₁)
    (b₂ : Basis (Fin (Module.finrank K V₂)) K V₂) (w : InfinitePlace K) :
    let eIdx : Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂) ≃
        Fin (Module.finrank K (V₁ ⊗[K] V₂)) :=
      finProdFinEquiv.trans (finCongr Module.finrank_tensorProduct.symm)
    let bT := (b₁.tensorProduct b₂).reindex eIdx
    (E₁.tensorProd E₂).detBundle.placeNorm w
        (_root_.exteriorPower.ιMulti K (Module.finrank K (V₁ ⊗[K] V₂)) bT) =
      E₁.detBundle.placeNorm w (_root_.exteriorPower.ιMulti K (Module.finrank K V₁) b₁) ^
          Module.finrank K V₂ *
        E₂.detBundle.placeNorm w (_root_.exteriorPower.ιMulti K (Module.finrank K V₂) b₂) ^
          Module.finrank K V₁ := by
  classical
  have _ : FiniteDimensional K V₁ := Module.Finite.of_isFullLattice E₁.lattice
  have _ : FiniteDimensional K V₂ := Module.Finite.of_isFullLattice E₂.lattice
  intro eIdx bT
  refine (sq_eq_sq₀ (placeNorm_nonneg _ _ _) (mul_nonneg (pow_nonneg
    (placeNorm_nonneg _ _ _) _) (pow_nonneg (placeNorm_nonneg _ _ _) _))).mp ?_
  have hbT : ∀ k, bT k = b₁ (eIdx.symm k).1 ⊗ₜ[K] b₂ (eIdx.symm k).2 := fun k ↦ by
    rw [Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply]
  rw [detBundle_def, detBundle_def, detBundle_def, mul_pow, pow_right_comm _ _ 2,
    pow_right_comm _ _ 2]
  by_cases hw : w.IsReal
  · rw [exteriorPower_placeNorm_ιMulti_of_isReal (E₁.tensorProd E₂) _ hw,
      exteriorPower_placeNorm_ιMulti_of_isReal E₁ _ hw,
      exteriorPower_placeNorm_ιMulti_of_isReal E₂ _ hw]
    let G₁ := Matrix.gram ℝ (fun i : Fin (Module.finrank K V₁) ↦
      ArchRealFiber.of (M := E₁.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] b₁ i))
    let G₂ := Matrix.gram ℝ (fun j : Fin (Module.finrank K V₂) ↦
      ArchRealFiber.of (M := E₂.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] b₂ j))
    have hgram : Matrix.gram ℝ (fun k ↦ ArchRealFiber.of (M := (E₁.tensorProd E₂).metric)
        (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] bT k)) =
        (Matrix.kroneckerMap (· * ·) G₁ G₂).submatrix eIdx.symm eIdx.symm := by
      ext k₁ k₂; rw [Matrix.gram_apply, ArchRealFiber.inner_of_eq, hbT k₁, hbT k₂]
      rw [HermitianLattice.tensorProd_metric, HermitianMetric.tensorProd_realCore_inner]
      simp only [placeFiberTensor_tmul_tmul, TensorProduct.congr_tmul,
        ArchRealFiber.linearEquiv_symm_apply, TensorProduct.inner_tmul, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply]; rfl
    rw [hgram, Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, Fintype.card_fin,
      Fintype.card_fin]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [exteriorPower_placeNorm_ιMulti_of_isComplex (E₁.tensorProd E₂) _ hc,
      exteriorPower_placeNorm_ιMulti_of_isComplex E₁ _ hc,
      exteriorPower_placeNorm_ιMulti_of_isComplex E₂ _ hc]
    let G₁ := Matrix.gram ℂ (fun i : Fin (Module.finrank K V₁) ↦
      ArchComplexFiber.of (M := E₁.metric) (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] b₁ i))
    let G₂ := Matrix.gram ℂ (fun j : Fin (Module.finrank K V₂) ↦
      ArchComplexFiber.of (M := E₂.metric) (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] b₂ j))
    have hgram : Matrix.gram ℂ (fun k ↦ ArchComplexFiber.of (M := (E₁.tensorProd E₂).metric)
        (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] bT k)) =
        (Matrix.kroneckerMap (· * ·) G₁ G₂).submatrix eIdx.symm eIdx.symm := by
      ext k₁ k₂; rw [Matrix.gram_apply, ArchComplexFiber.inner_of_eq, hbT k₁, hbT k₂]
      rw [HermitianLattice.tensorProd_metric, HermitianMetric.tensorProd_complexCore_inner]
      rw [placeFiberTensor_tmul_tmul, placeFiberTensor_tmul_tmul, TensorProduct.congr_tmul,
        TensorProduct.congr_tmul, ArchComplexFiber.linearEquiv_symm_apply,
        ArchComplexFiber.linearEquiv_symm_apply, ArchComplexFiber.linearEquiv_symm_apply,
        ArchComplexFiber.linearEquiv_symm_apply, TensorProduct.inner_tmul, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply]; rfl
    let u₁ : OrthonormalBasis (Fin (Module.finrank K V₁)) ℂ (ArchComplexFiber E₁.metric ⟨w, hc⟩) :=
      (stdOrthonormalBasis ℂ _).reindex (finCongr (finrank_archComplexFiber E₁.metric ⟨w, hc⟩))
    let u₂ : OrthonormalBasis (Fin (Module.finrank K V₂)) ℂ (ArchComplexFiber E₂.metric ⟨w, hc⟩) :=
      (stdOrthonormalBasis ℂ _).reindex (finCongr (finrank_archComplexFiber E₂.metric ⟨w, hc⟩))
    let B₁ (i : Fin _) := ArchComplexFiber.of (M := E₁.metric) (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] b₁ i)
    let B₂ (j : Fin _) := ArchComplexFiber.of (M := E₂.metric) (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] b₂ j)
    have hG1 : G₁.det = ((‖u₁.toBasis.det B₁‖ ^ 2 : ℝ) : ℂ) := by
      change (Matrix.gram ℂ B₁).det = _; rw [u₁.det_gram_eq_norm_det_sq B₁]; norm_cast
    have hG2 : G₂.det = ((‖u₂.toBasis.det B₂‖ ^ 2 : ℝ) : ℂ) := by
      change (Matrix.gram ℂ B₂).det = _; rw [u₂.det_gram_eq_norm_det_sq B₂]; norm_cast
    rw [hgram, Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, Fintype.card_fin,
      Fintype.card_fin, hG1, hG2]
    simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Tensor product Arakelov degree formula**:
$\widehat{\deg}(\overline{E}_1 \otimes \overline{E}_2) =
\mathrm{rk}(\overline{E}_2)\,\widehat{\deg}(\overline{E}_1) +
\mathrm{rk}(\overline{E}_1)\,\widehat{\deg}(\overline{E}_2)$. -/
@[simp]
theorem arakelovDeg_tensorProd {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁] [AddCommGroup V₂] [Module K V₂]
    [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.tensorProd E₂).arakelovDeg =
      (E₂.rank : ℝ) * E₁.arakelovDeg + (E₁.rank : ℝ) * E₂.arakelovDeg := by
  classical
  have _ : FiniteDimensional K V₁ := Module.Finite.of_isFullLattice E₁.lattice
  have _ : FiniteDimensional K V₂ := Module.Finite.of_isFullLattice E₂.lattice
  obtain ⟨e₁, J₁, hl₁⟩ := exists_equiv_pi_lattice_finrank E₁
  obtain ⟨e₂, J₂, hl₂⟩ := exists_equiv_pi_lattice_finrank E₂
  let r₁ := Module.finrank K V₁; let r₂ := Module.finrank K V₂
  let m := Module.finrank K (V₁ ⊗[K] V₂)
  let b₁ : Basis (Fin r₁) K V₁ := (Pi.basisFun K (Fin r₁)).map e₁
  let b₂ : Basis (Fin r₂) K V₂ := (Pi.basisFun K (Fin r₂)).map e₂
  let eIdx : Fin r₁ × Fin r₂ ≃ Fin m :=
    finProdFinEquiv.trans (finCongr Module.finrank_tensorProduct.symm)
  let bT : Basis (Fin m) K (V₁ ⊗[K] V₂) := (b₁.tensorProduct b₂).reindex eIdx
  let J : Fin m → (FractionalIdeal (𝓞 K)⁰ K)ˣ := fun k ↦ J₁ (eIdx.symm k).1 * J₂ (eIdx.symm k).2
  have hT := exp_neg_arakelovDeg_eq_prod_absNorm_mul_detBundle_placeNorm (E₁.tensorProd E₂)
    bT.equivFun.symm J (tensorProd_comap_lattice_eq_pi E₁ E₂ e₁ J₁ hl₁ e₂ J₂ hl₂)
  have h1 := exp_neg_arakelovDeg_eq_prod_absNorm_mul_detBundle_placeNorm E₁ e₁ J₁ hl₁
  have h2 := exp_neg_arakelovDeg_eq_prod_absNorm_mul_detBundle_placeNorm E₂ e₂ J₂ hl₂
  dsimp only at hT h1 h2
  have hbV : ⇑((Pi.basisFun K (Fin m)).map bT.equivFun.symm) = ⇑bT := funext fun k ↦ by
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    exact bT.equivFun.symm_apply_eq.mpr (by ext j; simp [Pi.single_apply, eq_comm])
  have hnorm_prod : (∏ k, (FractionalIdeal.absNorm (J k : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) =
      (∏ i, (FractionalIdeal.absNorm (J₁ i : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) ^ r₂ *
        (∏ j, (FractionalIdeal.absNorm (J₂ j : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) ^ r₁ := by
    rw [← Fintype.prod_equiv eIdx (fun p : Fin r₁ × Fin r₂ ↦ (FractionalIdeal.absNorm
        ((J₁ p.1 * J₂ p.2 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℝ))
      _ (fun p ↦ by dsimp only [J]; rw [Equiv.symm_apply_apply]), Fintype.prod_prod_type]
    simp_rw [Units.val_mul, map_mul FractionalIdeal.absNorm, Rat.cast_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.prod_pow, ← Finset.prod_pow]
  have hplace_prod : (∏ w : InfinitePlace K, (E₁.tensorProd E₂).detBundle.placeNorm w
        (_root_.exteriorPower.ιMulti K m ((Pi.basisFun K (Fin m)).map bT.equivFun.symm)) ^ w.mult) =
      (∏ w : InfinitePlace K,
          E₁.detBundle.placeNorm w (_root_.exteriorPower.ιMulti K r₁ b₁) ^ w.mult) ^ r₂ *
        (∏ w : InfinitePlace K,
          E₂.detBundle.placeNorm w (_root_.exteriorPower.ιMulti K r₂ b₂) ^ w.mult) ^ r₁ := by
    have htp (w : InfinitePlace K) := tensorProd_detBundle_placeNorm E₁ E₂ b₁ b₂ w
    dsimp only at htp
    rw [hbV, Finset.prod_congr rfl fun w _ ↦ congrArg (· ^ w.mult) (htp w)]
    simp only [mul_pow, ← pow_mul]; rw [Finset.prod_mul_distrib]
    simp_rw [mul_comm _ (InfinitePlace.mult _), pow_mul, ← Finset.prod_pow]; dsimp only [r₁, r₂]
  have hexp : Real.exp (-(E₁.tensorProd E₂).arakelovDeg) =
      Real.exp (-((E₂.rank : ℝ) * E₁.arakelovDeg + (E₁.rank : ℝ) * E₂.arakelovDeg)) := by
    rw [hT, hnorm_prod, hplace_prod]
    calc _ = ((∏ i, (FractionalIdeal.absNorm (J₁ i : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) *
          (∏ w : InfinitePlace K,
            E₁.detBundle.placeNorm w (_root_.exteriorPower.ιMulti K r₁ b₁) ^ w.mult)) ^ r₂ *
        ((∏ j, (FractionalIdeal.absNorm (J₂ j : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) *
          (∏ w : InfinitePlace K, E₂.detBundle.placeNorm w
            (_root_.exteriorPower.ιMulti K r₂ b₂) ^ w.mult)) ^ r₁ := by ring
      _ = Real.exp (-E₁.arakelovDeg) ^ r₂ * Real.exp (-E₂.arakelovDeg) ^ r₁ := by rw [← h1, ← h2]
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, E₁.rank_def, E₂.rank_def]
        congr 1; ring
  exact neg_inj.mp (Real.exp_injective hexp)

/-- **Tensor product covolume formula**:
$\mathrm{covol}(\overline{E}_1 \otimes \overline{E}_2) =
\exp(-\mathrm{rk}(\overline{E}_2)\,\widehat{\deg}\,\overline{E}_1 -
\mathrm{rk}(\overline{E}_1)\,\widehat{\deg}\,\overline{E}_2)
\sqrt{\lvert \Delta_K \rvert}^{\mathrm{rk}(\overline{E}_1)\,\mathrm{rk}(\overline{E}_2)}$. -/
theorem covolume_tensorProd {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁] [AddCommGroup V₂] [Module K V₂]
    [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.tensorProd E₂).covolume =
      Real.exp (-(E₂.rank : ℝ) * E₁.arakelovDeg - (E₁.rank : ℝ) * E₂.arakelovDeg) *
        Real.sqrt |(NumberField.discr K : ℝ)| ^ (E₁.rank * E₂.rank) := by
  rw [covolume_eq_exp_neg_arakelovDeg, rank_tensorProd, arakelovDeg_tensorProd]; congr 1; congr 1
  ring

/-- Normalized Euler characteristic of a tensor product:
$\widehat{\chi}(\overline{E}_1 \otimes \overline{E}_2) =
\mathrm{rk}(\overline{E}_2)\,\widehat{\deg}\,\overline{E}_1 +
\mathrm{rk}(\overline{E}_1)\,\widehat{\deg}\,\overline{E}_2 -
\frac{1}{2}\mathrm{rk}(\overline{E}_1)\,\mathrm{rk}(\overline{E}_2)\log\lvert\Delta_K\rvert$. -/
@[simp]
theorem chiHat_tensorProd {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁] [AddCommGroup V₂] [Module K V₂]
    [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.tensorProd E₂).chiHat =
      (E₂.rank : ℝ) * E₁.arakelovDeg + (E₁.rank : ℝ) * E₂.arakelovDeg -
        (E₁.rank : ℝ) * (E₂.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) := by
  rw [chiHat_eq_arakelovDeg_sub, rank_tensorProd, arakelovDeg_tensorProd, Nat.cast_mul]

/-- **Tensor product slope additivity**:
$\widehat{\mu}(\overline{E}_1 \otimes \overline{E}_2) =
\widehat{\mu}(\overline{E}_1) + \widehat{\mu}(\overline{E}_2)$
whenever $\mathrm{rk}(\overline{E}_1) > 0$ and $\mathrm{rk}(\overline{E}_2) > 0$. -/
theorem muHat_tensorProd {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁] [AddCommGroup V₂] [Module K V₂]
    [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂)
    (h1 : 0 < E₁.rank) (h2 : 0 < E₂.rank) :
    (E₁.tensorProd E₂).muHat = E₁.muHat + E₂.muHat := by
  have hr1 : (E₁.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  have hr2 : (E₂.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2.ne'
  rw [muHat_def, muHat_def, muHat_def, rank_tensorProd, arakelovDeg_tensorProd, Nat.cast_mul]
  field_simp

/-- Non-degeneracy witness on `ℚ²` verifying the determinant rank and degree formulas and
tensor-product degree and slope additivity on rescaled rank-2 lattices. -/
private theorem exists_nondegenerate_determinant_degree_witness :
    ∃ (E₁ E₂ : HermitianLattice ℚ (Fin 2 → ℚ)),
      E₁.rank = 2 ∧ E₂.rank = 2 ∧ E₁.arakelovDeg < 0 ∧ 0 < E₂.arakelovDeg ∧
      E₁.detBundle.rank = 1 ∧ E₁.detBundle.arakelovDeg = E₁.arakelovDeg ∧
      (E₁.tensorProd E₂).arakelovDeg =
        (E₂.rank : ℝ) * E₁.arakelovDeg + (E₁.rank : ℝ) * E₂.arakelovDeg ∧
      (E₁.tensorProd E₂).muHat = E₁.muHat + E₂.muHat := by
  let E₀ : HermitianLattice ℚ (Fin 2 → ℚ) :=
    ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)
  let E₁ := E₀.scaleMetric (fun _ ↦ 2) (fun _ ↦ by positivity)
  let E₂ := E₀.scaleMetric (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ by positivity)
  have hE0_rk : E₀.rank = 2 := by rw [rank_def, Module.finrank_fin_fun]
  have hE0_deg : E₀.arakelovDeg = 0 := by
    have htriv : (HermitianLattice.trivial ℚ).covolume = 1 := by rw [covolume_trivial]; simp
    rw [arakelovDeg_def, chiHat_def, covolume_comapEquiv, covolume_orthSum, htriv, one_mul,
      Real.log_one, neg_zero, NumberField.discr_rat, Int.cast_one, abs_one, Real.log_one,
      mul_zero, mul_zero, add_zero]
  have hE1_deg : E₁.arakelovDeg < 0 := by
    rw [show E₁ = E₀.scaleMetric (fun _ ↦ 2) (fun _ ↦ by positivity) from rfl,
      arakelovDeg_scaleMetric, hE0_deg, zero_sub, hE0_rk, Nat.cast_two]
    linarith [Finset.sum_pos (fun (w : InfinitePlace ℚ) _ ↦ mul_pos
      (Nat.cast_pos.mpr w.mult_pos) (Real.log_pos one_lt_two)) Finset.univ_nonempty]
  have hE2_deg : 0 < E₂.arakelovDeg := by
    rw [show E₂ = E₀.scaleMetric (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ by positivity) from rfl,
      arakelovDeg_scaleMetric, hE0_deg, zero_sub, hE0_rk, Nat.cast_two]
    linarith [Finset.sum_neg (fun (w : InfinitePlace ℚ) _ ↦ mul_neg_of_pos_of_neg
      (Nat.cast_pos.mpr w.mult_pos) (Real.log_neg (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num)))
      Finset.univ_nonempty]
  exact ⟨E₁, E₂, by rw [rank_def, Module.finrank_fin_fun],
    by rw [rank_def, Module.finrank_fin_fun], hE1_deg, hE2_deg, rank_detBundle E₁,
    arakelovDeg_detBundle E₁, arakelovDeg_tensorProd E₁ E₂,
    muHat_tensorProd E₁ E₂ (by rw [rank_def, Module.finrank_fin_fun]; omega)
      (by rw [rank_def, Module.finrank_fin_fun]; omega)⟩

end TensorProductDegree

end HermitianLattice

end PaperLib.AlgebraicGeometry.Hermitian
