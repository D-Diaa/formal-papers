/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import TauCeti.RingTheory.Semisimple.Trace.Form

/-!
# Degree-4 Symplectic Spinor Eichler--Shimura Quartic Correspondence

Building on `SpinorHeckeQuartic`, this module formalizes semisimple Wedderburn eigenpacket
extraction, cohomology dimension bounds, quartic Eichler--Shimura congruence descent, degree-4
symplectic pseudorepresentations, and unique subdirect lifting over integral Hecke algebras.

## Main definitions

* `packetIdempotent`, `packetSubspace`: Wedderburn eigenpacket orthogonal idempotents and
  invariant cohomology constituents attached to `𝕋_ℚ ≃ₐ[ℚ] ∀ i, K i`.
* `SymplecticPseudoRep4`: degree-4 symplectic pseudorepresentations `(t₁, t₂, ν)` on a group `G`
  valued in a commutative ring `R`, with `SymplecticPseudoRep4.ofGSp4Rep` from matrix
  representations into `GSp_4(R)`.
* `padicIntRing`: the `ℓ`-adic integral eigenpacket ring `𝓞 K ⊗[ℤ] ℤ_[ℓ]` with its canonical
  Hausdorff `ℤ_[ℓ]`-module topology (`padicIntRingTopology`).

## Main results

* **Wedderburn eigenpacket dimension bound and congruence descent**:
  `isSemisimpleRing_baseChange`, `wedderburn_degree_eq_one_of_commRing`,
  `finrank_le_of_faithful_comm_semisimple`, `packetSubspace_directSum`,
  `sum_finrank_coeffField_le_finrank_of_faithful`, `packetSubspace_le_comap`, and
  `packetSubspace_invariant_and_quartic_congruence`.
* **Degree-4 symplectic pseudorepresentations and subdirect integral Hecke lifting**:
  `SymplecticPseudoRep4.charpoly_one`, `SymplecticPseudoRep4.charpoly_conj`,
  `SymplecticPseudoRep4.palindromic_charpoly`, `SymplecticPseudoRep4.charpoly_inv_mul`,
  `SymplecticPseudoRep4.charpoly_ofGSp4Rep`, `SymplecticPseudoRep4.eq_of_charpoly_eqOn_dense`,
  `t2Space_padicIntRing`, `existsUnique_subdirect_symplecticPseudoRep4`, and
  `existsUnique_dense_subdirect_symplecticPseudoRep4`.
* **Unified Siegel Eichler--Shimura quartic correspondence**:
  `siegel_eichler_shimura_quartic_correspondence` and concrete `GSp_4` / `ℚ_[7]` realization
  `temperedSpinorMatrix5_pseudoRep_and_wedderburn_realization`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), Vol. 22, Springer-Verlag (1990).
* R. Weissauer, *Four dimensional Galois representations*, Astérisque 302 (2005), 67--150.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*, Duke
  Math. J. 63 (1991), 281--332.
* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*, J. Algebra 180 (1996),
  571--586.
* H. Hida, *Modular Forms and Galois Cohomology*, Cambridge Studies in Advanced Mathematics 69,
  Cambridge University Press (2000).
* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Automorphic Forms and Galois Representations,
  LMS Lecture Note Series 414 (2014), 221--285.
-/

public section

open Finset Polynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
open scoped BigOperators NumberField TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.EichlerShimuraQuartic

/-! ### 1. Semisimple Wedderburn Eigenpackets and Cohomology Dimension Bounds -/

section WedderburnEigenpackets

/-- **Separable base change preserves semisimplicity in characteristic zero**: for any
characteristic-zero field `K`, any field extension `E / K`, and any finite-dimensional semisimple
`K`-algebra `A`, the base change `E ⊗[K] A` is semisimple. -/
theorem isSemisimpleRing_baseChange (K E A : Type*) [Field K] [CharZero K]
    [Field E] [Algebra K E] [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSemisimpleRing A] :
    IsSemisimpleRing (E ⊗[K] A) := by
  classical
  have hndK : (Algebra.regularTraceForm K A).Nondegenerate :=
    TauCeti.nondegenerate_regularTraceForm
  let b := Module.finBasis K A
  have hdetK : (LinearMap.BilinForm.toMatrix b (Algebra.regularTraceForm K A)).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hndK
  let bE : Module.Basis (Fin (Module.finrank K A)) E (E ⊗[K] A) := b.baseChange E
  have _ : FiniteDimensional E (E ⊗[K] A) := Module.Finite.of_basis bE
  have hmat : LinearMap.BilinForm.toMatrix bE (Algebra.regularTraceForm E (E ⊗[K] A)) =
      (LinearMap.BilinForm.toMatrix b (Algebra.regularTraceForm K A)).map (algebraMap K E) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply,
      Algebra.regularTraceForm_apply, bE, Module.Basis.baseChange_apply]
    have hmul : ((1 : E) ⊗ₜ[K] b i) * ((1 : E) ⊗ₜ[K] b j) = (1 ⊗ₜ[K] (b i * b j)) := by simp
    rw [hmul]
    have hlmul : Algebra.lmul E (E ⊗[K] A) ((1 : E) ⊗ₜ[K] (b i * b j)) =
        (Algebra.lmul K A (b i * b j)).baseChange E := by
      apply LinearMap.restrictScalars_injective K
      exact TensorProduct.ext' fun c x ↦ by simp
    rw [hlmul, LinearMap.trace_baseChange]
  refine TauCeti.isSemisimpleRing_of_nondegenerate_regularTraceForm (K := E) ?_
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bE, hmat]
  have hmap_det :
      ((LinearMap.BilinForm.toMatrix b (Algebra.regularTraceForm K A)).map (algebraMap K E)).det =
        (algebraMap K E)
          (LinearMap.BilinForm.toMatrix b (Algebra.regularTraceForm K A)).det :=
    (RingHom.map_det (algebraMap K E) _).symm
  rw [hmap_det]
  exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hdetK

/-- Every matrix block in a Wedderburn presentation of a commutative ring has degree `1`. -/
theorem wedderburn_degree_eq_one_of_commRing {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (P : TauCeti.WedderburnAlgebraPresentation K A) (b : Fin P.blockCount) :
    P.degree b = 1 := by
  have hpos : 0 < P.degree b := Nat.pos_of_ne_zero (NeZero.ne (P.degree b))
  by_contra hne
  have h2 : 2 ≤ P.degree b := by omega
  let i0 : Fin (P.degree b) := ⟨0, by omega⟩
  let i1 : Fin (P.degree b) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let E01 : Matrix (Fin (P.degree b)) (Fin (P.degree b)) (P.divisionRing b) :=
    Matrix.single i0 i1 (1 : P.divisionRing b)
  let E10 : Matrix (Fin (P.degree b)) (Fin (P.degree b)) (P.divisionRing b) :=
    Matrix.single i1 i0 (1 : P.divisionRing b)
  let x : A := P.equiv.symm (Pi.single b E01)
  let y : A := P.equiv.symm (Pi.single b E10)
  have hcomm : P.equiv (x * y) = P.equiv (y * x) := congrArg P.equiv (mul_comm x y)
  simp only [x, y, map_mul, AlgEquiv.apply_symm_apply] at hcomm
  have hbb := congrFun (congrFun (congrFun hcomm b) i0) i0
  simp only [Pi.mul_apply, Pi.single_eq_same, E01, E10, Matrix.mul_apply,
    Matrix.single_apply, true_and, and_true] at hbb
  rw [Finset.sum_eq_single i1] at hbb
  · simp [hi01.symm] at hbb
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ i1) h

private lemma biSup_finset_insert_submod {E W ι : Type*} [Field E] [AddCommGroup W] [Module E W]
    [DecidableEq ι] (k : ι) (S : Finset ι) (U : ι → Submodule E W) :
    (⨆ i ∈ insert k S, U i) = U k ⊔ (⨆ i ∈ S, U i) := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
    (sup_le (le_iSup_of_le k (le_iSup (fun _ ↦ U k) (Finset.mem_insert_self k S)))
      (iSup₂_le fun i hiS ↦ le_iSup_of_le i (le_iSup (fun _ ↦ U i) (Finset.mem_insert_of_mem hiS))))
  rcases Finset.mem_insert.mp hi with rfl | hiS
  · exact le_sup_left
  · exact le_sup_of_le_right (le_iSup_of_le i (le_iSup (fun _ ↦ U i) hiS))

private lemma finrank_iSup_eq_sum_of_iSupIndep {E W ι : Type*} [Field E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] [Fintype ι]
    (U : ι → Submodule E W) (hind : iSupIndep U) :
    Module.finrank E ↥(⨆ i : ι, U i) = ∑ i : ι, Module.finrank E (U i) := by
  classical
  have hS : ∀ S : Finset ι,
      Module.finrank E ↥(⨆ i ∈ S, U i) = ∑ i ∈ S, Module.finrank E (U i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hkS ih =>
      rw [Finset.sum_insert hkS, ← ih, biSup_finset_insert_submod k S U]
      have hdisj : Disjoint (U k) (⨆ i ∈ S, U i) :=
        hind.disjoint_biSup (x := k) (y := (S : Set ι)) hkS
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (U k) (⨆ i ∈ S, U i)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
      exact hadd
  have htop : (⨆ i ∈ (Finset.univ : Finset ι), U i) = ⨆ i, U i := by simp
  rw [← htop]
  exact hS Finset.univ

/-- **Faithful commutative semisimple dimension bound**: if a finite-dimensional commutative
semisimple `E`-algebra `B` acts faithfully on a finite-dimensional `E`-vector space `W`, then
`dim_E B ≤ dim_E W`. -/
theorem finrank_le_of_faithful_comm_semisimple (E B W : Type*) [Field E] [CommRing B]
    [Algebra E B] [FiniteDimensional E B] [IsSemisimpleRing B] [AddCommGroup W] [Module E W]
    [Module B W] [IsScalarTower E B W] [FiniteDimensional E W]
    (hfaith : Function.Injective (Algebra.lsmul E E W : B →ₐ[E] Module.End E W)) :
    Module.finrank E B ≤ Module.finrank E W := by
  classical
  let P := IsSemisimpleRing.finiteWedderburnAlgebraPresentation E B
  let e : Fin P.blockCount → B := fun b ↦ P.equiv.symm (Pi.single b 1)
  have he_idem : ∀ b : Fin P.blockCount, e b * e b = e b := fun b ↦ P.equiv.injective (by
    simp only [e, map_mul, AlgEquiv.apply_symm_apply]
    ext k r c
    by_cases hk : k = b
    · subst hk; simp
    · simp [hk])
  have he_orth : ∀ b₁ b₂ : Fin P.blockCount, b₁ ≠ b₂ → e b₁ * e b₂ = 0 := fun b₁ b₂ hne ↦
    P.equiv.injective (by
      simp only [e, map_mul, AlgEquiv.apply_symm_apply, map_zero]
      ext k r c; by_cases hk : k = b₁ <;> simp [hk, hne])
  have he_sum : ∑ b : Fin P.blockCount, e b = 1 := P.equiv.injective (by
    simp only [e, map_sum, AlgEquiv.apply_symm_apply, map_one]
    ext k r c
    simp only [Finset.sum_apply, Pi.one_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk)
  let U : Fin P.blockCount → Submodule E W := fun b ↦ LinearMap.range (Algebra.lsmul E E W (e b))
  have hmem_iff : ∀ (b : Fin P.blockCount) (w : W), w ∈ U b ↔ e b • w = w := fun b w ↦
    ⟨fun ⟨v, hv⟩ ↦ hv ▸ by simp [Algebra.lsmul_apply, ← mul_smul, he_idem b],
      fun hw ↦ ⟨w, by simpa [Algebra.lsmul_apply] using hw⟩⟩
  have hind : iSupIndep U := by
    rw [iSupIndep_def]; intro b; rw [Submodule.disjoint_def]; intro w hw1 hw2
    have hker : ⨆ (j) (_ : j ≠ b), U j ≤ LinearMap.ker (Algebra.lsmul E E W (e b)) :=
      iSup₂_le fun j hjb u hu ↦ by
        rw [LinearMap.mem_ker, Algebra.lsmul_apply, ← (hmem_iff j u).mp hu, ← mul_smul,
          he_orth b j hjb.symm, zero_smul]
    simpa [Algebra.lsmul_apply, (hmem_iff b w).mp hw1] using LinearMap.mem_ker.mp (hker hw2)
  have htop : ⨆ b : Fin P.blockCount, U b = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    rw [show w = ∑ b : Fin P.blockCount, e b • w by rw [← Finset.sum_smul, he_sum, one_smul]]
    exact Submodule.sum_mem _ fun b _ ↦ Submodule.mem_iSup_of_mem b ⟨w, rfl⟩
  have hdimW : Module.finrank E W = ∑ b : Fin P.blockCount, Module.finrank E (U b) := by
    rw [← finrank_iSup_eq_sum_of_iSupIndep U hind, htop, finrank_top]
  have hdeg1 : ∀ b : Fin P.blockCount, P.degree b = 1 :=
    wedderburn_degree_eq_one_of_commRing P.toWedderburnAlgebraPresentation
  have hdimB :
      Module.finrank E B = ∑ b : Fin P.blockCount, Module.finrank E (P.divisionRing b) := by
    rw [P.equiv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Module.finrank_matrix, Fintype.card_fin, hdeg1 b]
    simp
  have hblock_le : ∀ b : Fin P.blockCount,
      Module.finrank E (P.divisionRing b) ≤ Module.finrank E (U b) := fun b ↦ by
    have he_ne : e b ≠ 0 := by
      intro h0
      have h1 := congrArg P.equiv h0
      simp only [e, AlgEquiv.apply_symm_apply, map_zero] at h1
      have h00 := congrFun (congrFun (congrFun h1 b) ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩)
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩
      simp at h00
    have hlsmul_ne : Algebra.lsmul E E W (e b) ≠ 0 := fun h0 ↦
      he_ne (hfaith (h0.trans (map_zero (Algebra.lsmul E E W)).symm))
    have hex : ∃ w₀ : W, e b • w₀ ≠ 0 := by
      by_contra! hall
      exact hlsmul_ne (LinearMap.ext fun w ↦ by simpa [Algebra.lsmul_apply] using hall w)
    obtain ⟨w₀, hw₀⟩ := hex
    let u₀ : U b := ⟨e b • w₀, ⟨w₀, rfl⟩⟩
    have hu₀_ne : (u₀ : W) ≠ 0 := hw₀
    let ιb : P.divisionRing b →ₗ[E] B :=
      { toFun d := P.equiv.symm (Pi.single b (Matrix.scalar (Fin (P.degree b)) d))
        map_add' d₁ d₂ := by
          rw [map_add, Pi.single_add, map_add]
        map_smul' c d := by
          rw [RingHom.id_apply, ← map_smul]
          congr 1
          ext k r s
          by_cases hk : k = b
          · subst hk
            simp only [Pi.smul_apply, Pi.single_eq_same, Matrix.smul_apply,
              Matrix.scalar_apply, Matrix.diagonal_apply]
            by_cases hrs : r = s <;> simp [hrs]
          · simp [hk] }
    let act : P.divisionRing b →ₗ[E] U b :=
      { toFun d := ⟨ιb d • (u₀ : W), by
          rw [hmem_iff]
          have hmul : e b * ιb d = ιb d := P.equiv.injective (by
            simp only [e, ιb, LinearMap.coe_mk, AddHom.coe_mk, map_mul, AlgEquiv.apply_symm_apply]
            funext k
            by_cases hk : k = b
            · subst hk; simp [Pi.mul_apply]
            · simp [Pi.mul_apply, hk])
          rw [← mul_smul, hmul]⟩
        map_add' d₁ d₂ := Subtype.ext (by simp [map_add, add_smul])
        map_smul' c d := Subtype.ext (by simp [map_smul, smul_assoc]) }
    have hact_inj : Function.Injective act := by
      rw [injective_iff_map_eq_zero]
      intro d hd
      by_contra hd0
      have hmul_inv : ιb d⁻¹ * ιb d = e b := P.equiv.injective (by
        simp only [e, ιb, LinearMap.coe_mk, AddHom.coe_mk, map_mul, AlgEquiv.apply_symm_apply]
        ext k
        by_cases hk : k = b
        · subst hk
          simp only [Pi.mul_apply, Pi.single_eq_same, ← map_mul, inv_mul_cancel₀ hd0, map_one]
        · simp [hk])
      have hzero : ιb d • (u₀ : W) = 0 := congrArg Subtype.val hd
      have hu0 : (u₀ : W) = 0 := calc
        (u₀ : W) = e b • (u₀ : W) := ((hmem_iff b (u₀ : W)).mp u₀.2).symm
        _ = (ιb d⁻¹ * ιb d) • (u₀ : W) := by rw [hmul_inv]
        _ = ιb d⁻¹ • (ιb d • (u₀ : W)) := mul_smul _ _ _
        _ = 0 := by rw [hzero, smul_zero]
      exact hu₀_ne hu0
    exact LinearMap.finrank_le_finrank_of_injective hact_inj
  rw [hdimB, hdimW]
  exact Finset.sum_le_sum fun b _ ↦ hblock_le b

/-- Orthogonal idempotent `e_i ∈ 𝕋_ℚ` projecting onto the `i`-th number-field factor `K_i`. -/
@[expose] noncomputable def packetIdempotent {I T_Q : Type*} [DecidableEq I]
    {K : I → Type*} [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [CommRing T_Q] [Algebra ℚ T_Q]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i) (i : I) : T_Q :=
  eT.symm (Pi.single i 1)

/-- Eigenpacket constituent subspace `W_i = (1 ⊗ e_i) W ⊆ W` of an `(E ⊗[ℚ] 𝕋_ℚ)`-module `W`. -/
@[expose] noncomputable def packetSubspace (E W : Type*) [Field E] [CharZero E] [AddCommGroup W]
    [Module E W] {I T_Q : Type*} [DecidableEq I] {K : I → Type*}
    [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [CommRing T_Q] [Algebra ℚ T_Q]
    [Module (E ⊗[ℚ] T_Q) W] [IsScalarTower E (E ⊗[ℚ] T_Q) W]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i) (i : I) : Submodule E W :=
  LinearMap.range (Algebra.lsmul E E W ((1 : E) ⊗ₜ[ℚ] packetIdempotent eT i))

theorem packetIdempotent_mul_self {I T_Q : Type*} [DecidableEq I]
    {K : I → Type*} [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [CommRing T_Q] [Algebra ℚ T_Q]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i) (i : I) :
    packetIdempotent eT i * packetIdempotent eT i = packetIdempotent eT i :=
  eT.injective (by
    simp only [packetIdempotent, map_mul, AlgEquiv.apply_symm_apply]
    ext j
    by_cases h : j = i
    · subst h; simp [Pi.mul_apply]
    · simp [Pi.mul_apply, h])

theorem packetIdempotent_mul_of_ne {I T_Q : Type*} [DecidableEq I]
    {K : I → Type*} [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [CommRing T_Q] [Algebra ℚ T_Q]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i) {i j : I} (hij : i ≠ j) :
    packetIdempotent eT i * packetIdempotent eT j = 0 :=
  eT.injective (by
    simp only [packetIdempotent, map_mul, AlgEquiv.apply_symm_apply, map_zero]
    ext k
    by_cases hk : k = i
    · subst hk; simp [Pi.mul_apply, hij]
    · simp [Pi.mul_apply, hk])

theorem sum_packetIdempotent {I T_Q : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [CommRing T_Q] [Algebra ℚ T_Q]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i) :
    ∑ i : I, packetIdempotent eT i = 1 :=
  eT.injective (by
    simp only [packetIdempotent, map_sum, AlgEquiv.apply_symm_apply, map_one]
    ext j
    simp only [Finset.sum_apply, Pi.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj)

/-- **Eigenpacket direct-sum decomposition**: `W = ⨁_{i : I} packetSubspace E W eT i`. -/
theorem packetSubspace_directSum (E W : Type*) [Field E] [CharZero E] [AddCommGroup W]
    [Module E W] {I T_Q : Type*} [Finite I] [DecidableEq I] {K : I → Type*}
    [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [CommRing T_Q] [Algebra ℚ T_Q]
    [Module (E ⊗[ℚ] T_Q) W] [IsScalarTower E (E ⊗[ℚ] T_Q) W]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i) :
    iSupIndep (packetSubspace E W eT) ∧ ⨆ i : I, packetSubspace E W eT i = ⊤ := by
  let _ := Fintype.ofFinite I
  have hmem : ∀ (i : I) (w : W),
      w ∈ packetSubspace E W eT i ↔ ((1 : E) ⊗ₜ[ℚ] packetIdempotent eT i) • w = w := fun i w ↦
    ⟨fun ⟨v, hv⟩ ↦ hv ▸ by
      simp only [Algebra.lsmul_apply, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        packetIdempotent_mul_self],
      fun hw ↦ ⟨w, by simpa [Algebra.lsmul_apply] using hw⟩⟩
  refine ⟨?_, eq_top_iff.mpr fun w _ ↦ ?_⟩
  · rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro w hw1 hw2
    have hker : ⨆ (j) (_ : j ≠ i), packetSubspace E W eT j ≤
        LinearMap.ker (Algebra.lsmul E E W ((1 : E) ⊗ₜ[ℚ] packetIdempotent eT i)) :=
      iSup₂_le fun j hji u hu ↦ by
        rw [LinearMap.mem_ker, Algebra.lsmul_apply, ← (hmem j u).mp hu, ← mul_smul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          packetIdempotent_mul_of_ne eT hji.symm, TensorProduct.tmul_zero, zero_smul]
    simpa [Algebra.lsmul_apply, (hmem i w).mp hw1] using LinearMap.mem_ker.mp (hker hw2)
  · have hsum1 : (∑ i : I, ((1 : E) ⊗ₜ[ℚ] packetIdempotent eT i)) = 1 := by
      rw [← TensorProduct.tmul_sum, sum_packetIdempotent eT]
      rfl
    rw [show w = ∑ i : I, ((1 : E) ⊗ₜ[ℚ] packetIdempotent eT i) • w by
      rw [← Finset.sum_smul, hsum1, one_smul]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨w, rfl⟩

/-- **Eigenpacket dimension bound**: for a semisimple commutative `ℚ`-algebra
`𝕋_ℚ ≃ₐ[ℚ] ∀ i : I, K i` whose base change `E ⊗[ℚ] 𝕋_ℚ` acts faithfully on a finite-dimensional
`E`-vector space `W` (`CharZero E`, e.g. `E = ℚ_[ℓ]`), `∑ i, [K i : ℚ] ≤ dim_E W`. -/
theorem sum_finrank_coeffField_le_finrank_of_faithful (E W : Type*) [Field E] [CharZero E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    {I T_Q : Type*} [Fintype I] {K : I → Type*}
    [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, FiniteDimensional ℚ (K i)]
    [CommRing T_Q] [Algebra ℚ T_Q] [Module (E ⊗[ℚ] T_Q) W] [IsScalarTower E (E ⊗[ℚ] T_Q) W]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i)
    (hfaith : Function.Injective (Algebra.lsmul E E W : (E ⊗[ℚ] T_Q) →ₐ[E] Module.End E W)) :
    ∑ i : I, Module.finrank ℚ (K i) ≤ Module.finrank E W := by
  have _ : FiniteDimensional ℚ T_Q :=
    Module.Finite.equiv eT.symm.toLinearEquiv
  have _ : IsSemisimpleRing T_Q := eT.symm.toRingEquiv.isSemisimpleRing
  have _ : IsSemisimpleRing (E ⊗[ℚ] T_Q) := isSemisimpleRing_baseChange ℚ E T_Q
  have hdim_eq : ∑ i : I, Module.finrank ℚ (K i) = Module.finrank E (E ⊗[ℚ] T_Q) := by
    rw [Module.finrank_baseChange, eT.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  rw [hdim_eq]
  exact finrank_le_of_faithful_comm_semisimple E (E ⊗[ℚ] T_Q) W hfaith

/-- Invariance of `packetSubspace E W eT i` under any `E`-linear operator commuting with `T_Q`. -/
theorem packetSubspace_le_comap (E W : Type*) [Field E] [CharZero E]
    [AddCommGroup W] [Module E W] {I T_Q : Type*} [DecidableEq I] {K : I → Type*}
    [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [CommRing T_Q] [Algebra ℚ T_Q]
    [Module (E ⊗[ℚ] T_Q) W] [IsScalarTower E (E ⊗[ℚ] T_Q) W]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i) (F : Module.End E W)
    (hcomm : ∀ (t : T_Q) (w : W), F (((1 : E) ⊗ₜ[ℚ] t) • w) = ((1 : E) ⊗ₜ[ℚ] t) • F w)
    (i : I) :
    packetSubspace E W eT i ≤ (packetSubspace E W eT i).comap F := by
  rintro _ ⟨w, rfl⟩
  exact ⟨F w, (hcomm (packetIdempotent eT i) w).symm⟩

/-- **Quartic Eichler--Shimura congruence descent to eigenpackets**: if `F : Module.End E W`
commutes with `1 ⊗ t` for every `t : T_Q` and satisfies the global quartic congruence
`Q_q(F) = 0` on `W`, then on each `F`-invariant constituent `packetSubspace E W eT i`, the
restricted operator `F_i` satisfies the projected quartic congruence with eigenvalues `(eT (A q)) i`
and `(eT (B q)) i`. -/
theorem packetSubspace_invariant_and_quartic_congruence (E W : Type*) [Field E] [CharZero E]
    [AddCommGroup W] [Module E W] {I T_Q : Type*} [DecidableEq I] {K : I → Type*}
    [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [CommRing T_Q] [Algebra ℚ T_Q]
    [Module (E ⊗[ℚ] T_Q) W] [IsScalarTower E (E ⊗[ℚ] T_Q) W]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i)
    (A B : ℕ → T_Q) (m q : ℕ) (F : Module.End E W)
    (hcomm : ∀ (t : T_Q) (w : W), F (((1 : E) ⊗ₜ[ℚ] t) • w) = ((1 : E) ⊗ₜ[ℚ] t) • F w)
    (hcong : F ^ 4 -
        Algebra.lsmul E E W ((1 : E) ⊗ₜ[ℚ] A q) ∘ₗ F ^ 3 +
        Algebra.lsmul E E W ((1 : E) ⊗ₜ[ℚ] B q) ∘ₗ F ^ 2 -
        ((q : E) ^ siegelMotivicWeight m) •
          (Algebra.lsmul E E W ((1 : E) ⊗ₜ[ℚ] A q) ∘ₗ F) +
        ((q : E) ^ (2 * siegelMotivicWeight m)) • LinearMap.id = 0)
    (i : I) :
    let Wi := packetSubspace E W eT i
    let Fi : Module.End E Wi :=
      F.restrict (fun _ hx ↦ packetSubspace_le_comap E W eT F hcomm i hx)
    let Ai : T_Q := eT.symm (Pi.single i (eT (A q) i))
    let Bi : T_Q := eT.symm (Pi.single i (eT (B q) i))
    ∀ w : Wi,
      ((Fi ^ 4) w : W) - (((1 : E) ⊗ₜ[ℚ] Ai) • ((Fi ^ 3) w : W)) +
        (((1 : E) ⊗ₜ[ℚ] Bi) • ((Fi ^ 2) w : W)) -
        ((q : E) ^ siegelMotivicWeight m) • (((1 : E) ⊗ₜ[ℚ] Ai) • (Fi w : W)) +
        ((q : E) ^ (2 * siegelMotivicWeight m)) • (w : W) = 0 := by
  intro Wi Fi Ai Bi w
  have hmul_act : ∀ (t : T_Q) (u : Wi),
      ((1 : E) ⊗ₜ[ℚ] t) • (u : W) =
        ((1 : E) ⊗ₜ[ℚ] eT.symm (Pi.single i (eT t i))) • (u : W) := fun t u ↦ by
    obtain ⟨v, hv⟩ := u.2
    have hu_eq : (u : W) = ((1 : E) ⊗ₜ[ℚ] packetIdempotent eT i) • v := hv.symm
    have hte : t * packetIdempotent eT i =
        eT.symm (Pi.single i (eT t i)) * packetIdempotent eT i := eT.injective (by
      simp only [packetIdempotent, map_mul, AlgEquiv.apply_symm_apply]
      ext j
      by_cases hj : j = i
      · subst hj; simp [Pi.mul_apply]
      · simp [Pi.mul_apply, hj])
    rw [hu_eq, ← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, hte]
  have hpow_coe : ∀ (k : ℕ) (u : Wi), ((Fi ^ k) u : W) = (F ^ k) (u : W) := fun k u ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact congrArg F ih
  have h0 := LinearMap.congr_fun hcong (w : W)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, Algebra.lsmul_apply] at h0
  rw [hpow_coe 4 w, ← hmul_act (A q) ((Fi ^ 3) w), hpow_coe 3 w,
    ← hmul_act (B q) ((Fi ^ 2) w), hpow_coe 2 w, ← hmul_act (A q) (Fi w)]
  change (F ^ 4) (w : W) - ((1 : E) ⊗ₜ[ℚ] A q) • (F ^ 3) (w : W) +
      ((1 : E) ⊗ₜ[ℚ] B q) • (F ^ 2) (w : W) -
      ((q : E) ^ siegelMotivicWeight m) • (((1 : E) ⊗ₜ[ℚ] A q) • F (w : W)) +
      ((q : E) ^ (2 * siegelMotivicWeight m)) • (w : W) = 0
  exact h0

end WedderburnEigenpackets

/-! ### 2. Degree-4 Symplectic Pseudorepresentations and Subdirect Integral Hecke Lifting -/

section SymplecticPseudorepresentations

/-- A **degree-4 symplectic pseudorepresentation** `(t₁, t₂, ν)` of a group `G` valued in a
commutative ring `R` (Taylor 1991; Rouquier 1996; Chenevier 2014), capturing the trace, second
exterior trace, and symplectic similitude character of a degree-4 symplectic Galois representation
together with normalization, conjugation invariance, inverse symplectic duality, quadratic Newton
compatibility, and Taylor's 5-variable antisymmetrized degree-4 pseudocharacter identity
`taylorPseudoChar5 trace1 g = 0`. -/
@[ext]
structure SymplecticPseudoRep4 (G R : Type*) [Group G] [CommRing R] where
  /-- Spinor trace `t₁ : G → R`. -/
  trace1 : G → R
  /-- Second exterior trace `t₂ : G → R`. -/
  trace2 : G → R
  /-- Symplectic similitude character `ν : G →* Rˣ`. -/
  similitude : G →* Rˣ
  /-- Identity normalization `t₁(1) = 4`. -/
  trace1_one : trace1 1 = 4
  /-- Identity normalization `t₂(1) = 6`. -/
  trace2_one : trace2 1 = 6
  /-- Centrality `t₁(g h) = t₁(h g)`. -/
  trace1_mul_comm : ∀ g h : G, trace1 (g * h) = trace1 (h * g)
  /-- Centrality `t₂(g h) = t₂(h g)`. -/
  trace2_mul_comm : ∀ g h : G, trace2 (g * h) = trace2 (h * g)
  /-- Inverse symplectic duality `ν(g) * t₁(g⁻¹) = t₁(g)`. -/
  trace1_inv : ∀ g : G, (similitude g : R) * trace1 g⁻¹ = trace1 g
  /-- Inverse symplectic duality `ν(g)^2 * t₂(g⁻¹) = t₂(g)`. -/
  trace2_inv : ∀ g : G, (similitude g : R) ^ 2 * trace2 g⁻¹ = trace2 g
  /-- Quadratic Newton compatibility `t₁(g^2) = t₁(g)^2 - 2 t₂(g)`. -/
  newton_sq : ∀ g : G, trace1 (g ^ 2) = trace1 g ^ 2 - 2 * trace2 g
  /-- Taylor's degree-4 antisymmetrized 5-variable pseudocharacter identity `S₅(t₁) = 0`. -/
  taylor_s5 : ∀ g : Fin 5 → G, taylorPseudoChar5 trace1 g = 0

namespace SymplecticPseudoRep4

/-- Associated degree-4 spinor characteristic polynomial `Q(t₁(g), t₂(g), ν(g); X) ∈ R[X]`. -/
@[expose] noncomputable def charpoly {G R : Type*} [Group G] [CommRing R]
    (P : SymplecticPseudoRep4 G R) (g : G) : R[X] :=
  spinorHeckePolySimilitude (P.trace1 g) (P.trace2 g) (P.similitude g : R)

theorem charpoly_one {G R : Type*} [Group G] [CommRing R] (P : SymplecticPseudoRep4 G R) :
    P.charpoly 1 = (X - 1) ^ 4 := by
  have h1 : P.charpoly 1 = spinorHeckePolySimilitude 4 6 (1 : R) := by
    rw [charpoly, P.trace1_one, P.trace2_one, map_one, Units.val_one]
  rw [h1]
  ext k
  have hpow : ((X - 1 : R[X]) ^ 4) =
      X ^ 4 - C (4 : R) * X ^ 3 + C (6 : R) * X ^ 2 - C (4 : R) * X + C (1 : R) := by
    simp only [map_ofNat, map_one]
    ring
  rw [coeff_spinorHeckePolySimilitude, hpow]
  match k with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp
  | n + 5 =>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have h2 : n + 5 ≠ 2 := by omega
    have h3 : n + 5 ≠ 3 := by omega
    have h4 : n + 5 ≠ 4 := by omega
    simp [h2, h3, h4]

theorem charpoly_conj {G R : Type*} [Group G] [CommRing R]
    (P : SymplecticPseudoRep4 G R) (g h : G) :
    P.charpoly (h * g * h⁻¹) = P.charpoly g := by
  unfold charpoly
  have ht1 : P.trace1 (h * g * h⁻¹) = P.trace1 g := by
    rw [P.trace1_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  have ht2 : P.trace2 (h * g * h⁻¹) = P.trace2 g := by
    rw [P.trace2_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  have hν : P.similitude (h * g * h⁻¹) = P.similitude g := by
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  rw [ht1, ht2, hν]

/-- Palindromic reflection identity for `P.charpoly g`. -/
theorem palindromic_charpoly {G R : Type*} [Group G] [CommRing R]
    (P : SymplecticPseudoRep4 G R) (g : G) :
    ((P.charpoly g).comp (C (P.similitude g : R) * X)).reflect 4 =
      C ((P.similitude g : R) ^ 2) * P.charpoly g :=
  palindromic_reflect_spinorHeckePolySimilitude _ _ _

/-- Inverse characteristic polynomial reflection:
`ν(g)^2 * P.charpoly (g⁻¹) = reflect 4 (P.charpoly g)`. -/
theorem charpoly_inv_mul {G R : Type*} [Group G] [CommRing R]
    (P : SymplecticPseudoRep4 G R) (g : G) :
    C ((P.similitude g : R) ^ 2) * P.charpoly g⁻¹ = (P.charpoly g).reflect 4 := by
  rw [charpoly, charpoly, reflect_spinorHeckePolySimilitude]
  have hinv_u : ((P.similitude g⁻¹ : Rˣ) : R) * (P.similitude g : R) = 1 := by
    rw [map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  ext k
  rw [coeff_C_mul, coeff_spinorHeckePolySimilitude, coeff_spinorInvLFactor]
  match k with
  | 0 =>
    calc (P.similitude g : R) ^ 2 * ((P.similitude g⁻¹ : Rˣ) : R) ^ 2
        = (((P.similitude g⁻¹ : Rˣ) : R) * (P.similitude g : R)) ^ 2 := by ring
      _ = 1 := by rw [hinv_u, one_pow]
  | 1 =>
    calc (P.similitude g : R) ^ 2 * -(((P.similitude g⁻¹ : Rˣ) : R) * P.trace1 g⁻¹)
        = -((((P.similitude g⁻¹ : Rˣ) : R) * (P.similitude g : R)) *
            ((P.similitude g : R) * P.trace1 g⁻¹)) := by ring
      _ = -P.trace1 g := by rw [hinv_u, one_mul, P.trace1_inv]
  | 2 => exact P.trace2_inv g
  | 3 =>
    calc (P.similitude g : R) ^ 2 * -P.trace1 g⁻¹
        = -((P.similitude g : R) * ((P.similitude g : R) * P.trace1 g⁻¹)) := by ring
      _ = -((P.similitude g : R) * P.trace1 g) := by rw [P.trace1_inv]
  | 4 => simp
  | _ + 5 => simp

/-- Pushforward of a degree-4 symplectic pseudorepresentation along a ring homomorphism
`φ : R →+* S`. -/
@[expose] def map {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    (φ : R →+* S) (P : SymplecticPseudoRep4 G R) : SymplecticPseudoRep4 G S where
  trace1 g := φ (P.trace1 g)
  trace2 g := φ (P.trace2 g)
  similitude := (Units.map φ.toMonoidHom).comp P.similitude
  trace1_one := by rw [P.trace1_one, map_ofNat]
  trace2_one := by rw [P.trace2_one, map_ofNat]
  trace1_mul_comm g h := congrArg φ (P.trace1_mul_comm g h)
  trace2_mul_comm g h := congrArg φ (P.trace2_mul_comm g h)
  trace1_inv g := by
    change φ (P.similitude g : R) * φ (P.trace1 g⁻¹) = φ (P.trace1 g)
    rw [← map_mul, P.trace1_inv]
  trace2_inv g := by
    change φ (P.similitude g : R) ^ 2 * φ (P.trace2 g⁻¹) = φ (P.trace2 g)
    rw [← map_pow, ← map_mul, P.trace2_inv]
  newton_sq g := by
    rw [P.newton_sq, map_sub, map_pow, map_mul, map_ofNat]
  taylor_s5 g := by
    have hmap : taylorPseudoChar5 (fun x ↦ φ (P.trace1 x)) g =
        φ (taylorPseudoChar5 P.trace1 g) := by
      simp_rw [taylorPseudoChar5_eq, taylorPermProd5_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_zsmul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hmap, P.taylor_s5 g, map_zero]

theorem charpoly_map {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    (φ : R →+* S) (P : SymplecticPseudoRep4 G R) (g : G) :
    (P.map φ).charpoly g = (P.charpoly g).map φ := by
  unfold charpoly map
  rw [map_spinorHeckePolySimilitude]
  rfl

/-- Canonical degree-4 symplectic pseudorepresentation induced by any genuine matrix
representation `ρ : G →* (Matrix (Fin 4) (Fin 4) R)ˣ` into `GSp_4(R)`. -/
@[expose] def ofGSp4Rep {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* (Matrix (Fin 4) (Fin 4) R)ˣ) (ν : G →* Rˣ)
    (hsymp : ∀ g : G, IsSymplecticSimilitude4 (ρ g : Matrix (Fin 4) (Fin 4) R) (ν g : R)) :
    SymplecticPseudoRep4 G R where
  trace1 g := (ρ g : Matrix (Fin 4) (Fin 4) R).trace
  trace2 g := exteriorTrace2 (ρ g : Matrix (Fin 4) (Fin 4) R)
  similitude := ν
  trace1_one := by
    rw [map_one, Units.val_one]
    simp [Matrix.trace]
  trace2_one := by
    rw [map_one, Units.val_one]
    exact exteriorTrace2_one R
  trace1_mul_comm g h := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm]
  trace2_mul_comm g h := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, exteriorTrace2_mul_comm]
  trace1_inv g := by
    rw [map_inv]
    exact (symplectic_inv_traces (ρ g) (ν g) (hsymp g)).1
  trace2_inv g := by
    rw [map_inv]
    exact (symplectic_inv_traces (ρ g) (ν g) (hsymp g)).2
  newton_sq g := by
    rw [map_pow, Units.val_pow_eq_pow_val, trace_sq_eq_sub_two_exteriorTrace2]
  taylor_s5 g := by
    have hword : ∀ (σ : Equiv.Perm (Fin 5)) (k : Fin 5),
        ((ρ (cycleWord5 σ g k) : (Matrix (Fin 4) (Fin 4) R)ˣ) : Matrix (Fin 4) (Fin 4) R) =
          cycleWord5 σ (fun x ↦ (ρ (g x) : Matrix (Fin 4) (Fin 4) R)) k := fun σ k ↦ by
      rw [cycleWord5_eq, cycleWord5_eq]
      cases cycleLen5 σ k with
      | zero => simp [map_mul]
      | succ n =>
        match n with
        | 0 => rfl
        | 1 => simp [map_mul]
        | 2 => simp [map_mul]
        | 3 => simp [map_mul]
        | _ + 4 => simp [map_mul]
    have hEq : taylorPseudoChar5 (fun x ↦ (ρ x : Matrix (Fin 4) (Fin 4) R).trace) g =
        taylorPseudoChar5 Matrix.trace (fun x ↦ (ρ (g x) : Matrix (Fin 4) (Fin 4) R)) := by
      simp_rw [taylorPseudoChar5_eq, taylorPermProd5_eq]
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
      split_ifs with h
      · exact congrArg Matrix.trace (hword σ k)
      · rfl
    rw [hEq]
    exact taylorPseudoChar5_matrixTrace_eq_zero _

theorem charpoly_ofGSp4Rep {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* (Matrix (Fin 4) (Fin 4) R)ˣ) (ν : G →* Rˣ)
    (hsymp : ∀ g : G, IsSymplecticSimilitude4 (ρ g : Matrix (Fin 4) (Fin 4) R) (ν g : R))
    (g : G) :
    (ofGSp4Rep ρ ν hsymp).charpoly g = (ρ g : Matrix (Fin 4) (Fin 4) R).charpoly :=
  (charpoly_of_isSymplecticSimilitude4 (hsymp g)).symm

/-- Continuity predicate for a degree-4 symplectic pseudorepresentation into a topological ring. -/
@[expose] def IsContinuous {G R : Type*} [Group G] [TopologicalSpace G] [CommRing R]
    [TopologicalSpace R] (P : SymplecticPseudoRep4 G R) : Prop :=
  Continuous P.trace1 ∧ Continuous P.trace2 ∧ Continuous (fun g : G ↦ (P.similitude g : R))

/-- Two continuous degree-4 symplectic pseudorepresentations into a Hausdorff ring `R` whose
characteristic polynomials and similitudes agree on a dense subset `D ⊆ G` are identical. -/
theorem eq_of_charpoly_eqOn_dense {G R : Type*} [Group G] [TopologicalSpace G]
    [CommRing R] [TopologicalSpace R] [T2Space R]
    {P₁ P₂ : SymplecticPseudoRep4 G R}
    (hP₁ : P₁.IsContinuous) (hP₂ : P₂.IsContinuous)
    {D : Set G} (hD : Dense D)
    (hchar : ∀ g ∈ D, P₁.charpoly g = P₂.charpoly g)
    (hν : ∀ g ∈ D, (P₁.similitude g : R) = (P₂.similitude g : R)) :
    P₁ = P₂ := by
  have ht1_on : Set.EqOn P₁.trace1 P₂.trace1 D := fun g hg ↦ by
    have h3 := congrArg (fun p : R[X] ↦ p.coeff 3) (hchar g hg)
    simp only [charpoly, coeff_spinorHeckePolySimilitude] at h3
    exact neg_inj.mp h3
  have ht2_on : Set.EqOn P₁.trace2 P₂.trace2 D := fun g hg ↦ by
    have h2 := congrArg (fun p : R[X] ↦ p.coeff 2) (hchar g hg)
    simpa only [charpoly, coeff_spinorHeckePolySimilitude] using h2
  have ht1 : P₁.trace1 = P₂.trace1 := Continuous.ext_on hD hP₁.1 hP₂.1 ht1_on
  have ht2 : P₁.trace2 = P₂.trace2 := Continuous.ext_on hD hP₁.2.1 hP₂.2.1 ht2_on
  have hν_all : (fun g : G ↦ (P₁.similitude g : R)) = (fun g : G ↦ (P₂.similitude g : R)) :=
    Continuous.ext_on hD hP₁.2.2 hP₂.2.2 hν
  ext g
  · exact congrFun ht1 g
  · exact congrFun ht2 g
  · exact congrFun hν_all g

end SymplecticPseudoRep4

/-- Integral `ℓ`-adic eigenpacket ring `𝓞 K ⊗[ℤ] ℤ_[ℓ]`. -/
abbrev padicIntRing (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] :
    Type _ :=
  𝓞 K ⊗[ℤ] ℤ_[ℓ]

/-- Canonical ring homomorphism `𝓞 K →+* 𝓞 K ⊗[ℤ] ℤ_[ℓ]` sending `x ↦ x ⊗ 1`. -/
@[expose] noncomputable def intToPadicIntRing (K : Type*) [Field K]
    (ℓ : ℕ) [Fact ℓ.Prime] : 𝓞 K →+* padicIntRing K ℓ :=
  Algebra.TensorProduct.includeLeftRingHom

/-- Canonical `ℤ_[ℓ]`-module structure on `𝓞 K ⊗[ℤ] ℤ_[ℓ]` via right multiplication. -/
noncomputable abbrev padicIntRingAlgebra (K : Type*) [Field K]
    (ℓ : ℕ) [Fact ℓ.Prime] : Algebra ℤ_[ℓ] (padicIntRing K ℓ) :=
  Algebra.TensorProduct.rightAlgebra

/-- Canonical `ℤ_[ℓ]`-module topology on `𝓞 K ⊗[ℤ] ℤ_[ℓ]`. -/
noncomputable abbrev padicIntRingTopology (K : Type*) [Field K]
    (ℓ : ℕ) [Fact ℓ.Prime] : TopologicalSpace (padicIntRing K ℓ) :=
  let _ := padicIntRingAlgebra K ℓ
  moduleTopology ℤ_[ℓ] (padicIntRing K ℓ)

/-- `padicIntRing K ℓ` equipped with its canonical `ℤ_[ℓ]`-module topology is Hausdorff (`T2Space`).
-/
theorem t2Space_padicIntRing (K : Type*) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] :
    @T2Space (padicIntRing K ℓ) (padicIntRingTopology K ℓ) := by
  classical
  let _ : Algebra ℤ_[ℓ] (padicIntRing K ℓ) := padicIntRingAlgebra K ℓ
  let _ : TopologicalSpace (padicIntRing K ℓ) := padicIntRingTopology K ℓ
  have _ : IsModuleTopology ℤ_[ℓ] (padicIntRing K ℓ) := ⟨rfl⟩
  let bZ := Module.Free.chooseBasis ℤ (𝓞 K)
  let eComm : padicIntRing K ℓ ≃ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⊗[ℤ] 𝓞 K) :=
    { toFun := (TensorProduct.comm ℤ (𝓞 K) ℤ_[ℓ]).toFun
      invFun := (TensorProduct.comm ℤ (𝓞 K) ℤ_[ℓ]).invFun
      left_inv := (TensorProduct.comm ℤ (𝓞 K) ℤ_[ℓ]).left_inv
      right_inv := (TensorProduct.comm ℤ (𝓞 K) ℤ_[ℓ]).right_inv
      map_add' := (TensorProduct.comm ℤ (𝓞 K) ℤ_[ℓ]).map_add'
      map_smul' c x := by
        have h : ((TensorProduct.comm ℤ (𝓞 K) ℤ_[ℓ]).toLinearMap ∘ₗ
            (LinearMap.lsmul ℤ_[ℓ] (padicIntRing K ℓ) c).restrictScalars ℤ) =
            ((LinearMap.lsmul ℤ_[ℓ] (ℤ_[ℓ] ⊗[ℤ] 𝓞 K) c).restrictScalars ℤ ∘ₗ
              (TensorProduct.comm ℤ (𝓞 K) ℤ_[ℓ]).toLinearMap) := by
          apply TensorProduct.ext'
          intro a r
          change (TensorProduct.comm ℤ (𝓞 K) ℤ_[ℓ]) (c • (a ⊗ₜ[ℤ] r)) =
            c • (TensorProduct.comm ℤ (𝓞 K) ℤ_[ℓ]) (a ⊗ₜ[ℤ] r)
          rw [show c • (a ⊗ₜ[ℤ] r : padicIntRing K ℓ) = a ⊗ₜ[ℤ] (c * r) by
            rw [Algebra.smul_def]
            change (1 ⊗ₜ[ℤ] c) * (a ⊗ₜ[ℤ] r) = a ⊗ₜ[ℤ] (c * r)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
          simp [TensorProduct.smul_tmul', smul_eq_mul]
        exact LinearMap.congr_fun h x }
  let bPadic := bZ.baseChange ℤ_[ℓ]
  let eCoord : padicIntRing K ℓ ≃ₗ[ℤ_[ℓ]] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ_[ℓ]) :=
    eComm.trans bPadic.equivFun
  have hcont : Continuous eCoord := IsModuleTopology.continuous_of_linearMap eCoord.toLinearMap
  exact T2Space.of_injective_continuous eCoord.injective hcont

/-- **Algebraic subdirect lifting and uniqueness**: for any subring
`𝕋 : Subring (∀ i : I, R i)` of a product of commutative rings and any family of packet
pseudorepresentations `P : ∀ i : I, SymplecticPseudoRep4 G (R i)` whose tuples lie in `𝕋`, there
exists a unique `P_𝕋 : SymplecticPseudoRep4 G 𝕋` projecting to `P i` for every `i : I`. -/
theorem existsUnique_subdirect_symplecticPseudoRep4 {G I : Type*} [Group G]
    {R : I → Type*} [∀ i, CommRing (R i)]
    (𝕋 : Subring (∀ i : I, R i))
    (P : ∀ i : I, SymplecticPseudoRep4 G (R i))
    (ht1 : ∀ g : G, (fun i ↦ (P i).trace1 g) ∈ 𝕋)
    (ht2 : ∀ g : G, (fun i ↦ (P i).trace2 g) ∈ 𝕋)
    (hν : ∀ g : G, (fun i ↦ ((P i).similitude g : R i)) ∈ 𝕋) :
    ∃! P_𝕋 : SymplecticPseudoRep4 G 𝕋,
      ∀ i : I, P_𝕋.map ((Pi.evalRingHom R i).comp 𝕋.subtype) = P i := by
  let νT : G →* 𝕋ˣ :=
    { toFun g :=
        { val := ⟨fun i ↦ ((P i).similitude g : R i), hν g⟩
          inv := ⟨fun i ↦ ((P i).similitude g⁻¹ : R i), hν g⁻¹⟩
          val_inv := Subtype.ext <| funext fun i ↦ by
            simp only [Subring.coe_mul, Pi.mul_apply, OneMemClass.coe_one, Pi.one_apply]
            rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          inv_val := Subtype.ext <| funext fun i ↦ by
            simp only [Subring.coe_mul, Pi.mul_apply, OneMemClass.coe_one, Pi.one_apply]
            rw [map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one] }
      map_one' := Units.ext <| Subtype.ext <| funext fun i ↦ by
        simp [map_one]
      map_mul' g h := Units.ext <| Subtype.ext <| funext fun i ↦ by
        simp [map_mul] }
  let P_𝕋 : SymplecticPseudoRep4 G 𝕋 :=
    { trace1 g := ⟨fun i ↦ (P i).trace1 g, ht1 g⟩
      trace2 g := ⟨fun i ↦ (P i).trace2 g, ht2 g⟩
      similitude := νT
      trace1_one := Subtype.ext <| funext fun i ↦ (P i).trace1_one
      trace2_one := Subtype.ext <| funext fun i ↦ (P i).trace2_one
      trace1_mul_comm g h := Subtype.ext <| funext fun i ↦ (P i).trace1_mul_comm g h
      trace2_mul_comm g h := Subtype.ext <| funext fun i ↦ (P i).trace2_mul_comm g h
      trace1_inv g := Subtype.ext <| funext fun i ↦ (P i).trace1_inv g
      trace2_inv g := Subtype.ext <| funext fun i ↦ (P i).trace2_inv g
      newton_sq g := Subtype.ext <| funext fun i ↦ (P i).newton_sq g
      taylor_s5 g := Subtype.ext <| funext fun i ↦ by
        have hproj :
            ((taylorPseudoChar5 (fun x ↦ (⟨fun j ↦ (P j).trace1 x, ht1 x⟩ : 𝕋)) g : 𝕋) :
              ∀ j, R j) i = taylorPseudoChar5 (P i).trace1 g := by
          let ev : 𝕋 →+* R i := (Pi.evalRingHom R i).comp 𝕋.subtype
          change ev (taylorPseudoChar5 (fun x ↦ (⟨fun j ↦ (P j).trace1 x, ht1 x⟩ : 𝕋)) g) = _
          simp_rw [taylorPseudoChar5_eq, taylorPermProd5_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [map_zsmul, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          split_ifs <;> simp [ev]
        exact hproj.trans ((P i).taylor_s5 g) }
  refine ⟨P_𝕋, fun i ↦ ?_, fun Q hQ ↦ ?_⟩
  · ext g
    · rfl
    · rfl
    · rfl
  · apply SymplecticPseudoRep4.ext
    · funext g; apply Subtype.ext; funext i
      exact congrArg (fun X : SymplecticPseudoRep4 G (R i) ↦ X.trace1 g) (hQ i)
    · funext g; apply Subtype.ext; funext i
      exact congrArg (fun X : SymplecticPseudoRep4 G (R i) ↦ X.trace2 g) (hQ i)
    · apply MonoidHom.ext; intro g; apply Units.ext; apply Subtype.ext; funext i
      exact congrArg (fun X : SymplecticPseudoRep4 G (R i) ↦ (X.similitude g : R i)) (hQ i)

/-- **Chebotarev-dense subdirect integral Hecke lifting and uniqueness**:
on a closed integral Hecke subring `𝕋 ⊆ ∀ i : I, 𝓞 (K i) ⊗[ℤ] ℤ_[ℓ]` (with the canonical
Hausdorff `ℤ_[ℓ]`-module product topology), given a dense Frobenius locus `D = {Frob q | q ∈ S}`
and continuous packet symplectic pseudorepresentations `P i` matching the unramified spinor Hecke
polynomials `Q_{i, q}(X)` with `A(q), B(q) ∈ 𝕋` for `q ∈ S`:
1. The combined packet trace tuples `(P i).trace1 g`, `(P i).trace2 g`, and `(P i).similitude g`
   automatically land in `𝕋` for EVERY `g : G`.
2. There exists a **unique** continuous `P_𝕋 : SymplecticPseudoRep4 G 𝕋` matching
   `spinorHeckePoly A_𝕋 B_𝕋 m q` and similitude `q^{2m+2}` at every `q ∈ S`, and `P_𝕋` projects
   subdirectly to `P i` for every `i : I`. -/
theorem existsUnique_dense_subdirect_symplecticPseudoRep4 {G I : Type*} [Group G]
    [TopologicalSpace G] (ℓ : ℕ) [Fact ℓ.Prime] {K : I → Type*}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (𝕋 : Subring (∀ i : I, padicIntRing (K i) ℓ))
    (m : ℕ) (S : Set ℕ) (Frob : ℕ → G)
    (A_𝕋 B_𝕋 : ℕ → 𝕋)
    (hclosed : @IsClosed (∀ i : I, padicIntRing (K i) ℓ)
      (@Pi.topologicalSpace I (fun i ↦ padicIntRing (K i) ℓ)
        (fun i ↦ padicIntRingTopology (K i) ℓ)) (𝕋 : Set (∀ i : I, padicIntRing (K i) ℓ)))
    (hDense : Dense (Frob '' S))
    (P : ∀ i : I, SymplecticPseudoRep4 G (padicIntRing (K i) ℓ))
    (hP_cont : ∀ i : I,
      @SymplecticPseudoRep4.IsContinuous G (padicIntRing (K i) ℓ) _ _ _
        (padicIntRingTopology (K i) ℓ) (P i))
    (hP_frob : ∀ q ∈ S, ∀ i : I,
      (P i).charpoly (Frob q) =
        (spinorHeckePoly A_𝕋 B_𝕋 m q).map ((Pi.evalRingHom _ i).comp 𝕋.subtype) ∧
      ((P i).similitude (Frob q) : padicIntRing (K i) ℓ) = ((q : ℕ) : padicIntRing (K i) ℓ) ^
        siegelMotivicWeight m) :
    let _ : ∀ i : I, TopologicalSpace (padicIntRing (K i) ℓ) :=
      fun i ↦ padicIntRingTopology (K i) ℓ
    ∃! P_𝕋 : SymplecticPseudoRep4 G 𝕋,
      P_𝕋.IsContinuous ∧
      (∀ q ∈ S, P_𝕋.charpoly (Frob q) = spinorHeckePoly A_𝕋 B_𝕋 m q ∧
        (P_𝕋.similitude (Frob q) : 𝕋) = ((q : 𝕋) ^ siegelMotivicWeight m)) ∧
      (∀ i : I, P_𝕋.map ((Pi.evalRingHom _ i).comp 𝕋.subtype) = P i) := by
  let _ : ∀ i : I, TopologicalSpace (padicIntRing (K i) ℓ) :=
    fun i ↦ padicIntRingTopology (K i) ℓ
  have _ : ∀ i : I, T2Space (padicIntRing (K i) ℓ) := fun i ↦ t2Space_padicIntRing (K i) ℓ
  have _ : T2Space (∀ i : I, padicIntRing (K i) ℓ) := Pi.t2Space
  have _ : T2Space 𝕋 := inferInstance
  have hcont_t1 : Continuous (fun g : G ↦ fun i : I ↦ (P i).trace1 g) :=
    continuous_pi fun i ↦ (hP_cont i).1
  have hcont_t2 : Continuous (fun g : G ↦ fun i : I ↦ (P i).trace2 g) :=
    continuous_pi fun i ↦ (hP_cont i).2.1
  have hcont_ν : Continuous (fun g : G ↦ fun i : I ↦ ((P i).similitude g : padicIntRing (K i) ℓ)) :=
    continuous_pi fun i ↦ (hP_cont i).2.2
  have ht1_on : ∀ g ∈ Frob '' S, (fun i : I ↦ (P i).trace1 g) ∈ (𝕋 : Set _) := by
    rintro _ ⟨q, hqS, rfl⟩
    have heq : (fun i : I ↦ (P i).trace1 (Frob q)) = (A_𝕋 q : ∀ i : I, padicIntRing (K i) ℓ) := by
      funext i
      have h3 := congrArg (fun p : (padicIntRing (K i) ℓ)[X] ↦ p.coeff 3) (hP_frob q hqS i).1
      rw [SymplecticPseudoRep4.charpoly, coeff_spinorHeckePolySimilitude,
        map_spinorHeckePoly, spinorHeckePoly_eq_similitude, coeff_spinorHeckePolySimilitude] at h3
      exact neg_inj.mp h3
    rw [heq]; exact (A_𝕋 q).2
  have ht2_on : ∀ g ∈ Frob '' S, (fun i : I ↦ (P i).trace2 g) ∈ (𝕋 : Set _) := by
    rintro _ ⟨q, hqS, rfl⟩
    have heq : (fun i : I ↦ (P i).trace2 (Frob q)) = (B_𝕋 q : ∀ i : I, padicIntRing (K i) ℓ) := by
      funext i
      have h2 := congrArg (fun p : (padicIntRing (K i) ℓ)[X] ↦ p.coeff 2) (hP_frob q hqS i).1
      rw [SymplecticPseudoRep4.charpoly, coeff_spinorHeckePolySimilitude,
        map_spinorHeckePoly, spinorHeckePoly_eq_similitude, coeff_spinorHeckePolySimilitude] at h2
      exact h2
    rw [heq]; exact (B_𝕋 q).2
  have hν_on : ∀ g ∈ Frob '' S,
      (fun i : I ↦ ((P i).similitude g : padicIntRing (K i) ℓ)) ∈ (𝕋 : Set _) := by
    rintro _ ⟨q, hqS, rfl⟩
    have heq : (fun i : I ↦ ((P i).similitude (Frob q) : padicIntRing (K i) ℓ)) =
        (((q : 𝕋) ^ siegelMotivicWeight m : 𝕋) : ∀ i : I, padicIntRing (K i) ℓ) := by
      funext i
      rw [(hP_frob q hqS i).2]
      simp
    rw [heq]; exact ((q : 𝕋) ^ siegelMotivicWeight m).2
  have ht1_all : ∀ g : G, (fun i : I ↦ (P i).trace1 g) ∈ 𝕋 := fun g ↦ by
    have hsub : closure (Frob '' S) ⊆
        (fun x : G ↦ fun i : I ↦ (P i).trace1 x) ⁻¹' (𝕋 : Set _) :=
      closure_minimal (fun x hx ↦ ht1_on x hx) (hclosed.preimage hcont_t1)
    rw [hDense.closure_eq] at hsub
    exact hsub (Set.mem_univ g)
  have ht2_all : ∀ g : G, (fun i : I ↦ (P i).trace2 g) ∈ 𝕋 := fun g ↦ by
    have hsub : closure (Frob '' S) ⊆
        (fun x : G ↦ fun i : I ↦ (P i).trace2 x) ⁻¹' (𝕋 : Set _) :=
      closure_minimal (fun x hx ↦ ht2_on x hx) (hclosed.preimage hcont_t2)
    rw [hDense.closure_eq] at hsub
    exact hsub (Set.mem_univ g)
  have hν_all : ∀ g : G, (fun i : I ↦ ((P i).similitude g : padicIntRing (K i) ℓ)) ∈ 𝕋 := fun g ↦ by
    have hsub : closure (Frob '' S) ⊆
        (fun x : G ↦ fun i : I ↦ ((P i).similitude x : padicIntRing (K i) ℓ)) ⁻¹' (𝕋 : Set _) :=
      closure_minimal (fun x hx ↦ hν_on x hx) (hclosed.preimage hcont_ν)
    rw [hDense.closure_eq] at hsub
    exact hsub (Set.mem_univ g)
  obtain ⟨P_𝕋, hP_proj, -⟩ :=
    existsUnique_subdirect_symplecticPseudoRep4 𝕋 P ht1_all ht2_all hν_all
  have hP_𝕋_cont : P_𝕋.IsContinuous := by
    have h1 : (fun g : G ↦ (P_𝕋.trace1 g : ∀ i, padicIntRing (K i) ℓ)) =
        (fun g : G ↦ fun i : I ↦ (P i).trace1 g) := by
      funext g i
      exact congrArg (fun X : SymplecticPseudoRep4 G (padicIntRing (K i) ℓ) ↦ X.trace1 g)
        (hP_proj i)
    have h2 : (fun g : G ↦ (P_𝕋.trace2 g : ∀ i, padicIntRing (K i) ℓ)) =
        (fun g : G ↦ fun i : I ↦ (P i).trace2 g) := by
      funext g i
      exact congrArg (fun X : SymplecticPseudoRep4 G (padicIntRing (K i) ℓ) ↦ X.trace2 g)
        (hP_proj i)
    have h3 : (fun g : G ↦ ((P_𝕋.similitude g : 𝕋) : ∀ i, padicIntRing (K i) ℓ)) =
        (fun g : G ↦ fun i : I ↦ ((P i).similitude g : padicIntRing (K i) ℓ)) := by
      funext g i
      exact congrArg (fun X : SymplecticPseudoRep4 G (padicIntRing (K i) ℓ) ↦
        (X.similitude g : padicIntRing (K i) ℓ)) (hP_proj i)
    refine ⟨continuous_induced_rng.mpr (by simpa [Function.comp_def, h1] using hcont_t1),
      continuous_induced_rng.mpr (by simpa [Function.comp_def, h2] using hcont_t2),
      continuous_induced_rng.mpr (by simpa [Function.comp_def, h3] using hcont_ν)⟩
  have hP_𝕋_frob : ∀ q ∈ S, P_𝕋.charpoly (Frob q) = spinorHeckePoly A_𝕋 B_𝕋 m q ∧
      (P_𝕋.similitude (Frob q) : 𝕋) = ((q : 𝕋) ^ siegelMotivicWeight m) := fun q hqS ↦ by
    have hνq : (P_𝕋.similitude (Frob q) : 𝕋) = ((q : 𝕋) ^ siegelMotivicWeight m) := by
      apply Subtype.ext; funext i
      have hi := congrArg (fun X : SymplecticPseudoRep4 G (padicIntRing (K i) ℓ) ↦
        (X.similitude (Frob q) : padicIntRing (K i) ℓ)) (hP_proj i)
      have hcoe : ((P_𝕋.map ((Pi.evalRingHom _ i).comp 𝕋.subtype)).similitude (Frob q) :
          padicIntRing (K i) ℓ) =
          ((P_𝕋.similitude (Frob q) : 𝕋) : ∀ j, padicIntRing (K j) ℓ) i := rfl
      rw [hcoe] at hi
      rw [hi, (hP_frob q hqS i).2]
      simp
    refine ⟨?_, hνq⟩
    ext k i
    have hi := congrArg (fun X : SymplecticPseudoRep4 G (padicIntRing (K i) ℓ) ↦
      (X.charpoly (Frob q)).coeff k) (hP_proj i)
    rw [SymplecticPseudoRep4.charpoly_map, Polynomial.coeff_map] at hi
    change ((Pi.evalRingHom _ i).comp 𝕋.subtype) ((P_𝕋.charpoly (Frob q)).coeff k) = _
    rw [hi, (hP_frob q hqS i).1, Polynomial.coeff_map]
    rfl
  refine ⟨P_𝕋, ⟨hP_𝕋_cont, hP_𝕋_frob, hP_proj⟩, fun Q ⟨hQ_cont, hQ_frob, _⟩ ↦ ?_⟩
  refine SymplecticPseudoRep4.eq_of_charpoly_eqOn_dense hQ_cont hP_𝕋_cont hDense ?_ ?_
  · rintro _ ⟨q, hqS, rfl⟩
    rw [(hQ_frob q hqS).1, (hP_𝕋_frob q hqS).1]
  · rintro _ ⟨q, hqS, rfl⟩
    rw [(hQ_frob q hqS).2, (hP_𝕋_frob q hqS).2]

end SymplecticPseudorepresentations

/-! ### 3. Unified Siegel Eichler--Shimura Quartic Correspondence -/

section MasterSynthesis

/-- **Siegel Eichler--Shimura--Faltings--Chai--Weissauer quartic correspondence**:
let `𝕋_ℚ ≃ₐ[ℚ] ∀ i : I, K i` be a finite-dimensional commutative semisimple `ℚ`-algebra of number
fields whose `ℚ_[ℓ]`-base change acts faithfully on a finite-dimensional `ℚ_[ℓ]`-vector space `W`
with a commuting `G`-action satisfying the quartic Eichler--Shimura congruence
`Q_q(Frob q) = 0` at unramified primes `q ∤ 2 N ℓ` and punctual Weil purity `|ι(α_{i,j})| = q^{m+1}`
under every complex embedding `ι : K_i →+* ℂ`. Then:
1. `∑ i, [K_i : ℚ] ≤ dim_{ℚ_[ℓ]} W`;
2. Every eigenpacket subspace `W_i` is `G`-invariant and its restricted Frobenius operators satisfy
   the `K_i`-projected quartic Eichler--Shimura congruence at every unramified prime `q ∤ 2 N ℓ`;
3. For every `i : I`, every `ι : K_i →+* ℂ`, and every unramified prime `q ∤ 2 N ℓ`, the
   projected trace `A_i(q) ∈ 𝓞 (K i)` satisfies `‖ι(A_i(q))‖ ≤ 4 q^{m+1}`,
   `‖ι(B_i(q))‖ ≤ 6 q^{2m+2}`, and admits unit-circle symplectic Satake parameters
   `β₀ β₃ = β₁ β₂ = 1` with `‖β_j‖ = 1` factoring `Q_{i,q}(X)`;
4. On any closed integral Hecke subring `𝕋 ⊆ ∀ i, 𝓞 (K i) ⊗[ℤ] ℤ_[ℓ]` containing the unramified
   Hecke operators `(A_i(q) ⊗ 1)_i`, `(B_i(q) ⊗ 1)_i`, any dense unramified Frobenius locus
   together with matching continuous packet pseudorepresentations `P i` induces a unique continuous
   subdirect `𝕋`-valued degree-4 symplectic pseudorepresentation matching `Q_q(X)` at all
   unramified primes `q ∤ 2 N ℓ`. -/
theorem siegel_eichler_shimura_quartic_correspondence
    {G I T_Q W : Type*} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (N ℓ m : ℕ) [Fact ℓ.Prime]
    [CommRing T_Q] [Algebra ℚ T_Q]
    [AddCommGroup W] [Module ℚ_[ℓ] W] [FiniteDimensional ℚ_[ℓ] W]
    [Module (ℚ_[ℓ] ⊗[ℚ] T_Q) W] [IsScalarTower ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] T_Q) W]
    (eT : T_Q ≃ₐ[ℚ] ∀ i : I, K i)
    (hfaith : Function.Injective (Algebra.lsmul ℚ_[ℓ] ℚ_[ℓ] W :
      (ℚ_[ℓ] ⊗[ℚ] T_Q) →ₐ[ℚ_[ℓ]] Module.End ℚ_[ℓ] W))
    (ρW : G →* Module.End ℚ_[ℓ] W)
    (hcomm : ∀ (g : G) (t : T_Q) (w : W),
      ρW g (((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] t) • w) = ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] t) • ρW g w)
    (Frob : ℕ → G) (A B : ℕ → T_Q)
    (A_int B_int : ∀ i : I, ℕ → 𝓞 (K i))
    (hA_int : ∀ i q, algebraMap (𝓞 (K i)) (K i) (A_int i q) = eT (A q) i)
    (hB_int : ∀ i q, algebraMap (𝓞 (K i)) (K i) (B_int i q) = eT (B q) i)
    (hcong : ∀ q : ℕ, q.Prime → ¬ q ∣ 2 * N * ℓ →
      (ρW (Frob q)) ^ 4 -
        Algebra.lsmul ℚ_[ℓ] ℚ_[ℓ] W ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] A q) ∘ₗ (ρW (Frob q)) ^ 3 +
        Algebra.lsmul ℚ_[ℓ] ℚ_[ℓ] W ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] B q) ∘ₗ (ρW (Frob q)) ^ 2 -
        ((q : ℚ_[ℓ]) ^ siegelMotivicWeight m) •
          (Algebra.lsmul ℚ_[ℓ] ℚ_[ℓ] W ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] A q) ∘ₗ ρW (Frob q)) +
        ((q : ℚ_[ℓ]) ^ (2 * siegelMotivicWeight m)) • LinearMap.id = 0)
    (hpure : ∀ (i : I) (ι : K i →+* ℂ) (q : ℕ), q.Prime → ¬ q ∣ 2 * N * ℓ →
      IsQuarticWeilPure ι m q (algebraMap (𝓞 (K i)) (K i) (A_int i q))
        (algebraMap (𝓞 (K i)) (K i) (B_int i q)))
    (𝕋 : Subring (∀ i : I, padicIntRing (K i) ℓ))
    (hclosed : @IsClosed (∀ i : I, padicIntRing (K i) ℓ)
      (@Pi.topologicalSpace I (fun i ↦ padicIntRing (K i) ℓ)
        (fun i ↦ padicIntRingTopology (K i) ℓ)) (𝕋 : Set (∀ i : I, padicIntRing (K i) ℓ)))
    (hA_𝕋 : ∀ q : ℕ, (fun i : I ↦ intToPadicIntRing (K i) ℓ (A_int i q)) ∈ 𝕋)
    (hB_𝕋 : ∀ q : ℕ, (fun i : I ↦ intToPadicIntRing (K i) ℓ (B_int i q)) ∈ 𝕋)
    (hDense : Dense (Frob '' {q : ℕ | q.Prime ∧ ¬ q ∣ 2 * N * ℓ}))
    (P : ∀ i : I, SymplecticPseudoRep4 G (padicIntRing (K i) ℓ))
    (hP_cont : ∀ i : I,
      @SymplecticPseudoRep4.IsContinuous G (padicIntRing (K i) ℓ) _ _ _
        (padicIntRingTopology (K i) ℓ) (P i))
    (hP_frob : ∀ q : ℕ, q.Prime → ¬ q ∣ 2 * N * ℓ → ∀ i : I,
      (P i).charpoly (Frob q) =
        spinorHeckePoly (fun n ↦ intToPadicIntRing (K i) ℓ (A_int i n))
          (fun n ↦ intToPadicIntRing (K i) ℓ (B_int i n)) m q ∧
      ((P i).similitude (Frob q) : padicIntRing (K i) ℓ) =
        ((q : ℕ) : padicIntRing (K i) ℓ) ^ siegelMotivicWeight m) :
    let _ : ∀ i : I, TopologicalSpace (padicIntRing (K i) ℓ) :=
      fun i ↦ padicIntRingTopology (K i) ℓ
    let A_𝕋 : ℕ → 𝕋 := fun q ↦ ⟨fun i ↦ intToPadicIntRing (K i) ℓ (A_int i q), hA_𝕋 q⟩
    let B_𝕋 : ℕ → 𝕋 := fun q ↦ ⟨fun i ↦ intToPadicIntRing (K i) ℓ (B_int i q), hB_𝕋 q⟩
    (∑ i : I, Module.finrank ℚ (K i) ≤ Module.finrank ℚ_[ℓ] W) ∧
    (∀ (i : I) (g : G), packetSubspace ℚ_[ℓ] W eT i ≤ (packetSubspace ℚ_[ℓ] W eT i).comap (ρW g)) ∧
    (∀ (i : I) (q : ℕ), q.Prime → ¬ q ∣ 2 * N * ℓ →
      let Wi := packetSubspace ℚ_[ℓ] W eT i
      let Fi : Module.End ℚ_[ℓ] Wi :=
        (ρW (Frob q)).restrict (fun _ hx ↦ packetSubspace_le_comap ℚ_[ℓ] W eT (ρW (Frob q))
          (hcomm (Frob q)) i hx)
      let Ai : T_Q := eT.symm (Pi.single i (eT (A q) i))
      let Bi : T_Q := eT.symm (Pi.single i (eT (B q) i))
      ∀ w : Wi,
        ((Fi ^ 4) w : W) - (((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] Ai) • ((Fi ^ 3) w : W)) +
          (((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] Bi) • ((Fi ^ 2) w : W)) -
          ((q : ℚ_[ℓ]) ^ siegelMotivicWeight m) • (((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] Ai) • (Fi w : W)) +
          ((q : ℚ_[ℓ]) ^ (2 * siegelMotivicWeight m)) • (w : W) = 0) ∧
    (∀ (i : I) (ι : K i →+* ℂ) (q : ℕ), q.Prime → ¬ q ∣ 2 * N * ℓ →
      ∃ β : Fin 4 → ℂ,
        IsSymplecticSatakePair β 1 ∧ IsUnitSymplecticSatake β ∧
        (spinorHeckePoly (fun n ↦ eT (A n) i) (fun n ↦ eT (B n) i) m q).map ι =
          ∏ j : Fin 4, (X - C ((q : ℂ) ^ (m + 1) * β j)) ∧
        ‖ι (algebraMap (𝓞 (K i)) (K i) (A_int i q))‖ ≤ 4 * (q : ℝ) ^ (m + 1) ∧
        ‖ι (algebraMap (𝓞 (K i)) (K i) (B_int i q))‖ ≤ 6 * (q : ℝ) ^ siegelMotivicWeight m) ∧
    (∃! P_𝕋 : SymplecticPseudoRep4 G 𝕋,
      P_𝕋.IsContinuous ∧
      (∀ q : ℕ, q.Prime → ¬ q ∣ 2 * N * ℓ →
        P_𝕋.charpoly (Frob q) = spinorHeckePoly A_𝕋 B_𝕋 m q ∧
        (P_𝕋.similitude (Frob q) : 𝕋) = ((q : 𝕋) ^ siegelMotivicWeight m)) ∧
      (∀ i : I, P_𝕋.map ((Pi.evalRingHom _ i).comp 𝕋.subtype) = P i)) := by
  let _ : ∀ i : I, TopologicalSpace (padicIntRing (K i) ℓ) :=
    fun i ↦ padicIntRingTopology (K i) ℓ
  let A_𝕋 : ℕ → 𝕋 := fun q ↦ ⟨fun i ↦ intToPadicIntRing (K i) ℓ (A_int i q), hA_𝕋 q⟩
  let B_𝕋 : ℕ → 𝕋 := fun q ↦ ⟨fun i ↦ intToPadicIntRing (K i) ℓ (B_int i q), hB_𝕋 q⟩
  refine ⟨sum_finrank_coeffField_le_finrank_of_faithful ℚ_[ℓ] W eT hfaith,
    fun i g ↦ packetSubspace_le_comap ℚ_[ℓ] W eT (ρW g) (hcomm g) i,
    fun i q hp hu ↦ packetSubspace_invariant_and_quartic_congruence ℚ_[ℓ] W eT A B m q
      (ρW (Frob q)) (hcomm (Frob q)) (hcong q hp hu) i, ?_, ?_⟩
  · intro i ι q hq_prime hq_unram
    obtain ⟨β, hpair, hunit, hprod, -, hba, hbb⟩ :=
      ramanujan_satake_of_isQuarticWeilPure ι hq_prime.one_le (hpure i ι q hq_prime hq_unram)
    refine ⟨β, hpair, hunit, ?_, hba, hbb⟩
    rw [spinorHeckePoly_eq_similitude, ← hA_int i q, ← hB_int i q]
    exact hprod
  · have hS_frob : ∀ q ∈ {n : ℕ | n.Prime ∧ ¬ n ∣ 2 * N * ℓ}, ∀ i : I,
        (P i).charpoly (Frob q) =
          (spinorHeckePoly A_𝕋 B_𝕋 m q).map ((Pi.evalRingHom _ i).comp 𝕋.subtype) ∧
        ((P i).similitude (Frob q) : padicIntRing (K i) ℓ) =
          ((q : ℕ) : padicIntRing (K i) ℓ) ^ siegelMotivicWeight m := by
      rintro q ⟨hq_p, hq_u⟩ i
      refine ⟨?_, (hP_frob q hq_p hq_u i).2⟩
      rw [(hP_frob q hq_p hq_u i).1, map_spinorHeckePoly]
      rfl
    obtain ⟨P_𝕋, ⟨hcont, hfrob, hproj⟩, huniq⟩ :=
      existsUnique_dense_subdirect_symplecticPseudoRep4 ℓ 𝕋 m {n : ℕ | n.Prime ∧ ¬ n ∣ 2 * N * ℓ}
        Frob A_𝕋 B_𝕋 hclosed hDense P hP_cont hS_frob
    refine ⟨P_𝕋, ⟨hcont, fun q hp hu ↦ hfrob q ⟨hp, hu⟩, hproj⟩, fun Q ⟨hQc, hQf, hQp⟩ ↦ ?_⟩
    exact huniq Q ⟨hQc, fun q ⟨hp, hu⟩ ↦ hQf q hp hu, hQp⟩

end MasterSynthesis

/-! ### 4. Concrete `GSp_4` Pseudorepresentation and Wedderburn Eigenpacket Realization -/

section ConcreteRealization

/-- **Concrete `GSp_4` pseudorepresentation and Wedderburn realization**:
1. The tempered matrix `temperedSpinorMatrix5 ℚ` has determinant `625 ≠ 0` and generates a
   cyclic `GSp_4(ℚ)`-representation `ρ : Multiplicative ℤ →* (Matrix (Fin 4) (Fin 4) ℚ)ˣ` whose
   associated `SymplecticPseudoRep4.ofGSp4Rep` has spinor characteristic polynomial
   `X^4 - 14 X^3 + 98 X^2 - 350 X + 625` and similitude `25` at the Frobenius generator `1`.
2. For every prime `ℓ`, on the 4-dimensional `ℚ_[ℓ]`-module `Fin 4 → ℚ_[ℓ]` with faithful
   `ℚ_[ℓ] ⊗[ℚ] ℚ`-action (`Function.Injective (Algebra.lsmul ℚ_[ℓ] ℚ_[ℓ] (Fin 4 → ℚ_[ℓ]))`), the
   eigenpacket dimension bound yields `∑ _ : Unit, [ℚ : ℚ] = 1 ≤ 4 = dim_{ℚ_[ℓ]} (Fin 4 → ℚ_[ℓ])`.
-/
theorem temperedSpinorMatrix5_pseudoRep_and_wedderburn_realization :
    (temperedSpinorMatrix5 ℚ).det = 625 ∧
    (∃ (ρ : Multiplicative ℤ →* (Matrix (Fin 4) (Fin 4) ℚ)ˣ) (ν : Multiplicative ℤ →* ℚˣ)
      (hsymp : ∀ g, IsSymplecticSimilitude4 (ρ g : Matrix (Fin 4) (Fin 4) ℚ) (ν g : ℚ)),
      (ρ (Multiplicative.ofAdd (1 : ℤ)) : Matrix (Fin 4) (Fin 4) ℚ) = temperedSpinorMatrix5 ℚ ∧
      (SymplecticPseudoRep4.ofGSp4Rep ρ ν hsymp).charpoly (Multiplicative.ofAdd (1 : ℤ)) =
        spinorHeckePolySimilitude (14 : ℚ) 98 25 ∧
      ((SymplecticPseudoRep4.ofGSp4Rep ρ ν hsymp).similitude (Multiplicative.ofAdd (1 : ℤ)) : ℚ) =
        25) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime],
      let _ : Module (ℚ_[ℓ] ⊗[ℚ] ℚ) (Fin 4 → ℚ_[ℓ]) :=
        Module.compHom (Fin 4 → ℚ_[ℓ]) (Algebra.TensorProduct.rid ℚ ℚ_[ℓ] ℚ_[ℓ]).toRingHom
      let _ : IsScalarTower ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] ℚ) (Fin 4 → ℚ_[ℓ]) :=
        { smul_assoc c x w := by
            ext j
            change (Algebra.TensorProduct.rid ℚ ℚ_[ℓ] ℚ_[ℓ] (c • x)) * w j =
              c * (Algebra.TensorProduct.rid ℚ ℚ_[ℓ] ℚ_[ℓ] x * w j)
            rw [map_smul, smul_eq_mul, mul_assoc] }
      Function.Injective (Algebra.lsmul ℚ_[ℓ] ℚ_[ℓ] (Fin 4 → ℚ_[ℓ]) :
        (ℚ_[ℓ] ⊗[ℚ] ℚ) →ₐ[ℚ_[ℓ]] Module.End ℚ_[ℓ] (Fin 4 → ℚ_[ℓ])) ∧
      ∑ _ : Unit, Module.finrank ℚ ℚ ≤ Module.finrank ℚ_[ℓ] (Fin 4 → ℚ_[ℓ])) := by
  have hprop := temperedSpinorMatrix5_properties
  have hdet : (temperedSpinorMatrix5 ℚ).det = 625 := by
    rw [det_of_isSymplecticSimilitude4 hprop.1]
    norm_num
  have hdet_u : IsUnit (temperedSpinorMatrix5 ℚ).det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let M_u : (Matrix (Fin 4) (Fin 4) ℚ)ˣ :=
    (Matrix.isUnit_iff_isUnit_det (temperedSpinorMatrix5 ℚ)).mpr hdet_u |>.unit
  have hM_val : (M_u : Matrix (Fin 4) (Fin 4) ℚ) = temperedSpinorMatrix5 ℚ :=
    IsUnit.unit_spec _
  let ν_u : ℚˣ := Units.mk0 (25 : ℚ) (by norm_num)
  have hM_symp : IsSymplecticSimilitude4 (M_u : Matrix (Fin 4) (Fin 4) ℚ) (ν_u : ℚ) := by
    rw [hM_val]
    exact hprop.1
  let ρ : Multiplicative ℤ →* (Matrix (Fin 4) (Fin 4) ℚ)ˣ := zpowersHom _ M_u
  let ν : Multiplicative ℤ →* ℚˣ := zpowersHom _ ν_u
  have hsymp_all : ∀ g : Multiplicative ℤ,
      IsSymplecticSimilitude4 (ρ g : Matrix (Fin 4) (Fin 4) ℚ) (ν g : ℚ) := by
    intro g
    have hpow_nat : ∀ n : ℕ,
        IsSymplecticSimilitude4 ((M_u ^ n : (Matrix (Fin 4) (Fin 4) ℚ)ˣ) :
          Matrix (Fin 4) (Fin 4) ℚ) ((ν_u ^ n : ℚˣ) : ℚ) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, Units.val_one, Units.val_one]
        exact isSymplecticSimilitude4_one ℚ
      | succ n ih =>
        rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul]
        exact isSymplecticSimilitude4_mul ih hM_symp
    change IsSymplecticSimilitude4
      ((M_u ^ Multiplicative.toAdd g : (Matrix (Fin 4) (Fin 4) ℚ)ˣ) :
        Matrix (Fin 4) (Fin 4) ℚ)
      ((ν_u ^ Multiplicative.toAdd g : ℚˣ) : ℚ)
    cases Multiplicative.toAdd g with
    | ofNat n =>
      rw [show Int.ofNat n = (n : ℤ) from rfl, zpow_natCast, zpow_natCast]
      exact hpow_nat n
    | negSucc n =>
      simpa only [zpow_negSucc] using isSymplecticSimilitude4_inv (M_u ^ (n + 1)) (ν_u ^ (n + 1))
        (hpow_nat (n + 1))
  have h1 : (ρ (Multiplicative.ofAdd (1 : ℤ)) : Matrix (Fin 4) (Fin 4) ℚ) =
      temperedSpinorMatrix5 ℚ := by
    change ((M_u ^ (1 : ℤ) : (Matrix (Fin 4) (Fin 4) ℚ)ˣ) : Matrix (Fin 4) (Fin 4) ℚ) = _
    rw [zpow_one, hM_val]
  refine ⟨hdet, ⟨ρ, ν, hsymp_all, h1, ?_, ?_⟩, fun ℓ _ ↦ ?_⟩
  · rw [SymplecticPseudoRep4.charpoly_ofGSp4Rep, h1]
    exact hprop.2.1
  · change ((ν_u ^ (1 : ℤ) : ℚˣ) : ℚ) = 25
    rw [zpow_one]
    rfl
  · let _ : Module (ℚ_[ℓ] ⊗[ℚ] ℚ) (Fin 4 → ℚ_[ℓ]) :=
      Module.compHom (Fin 4 → ℚ_[ℓ]) (Algebra.TensorProduct.rid ℚ ℚ_[ℓ] ℚ_[ℓ]).toRingHom
    have _ : IsScalarTower ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] ℚ) (Fin 4 → ℚ_[ℓ]) :=
      { smul_assoc c x w := by
          ext j
          change (Algebra.TensorProduct.rid ℚ ℚ_[ℓ] ℚ_[ℓ] (c • x)) * w j =
            c * (Algebra.TensorProduct.rid ℚ ℚ_[ℓ] ℚ_[ℓ] x * w j)
          rw [map_smul, smul_eq_mul, mul_assoc] }
    let eT : ℚ ≃ₐ[ℚ] (Unit → ℚ) :=
      { toFun := fun q _ ↦ q, invFun := fun f ↦ f (),
        left_inv := fun _ ↦ rfl, right_inv := fun f ↦ funext fun u ↦ by cases u; rfl,
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hfaith : Function.Injective (Algebra.lsmul ℚ_[ℓ] ℚ_[ℓ] (Fin 4 → ℚ_[ℓ]) :
        (ℚ_[ℓ] ⊗[ℚ] ℚ) →ₐ[ℚ_[ℓ]] Module.End ℚ_[ℓ] (Fin 4 → ℚ_[ℓ])) := by
      intro a b hab
      have h0 := congrFun (LinearMap.congr_fun hab (fun _ : Fin 4 ↦ (1 : ℚ_[ℓ]))) 0
      change Algebra.TensorProduct.rid ℚ ℚ_[ℓ] ℚ_[ℓ] a * 1 =
        Algebra.TensorProduct.rid ℚ ℚ_[ℓ] ℚ_[ℓ] b * 1 at h0
      rw [mul_one, mul_one] at h0
      exact (Algebra.TensorProduct.rid ℚ ℚ_[ℓ] ℚ_[ℓ]).injective h0
    exact ⟨hfaith, sum_finrank_coeffField_le_finrank_of_faithful ℚ_[ℓ] (Fin 4 → ℚ_[ℓ]) eT hfaith⟩

/-- **Sharpness of Taylor's `S₅ = 0` axiom**: on `Multiplicative (ZMod 5)`, the naive function
`t₁(1) = 4`, `t₁(g) = 0` (`g ≠ 1`) satisfies all 7 weak pointwise/pair axioms with `t₂(1) = 6`,
`t₂(g) = 0` (`g ≠ 1`), and `ν = 1`, yet fails `taylorPseudoChar5 t₁ = 0` at the constant 5-tuple
of the generator `1 ∈ ZMod 5` (where every 5-cycle contributes `+4` and all other permutations
contribute `0`, yielding `taylorPseudoChar5 t₁ > 0`). -/
theorem taylor_s5_sharpness_zmod5 :
    let t₁ : Multiplicative (ZMod 5) → ℚ := fun g ↦ if g = 1 then 4 else 0
    let t₂ : Multiplicative (ZMod 5) → ℚ := fun g ↦ if g = 1 then 6 else 0
    t₁ 1 = 4 ∧ t₂ 1 = 6 ∧
    (∀ g h, t₁ (g * h) = t₁ (h * g)) ∧
    (∀ g h, t₂ (g * h) = t₂ (h * g)) ∧
    (∀ g, (1 : ℚ) * t₁ g⁻¹ = t₁ g) ∧
    (∀ g, (1 : ℚ) ^ 2 * t₂ g⁻¹ = t₂ g) ∧
    (∀ g, t₁ (g ^ 2) = t₁ g ^ 2 - 2 * t₂ g) ∧
    ∃ g : Fin 5 → Multiplicative (ZMod 5), taylorPseudoChar5 t₁ g ≠ 0 := by
  intro t₁ t₂
  let g1 : Multiplicative (ZMod 5) := Multiplicative.ofAdd (1 : ZMod 5)
  let v : Fin 5 → Multiplicative (ZMod 5) := fun _ ↦ g1
  have hne_nat : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ((k : ℕ) : ZMod 5) ≠ 0 := fun k hk1 hk4 h0 ↦ by
    have hdvd : 5 ∣ k := (ZMod.natCast_eq_zero_iff k 5).mp h0
    have hle : 5 ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega
  have hne1 : g1 ≠ 1 := fun h ↦ hne_nat 1 (by omega) (by omega) (congrArg Multiplicative.toAdd h)
  have hne2 : g1 * g1 ≠ 1 := fun h ↦ by
    have hadd := congrArg Multiplicative.toAdd h
    simp only [toAdd_mul, toAdd_one, g1, toAdd_ofAdd] at hadd
    exact hne_nat 2 (by omega) (by omega) (by push_cast; linear_combination hadd)
  have hne3 : g1 * g1 * g1 ≠ 1 := fun h ↦ by
    have hadd := congrArg Multiplicative.toAdd h
    simp only [toAdd_mul, toAdd_one, g1, toAdd_ofAdd] at hadd
    exact hne_nat 3 (by omega) (by omega) (by push_cast; linear_combination hadd)
  have hne4 : g1 * g1 * g1 * g1 ≠ 1 := fun h ↦ by
    have hadd := congrArg Multiplicative.toAdd h
    simp only [toAdd_mul, toAdd_one, g1, toAdd_ofAdd] at hadd
    exact hne_nat 4 (by omega) (by omega) (by push_cast; linear_combination hadd)
  have heq5 : g1 * g1 * g1 * g1 * g1 = 1 := by
    apply Multiplicative.toAdd.injective
    change ((1 + 1 + 1 + 1 + 1 : ℕ) : ZMod 5) = 0
    exact ZMod.natCast_self 5
  have hmin0 : ∀ σ : Equiv.Perm (Fin 5), cycleMin5 σ 0 = 0 := fun σ ↦
    le_antisymm (min_le_left _ _) (Fin.zero_le _)
  have hterm_5 : ∀ σ : Equiv.Perm (Fin 5), cycleLen5 σ 0 = 5 →
      (Equiv.Perm.sign σ : ℤ) • taylorPermProd5 t₁ σ v = 4 := fun σ hlen ↦ by
    have hstep : ∀ a b : ℕ, a < b → b - a ≤ 4 → (σ ^ a) 0 ≠ (σ ^ b) 0 := fun a b hab hle heq ↦ by
      have hfix : (σ ^ (b - a)) 0 = 0 := (σ ^ a).injective <| by
        change ((σ ^ a) * (σ ^ (b - a))) 0 = (σ ^ a) 0
        rw [← pow_add, Nat.add_sub_cancel' hab.le]; exact heq.symm
      rw [cycleLen5_eq] at hlen
      split_ifs at hlen with h1 h2 h3 h4
      · omega
      · omega
      · omega
      · omega
      · have hpos : 1 ≤ b - a := by omega
        interval_cases (b - a)
        · exact h1 (by simpa using hfix)
        · exact h2 hfix
        · exact h3 hfix
        · exact h4 hfix
    let f : Fin 5 → Fin 5 := fun t ↦ (σ ^ t.1) 0
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp fun a b hab ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hstep a.1 b.1 hlt (by omega) hab
      · exact hstep b.1 a.1 hgt (by omega) hab.symm
    have hmin_all : ∀ x : Fin 5, cycleMin5 σ x = 0 := fun x ↦ by
      obtain ⟨t, rfl⟩ := hf_surj x
      refine le_antisymm ?_ (Fin.zero_le _)
      have h0 : ∃ j < 5, (σ ^ j) ((σ ^ t.1) 0) = 0 := by
        by_cases ht0 : t.1 = 0
        · exact ⟨0, by omega, by simp [ht0]⟩
        · refine ⟨5 - t.1, by omega, ?_⟩
          change ((σ ^ (5 - t.1)) * (σ ^ t.1)) 0 = 0
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h5 : (σ ^ 5) 0 = 0 := by
            have hpow5 : (σ ^ 5) 0 = f 0 := by
              obtain ⟨u, hu⟩ := hf_surj ((σ ^ 5) 0)
              rcases Nat.eq_zero_or_pos u.1 with hu0 | hupos
              · rw [← hu]; simp [f, hu0]
              · exact absurd hu (hstep u.1 5 u.2 (by omega))
            simpa [f] using hpow5
          exact h5
      obtain ⟨j, hj5, hj⟩ := h0
      rw [← hj, cycleMin5_eq]
      interval_cases j
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _)))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hprod : taylorPermProd5 t₁ σ v = 4 := by
      rw [taylorPermProd5_eq, Finset.prod_eq_single (0 : Fin 5)]
      · simp [hmin0, cycleWord5_eq, hlen, v, heq5, t₁]
      · intro k _ hk; simp [hmin_all k, hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnofix : ∀ x : Fin 5, σ x ≠ x := fun x hx ↦ by
      obtain ⟨t, rfl⟩ := hf_surj x
      have h0fix : σ 0 = 0 := (σ ^ t.1).injective <| by
        change (σ ^ t.1) (σ 0) = (σ ^ t.1) 0
        have hcomm : (σ ^ t.1) (σ 0) = σ ((σ ^ t.1) 0) := by
          change ((σ ^ t.1) * σ) 0 = (σ * (σ ^ t.1)) 0
          rw [← pow_succ, ← pow_succ']
        rw [hcomm]; exact hx
      exact hstep 0 1 (by omega) (by omega) (by simpa using h0fix.symm)
    have hcyc : σ.IsCycle := ⟨0, hnofix 0, fun y _ ↦ by
      obtain ⟨t, rfl⟩ := hf_surj y
      exact ⟨(t.1 : ℤ), by simp [f]⟩⟩
    have hsupp : σ.support = Finset.univ := by
      ext x; simp [Equiv.Perm.mem_support, hnofix x]
    have hsign : Equiv.Perm.sign σ = 1 := by
      rw [hcyc.sign, hsupp, Finset.card_univ, Fintype.card_fin]
      apply Units.ext
      norm_num
    rw [hsign, hprod]
    norm_num
  have hterm_nonneg : ∀ σ : Equiv.Perm (Fin 5),
      0 ≤ (Equiv.Perm.sign σ : ℤ) • taylorPermProd5 t₁ σ v := fun σ ↦ by
    by_cases h5 : cycleLen5 σ 0 = 5
    · rw [hterm_5 σ h5]; norm_num
    · have hprod0 : taylorPermProd5 t₁ σ v = 0 := by
        rw [taylorPermProd5_eq]
        refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 5)) ?_
        rw [ite_eq_left (hmin0 σ)]
        have hlen_lt : cycleLen5 σ 0 < 5 := by
          rw [cycleLen5_eq] at h5 ⊢; split_ifs at h5 ⊢ <;> omega
        have hlen_pos : 1 ≤ cycleLen5 σ 0 := by rw [cycleLen5_eq]; split_ifs <;> omega
        have hcw : cycleWord5 σ v 0 ≠ 1 := by
          rw [cycleWord5_eq]
          set r := cycleLen5 σ 0
          interval_cases r
          · exact hne1
          · exact hne2
          · exact hne3
          · exact hne4
        simp [t₁, hcw]
      rw [hprod0, smul_zero]
  refine ⟨rfl, rfl, fun g h ↦ by rw [mul_comm], fun g h ↦ by rw [mul_comm],
    fun g ↦ by simp [t₁], fun g ↦ by simp [t₂], fun g ↦ ?_, v, ?_⟩
  · have hiff : g ^ 2 = 1 ↔ g = 1 := by
      constructor
      · intro h
        have hadd : Multiplicative.toAdd g + Multiplicative.toAdd g = 0 := by
          simpa [sq] using congrArg Multiplicative.toAdd h
        have hz : Multiplicative.toAdd g = 0 := by
          have h2x : ((2 : ℕ) : ZMod 5) * Multiplicative.toAdd g = 0 := by
            push_cast; linear_combination hadd
          have h2inv : ((3 : ℕ) : ZMod 5) * ((2 : ℕ) : ZMod 5) = 1 := by
            have h6 : ((6 : ℕ) : ZMod 5) = 1 := by
              have h5 : ((5 : ℕ) : ZMod 5) = 0 := ZMod.natCast_self 5
              calc ((6 : ℕ) : ZMod 5) = ((5 : ℕ) : ZMod 5) + 1 := by push_cast; ring
                _ = 1 := by rw [h5, zero_add]
            calc ((3 : ℕ) : ZMod 5) * ((2 : ℕ) : ZMod 5) = ((6 : ℕ) : ZMod 5) := by
                  push_cast; ring
              _ = 1 := h6
          calc Multiplicative.toAdd g
              = (((3 : ℕ) : ZMod 5) * ((2 : ℕ) : ZMod 5)) * Multiplicative.toAdd g := by
                rw [h2inv, one_mul]
            _ = ((3 : ℕ) : ZMod 5) * (((2 : ℕ) : ZMod 5) * Multiplicative.toAdd g) := by
                rw [mul_assoc]
            _ = 0 := by rw [h2x, mul_zero]
        exact Multiplicative.toAdd.injective hz
      · intro h; simp [h]
    by_cases hg : g = 1
    · subst hg; norm_num [t₁, t₂]
    · have hg2 : g ^ 2 ≠ 1 := fun h ↦ hg (hiff.mp h)
      simp [t₁, t₂, hg, hg2]
  · have hpos : 0 < taylorPseudoChar5 t₁ v := by
      rw [taylorPseudoChar5_eq]
      let c5 : Equiv.Perm (Fin 5) :=
        { toFun := fun i ↦ ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
          invFun := fun i ↦ ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i ↦ Fin.ext (by dsimp; have := i.2; omega)
          right_inv := fun i ↦ Fin.ext (by dsimp; have := i.2; omega) }
      refine Finset.sum_pos' (fun σ _ ↦ hterm_nonneg σ) ⟨c5, Finset.mem_univ _, ?_⟩
      have hc5_val : ∀ k : ℕ, ((c5 ^ k) 0).1 = k % 5 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          change (((c5 ^ k) 0).1 + 1) % 5 = (k + 1) % 5
          rw [ih]; omega
      have hlen_c5 : cycleLen5 c5 0 = 5 := by
        rw [cycleLen5_eq]
        have h1 : c5 0 ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; have := hc5_val 1; simp at this; omega
        have h2 : (c5 ^ 2) 0 ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; have := hc5_val 2; omega
        have h3 : (c5 ^ 3) 0 ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; have := hc5_val 3; omega
        have h4 : (c5 ^ 4) 0 ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; have := hc5_val 4; omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
      rw [hterm_5 c5 hlen_c5]
      norm_num
    exact ne_of_gt hpos

end ConcreteRealization

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.EichlerShimuraQuartic
