/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.CompactAveraging
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.TorusSubgroupSplit
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Instances.ZMod

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# General Compact-Subgroup Quotients and Haar Averaging on Elementary Abelian Lie Groups

This module proves the general compact-subgroup quotient identification and probability Haar
averaging theorem for elementary abelian Lie groups `ElemAbelianModel m n r F` and their
Schwartz–Bruhat spaces `ElemAbelianSchwartz m n r F` under standard Lean axioms.

## Main declarations

- `ElemAbelianSchwartz.saturatedTorusAnnihilator`,
  `ElemAbelianSchwartz.noZeroSMulDivisors_quotient_saturatedTorusAnnihilator`,
  `ElemAbelianSchwartz.exists_intEquiv_saturatedAnnihilator_splitting`,
  `ElemAbelianSchwartz.exists_closed_torus_subgroup_decomp`: saturated character annihilator and
  direct-product decomposition of an arbitrary closed subgroup `K_T ≤ UnitAddTorus (Fin n)` into
  `K_fin × UnitAddTorus (Fin b)` with `K_fin` finite.
- `ElemAbelianSchwartz.exists_addMonoidHom_extend_unitAddTorus`,
  `ElemAbelianSchwartz.torusShearCLM`, `ElemAbelianSchwartz.torusShearCLE`,
  `ElemAbelianSchwartz.exists_finiteQuotient_averaging`: divisible extension of homomorphisms from
  subgroups of a finite abelian group into `UnitAddTorus (Fin a)`, isometric torus-shear
  automorphisms on `ElemAbelianSchwartz`, and open-quotient identification and averaging for any
  finite subgroup `K₁ ≤ ElemAbelianModel m a r F`.
- `ElemAbelianSchwartz.invariantSubmodule`, `ElemAbelianSchwartz.isClosed_invariantSubmodule`,
  `ElemAbelianSchwartz.exists_compactSubgroup_product_decomp`,
  `ElemAbelianSchwartz.integral_eq_finite_torus_average`,
  `ElemAbelianSchwartz.exists_compactQuotient_averaging`: general compact-subgroup decomposition
  `K ≃ₜ+ K₁ × UnitAddTorus (Fin b)`, uniqueness-of-Haar integration formula on `K`, and the full
  open-quotient / Fréchet-isomorphism / probability-Haar averaging theorem.
- `ElemAbelianSchwartz.diagTwistedSubgroup`,
  `ElemAbelianSchwartz.isCompact_diagTwistedSubgroup`,
  `ElemAbelianSchwartz.not_isConnected_diagTwistedSubgroup`,
  `ElemAbelianSchwartz.not_finite_diagTwistedSubgroup`,
  `ElemAbelianSchwartz.diagTwistedSubgroup_quotient_averaging_witness`: concrete non-split,
  disconnected, infinite compact subgroup witness in `ElemAbelianModel 1 2 1 (ZMod 2)`.

## Source correspondence

- F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques*, Bull. Soc. Math. France 89 (1961), 43–75;
  M. S. Osborne, *On the Schwartz–Bruhat space and the Paley–Wiener theorem for locally compact
  abelian groups*, J. Funct. Anal. 19 (1975), 40–49.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal NNReal

namespace SchwartzBruhat

namespace ElemAbelianSchwartz

/-! ### General closed-subgroup decomposition of a torus -/

section ClosedTorusSubgroup

/-- The saturated integer character annihilator of an additive subgroup `K` of
`UnitAddTorus (Fin n)`: weights `w` for which some positive integer multiple lies in
`torusAnnihilator K`. -/
def saturatedTorusAnnihilator {n : ℕ} (K : AddSubgroup (UnitAddTorus (Fin n))) :
    Submodule ℤ (Fin n → ℤ) where
  carrier := {w : Fin n → ℤ | ∃ d : ℕ, 0 < d ∧ (d : ℤ) • w ∈ torusAnnihilator K}
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨d₁, hd₁, h₁⟩ ⟨d₂, hd₂, h₂⟩
    refine ⟨d₁ * d₂, Nat.mul_pos hd₁ hd₂, ?_⟩
    have heq : ((d₁ * d₂ : ℕ) : ℤ) • (w₁ + w₂) =
        (d₂ : ℤ) • ((d₁ : ℤ) • w₁) + (d₁ : ℤ) • ((d₂ : ℤ) • w₂) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [heq]
    exact (torusAnnihilator K).add_mem ((torusAnnihilator K).smul_mem _ h₁)
      ((torusAnnihilator K).smul_mem _ h₂)
  smul_mem' := by
    rintro c w ⟨d, hd, hw⟩
    refine ⟨d, hd, ?_⟩
    rw [smul_comm]
    exact (torusAnnihilator K).smul_mem c hw

/-- Membership characterization of `saturatedTorusAnnihilator K`. -/
theorem mem_saturatedTorusAnnihilator_iff {n : ℕ} (K : AddSubgroup (UnitAddTorus (Fin n)))
    (w : Fin n → ℤ) :
    w ∈ saturatedTorusAnnihilator K ↔ ∃ d : ℕ, 0 < d ∧ (d : ℤ) • w ∈ torusAnnihilator K :=
  Iff.rfl

/-- The character annihilator is contained in its saturation. -/
theorem torusAnnihilator_le_saturatedTorusAnnihilator {n : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin n))) :
    torusAnnihilator K ≤ saturatedTorusAnnihilator K :=
  fun w hw ↦ ⟨1, Nat.one_pos, by simpa using hw⟩

/-- The quotient of `Fin n → ℤ` by `saturatedTorusAnnihilator K` is torsion-free. -/
theorem noZeroSMulDivisors_quotient_saturatedTorusAnnihilator {n : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin n))) :
    NoZeroSMulDivisors ℤ ((Fin n → ℤ) ⧸ saturatedTorusAnnihilator K) := by
  refine ⟨fun {d x} hdx ↦ ?_⟩
  by_cases hd : d = 0
  · exact Or.inl hd
  · right
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      rw [Submodule.Quotient.mk_eq_zero, mem_saturatedTorusAnnihilator_iff]
      have hdw : d • w ∈ saturatedTorusAnnihilator K := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
        exact hdx
      rcases hdw with ⟨m, hm, hmdw⟩
      refine ⟨m * d.natAbs, Nat.mul_pos hm (Int.natAbs_pos.mpr hd), ?_⟩
      rcases Int.natAbs_eq d with hpos | hneg
      · have heq : ((m * d.natAbs : ℕ) : ℤ) • w = (m : ℤ) • (d • w) := by
          rw [Nat.cast_mul, ← hpos, mul_smul]
        rw [heq]; exact hmdw
      · have heq : ((m * d.natAbs : ℕ) : ℤ) • w = (-1 : ℤ) • ((m : ℤ) • (d • w)) := by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
          have hdn : (d.natAbs : ℤ) = -d := by linarith
          rw [hdn]; ring
        rw [heq]
        exact (torusAnnihilator K).smul_mem (-1 : ℤ) hmdw

private def splitIntEquivLocal (a b : ℕ) :
    ((Fin a → ℤ) × (Fin b → ℤ)) ≃ₗ[ℤ] (Fin (a + b) → ℤ) where
  toFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
  invFun u := (fun i ↦ u (Fin.castAdd b i), fun j ↦ u (Fin.natAdd a j))
  left_inv p := by ext i <;> simp
  right_inv u := by
    ext k
    rcases h : finSumFinEquiv.symm k with i | j
    · have hk : k = Fin.castAdd b i := by
        simpa [finSumFinEquiv_apply_left] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv h)
      simp [hk]
    · have hk : k = Fin.natAdd a j := by
        simpa [finSumFinEquiv_apply_right] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv h)
      simp [hk]
  map_add' p q := funext fun k ↦ by
    change Sum.elim (p.1 + q.1) (p.2 + q.2) (finSumFinEquiv.symm k) =
      Sum.elim p.1 p.2 (finSumFinEquiv.symm k) + Sum.elim q.1 q.2 (finSumFinEquiv.symm k)
    rcases finSumFinEquiv.symm k with i | j <;> rfl
  map_smul' c p := funext fun k ↦ by
    change Sum.elim (c • p.1) (c • p.2) (finSumFinEquiv.symm k) =
      c • Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
    rcases finSumFinEquiv.symm k with i | j <;> rfl

/-- Unimodular splitting of `saturatedTorusAnnihilator K`: for any subgroup `K` of
`UnitAddTorus (Fin n)`, there exist `a b : ℕ` with `a + b = n` and a `ℤ`-linear equivalence
`M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)` whose transpose maps `saturatedTorusAnnihilator K` onto
`{u : Fin (a + b) → ℤ | ∀ j : Fin b, u (Fin.natAdd a j) = 0}`. -/
theorem exists_intEquiv_saturatedAnnihilator_splitting {n : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin n))) :
    ∃ a b : ℕ, a + b = n ∧
      ∃ M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
        intEquivTranspose M '' (saturatedTorusAnnihilator K : Set (Fin n → ℤ)) =
          {u : Fin (a + b) → ℤ | ∀ j : Fin b, u (Fin.natAdd a j) = 0} := by
  let N : Submodule ℤ (Fin n → ℤ) := saturatedTorusAnnihilator K
  let Q := (Fin n → ℤ) ⧸ N
  have _ : Module.Finite ℤ Q := Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  have _ : NoZeroSMulDivisors ℤ Q := noZeroSMulDivisors_quotient_saturatedTorusAnnihilator K
  obtain ⟨b, bQ⟩ : Σ b : ℕ, Module.Basis (Fin b) ℤ Q := Module.basisOfFiniteTypeTorsionFree'
  obtain ⟨a, bN⟩ : Σ a : ℕ, Module.Basis (Fin a) ℤ N :=
    Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) N
  choose v hv using fun j : Fin b ↦ N.mkQ_surjective (bQ j)
  let s : Q →ₗ[ℤ] (Fin n → ℤ) := bQ.constr ℤ v
  have hmkQ_s : ∀ q : Q, N.mkQ (s q) = q :=
    LinearMap.congr_fun (f := N.mkQ.comp s) (g := LinearMap.id)
      (bQ.ext fun j ↦ by simp [s, hv j])
  let Φ : (N × Q) ≃ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun p ↦ (p.1 : Fin n → ℤ) + s p.2
      invFun := fun w ↦
        (⟨w - s (N.mkQ w), (Submodule.Quotient.mk_eq_zero N).mp <| by
            change N.mkQ (w - s (N.mkQ w)) = 0; rw [map_sub, hmkQ_s, sub_self]⟩, N.mkQ w)
      left_inv := fun ⟨u, q⟩ ↦ by
        have hq : N.mkQ ((u : Fin n → ℤ) + s q) = q := by
          rw [map_add, N.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr u.2, zero_add, hmkQ_s]
        exact Prod.ext (Subtype.ext (by simp [hq])) hq
      right_inv := fun w ↦ by simp
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, smul_add,
          RingHom.id_apply] }
  let T : (Fin n → ℤ) ≃ₗ[ℤ] (Fin (a + b) → ℤ) :=
    Φ.symm.trans ((bN.equivFun.prodCongr bQ.equivFun).trans (splitIntEquivLocal a b))
  have hdim : a + b = n := by
    have h := T.finrank_eq
    rw [Module.finrank_fin_fun ℤ, Module.finrank_fin_fun ℤ] at h
    exact h.symm
  let M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := intEquivTranspose T
  have hT_mem (w : Fin n → ℤ) : w ∈ N ↔ ∀ j : Fin b, T w (Fin.natAdd a j) = 0 := by
    have hcoord (j : Fin b) : T w (Fin.natAdd a j) = bQ.equivFun (N.mkQ w) j := by
      simp [T, Φ, splitIntEquivLocal]
    simp_rw [hcoord]
    constructor
    · intro hw j; simp [(Submodule.Quotient.mk_eq_zero N).mpr hw]
    · intro hj
      exact (Submodule.Quotient.mk_eq_zero N).mp
        (bQ.equivFun.injective ((funext hj).trans (map_zero _).symm))
  refine ⟨a, b, hdim, M, ?_⟩
  rw [show intEquivTranspose M = T from intEquivTranspose_intEquivTranspose T]
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩; exact (hT_mem w).mp hw
  · intro hu
    refine ⟨T.symm u, (hT_mem (T.symm u)).mpr fun j ↦ ?_, T.apply_symm_apply u⟩
    simpa only [T.apply_symm_apply] using hu j

private lemma finite_nsmul_eq_zero_unitAddCircle {d : ℕ} (hd : 0 < d) :
    ({y : UnitAddCircle | d • y = (0 : UnitAddCircle)} : Set UnitAddCircle).Finite := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ((Set.finite_Icc (0 : ℤ) (d : ℤ)).image
    fun m : ℤ ↦ (((m : ℝ) / (d : ℝ) : ℝ) : UnitAddCircle)).subset ?_
  intro y hy
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  let t : ℝ := Int.fract r
  have ht_eq : (t : UnitAddCircle) = (r : UnitAddCircle) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨⌊r⌋, by simp only [zsmul_eq_mul, mul_one, t, Int.fract]; ring⟩
  have hd_coe : (((d : ℝ) * t : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) := by
    have hmk : QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) ((d : ℝ) * t) =
        d • (t : UnitAddCircle) := by rw [← nsmul_eq_mul, map_nsmul]; rfl
    exact hmk.trans (ht_eq.symm ▸ hy)
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((QuotientAddGroup.eq_zero_iff ((d : ℝ) * t)).mp hd_coe)
  simp only [zsmul_eq_mul, mul_one] at hm
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by
    rw [hm]; exact mul_nonneg (Nat.cast_nonneg d) (Int.fract_nonneg r)
  have hm_le : (m : ℝ) ≤ (d : ℝ) := by
    rw [hm]; exact mul_le_of_le_one_right (Nat.cast_nonneg d) (Int.fract_lt_one r).le
  refine ⟨m, ⟨by exact_mod_cast hm_nonneg, by exact_mod_cast hm_le⟩, ?_⟩
  dsimp only
  rw [← ht_eq, hm, mul_div_cancel_left₀ t hdR]

private lemma finite_nsmul_eq_zero_unitAddTorus {a d : ℕ} (hd : 0 < d) :
    ({θ : UnitAddTorus (Fin a) | d • θ = 0} : Set (UnitAddTorus (Fin a))).Finite := by
  refine ((Set.Finite.pi fun _ : Fin a ↦ finite_nsmul_eq_zero_unitAddCircle hd).subset ?_)
  intro θ hθ i _
  exact congr_fun hθ i

/-- **General closed-subgroup decomposition of a torus**: for every closed additive subgroup `K_T`
of `UnitAddTorus (Fin n)`, there exist `a b : ℕ` with `a + b = n`, a unimodular equivalence
`M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)`, and a finite subgroup
`K_fin : AddSubgroup (UnitAddTorus (Fin a))` such that under
`e = (splitTorusEquiv a b).trans (torusEquivOfIntEquiv M)`, membership in `K_T` depends only on
the first coordinate lying in `K_fin`. -/
theorem exists_closed_torus_subgroup_decomp {n : ℕ}
    {K_T : AddSubgroup (UnitAddTorus (Fin n))}
    (hK_closed : IsClosed (K_T : Set (UnitAddTorus (Fin n)))) :
    ∃ a b : ℕ, a + b = n ∧
      ∃ (M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
        (K_fin : AddSubgroup (UnitAddTorus (Fin a))),
        Finite K_fin ∧
        let e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n) :=
          (splitTorusEquiv a b).trans (torusEquivOfIntEquiv M)
        ∀ θ : UnitAddTorus (Fin n), θ ∈ K_T ↔ (e.symm θ).1 ∈ K_fin := by
  obtain ⟨a, b, hab, M, hM⟩ := exists_intEquiv_saturatedAnnihilator_splitting K_T
  let e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n) :=
    (splitTorusEquiv a b).trans (torusEquivOfIntEquiv M)
  have hbasis_mem (i : Fin a) :
      (intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ)) ∈
        saturatedTorusAnnihilator K_T := by
    have hmem : Pi.single (Fin.castAdd b i) (1 : ℤ) ∈
        intEquivTranspose M '' (saturatedTorusAnnihilator K_T : Set (Fin n → ℤ)) := by
      rw [hM]; intro j
      have hne : Fin.natAdd a j ≠ Fin.castAdd b i := fun hEq ↦ by
        have hval := congrArg Fin.val hEq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
      simp [hne]
    rcases hmem with ⟨w, hw, hwu⟩
    have hw_eq : (intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ)) = w := by
      rw [← hwu, LinearEquiv.symm_apply_apply]
    exact hw_eq ▸ hw
  choose d hd_pos hd_ann using fun i : Fin a ↦
    (mem_saturatedTorusAnnihilator_iff K_T _).mp (hbasis_mem i)
  let D : ℕ := ∏ i : Fin a, d i
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ hd_pos i
  have hD_ann (i : Fin a) :
      (D : ℤ) • (intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ)) ∈
        torusAnnihilator K_T := by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have hsmul : (D : ℤ) • (intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ)) =
        (q : ℤ) • ((d i : ℤ) •
          (intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ))) := by
      change ((∏ j : Fin a, d j : ℕ) : ℤ) • _ = _
      rw [hq, Nat.cast_mul, mul_comm, mul_smul]
    rw [hsmul]
    exact (torusAnnihilator K_T).smul_mem (q : ℤ) (hd_ann i)
  have hsecond_mem (θ₂ : UnitAddTorus (Fin b)) : e (0, θ₂) ∈ K_T := by
    rw [mem_iff_forall_mem_torusAnnihilator hK_closed]
    intro w hw
    have hw_sat : w ∈ saturatedTorusAnnihilator K_T :=
      torusAnnihilator_le_saturatedTorusAnnihilator K_T hw
    have hwu : ∀ j : Fin b, intEquivTranspose M w (Fin.natAdd a j) = 0 := by
      have hmem : intEquivTranspose M w ∈
          intEquivTranspose M '' (saturatedTorusAnnihilator K_T : Set (Fin n → ℤ)) :=
        ⟨w, hw_sat, rfl⟩
      rwa [hM] at hmem
    change ∑ j : Fin n, w j • torusEquivOfIntEquiv M (splitTorusEquiv a b (0, θ₂)) j = 0
    rw [sum_zsmul_torusEquivOfIntEquiv]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← intEquivTranspose_apply]
    rcases hk : finSumFinEquiv.symm k with i | j
    · have hk_eq : k = Fin.castAdd b i := by
        simpa [finSumFinEquiv_apply_left] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv hk)
      rw [hk_eq, splitTorusEquiv_apply_castAdd, Pi.zero_apply, smul_zero]
    · have hk_eq : k = Fin.natAdd a j := by
        simpa [finSumFinEquiv_apply_right] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv hk)
      rw [hk_eq, hwu j, zero_zsmul]
  let K_fin : AddSubgroup (UnitAddTorus (Fin a)) :=
    K_T.comap (e.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  have hK_fin_tors : ∀ θ₁ ∈ K_fin, D • θ₁ = 0 := fun θ₁ hθ₁ ↦ by
    ext i
    have h0 := (mem_torusAnnihilator_iff K_T _).mp (hD_ann i) (e (θ₁, 0)) hθ₁
    have hpair : ∑ j : Fin n,
        ((D : ℤ) • (intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ))) j •
          e (θ₁, 0) j = D • θ₁ i := by
      have hpull : ∑ j : Fin n,
          ((D : ℤ) • (intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ))) j •
            e (θ₁, 0) j =
          (D : ℤ) • ∑ j : Fin n,
            (intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ)) j •
              torusEquivOfIntEquiv M (splitTorusEquiv a b (θ₁, 0)) j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
        rfl
      rw [hpull, sum_zsmul_torusEquivOfIntEquiv]
      have hsimp : ∑ k : Fin (a + b),
          intEquivTranspose M ((intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ))) k •
            splitTorusEquiv a b (θ₁, 0) k = θ₁ i := by
        simp only [LinearEquiv.apply_symm_apply]
        simp [Pi.single_apply, splitTorusEquiv_apply_castAdd]
      have hrew : ∑ k : Fin (a + b),
          (∑ j : Fin n, (intEquivTranspose M).symm (Pi.single (Fin.castAdd b i) (1 : ℤ)) j *
            M (Pi.single k 1) j) • splitTorusEquiv a b (θ₁, 0) k = θ₁ i := by
        simpa only [intEquivTranspose_apply] using hsimp
      rw [hrew, natCast_zsmul]
    exact hpair.symm.trans h0
  have hK_fin_finite : Finite K_fin :=
    Set.Finite.to_subtype ((finite_nsmul_eq_zero_unitAddTorus (a := a) hD_pos).subset hK_fin_tors)
  refine ⟨a, b, hab, M, K_fin, hK_fin_finite, fun θ ↦ ?_⟩
  have hsplit : θ = e ((e.symm θ).1, 0) + e (0, (e.symm θ).2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, e.apply_symm_apply]
  constructor
  · intro hθ
    have hmem : e ((e.symm θ).1, 0) ∈ K_T := by
      have hsub := K_T.sub_mem hθ (hsecond_mem (e.symm θ).2)
      have heq : θ - e (0, (e.symm θ).2) = e ((e.symm θ).1, 0) := sub_eq_of_eq_add hsplit
      exact heq ▸ hsub
    exact hmem
  · intro hθ₁
    have hmem := K_T.add_mem hθ₁ (hsecond_mem (e.symm θ).2)
    change e ((e.symm θ).1, 0) + e (0, (e.symm θ).2) ∈ K_T at hmem
    rwa [← hsplit] at hmem

end ClosedTorusSubgroup

/-! ### Divisible extension into `UnitAddTorus` and finite-subgroup quotients -/

section FiniteSubgroupQuotient

private lemma exists_nsmul_eq_unitAddTorus {a : ℕ} {d : ℕ} (hd : 0 < d)
    (z : UnitAddTorus (Fin a)) : ∃ y : UnitAddTorus (Fin a), d • y = z := by
  obtain ⟨v, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  refine ⟨fun i ↦ ((v i / (d : ℝ) : ℝ) : UnitAddCircle), ?_⟩
  ext i
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  change d • ((v i / (d : ℝ) : ℝ) : UnitAddCircle) = (v i : UnitAddCircle)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hdR]

/-- **Divisible extension into a torus**: any additive homomorphism from a subgroup `H` of a finite
abelian group `F` into `UnitAddTorus (Fin a)` extends to an additive homomorphism on all of `F`. -/
theorem exists_addMonoidHom_extend_unitAddTorus {a : ℕ} {F : Type*} [AddCommGroup F] [Finite F]
    (H : AddSubgroup F) (ψ : H →+ UnitAddTorus (Fin a)) :
    ∃ τ : F →+ UnitAddTorus (Fin a), ∀ h : H, τ h.1 = ψ h := by
  classical
  have : Fintype F := Fintype.ofFinite F
  suffices ∀ (k : ℕ) (H : AddSubgroup F), Fintype.card F - Nat.card H = k →
      ∀ ψ : H →+ UnitAddTorus (Fin a), ∃ τ : F →+ UnitAddTorus (Fin a), ∀ h : H, τ h.1 = ψ h from
    this (Fintype.card F - Nat.card H) H rfl ψ
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hk ψ
    by_cases htop : ∀ x : F, x ∈ H
    · refine ⟨{ toFun := fun x ↦ ψ ⟨x, htop x⟩
                map_zero' := by change ψ 0 = 0; exact map_zero ψ
                map_add' := fun x y ↦ by
                  change ψ (⟨x, htop x⟩ + ⟨y, htop y⟩) = ψ ⟨x, htop x⟩ + ψ ⟨y, htop y⟩
                  exact map_add ψ _ _ }, fun h ↦ rfl⟩
    · push Not at htop
      obtain ⟨x, hx⟩ := htop
      have hex : ∃ m : ℕ, 0 < m ∧ m • x ∈ H :=
        ⟨Fintype.card F, Fintype.card_pos_iff.mpr ⟨0⟩, by
          rw [card_nsmul_eq_zero]; exact H.zero_mem⟩
      let d : ℕ := Nat.find hex
      have hd_pos : 0 < d := (Nat.find_spec hex).1
      have hdx : d • x ∈ H := (Nat.find_spec hex).2
      have hmin : ∀ m < d, 0 < m → m • x ∉ H := fun m hm hmpos hmem ↦
        Nat.find_min hex hm ⟨hmpos, hmem⟩
      have hd_dvd : ∀ z : ℤ, z • x ∈ H → (d : ℤ) ∣ z := fun z hz ↦ by
        have hd_zpos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd_pos
        have hr_nn : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z hd_zpos.ne'
        have hr_lt : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z hd_zpos
        let r : ℕ := (z % (d : ℤ)).toNat
        have hr_eq : (r : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg hr_nn
        have hr_lt_d : r < d := by omega
        have hr_mem : r • x ∈ H := by
          have heq : (r : ℤ) • x = z • x - (z / (d : ℤ)) • (d • x) := by
            have hdiv := Int.mul_ediv_add_emod z (d : ℤ)
            rw [← natCast_zsmul, ← mul_smul, ← sub_smul]
            congr 1; linarith
          rw [← natCast_zsmul, heq]
          exact H.sub_mem hz (H.zsmul_mem hdx _)
        have hr0 : r = 0 := by
          by_contra hne
          exact hmin r hr_lt_d (Nat.pos_of_ne_zero hne) hr_mem
        rw [Int.dvd_iff_emod_eq_zero, ← hr_eq, hr0, Nat.cast_zero]
      obtain ⟨y, hy⟩ := exists_nsmul_eq_unitAddTorus hd_pos (ψ ⟨d • x, hdx⟩)
      let H' : AddSubgroup F := H ⊔ AddSubgroup.zmultiples x
      have hH'_repr : ∀ w : H', ∃ (h : H) (z : ℤ), w.1 = h.1 + z • x := fun w ↦ by
        rcases AddSubgroup.mem_sup.mp w.2 with ⟨h, hh, u, hu, hwu⟩
        rcases AddSubgroup.mem_zmultiples_iff.mp hu with ⟨z, rfl⟩
        exact ⟨⟨h, hh⟩, z, hwu.symm⟩
      have hwell : ∀ (h₁ h₂ : H) (z₁ z₂ : ℤ),
          h₁.1 + z₁ • x = h₂.1 + z₂ • x → ψ h₁ + z₁ • y = ψ h₂ + z₂ • y := by
        intro h₁ h₂ z₁ z₂ heq
        have hdiff_x : (z₁ - z₂) • x = h₂.1 - h₁.1 := by
          rw [sub_zsmul]
          exact eq_sub_of_add_eq' (by rw [← add_assoc, heq]; abel)
        have hmem_diff : (z₁ - z₂) • x ∈ H := hdiff_x ▸ H.sub_mem h₂.2 h₁.2
        obtain ⟨q, hq⟩ := hd_dvd (z₁ - z₂) hmem_diff
        have hH_eq : h₂ - h₁ = q • (⟨d • x, hdx⟩ : H) := Subtype.ext <| by
          change h₂.1 - h₁.1 = q • (d • x)
          rw [← hdiff_x, hq, ← natCast_zsmul, ← mul_smul, mul_comm]
        have hψ_diff : ψ h₂ - ψ h₁ = (z₁ - z₂) • y := by
          rw [← map_sub, hH_eq, map_zsmul, ← hy, ← natCast_zsmul, ← mul_smul, mul_comm, ← hq]
        rw [sub_zsmul] at hψ_diff
        exact eq_of_sub_eq_zero (by
          have : (ψ h₁ + z₁ • y) - (ψ h₂ + z₂ • y) = (z₁ • y - z₂ • y) - (ψ h₂ - ψ h₁) := by abel
          rw [this, hψ_diff]; abel)
      choose hrep zrep hrep_eq using hH'_repr
      have hval : ∀ (w : H') (h : H) (z : ℤ), w.1 = h.1 + z • x →
          ψ (hrep w) + zrep w • y = ψ h + z • y := fun w h z heq ↦
        hwell (hrep w) h (zrep w) z ((hrep_eq w).symm.trans heq)
      let ψ' : H' →+ UnitAddTorus (Fin a) :=
        { toFun := fun w ↦ ψ (hrep w) + zrep w • y
          map_zero' := by
            rw [hval 0 0 0 (by simp), map_zero, zero_zsmul, add_zero]
          map_add' := fun w₁ w₂ ↦ by
            have hadd : (w₁ + w₂).1 = (hrep w₁ + hrep w₂).1 + (zrep w₁ + zrep w₂) • x := by
              change w₁.1 + w₂.1 = hrep w₁ + hrep w₂ + (zrep w₁ + zrep w₂) • x
              rw [hrep_eq w₁, hrep_eq w₂, add_zsmul]; abel
            rw [hval (w₁ + w₂) (hrep w₁ + hrep w₂) (zrep w₁ + zrep w₂) hadd,
              map_add, add_zsmul]
            abel }
      have hψ'_ext : ∀ h : H, ψ' ⟨h.1, (le_sup_left : H ≤ H') h.2⟩ = ψ h := fun h ↦ by
        change ψ (hrep _) + zrep _ • y = ψ h
        rw [hval ⟨h.1, (le_sup_left : H ≤ H') h.2⟩ h 0 (by simp), zero_zsmul, add_zero]
      have hcard_lt : Nat.card H < Nat.card H' := by
        have hinj : Function.Injective
            (fun h : H ↦ (⟨h.1, (le_sup_left : H ≤ H') h.2⟩ : H')) := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
          have hab : a = b := congrArg Subtype.val heq
          subst hab
          rfl
        have hnsurj : ¬ Function.Surjective
            (fun h : H ↦ (⟨h.1, (le_sup_left : H ≤ H') h.2⟩ : H')) := fun hsurj ↦ by
          obtain ⟨⟨h, hh⟩, heq⟩ := hsurj
            ⟨x, (le_sup_right : AddSubgroup.zmultiples x ≤ H') (AddSubgroup.mem_zmultiples x)⟩
          have hx_eq : h = x := congrArg Subtype.val heq
          exact hx (hx_eq ▸ hh)
        have : Fintype H := Fintype.ofFinite H
        have : Fintype H' := Fintype.ofFinite H'
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_not_surjective _ hinj hnsurj
      have hcard_le : Nat.card H' ≤ Fintype.card F := by
        have : Fintype H' := Fintype.ofFinite H'
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hk' : Fintype.card F - Nat.card H' < k := by omega
      obtain ⟨τ, hτ⟩ := ih (Fintype.card F - Nat.card H') hk' H' rfl ψ'
      exact ⟨τ, fun h ↦ (hτ ⟨h.1, (le_sup_left : H ≤ H') h.2⟩).trans (hψ'_ext h)⟩

section TorusShear

variable {m a r : ℕ} {F : Type*} [Fintype F]

private lemma liftFun_torusShear (τ : F → UnitAddTorus (Fin a))
    (f : ElemAbelianSchwartz m a r F) (ν : Fin r → ℤ) (c : F) :
    liftFun (fun p : ElemAbelianModel m a r F ↦ f (p.1, p.2.1 + τ p.2.2.2, p.2.2.1, p.2.2.2)) ν c =
      fun q : (Fin m → ℝ) × (Fin a → ℝ) ↦ f.lift ν c (q + ((0 : Fin m → ℝ), fun i ↦ (τ c i).out)) :=
  funext fun ⟨x, θ⟩ ↦ by
    simp only [liftFun_apply, Prod.mk_add_mk, add_zero, lift_apply]
    refine congrArg f (Prod.ext rfl (Prod.ext ?_ rfl))
    ext i
    simp

private lemma decayBound_torusShear (τ : F → UnitAddTorus (Fin a))
    (f : ElemAbelianSchwartz m a r F) (k N : ℕ) :
    DecayBound k N (seminorm k N f)
      (fun p : ElemAbelianModel m a r F ↦ f (p.1, p.2.1 + τ p.2.2.2, p.2.2.1, p.2.2.2)) := by
  rw [decayBound_iff]
  refine ⟨apply_nonneg _ _, fun x θ ν c j hj ↦ ?_⟩
  rw [liftFun_torusShear, iteratedFDeriv_comp_add_right, Prod.mk_add_mk, add_zero]
  exact weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj f x
    (θ + fun i ↦ (τ c i).out) ν c

/-- Isometric continuous linear torus-shear operator
`f ↦ ((x, θ, ν, c) ↦ f (x, θ + τ c, ν, c))` on `ElemAbelianSchwartz m a r F`. -/
noncomputable def torusShearCLM (τ : F → UnitAddTorus (Fin a)) :
    ElemAbelianSchwartz m a r F →L[ℂ] ElemAbelianSchwartz m a r F :=
  let toLM : ElemAbelianSchwartz m a r F →ₗ[ℂ] ElemAbelianSchwartz m a r F :=
    { toFun := fun f ↦
        ⟨fun p ↦ f (p.1, p.2.1 + τ p.2.2.2, p.2.2.1, p.2.2.2),
          fun ν c ↦ by
            rw [liftFun_torusShear]
            exact (f.contDiff_lift ν c).comp (contDiff_id.add contDiff_const),
          fun k N ↦ ⟨seminorm k N f, fun x θ ν c _ hj ↦
            (decayBound_torusShear τ f k N).bound x θ ν c hj⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms toLM
      fun ⟨k, N⟩ ↦ ⟨{(k, N)}, 1, fun f ↦ by
        rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, seminormFamily_apply,
          seminormFamily_apply]
        exact seminorm_le_iff.2 (decayBound_torusShear τ f k N)⟩ }

@[simp, grind =]
theorem torusShearCLM_apply (τ : F → UnitAddTorus (Fin a))
    (f : ElemAbelianSchwartz m a r F) (x : Fin m → ℝ) (θ : UnitAddTorus (Fin a))
    (ν : Fin r → ℤ) (c : F) :
    torusShearCLM τ f (x, θ, ν, c) = f (x, θ + τ c, ν, c) := by
  rfl

/-- Fréchet automorphism `g ↦ ((x, φ, ν, c) ↦ g (x, φ - τ c, ν, c))` induced by a fiberwise
torus shift `τ : F → UnitAddTorus (Fin a)`. -/
noncomputable def torusShearCLE (τ : F → UnitAddTorus (Fin a)) :
    ElemAbelianSchwartz m a r F ≃L[ℂ] ElemAbelianSchwartz m a r F where
  toLinearMap := (torusShearCLM (m := m) (r := r) (-τ)).toLinearMap
  invFun := torusShearCLM (m := m) (r := r) τ
  left_inv g := by
    ext ⟨x, φ, ν, c⟩
    change g (x, (φ + τ c) + (-τ c), ν, c) = g (x, φ, ν, c)
    rw [add_neg_cancel_right]
  right_inv f := by
    ext ⟨x, φ, ν, c⟩
    change f (x, (φ + (-τ c)) + τ c, ν, c) = f (x, φ, ν, c)
    rw [neg_add_cancel_right]
  continuous_toFun := (torusShearCLM (-τ)).continuous
  continuous_invFun := (torusShearCLM τ).continuous

@[simp, grind =]
theorem torusShearCLE_apply (τ : F → UnitAddTorus (Fin a))
    (g : ElemAbelianSchwartz m a r F) (x : Fin m → ℝ) (φ : UnitAddTorus (Fin a))
    (ν : Fin r → ℤ) (c : F) :
    torusShearCLE τ g (x, φ, ν, c) = g (x, φ - τ c, ν, c) := by
  change g (x, φ + (-τ c), ν, c) = g (x, φ - τ c, ν, c)
  rw [sub_eq_add_neg]

@[simp, grind =]
theorem torusShearCLE_symm_apply (τ : F → UnitAddTorus (Fin a))
    (f : ElemAbelianSchwartz m a r F) (x : Fin m → ℝ) (φ : UnitAddTorus (Fin a))
    (ν : Fin r → ℤ) (c : F) :
    (torusShearCLE τ).symm f (x, φ, ν, c) = f (x, φ + τ c, ν, c) := by
  rfl

end TorusShear

/-- **General finite-subgroup quotient and averaging theorem**: for any finite additive subgroup
`K₁` of `ElemAbelianModel m a r F`, there exist a subgroup `H_F ≤ F`, an open continuous quotient
homomorphism `q₁ : ElemAbelianModel m a r F →ₜ+ ElemAbelianModel m a r (F ⧸ H_F)` with kernel `K₁`,
a continuous linear pullback `pull₁`, and a surjective continuous linear finite-averaging operator
`avg₁` realizing `avg₁ f (q₁ p) = (Fintype.card K₁ : ℂ)⁻¹ * ∑ k : K₁, f (p + k.1)`. -/
theorem exists_finiteQuotient_averaging {m a r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F]
    (K₁ : AddSubgroup (ElemAbelianModel m a r F)) [Fintype K₁] :
    ∃ (H_F : AddSubgroup F) (_ : Fintype (F ⧸ H_F))
      (q₁ : ElemAbelianModel m a r F →ₜ+ ElemAbelianModel m a r (F ⧸ H_F))
      (pull₁ : ElemAbelianSchwartz m a r (F ⧸ H_F) →L[ℂ] ElemAbelianSchwartz m a r F)
      (avg₁ : ElemAbelianSchwartz m a r F →L[ℂ] ElemAbelianSchwartz m a r (F ⧸ H_F)),
      IsOpenQuotientMap q₁ ∧
      q₁.toAddMonoidHom.ker = K₁ ∧
      (∀ g p, pull₁ g p = g (q₁ p)) ∧
      (∀ g, avg₁ (pull₁ g) = g) ∧
      (∀ f p, avg₁ f (q₁ p) = (Fintype.card K₁ : ℂ)⁻¹ * ∑ k : K₁, f (p + k.1)) := by
  classical
  have hK₁_comp : IsCompact (K₁ : Set (ElemAbelianModel m a r F)) :=
    (Set.toFinite (K₁ : Set (ElemAbelianModel m a r F))).isCompact
  have hK₁_zero : ∀ p ∈ K₁, p.1 = 0 ∧ p.2.2.1 = 0 := fun _ hp ↦
    eq_zero_fst_and_int_of_isCompact hK₁_comp hp
  let K₁_T : AddSubgroup (UnitAddTorus (Fin a)) :=
    { carrier := {θ | (0, θ, 0, 0) ∈ K₁}
      zero_mem' := K₁.zero_mem
      add_mem' := fun {θ₁ θ₂} h₁ h₂ ↦ by simpa using K₁.add_mem h₁ h₂
      neg_mem' := fun {θ} h ↦ by simpa using K₁.neg_mem h }
  have hK₁T_fin : Finite K₁_T :=
    Finite.of_injective (fun t : K₁_T ↦ (⟨(0, t.1, 0, 0), t.2⟩ : K₁)) fun t₁ t₂ h ↦
      Subtype.ext (congrArg (fun k : K₁ ↦ k.1.2.1) h)
  have : Fintype K₁_T := Fintype.ofFinite K₁_T
  let H_F : AddSubgroup F :=
    { carrier := {c : F | ∃ θ : UnitAddTorus (Fin a), (0, θ, 0, c) ∈ K₁}
      zero_mem' := ⟨0, K₁.zero_mem⟩
      add_mem' := by
        rintro c₁ c₂ ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩
        refine ⟨θ₁ + θ₂, ?_⟩
        simpa using K₁.add_mem h₁ h₂
      neg_mem' := by
        rintro c ⟨θ, h⟩
        refine ⟨-θ, ?_⟩
        simpa using K₁.neg_mem h }
  have : Fintype H_F := Fintype.ofFinite H_F
  have : Fintype (F ⧸ H_F) := Fintype.ofFinite (F ⧸ H_F)
  obtain ⟨A, hA⟩ := exists_torus_quotient_covering K₁_T
  let π_T : UnitAddTorus (Fin a) →ₜ+ UnitAddTorus (Fin a) := torusQuotientHom A hA
  choose θLift hθLift using fun c : H_F ↦ c.2
  have hψ_well : ∀ {θ : UnitAddTorus (Fin a)} {c : F},
      (0, θ, 0, c) ∈ K₁ → ∀ (hc : c ∈ H_F), π_T θ = π_T (θLift ⟨c, hc⟩) := by
    intro θ c hmem hc
    have hsub : θ - θLift ⟨c, hc⟩ ∈ K₁_T := by
      change (0, θ - θLift ⟨c, hc⟩, 0, 0) ∈ K₁
      simpa [sub_eq_add_neg] using K₁.sub_mem hmem (hθLift ⟨c, hc⟩)
    have hker : π_T (θ - θLift ⟨c, hc⟩) = 0 := (torusQuotientHom_eq_zero_iff A hA _).2 hsub
    rw [map_sub] at hker
    exact sub_eq_zero.mp hker
  let ψ : H_F →+ UnitAddTorus (Fin a) :=
    { toFun := fun c ↦ π_T (θLift c)
      map_zero' := (hψ_well K₁.zero_mem H_F.zero_mem).symm.trans (map_zero π_T)
      map_add' := fun c₁ c₂ ↦ by
        have hsum : (0, θLift c₁ + θLift c₂, 0, (c₁ + c₂).1) ∈ K₁ := by
          simpa using K₁.add_mem (hθLift c₁) (hθLift c₂)
        exact ((hψ_well hsum (c₁ + c₂).2).symm).trans (map_add π_T _ _) }
  obtain ⟨τ, hτ⟩ := exists_addMonoidHom_extend_unitAddTorus H_F ψ
  have hτ_mem : ∀ {θ : UnitAddTorus (Fin a)} {c : F},
      (0, θ, 0, c) ∈ K₁ → π_T θ = τ c := fun {θ c} hmem ↦
    (hψ_well hmem ⟨θ, hmem⟩).trans (hτ ⟨c, θ, hmem⟩).symm
  let q₁ : ElemAbelianModel m a r F →ₜ+ ElemAbelianModel m a r (F ⧸ H_F) :=
    { toFun := fun p ↦ (p.1, π_T p.2.1 - τ p.2.2.2, p.2.2.1, QuotientAddGroup.mk p.2.2.2)
      map_zero' := by
        change ((0 : Fin m → ℝ), π_T 0 - τ 0, (0 : Fin r → ℤ),
          (QuotientAddGroup.mk (0 : F) : F ⧸ H_F)) = 0
        simp
      map_add' := fun p₁ p₂ ↦ by
        rcases p₁ with ⟨x₁, θ₁, ν₁, c₁⟩; rcases p₂ with ⟨x₂, θ₂, ν₂, c₂⟩
        change (x₁ + x₂, π_T (θ₁ + θ₂) - τ (c₁ + c₂), ν₁ + ν₂,
            (QuotientAddGroup.mk (c₁ + c₂) : F ⧸ H_F)) =
          (x₁ + x₂, (π_T θ₁ - τ c₁) + (π_T θ₂ - τ c₂), ν₁ + ν₂,
            QuotientAddGroup.mk c₁ + QuotientAddGroup.mk c₂)
        rw [map_add π_T, map_add τ, QuotientAddGroup.mk_add]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only
        exact (sub_add_sub_comm (π_T θ₁) (τ c₁) (π_T θ₂) (τ c₂)).symm
      continuous_toFun :=
        continuous_fst.prodMk <|
          ((π_T.continuous.comp (continuous_fst.comp continuous_snd)).sub
            ((continuous_of_discreteTopology (f := τ)).comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd)))).prodMk <|
            (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
              (QuotientAddGroup.continuous_mk.comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd))) }
  have hq₁_open : IsOpenQuotientMap q₁ := by
    let qT : ElemAbelianModel m a r F → ElemAbelianModel m a r F :=
      Prod.map id (Prod.map π_T (Prod.map id id))
    let S : ElemAbelianModel m a r F ≃ₜ ElemAbelianModel m a r F :=
      { toFun := fun p ↦ (p.1, p.2.1 - τ p.2.2.2, p.2.2.1, p.2.2.2)
        invFun := fun p ↦ (p.1, p.2.1 + τ p.2.2.2, p.2.2.1, p.2.2.2)
        left_inv := fun ⟨x, φ, ν, c⟩ ↦ by simp
        right_inv := fun ⟨x, φ, ν, c⟩ ↦ by simp
        continuous_toFun :=
          continuous_fst.prodMk <|
            ((continuous_fst.comp continuous_snd).sub
              ((continuous_of_discreteTopology (f := τ)).comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd)))).prodMk <|
              (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
                (continuous_snd.comp (continuous_snd.comp continuous_snd))
        continuous_invFun :=
          continuous_fst.prodMk <|
            ((continuous_fst.comp continuous_snd).add
              ((continuous_of_discreteTopology (f := τ)).comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd)))).prodMk <|
              (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
                (continuous_snd.comp (continuous_snd.comp continuous_snd)) }
    let qF : ElemAbelianModel m a r F → ElemAbelianModel m a r (F ⧸ H_F) :=
      Prod.map id (Prod.map id (Prod.map id QuotientAddGroup.mk))
    have hqT : IsOpenQuotientMap qT :=
      IsOpenQuotientMap.id.prodMap
        ((isOpenQuotientMap_torusQuotientHom A hA).prodMap
          (IsOpenQuotientMap.id.prodMap IsOpenQuotientMap.id))
    have hS : IsOpenQuotientMap S := S.isOpenQuotientMap
    have hqF : IsOpenQuotientMap qF :=
      IsOpenQuotientMap.id.prodMap
        (IsOpenQuotientMap.id.prodMap
          (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk))
    have hcomp : (q₁ : ElemAbelianModel m a r F → ElemAbelianModel m a r (F ⧸ H_F)) =
        qF ∘ S ∘ qT := by
      funext ⟨x, θ, ν, c⟩; rfl
    rw [hcomp]
    exact hqF.comp (hS.comp hqT)
  have hq₁_ker : q₁.toAddMonoidHom.ker = K₁ := by
    ext ⟨x, θ, ν, c⟩
    change ((x, π_T θ - τ c, ν, (QuotientAddGroup.mk c : F ⧸ H_F)) :
      ElemAbelianModel m a r (F ⧸ H_F)) = 0 ↔ (x, θ, ν, c) ∈ K₁
    simp only [Prod.mk_eq_zero, sub_eq_zero, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨rfl, hθ, rfl, hc⟩
      have h0 : π_T (θ - θLift ⟨c, hc⟩) = 0 := by
        rw [map_sub, hθ, hτ ⟨c, hc⟩]; exact sub_self _
      have hT : (0, θ - θLift ⟨c, hc⟩, 0, 0) ∈ K₁ :=
        (torusQuotientHom_eq_zero_iff A hA _).1 h0
      simpa [sub_add_cancel] using K₁.add_mem hT (hθLift ⟨c, hc⟩)
    · intro hmem
      obtain ⟨hx, hν⟩ := hK₁_zero _ hmem
      have hmem0 : (0, θ, 0, c) ∈ K₁ := by
        have heq : (0, θ, 0, c) = (x, θ, ν, c) :=
          Prod.ext hx.symm (Prod.ext rfl (Prod.ext hν.symm rfl))
        exact heq ▸ hmem
      exact ⟨hx, hτ_mem hmem0, hν, ⟨θ, hmem0⟩⟩
  let pull₁ : ElemAbelianSchwartz m a r (F ⧸ H_F) →L[ℂ] ElemAbelianSchwartz m a r F :=
    (torusFinitePullbackCLM A hA).comp
      ((torusShearCLE (m := m) (r := r) τ).toContinuousLinearMap.comp
        (quotientFinitePullbackCLM H_F))
  let avg₁ : ElemAbelianSchwartz m a r F →L[ℂ] ElemAbelianSchwartz m a r (F ⧸ H_F) :=
    (quotientFiniteAverageCLM H_F).comp
      ((torusShearCLE (m := m) (r := r) τ).symm.toContinuousLinearMap.comp
        (torusFiniteAverageCLM A hA))
  have hpull₁ : ∀ g p, pull₁ g p = g (q₁ p) := fun g ⟨x, θ, ν, c⟩ ↦ by
    change torusFinitePullbackCLM A hA
      (torusShearCLE τ (quotientFinitePullbackCLM H_F g)) (x, θ, ν, c) =
      g (x, π_T θ - τ c, ν, QuotientAddGroup.mk c)
    rw [torusFinitePullbackCLM_apply, torusShearCLE_apply, quotientFinitePullbackCLM_apply]
  have havg_pull : ∀ g, avg₁ (pull₁ g) = g := fun g ↦ by
    simp [avg₁, pull₁]
  let eK₁ : H_F × K₁_T ≃ K₁ :=
    { toFun := fun p ↦ ⟨(0, θLift p.1 + p.2.1, 0, p.1.1), by
        simpa using K₁.add_mem (hθLift p.1) p.2.2⟩
      invFun := fun k ↦
        let hc : k.1.2.2.2 ∈ H_F := ⟨k.1.2.1, by
          obtain ⟨hx, hν⟩ := hK₁_zero k.1 k.2
          have heq : (0, k.1.2.1, 0, k.1.2.2.2) = k.1 :=
            Prod.ext hx.symm (Prod.ext rfl (Prod.ext hν.symm rfl))
          exact heq ▸ k.2⟩
        (⟨k.1.2.2.2, hc⟩, ⟨k.1.2.1 - θLift ⟨k.1.2.2.2, hc⟩, by
          change (0, k.1.2.1 - θLift ⟨k.1.2.2.2, hc⟩, 0, 0) ∈ K₁
          obtain ⟨hx, hν⟩ := hK₁_zero k.1 k.2
          have hmem : (0, k.1.2.1, 0, k.1.2.2.2) ∈ K₁ := by
            have heq : (0, k.1.2.1, 0, k.1.2.2.2) = k.1 :=
              Prod.ext hx.symm (Prod.ext rfl (Prod.ext hν.symm rfl))
            exact heq ▸ k.2
          have hsub := K₁.sub_mem hmem (hθLift ⟨k.1.2.2.2, hc⟩)
          simp only [Prod.mk_sub_mk, sub_self] at hsub
          exact hsub⟩)
      left_inv := fun ⟨h, t⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext (by simp))
      right_inv := fun k ↦ Subtype.ext <| by
        obtain ⟨hx, hν⟩ := hK₁_zero k.1 k.2
        refine Prod.ext hx.symm (Prod.ext ?_ (Prod.ext hν.symm rfl))
        simp }
  have hcard : (Fintype.card K₁ : ℂ) = (Nat.card H_F : ℂ) * (Fintype.card K₁_T : ℂ) := by
    have hnat : Fintype.card K₁ = Nat.card H_F * Fintype.card K₁_T := by
      rw [← Fintype.card_congr eK₁, Fintype.card_prod, Nat.card_eq_fintype_card]
    exact_mod_cast hnat
  have havg_apply : ∀ f p, avg₁ f (q₁ p) = (Fintype.card K₁ : ℂ)⁻¹ * ∑ k : K₁, f (p + k.1) := by
    intro f ⟨x, θ, ν, c⟩
    change quotientFiniteAverageCLM H_F
      ((torusShearCLE τ).symm (torusFiniteAverageCLM A hA f))
      (x, π_T θ - τ c, ν, QuotientAddGroup.mk c) = _
    rw [quotientFiniteAverageCLM_apply]
    have hterm (h : H_F) :
        (torusShearCLE τ).symm (torusFiniteAverageCLM A hA f)
          (x, π_T θ - τ c, ν, c + h.1) =
        (Fintype.card K₁_T : ℂ)⁻¹ * ∑ t : K₁_T, f (x, θ + (θLift h + t.1), ν, c + h.1) := by
      rw [torusShearCLE_symm_apply]
      have harg : (π_T θ - τ c) + τ (c + h.1) = π_T (θ + θLift h) := by
        rw [map_add τ, hτ h, map_add π_T]
        change (π_T θ - τ c) + (τ c + π_T (θLift h)) = π_T θ + π_T (θLift h)
        abel
      rw [harg, torusFiniteAverageCLM_apply_quotient]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [add_assoc]
    have hsum_terms :
        (∑ h : H_F, (torusShearCLE τ).symm (torusFiniteAverageCLM A hA f)
          (x, π_T θ - τ c, ν, c + h.1)) =
        (Fintype.card K₁_T : ℂ)⁻¹ *
          ∑ h : H_F, ∑ t : K₁_T, f (x, θ + (θLift h + t.1), ν, c + h.1) := by
      calc (∑ h : H_F, (torusShearCLE τ).symm (torusFiniteAverageCLM A hA f)
            (x, π_T θ - τ c, ν, c + h.1))
          = ∑ h : H_F,
              (Fintype.card K₁_T : ℂ)⁻¹ *
                ∑ t : K₁_T, f (x, θ + (θLift h + t.1), ν, c + h.1) :=
            Finset.sum_congr rfl fun h _ ↦ hterm h
        _ = (Fintype.card K₁_T : ℂ)⁻¹ *
              ∑ h : H_F, ∑ t : K₁_T, f (x, θ + (θLift h + t.1), ν, c + h.1) := by
            rw [← Finset.mul_sum]
    rw [hsum_terms, ← mul_assoc, ← mul_inv, ← hcard]
    congr 1
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eK₁ _ _ fun ⟨h, t⟩ ↦ ?_
    change f (x, θ + (θLift h + t.1), ν, c + h.1) =
      f ((x, θ, ν, c) + (0, θLift h + t.1, 0, h.1))
    exact congrArg f (Prod.ext (by simp) (Prod.ext rfl (Prod.ext (by simp) rfl)))
  exact ⟨H_F, inferInstance, q₁, pull₁, avg₁, hq₁_open, hq₁_ker, hpull₁, havg_pull, havg_apply⟩

end FiniteSubgroupQuotient

/-! ### General compact-subgroup quotient and probability Haar averaging -/

section CompactQuotientAveraging

variable {m n r : ℕ} {F : Type*}

/-- The submodule of `ElemAbelianSchwartz m n r F` consisting of functions invariant under
translation by every element of an additive subgroup `K ≤ ElemAbelianModel m n r F`. -/
def invariantSubmodule [AddCommGroup F] [Fintype F]
    (K : AddSubgroup (ElemAbelianModel m n r F)) :
    Submodule ℂ (ElemAbelianSchwartz m n r F) where
  carrier := {f | ∀ k ∈ K, translateCLM k f = f}
  zero_mem' _ _ := map_zero _
  add_mem' {f₁ f₂} h₁ h₂ k hk := by rw [map_add, h₁ k hk, h₂ k hk]
  smul_mem' c {f} h k hk := by rw [map_smul, h k hk]

@[simp, grind =]
theorem mem_invariantSubmodule [AddCommGroup F] [Fintype F]
    (K : AddSubgroup (ElemAbelianModel m n r F)) {f : ElemAbelianSchwartz m n r F} :
    f ∈ invariantSubmodule K ↔ ∀ k ∈ K, translateCLM k f = f :=
  Iff.rfl

/-- The `K`-invariant submodule `invariantSubmodule K` is closed in
`ElemAbelianSchwartz m n r F`. -/
theorem isClosed_invariantSubmodule [AddCommGroup F] [Fintype F]
    (K : AddSubgroup (ElemAbelianModel m n r F)) :
    IsClosed (invariantSubmodule (m := m) (n := n) (r := r) (F := F) K :
      Set (ElemAbelianSchwartz m n r F)) := by
  have heq : (invariantSubmodule (m := m) (n := n) (r := r) (F := F) K :
      Set (ElemAbelianSchwartz m n r F)) =
      ⋂ k : K, {f | translateCLM k.1 f = f} := by
    ext f; simp [invariantSubmodule]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_eq (translateCLM k.1).continuous continuous_id

/-- **Product decomposition of a compact subgroup of `ElemAbelianModel`**: for any compact additive
subgroup `K ≤ ElemAbelianModel m n r F`, there exist `a b : ℕ` with `a + b = n`, a unimodular
equivalence `M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)`, and a finite subgroup
`K₁ ≤ ElemAbelianModel m a r F` such that `Φ = (splitModelEquiv m a b r F).trans
(modelEquivOfIntEquiv m r F M)` identifies `K` with `K₁ × UnitAddTorus (Fin b)`. -/
theorem exists_compactSubgroup_product_decomp [AddCommGroup F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F]
    {K : AddSubgroup (ElemAbelianModel m n r F)}
    (hK : IsCompact (K : Set (ElemAbelianModel m n r F))) :
    ∃ a b : ℕ, a + b = n ∧
      ∃ (M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
        (K₁ : AddSubgroup (ElemAbelianModel m a r F)),
        Finite K₁ ∧
        let Φ : ElemAbelianModel m a r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m n r F :=
          (splitModelEquiv m a b r F).trans (modelEquivOfIntEquiv m r F M)
        (∀ p : ElemAbelianModel m n r F, p ∈ K ↔ (Φ.symm p).1 ∈ K₁) ∧
        Nonempty (K ≃ₜ+ K₁ × UnitAddTorus (Fin b)) := by
  have : Fintype F := Fintype.ofFinite F
  let K_T : AddSubgroup (UnitAddTorus (Fin n)) :=
    K.comap (torusInclusion m n r F).toAddMonoidHom
  have hKT_closed : IsClosed (K_T : Set (UnitAddTorus (Fin n))) :=
    hK.isClosed.preimage (torusInclusion m n r F).continuous
  obtain ⟨a, b, hab, M, K_fin, hK_fin_finite, hKT_split⟩ :=
    exists_closed_torus_subgroup_decomp hKT_closed
  let e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n) :=
    (splitTorusEquiv a b).trans (torusEquivOfIntEquiv M)
  let Φ : ElemAbelianModel m a r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m n r F :=
    (splitModelEquiv m a b r F).trans (modelEquivOfIntEquiv m r F M)
  have hΦ_eval (x : Fin m → ℝ) (θ₁ : UnitAddTorus (Fin a)) (ν : Fin r → ℤ) (c : F)
      (θ₂ : UnitAddTorus (Fin b)) :
      Φ ((x, θ₁, ν, c), θ₂) = (x, e (θ₁, θ₂), ν, c) := by
    change modelEquivOfIntEquiv m r F M (splitModelEquiv m a b r F ((x, θ₁, ν, c), θ₂)) = _
    rw [splitModelEquiv_apply, modelEquivOfIntEquiv_apply]
    rfl
  let K₁ : AddSubgroup (ElemAbelianModel m a r F) :=
    K.comap (Φ.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  have hΦ_snd (θ₂ : UnitAddTorus (Fin b)) : Φ (0, θ₂) ∈ K := by
    have hmem : e (0, θ₂) ∈ K_T := by
      refine (hKT_split (e (0, θ₂))).mpr ?_
      change (e.symm (e (0, θ₂))).1 ∈ K_fin
      rw [e.symm_apply_apply]
      exact K_fin.zero_mem
    have hEq : Φ (0, θ₂) = torusInclusion m n r F (e (0, θ₂)) := by
      rw [torusInclusion_apply]
      exact hΦ_eval 0 0 0 0 θ₂
    rw [hEq]
    exact hmem
  have hK_split : ∀ p : ElemAbelianModel m n r F, p ∈ K ↔ (Φ.symm p).1 ∈ K₁ := fun p ↦ by
    have hdecomp : p = Φ ((Φ.symm p).1, 0) + Φ (0, (Φ.symm p).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, Φ.apply_symm_apply]
    constructor
    · intro hp
      have hmem : Φ ((Φ.symm p).1, 0) ∈ K := by
        have hsub := K.sub_mem hp (hΦ_snd (Φ.symm p).2)
        have heq : p - Φ (0, (Φ.symm p).2) = Φ ((Φ.symm p).1, 0) := sub_eq_of_eq_add hdecomp
        exact heq ▸ hsub
      exact hmem
    · intro hp₁
      have hmem := K.add_mem hp₁ (hΦ_snd (Φ.symm p).2)
      change Φ ((Φ.symm p).1, 0) + Φ (0, (Φ.symm p).2) ∈ K at hmem
      rwa [← hdecomp] at hmem
  have hK₁_fin : Finite K₁ := by
    let NF : ℕ := Fintype.card F
    have hNF_pos : 0 < NF := Fintype.card_pos_iff.mpr ⟨0⟩
    let Mfin : ℕ := Nat.card K_fin
    have hMfin_pos : 0 < Mfin := Nat.card_pos_iff.mpr ⟨⟨⟨0, K_fin.zero_mem⟩⟩, hK_fin_finite⟩
    have hprod_pos : 0 < Mfin * NF := Nat.mul_pos hMfin_pos hNF_pos
    let Tfin : Set (UnitAddTorus (Fin a)) := {θ₁ | (Mfin * NF) • θ₁ = 0}
    have hTfin_finite : Tfin.Finite := finite_nsmul_eq_zero_unitAddTorus hprod_pos
    have : Finite Tfin := hTfin_finite.to_subtype
    have hK₁_mem : ∀ k : K₁, k.1.1 = 0 ∧ k.1.2.2.1 = 0 ∧ k.1.2.1 ∈ Tfin := by
      rintro ⟨⟨x, θ₁, ν, c⟩, hkK⟩
      change Φ ((x, θ₁, ν, c), 0) ∈ K at hkK
      rw [hΦ_eval] at hkK
      obtain ⟨hx, hν⟩ := eq_zero_fst_and_int_of_isCompact hK hkK
      have hxc : x = 0 := hx
      have hνc : ν = 0 := hν
      have hNF_k : NF • (x, e (θ₁, 0), ν, c) ∈ K := K.nsmul_mem hkK NF
      have hNF_eq : NF • (x, e (θ₁, 0), ν, c) = torusInclusion m n r F (e (NF • θ₁, 0)) := by
        rw [torusInclusion_apply]
        change (NF • x, NF • e (θ₁, 0), NF • ν, NF • c) = (0, e (NF • θ₁, 0), 0, 0)
        rw [hxc, hνc, smul_zero, smul_zero, card_nsmul_eq_zero, ← map_nsmul]
        simp
      have he_mem : e (NF • θ₁, 0) ∈ K_T := by
        change torusInclusion m n r F (e (NF • θ₁, 0)) ∈ K
        rw [← hNF_eq]
        exact hNF_k
      have hfin_mem : NF • θ₁ ∈ K_fin := by
        have h := (hKT_split (e (NF • θ₁, 0))).mp he_mem
        change (e.symm (e (NF • θ₁, 0))).1 ∈ K_fin at h
        rwa [e.symm_apply_apply] at h
      have htors : Mfin • (NF • θ₁) = 0 := by
        have h0 : Mfin • (⟨NF • θ₁, hfin_mem⟩ : K_fin) = 0 :=
          card_nsmul_eq_zero' (x := (⟨NF • θ₁, hfin_mem⟩ : K_fin))
        exact congrArg Subtype.val h0
      refine ⟨hxc, hνc, ?_⟩
      change (Mfin * NF) • θ₁ = 0
      rwa [mul_comm, mul_nsmul]
    refine Finite.of_injective (fun k : K₁ ↦ ((⟨k.1.2.1, (hK₁_mem k).2.2⟩ : Tfin), k.1.2.2.2)) ?_
    intro k₁ k₂ h
    rcases Prod.mk.inj h with ⟨hθ, hc⟩
    have hθ' : k₁.1.2.1 = k₂.1.2.1 := congrArg Subtype.val hθ
    exact Subtype.ext (Prod.ext ((hK₁_mem k₁).1.trans (hK₁_mem k₂).1.symm)
      (Prod.ext hθ' (Prod.ext ((hK₁_mem k₁).2.1.trans (hK₁_mem k₂).2.1.symm) hc)))
  let eK : K ≃ₜ+ K₁ × UnitAddTorus (Fin b) :=
    { toFun := fun k ↦ (⟨(Φ.symm k.1).1, (hK_split k.1).mp k.2⟩, (Φ.symm k.1).2)
      invFun := fun q ↦ ⟨Φ (q.1.1, q.2), (hK_split (Φ (q.1.1, q.2))).mpr (by
        rw [Φ.symm_apply_apply]; exact q.1.2)⟩
      left_inv := fun k ↦ Subtype.ext (by simp)
      right_inv := fun ⟨k₁, θ₂⟩ ↦ Prod.ext (Subtype.ext (by simp)) (by simp)
      map_add' := fun k₁ k₂ ↦ Prod.ext
        (Subtype.ext (by
          change (Φ.symm (k₁.1 + k₂.1)).1 = (Φ.symm k₁.1).1 + (Φ.symm k₂.1).1
          rw [map_add, Prod.fst_add]))
        (by
          change (Φ.symm (k₁.1 + k₂.1)).2 = (Φ.symm k₁.1).2 + (Φ.symm k₂.1).2
          rw [map_add, Prod.snd_add])
      continuous_toFun :=
        ((continuous_fst.comp (Φ.symm.continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp (Φ.symm.continuous.comp continuous_subtype_val))
      continuous_invFun :=
        (Φ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)).subtype_mk _ }
  exact ⟨a, b, hab, M, K₁, hK₁_fin, hK_split, ⟨eK⟩⟩

private lemma isAddLeftInvariant_volume_unitAddTorus (b : ℕ) :
    Measure.IsAddLeftInvariant (volume : Measure (UnitAddTorus (Fin b))) := by
  refine ⟨fun g ↦ ?_⟩
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_const_add g) (MeasurableSet.univ_pi hs)]
  have hpre : (g + ·) ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ (g i + ·) ⁻¹' s i := by
    ext θ; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact MeasureTheory.measure_preimage_add AddCircle.haarAddCircle (g i) (s i)

private lemma isAddLeftInvariant_count {K₁ : Type*} [AddCommGroup K₁]
    [MeasurableSpace K₁] [DiscreteMeasurableSpace K₁] :
    Measure.IsAddLeftInvariant (Measure.count : Measure K₁) := by
  refine ⟨fun g ↦ ?_⟩
  ext s _
  rw [Measure.map_apply (measurable_const_add g) (MeasurableSet.of_discrete),
    Measure.count_apply MeasurableSet.of_discrete,
    Measure.count_apply MeasurableSet.of_discrete]
  exact congrArg ENat.toENNReal (Set.encard_preimage_of_bijective (Equiv.addLeft g).bijective s)

private lemma exists_probAddHaarMeasure_and_formula {K K₁ : Type*} {b : ℕ}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup K₁] [Fintype K₁] [TopologicalSpace K₁] [DiscreteTopology K₁]
    (eK : K ≃ₜ+ K₁ × UnitAddTorus (Fin b)) :
    ∃ μ₀ : Measure K, μ₀.IsAddHaarMeasure ∧ IsProbabilityMeasure μ₀ ∧
      ∀ (φ : K → ℂ), Continuous φ →
        ∫ k : K, φ k ∂μ₀ =
          (Fintype.card K₁ : ℂ)⁻¹ * ∑ k₁ : K₁, ∫ θ₂ : UnitAddTorus (Fin b),
            φ (eK.symm (k₁, θ₂)) := by
  let _ : MeasurableSpace K₁ := ⊤
  have : DiscreteMeasurableSpace K₁ := ⟨fun _ ↦ trivial⟩
  have : BorelSpace K₁ := ⟨borel_eq_top_of_discrete.symm⟩
  have : SecondCountableTopology K₁ := by
    have : Countable K₁ := Finite.to_countable
    infer_instance
  have : MeasurableAdd K₁ := ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : CompactSpace K := eK.symm.toHomeomorph.compactSpace
  have : T2Space K := eK.symm.toHomeomorph.t2Space
  have : Measure.IsAddLeftInvariant (Measure.count : Measure K₁) := isAddLeftInvariant_count
  have : Measure.IsAddLeftInvariant (volume : Measure (UnitAddTorus (Fin b))) :=
    isAddLeftInvariant_volume_unitAddTorus b
  have hcard_pos : 0 < Fintype.card K₁ := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_ne0 : (Fintype.card K₁ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hcard_top : (Fintype.card K₁ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let μ₁ : Measure K₁ := (Fintype.card K₁ : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure μ₁ := ⟨by
    simp [μ₁, Measure.count_univ, ENNReal.inv_mul_cancel hcard_ne0 hcard_top]⟩
  have : Measure.IsAddLeftInvariant μ₁ := MeasureTheory.isAddLeftInvariant_smul _
  let ν : Measure (K₁ × UnitAddTorus (Fin b)) := μ₁.prod volume
  let ψ : (K₁ × UnitAddTorus (Fin b)) → K := fun z ↦ eK.symm z
  have hψ_cont : Continuous ψ := eK.symm.continuous
  let μ₀ : Measure K := ν.map ψ
  have : IsProbabilityMeasure μ₀ := ⟨by
    change (ν.map ψ) Set.univ = 1
    rw [Measure.map_apply hψ_cont.measurable MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ⟩
  have : Measure.IsAddLeftInvariant μ₀ :=
    isAddLeftInvariant_map eK.symm.toAddMonoidHom.toAddHom
      hψ_cont.measurable eK.symm.surjective
  have hHaar : μ₀.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ₀ Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  refine ⟨μ₀, hHaar, inferInstance, fun φ hφ ↦ ?_⟩
  change ∫ k : K, φ k ∂(ν.map ψ) = _
  rw [MeasureTheory.integral_map hψ_cont.measurable.aemeasurable hφ.aestronglyMeasurable]
  have hint : Integrable (fun z : K₁ × UnitAddTorus (Fin b) ↦ φ (eK.symm z)) ν :=
    (hφ.comp eK.symm.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint]
  simp only [μ₁, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    MeasureTheory.integral_count]
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- **Haar integral formula on a compact product `K ≃ₜ+ K₁ × UnitAddTorus (Fin b)`**: for every
Borel probability additive Haar measure `μ` on `K` and every continuous function `φ : K → ℂ`,
integration against `μ` equals the finite average over `K₁` of the torus integral over
`UnitAddTorus (Fin b)`. -/
theorem integral_eq_finite_torus_average {K K₁ : Type*} {b : ℕ}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup K₁] [Fintype K₁] [TopologicalSpace K₁] [DiscreteTopology K₁]
    (eK : K ≃ₜ+ K₁ × UnitAddTorus (Fin b))
    (μ : Measure K) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {φ : K → ℂ} (hφ : Continuous φ) :
    ∫ k : K, φ k ∂μ =
      (Fintype.card K₁ : ℂ)⁻¹ * ∑ k₁ : K₁, ∫ θ₂ : UnitAddTorus (Fin b),
        φ (eK.symm (k₁, θ₂)) := by
  have : CompactSpace K := eK.symm.toHomeomorph.compactSpace
  have : T2Space K := eK.symm.toHomeomorph.t2Space
  obtain ⟨μ₀, hHaar, hProb, hform⟩ := exists_probAddHaarMeasure_and_formula eK
  have : μ₀.IsAddHaarMeasure := hHaar
  have : IsProbabilityMeasure μ₀ := hProb
  have hμ : μ = μ₀ := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ μ₀
  rw [hμ]
  exact hform φ hφ

/-- **General compact-subgroup quotient and probability Haar averaging theorem**: for ANY compact
additive subgroup `K` of an elementary abelian Lie group `ElemAbelianModel m n r F`, there exist
`a ≤ n`, a subgroup `H_F ≤ F`, an open continuous quotient homomorphism
`q : ElemAbelianModel m n r F →ₜ+ ElemAbelianModel m a r (F ⧸ H_F)` with kernel `K`, a continuous
linear pullback `pull`, a surjective continuous linear averaging operator `avg`, and a Fréchet
isomorphism `eInv : ElemAbelianSchwartz m a r (F ⧸ H_F) ≃L[ℂ] invariantSubmodule K` such that
`avg` computes the Haar average `avg f (q p) = ∫ k : K, f (p + k.1) ∂μ` for every Borel probability
additive Haar measure `μ` on `K`. -/
theorem exists_compactQuotient_averaging [AddCommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F]
    {K : AddSubgroup (ElemAbelianModel m n r F)}
    (hK : IsCompact (K : Set (ElemAbelianModel m n r F))) :
    ∃ (a : ℕ) (H_F : AddSubgroup F) (_ : Fintype (F ⧸ H_F))
      (q : ElemAbelianModel m n r F →ₜ+ ElemAbelianModel m a r (F ⧸ H_F))
      (pull : ElemAbelianSchwartz m a r (F ⧸ H_F) →L[ℂ] ElemAbelianSchwartz m n r F)
      (avg : ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m a r (F ⧸ H_F))
      (eInv : ElemAbelianSchwartz m a r (F ⧸ H_F) ≃L[ℂ] invariantSubmodule K),
      a ≤ n ∧
      IsOpenQuotientMap q ∧
      q.toAddMonoidHom.ker = K ∧
      (∀ g p, pull g p = g (q p)) ∧
      Function.Surjective avg ∧
      (∀ g, avg (pull g) = g) ∧
      (∀ g, (eInv g : ElemAbelianSchwartz m n r F) = pull g) ∧
      (∀ f, eInv.symm f = avg f.1) ∧
      (∀ [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
          [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
          (f : ElemAbelianSchwartz m n r F) (p : ElemAbelianModel m n r F),
        avg f (q p) = ∫ k : K, f (p + k.1) ∂μ) := by
  classical
  obtain ⟨a, b, hab, M, K₁, hK₁_fin, hK_split, _⟩ :=
    exists_compactSubgroup_product_decomp hK
  have : Fintype K₁ := Fintype.ofFinite K₁
  have : DiscreteTopology K₁ := Finite.instDiscreteTopology
  let Φ : ElemAbelianModel m a r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m n r F :=
    (splitModelEquiv m a b r F).trans (modelEquivOfIntEquiv m r F M)
  obtain ⟨H_F, hFinQ, q₁, pull₁, avg₁, hq₁_open, hq₁_ker, hpull₁, havg₁_pull₁, havg₁_apply⟩ :=
    exists_finiteQuotient_averaging K₁
  let _ : Fintype (F ⧸ H_F) := hFinQ
  let q : ElemAbelianModel m n r F →ₜ+ ElemAbelianModel m a r (F ⧸ H_F) :=
    { toFun := fun p ↦ q₁ (Φ.symm p).1
      map_zero' := by simp
      map_add' := fun p₁ p₂ ↦ by simp [map_add]
      continuous_toFun := q₁.continuous.comp (continuous_fst.comp Φ.symm.continuous) }
  have hq_open : IsOpenQuotientMap q := by
    have hfst : IsOpenQuotientMap
        (Prod.fst : ElemAbelianModel m a r F × UnitAddTorus (Fin b) → ElemAbelianModel m a r F) :=
      ⟨fun p₁ ↦ ⟨(p₁, 0), rfl⟩, continuous_fst, isOpenMap_fst⟩
    exact hq₁_open.comp (hfst.comp Φ.symm.toHomeomorph.isOpenQuotientMap)
  have hq_ker : q.toAddMonoidHom.ker = K := by
    ext p
    change q₁ (Φ.symm p).1 = 0 ↔ p ∈ K
    have hker1 : q₁ (Φ.symm p).1 = 0 ↔ (Φ.symm p).1 ∈ K₁ := by
      change (Φ.symm p).1 ∈ q₁.toAddMonoidHom.ker ↔ (Φ.symm p).1 ∈ K₁
      rw [hq₁_ker]
    exact hker1.trans (hK_split p).symm
  let pull : ElemAbelianSchwartz m a r (F ⧸ H_F) →L[ℂ] ElemAbelianSchwartz m n r F :=
    (elemSchwartzEquivOfIntEquiv M).symm.toContinuousLinearMap.comp
      ((torusPullbackCLM b).comp pull₁)
  let avg : ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m a r (F ⧸ H_F) :=
    avg₁.comp ((torusAverageCLM b).comp (elemSchwartzEquivOfIntEquiv M).toContinuousLinearMap)
  have hpull_apply : ∀ g p, pull g p = g (q p) := fun g p ↦ by
    set p₁ := (Φ.symm p).1; set θ₂ := (Φ.symm p).2
    have hM_symm : (p.1, torusEquivOfIntEquiv M.symm p.2.1, p.2.2.1, p.2.2.2) =
        splitModelEquiv m a b r F (p₁, θ₂) := by
      have hp : Φ (p₁, θ₂) = p := Φ.apply_symm_apply p
      have h1 : (p.1, torusEquivOfIntEquiv M.symm p.2.1, p.2.2.1, p.2.2.2) =
          modelEquivOfIntEquiv m r F M.symm p := by
        rcases p with ⟨x, θ, ν, c⟩
        exact (modelEquivOfIntEquiv_apply m r M.symm x θ ν c).symm
      rw [h1, ← modelEquivOfIntEquiv_symm, ← hp]
      change (modelEquivOfIntEquiv m r F M).symm
        (modelEquivOfIntEquiv m r F M (splitModelEquiv m a b r F (p₁, θ₂))) = _
      exact (modelEquivOfIntEquiv m r F M).symm_apply_apply _
    dsimp only [pull, q, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [elemSchwartzEquivOfIntEquiv_symm, elemSchwartzEquivOfIntEquiv_apply, hM_symm,
      torusPullbackCLM_apply, hpull₁]
    rfl
  have havg_pull : ∀ g, avg (pull g) = g := fun g ↦ by
    change avg₁ (torusAverageCLM b (elemSchwartzEquivOfIntEquiv M
      ((elemSchwartzEquivOfIntEquiv M).symm (torusPullbackCLM b (pull₁ g))))) = g
    rw [ContinuousLinearEquiv.apply_symm_apply, torusAverageCLM_comp_torusPullbackCLM, havg₁_pull₁]
  have havg_explicit : ∀ (f : ElemAbelianSchwartz m n r F) (p : ElemAbelianModel m n r F),
      avg f (q p) = (Fintype.card K₁ : ℂ)⁻¹ *
        ∑ k₁ : K₁, ∫ φ : UnitAddTorus (Fin b), f (p + Φ (k₁.1, φ)) := fun f p ↦ by
    set p₁ := (Φ.symm p).1; set θ₂ := (Φ.symm p).2
    have hp : Φ (p₁, θ₂) = p := Φ.apply_symm_apply p
    change avg₁ (torusAverageCLM b (elemSchwartzEquivOfIntEquiv M f)) (q₁ p₁) = _
    rw [havg₁_apply]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [torusAverageCLM_apply_add _ _ θ₂]
    refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
    dsimp only
    have hsplit : (elemSchwartzEquivOfIntEquiv M f)
        (splitModelEquiv m a b r F (p₁ + k₁.1, θ₂ + φ)) = f (Φ (p₁ + k₁.1, θ₂ + φ)) := by
      rcases p₁ + k₁.1 with ⟨x, θ₁, ν, c⟩
      rw [splitModelEquiv_apply, elemSchwartzEquivOfIntEquiv_apply]
      change f (x, torusEquivOfIntEquiv M (splitTorusEquiv a b (θ₁, θ₂ + φ)), ν, c) =
        f (modelEquivOfIntEquiv m r F M (splitModelEquiv m a b r F ((x, θ₁, ν, c), θ₂ + φ)))
      rw [splitModelEquiv_apply, modelEquivOfIntEquiv_apply]
    rw [hsplit]
    have hadd : Φ (p₁ + k₁.1, θ₂ + φ) = p + Φ (k₁.1, φ) := by
      rw [← hp, ← map_add]
      rfl
    rw [hadd]
  have hpull_mem : ∀ g, pull g ∈ invariantSubmodule K := fun g k hk ↦ by
    ext p
    have hqk : q k = 0 := by
      change k ∈ q.toAddMonoidHom.ker; rwa [hq_ker]
    rw [translateCLM_apply, hpull_apply, hpull_apply, map_add, hqk, zero_add]
  let eInv : ElemAbelianSchwartz m a r (F ⧸ H_F) ≃L[ℂ] invariantSubmodule K :=
    { toFun := fun g ↦ ⟨pull g, hpull_mem g⟩
      invFun := fun f ↦ avg f.1
      map_add' := fun g₁ g₂ ↦ Subtype.ext (map_add pull g₁ g₂)
      map_smul' := fun c g ↦ Subtype.ext (map_smul pull c g)
      left_inv := havg_pull
      right_inv := fun f ↦ Subtype.ext <| by
        ext p
        rw [hpull_apply, havg_explicit]
        have hconst (k₁ : K₁) (φ : UnitAddTorus (Fin b)) : f.1 (p + Φ (k₁.1, φ)) = f.1 p := by
          have hk : Φ (k₁.1, φ) ∈ K := (hK_split (Φ (k₁.1, φ))).mpr (by
            change (Φ.symm (Φ (k₁.1, φ))).1 ∈ K₁
            rw [Φ.symm_apply_apply]
            exact k₁.2)
          have hinv := DFunLike.congr_fun (f.2 (Φ (k₁.1, φ)) hk) p
          rw [translateCLM_apply, add_comm] at hinv
          exact hinv
        have hcard : (Fintype.card K₁ : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨⟨0, K₁.zero_mem⟩⟩).ne'
        simp only [hconst, integral_const, probReal_univ, one_smul, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
      continuous_toFun := pull.continuous.subtype_mk _
      continuous_invFun := avg.continuous.comp continuous_subtype_val }
  refine ⟨a, H_F, hFinQ, q, pull, avg, eInv, by omega, hq_open, hq_ker, hpull_apply,
    Function.RightInverse.surjective havg_pull, havg_pull, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro _ _ μ _ _ f p
  have hcont : Continuous (fun k : K ↦ f (p + k.1)) :=
    f.continuous.comp (continuous_const.add continuous_subtype_val)
  let eK' : K ≃ₜ+ K₁ × UnitAddTorus (Fin b) :=
    { toFun := fun k ↦ (⟨(Φ.symm k.1).1, (hK_split k.1).mp k.2⟩, (Φ.symm k.1).2)
      invFun := fun z ↦ ⟨Φ (z.1.1, z.2), (hK_split (Φ (z.1.1, z.2))).mpr (by
        change (Φ.symm (Φ (z.1.1, z.2))).1 ∈ K₁
        rw [Φ.symm_apply_apply]
        exact z.1.2)⟩
      left_inv := fun k ↦ Subtype.ext (by simp)
      right_inv := fun ⟨k₁, θ₂⟩ ↦ Prod.ext (Subtype.ext (by simp)) (by simp)
      map_add' := fun k₁ k₂ ↦ Prod.ext
        (Subtype.ext (by
          change (Φ.symm (k₁.1 + k₂.1)).1 = (Φ.symm k₁.1).1 + (Φ.symm k₂.1).1
          rw [map_add, Prod.fst_add]))
        (by
          change (Φ.symm (k₁.1 + k₂.1)).2 = (Φ.symm k₁.1).2 + (Φ.symm k₂.1).2
          rw [map_add, Prod.snd_add])
      continuous_toFun :=
        ((continuous_fst.comp (Φ.symm.continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp (Φ.symm.continuous.comp continuous_subtype_val))
      continuous_invFun :=
        (Φ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)).subtype_mk _ }
  rw [integral_eq_finite_torus_average eK' μ hcont]
  exact havg_explicit f p

end CompactQuotientAveraging

/-! ### Concrete non-split, disconnected, infinite compact subgroup witness -/

section ConcreteWitness

/-- The non-split, disconnected, infinite compact subgroup
`{(0, (θ, θ + (c.val / 2 mod 1)), 0, c) | θ : UnitAddCircle, c : ZMod 2}` of
`ElemAbelianModel 1 2 1 (ZMod 2)`. -/
def diagTwistedSubgroup : AddSubgroup (ElemAbelianModel 1 2 1 (ZMod 2)) where
  carrier := {p | p.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.1 1 = p.2.1 0 + ZMod.toAddCircle p.2.2.2}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨x₁, θ₁, ν₁, c₁⟩ ⟨x₂, θ₂, ν₂, c₂⟩ ⟨hx₁, hν₁, hθ₁⟩ ⟨hx₂, hν₂, hθ₂⟩
    dsimp only at hx₁ hν₁ hθ₁ hx₂ hν₂ hθ₂
    refine ⟨by simp [hx₁, hx₂], by simp [hν₁, hν₂], ?_⟩
    change θ₁ 1 + θ₂ 1 = (θ₁ 0 + θ₂ 0) + ZMod.toAddCircle (c₁ + c₂)
    rw [hθ₁, hθ₂, map_add]
    abel
  neg_mem' := by
    rintro ⟨x, θ, ν, c⟩ ⟨hx, hν, hθ⟩
    dsimp only at hx hν hθ
    refine ⟨by simp [hx], by simp [hν], ?_⟩
    change -θ 1 = -θ 0 + ZMod.toAddCircle (-c)
    rw [hθ, map_neg]
    abel

@[simp, grind =]
theorem mem_diagTwistedSubgroup_iff (p : ElemAbelianModel 1 2 1 (ZMod 2)) :
    p ∈ diagTwistedSubgroup ↔
      p.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.1 1 = p.2.1 0 + ZMod.toAddCircle p.2.2.2 :=
  Iff.rfl

private noncomputable def diagTwistedEquiv :
    diagTwistedSubgroup ≃ₜ+ ZMod 2 × UnitAddTorus (Fin 1) where
  toFun k := (k.1.2.2.2, fun _ ↦ k.1.2.1 0)
  invFun q :=
    ⟨(0, (fun i : Fin 2 ↦ if i = 0 then q.2 0 else q.2 0 + ZMod.toAddCircle q.1), 0, q.1),
      ⟨rfl, rfl, by simp⟩⟩
  left_inv k := Subtype.ext <| by
    rcases k with ⟨⟨x, θ, ν, c⟩, hx, hν, hθ⟩
    dsimp only at hx hν hθ
    refine Prod.ext hx.symm (Prod.ext ?_ (Prod.ext hν.symm rfl))
    ext i
    fin_cases i
    · rfl
    · exact hθ.symm
  right_inv q := Prod.ext rfl (funext fun i ↦ by fin_cases i; rfl)
  map_add' _ _ := rfl
  continuous_toFun :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      (continuous_pi fun _ ↦ (continuous_apply 0).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun :=
    (continuous_const.prodMk <|
      (continuous_pi fun i : Fin 2 ↦ by
        fin_cases i
        · exact (continuous_apply 0).comp continuous_snd
        · exact ((continuous_apply 0).comp continuous_snd).add
            (continuous_of_discreteTopology.comp continuous_fst)).prodMk <|
      continuous_const.prodMk continuous_fst).subtype_mk _

/-- `diagTwistedSubgroup` is compact in `ElemAbelianModel 1 2 1 (ZMod 2)`. -/
theorem isCompact_diagTwistedSubgroup :
    IsCompact (diagTwistedSubgroup : Set (ElemAbelianModel 1 2 1 (ZMod 2))) := by
  have hrange : Set.range (fun q : ZMod 2 × UnitAddTorus (Fin 1) ↦ (diagTwistedEquiv.symm q).1) =
      (diagTwistedSubgroup : Set (ElemAbelianModel 1 2 1 (ZMod 2))) := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩; exact (diagTwistedEquiv.symm q).2
    · intro hp; exact ⟨diagTwistedEquiv ⟨p, hp⟩, congrArg Subtype.val (diagTwistedEquiv.left_inv _)⟩
  rw [← hrange]
  exact isCompact_range (continuous_subtype_val.comp diagTwistedEquiv.symm.continuous)

/-- `diagTwistedSubgroup` is not connected (it contains the nontrivial 2-torsion element
`(0, (0, 1/2), 0, 1)`). -/
theorem not_isConnected_diagTwistedSubgroup :
    ¬ IsConnected (diagTwistedSubgroup : Set (ElemAbelianModel 1 2 1 (ZMod 2))) := by
  intro hconn
  have hmem : ((0 : Fin 1 → ℝ),
      (fun i : Fin 2 ↦ if i = 0 then (0 : UnitAddCircle) else ZMod.toAddCircle (1 : ZMod 2)),
      (0 : Fin 1 → ℤ), (1 : ZMod 2)) ∈ diagTwistedSubgroup :=
    ⟨rfl, rfl, by simp⟩
  have h0 := (eq_zero_int_and_finite_of_isConnected hconn hmem).2
  exact one_ne_zero h0

/-- `diagTwistedSubgroup` is infinite (it contains a copy of `UnitAddCircle`). -/
theorem not_finite_diagTwistedSubgroup :
    ¬ (diagTwistedSubgroup : Set (ElemAbelianModel 1 2 1 (ZMod 2))).Finite := by
  intro hfin
  have : Finite diagTwistedSubgroup := hfin.to_subtype
  have hinf : Infinite UnitAddCircle := by
    refine Infinite.of_injective (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : UnitAddCircle)) ?_
    intro n₁ n₂ h
    have h1 : (1 / ((n₁ : ℝ) + 2)) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_one (by positivity)]; linarith
    have h2 : (1 / ((n₂ : ℝ) + 2)) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_one (by positivity)]; linarith
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2] at h
    have heq : (n₁ : ℝ) + 2 = (n₂ : ℝ) + 2 := by
      have hne1 : (n₁ : ℝ) + 2 ≠ 0 := by positivity
      have hne2 : (n₂ : ℝ) + 2 ≠ 0 := by positivity
      field_simp at h; linarith
    exact_mod_cast (by linarith : (n₁ : ℝ) = (n₂ : ℝ))
  let ι : UnitAddCircle → diagTwistedSubgroup :=
    fun θ ↦ ⟨(0, fun _ : Fin 2 ↦ θ, 0, (0 : ZMod 2)), ⟨rfl, rfl, by simp⟩⟩
  have hinj : Function.Injective ι := fun θ₁ θ₂ h ↦
    congr_fun (congrArg (fun k : diagTwistedSubgroup ↦ k.1.2.1) h) 0
  exact not_finite_iff_infinite.mpr (Infinite.of_injective ι hinj) inferInstance

/-- Concrete non-degenerate witness instantiating `exists_compactQuotient_averaging` on the
disconnected, infinite, non-split compact subgroup `diagTwistedSubgroup`: averaging the embedded
Gaussian `embedSchwartzCLM (0 : ZMod 2) ψ` over `diagTwistedSubgroup` evaluates to `(2 : ℂ)⁻¹ ≠ 0`
at `q 0`. -/
theorem diagTwistedSubgroup_quotient_averaging_witness :
    ∃ (a : ℕ) (H_F : AddSubgroup (ZMod 2)) (_ : Fintype (ZMod 2 ⧸ H_F))
      (q : ElemAbelianModel 1 2 1 (ZMod 2) →ₜ+ ElemAbelianModel 1 a 1 (ZMod 2 ⧸ H_F))
      (avg : ElemAbelianSchwartz 1 2 1 (ZMod 2) →L[ℂ]
        ElemAbelianSchwartz 1 a 1 (ZMod 2 ⧸ H_F))
      (f : ElemAbelianSchwartz 1 2 1 (ZMod 2)),
      a ≤ 2 ∧
      IsOpenQuotientMap q ∧
      q.toAddMonoidHom.ker = diagTwistedSubgroup ∧
      avg f (q 0) = (2 : ℂ)⁻¹ ∧
      avg f ≠ 0 := by
  obtain ⟨a, H_F, hFinQ, q, pull, avg, eInv, ha, hq_open, hq_ker, _, _, _, _, _, hhaar⟩ :=
    exists_compactQuotient_averaging isCompact_diagTwistedSubgroup
  let _ : Fintype (ZMod 2 ⧸ H_F) := hFinQ
  let _ : MeasurableSpace diagTwistedSubgroup := borel diagTwistedSubgroup
  have : BorelSpace diagTwistedSubgroup := ⟨rfl⟩
  obtain ⟨μ, hHaar, hProb, hform⟩ := exists_probAddHaarMeasure_and_formula diagTwistedEquiv
  have : μ.IsAddHaarMeasure := hHaar
  have : IsProbabilityMeasure μ := hProb
  let ψ : SchwartzMap (Fin 1 → ℝ) ℂ :=
    (schwartzEquivElem 1).symm
      (gaussianWitness (m := 1) (n := 0) (r := 0) (PUnit.unit : PUnit.{1}))
  let f : ElemAbelianSchwartz 1 2 1 (ZMod 2) := embedSchwartzCLM (0 : ZMod 2) ψ
  have hψ0 : ψ 0 = 1 := by
    rw [schwartzEquivElem_symm_apply]
    exact gaussianWitness_apply_zero (m := 1) (n := 0) (r := 0) (PUnit.unit : PUnit.{1})
  have hcont : Continuous (fun k : diagTwistedSubgroup ↦ f (0 + k.1)) :=
    f.continuous.comp (continuous_const.add continuous_subtype_val)
  have hval : avg f (q 0) = (2 : ℂ)⁻¹ := by
    rw [hhaar μ f 0, hform _ hcont]
    have h0 : ∀ θ₂ : UnitAddTorus (Fin 1),
        f (diagTwistedEquiv.symm (0, θ₂)).1 = 1 := fun θ₂ ↦ by
      change embedSchwartzCLM (n := 2) (r := 1) (0 : ZMod 2) ψ
        (0, _, 0, (0 : ZMod 2)) = 1
      rw [embedSchwartzCLM_apply_zero_self, hψ0]
    have h1 : ∀ θ₂ : UnitAddTorus (Fin 1),
        f (diagTwistedEquiv.symm (1, θ₂)).1 = 0 := fun θ₂ ↦ by
      change embedSchwartzCLM (n := 2) (r := 1) (0 : ZMod 2) ψ
        (0, _, 0, (1 : ZMod 2)) = 0
      rw [embedSchwartzCLM_apply]
      simp
    have hsum : ∑ c : ZMod 2, ∫ θ₂ : UnitAddTorus (Fin 1),
        f (0 + (diagTwistedEquiv.symm (c, θ₂)).1) = 1 := by
      simp only [zero_add]
      change (∑ c : Fin 2, ∫ θ₂ : UnitAddTorus (Fin 1),
        f (diagTwistedEquiv.symm ((c : ZMod 2), θ₂)).1) = 1
      rw [Fin.sum_univ_two]
      change (∫ θ₂ : UnitAddTorus (Fin 1), f (diagTwistedEquiv.symm (0, θ₂)).1) +
        (∫ θ₂ : UnitAddTorus (Fin 1), f (diagTwistedEquiv.symm (1, θ₂)).1) = 1
      simp [h0, h1]
    rw [hsum, ZMod.card, mul_one]
    norm_num
  refine ⟨a, H_F, hFinQ, q, avg, f, ha, hq_open, hq_ker, hval, fun hzero ↦ ?_⟩
  have hc := DFunLike.congr_fun hzero (q 0)
  rw [hval, coe_zero, Pi.zero_apply] at hc
  norm_num at hc

end ConcreteWitness

end ElemAbelianSchwartz

end SchwartzBruhat
