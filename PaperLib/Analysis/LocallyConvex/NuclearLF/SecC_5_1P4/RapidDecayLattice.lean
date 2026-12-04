/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.VectorTorusSmooth
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.UniformFilterBasis

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Vector-Valued Rapidly Decaying Lattice Functions (`𝒮(ℤᵈ, E)`)

This module defines the locally convex topological vector space `RapidDecayLattice d E`
(`𝒮(ℤᵈ, E)`) of rapidly decaying functions `(Fin d → ℤ) → E` valued in a Hausdorff locally convex
`ℂ`-vector space `E`, and establishes its locally convex Hausdorff topology, completeness when
`E` is complete, and Fréchet structure when `E` is Fréchet (Theorem C.5.1.30(1)–(3) for `ℤᵈ`).

## Main declarations

* `LocallyConvex.RapidDecayLattice`, `LocallyConvex.RapidDecayLattice.seminorm`,
  `LocallyConvex.RapidDecayLattice.withSeminorms`,
  `LocallyConvex.RapidDecayLattice.instT2Space`,
  `LocallyConvex.RapidDecayLattice.instCompleteSpace`,
  `LocallyConvex.RapidDecayLattice.isFrechetSpace`

## Source correspondence

Corresponds to Theorem C.5.1.30(1)–(3) for `𝒮(ℤᵈ, E)` in Section C.5.1.
-/

@[expose] public section

open Filter Set Topology Bornology
open scoped BigOperators ComplexOrder NNReal Pointwise Topology Uniformity

namespace LocallyConvex

/-! ### Vector-valued rapidly decaying lattice functions `RapidDecayLattice d E` (`𝒮(ℤᵈ, E)`) -/

section RapidDecayLatticeSpace

/-- A **vector-valued rapidly decaying function on `ℤᵈ`** valued in a locally convex `ℂ`-vector
space `E` (`RapidDecayLattice d E`, written `𝒮(ℤᵈ, E)`): a map `toFun : (Fin d → ℤ) → E` such
that for every continuous `ℂ`-seminorm `q` on `E` and every `k : ℕ`,
`(1 + ‖n‖) ^ k * q (toFun n)` is bounded on `ℤᵈ`. -/
structure RapidDecayLattice (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] where
  /-- Underlying function on `ℤᵈ`. -/
  toFun : (Fin d → ℤ) → E
  /-- Rapid decay with respect to every continuous `ℂ`-seminorm `q` on `E`. -/
  decay : ∀ (q : Seminorm ℂ E), Continuous q → ∀ k : ℕ,
    ∃ C : ℝ, ∀ n : Fin d → ℤ, (1 + ‖n‖) ^ k * q (toFun n) ≤ C

namespace RapidDecayLattice

section Algebraic

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- `FunLike` instance on `RapidDecayLattice d E`. -/
instance instFunLike : FunLike (RapidDecayLattice d E) (Fin d → ℤ) E where
  coe := toFun
  coe_injective f g h := by cases f; cases g; simpa using h

/-- Extensionality for `RapidDecayLattice`. -/
@[ext] theorem ext {f g : RapidDecayLattice d E} (h : ∀ n, f n = g n) : f = g :=
  DFunLike.ext f g h

/-- Zero rapidly decaying lattice function. -/
instance instZero : Zero (RapidDecayLattice d E) where
  zero := ⟨fun _ ↦ 0, fun _ _ _ ↦ ⟨0, fun _ ↦ by simp⟩⟩

@[simp] theorem zero_apply (n : Fin d → ℤ) : (0 : RapidDecayLattice d E) n = 0 := rfl

/-- Addition of rapidly decaying lattice functions. -/
instance instAdd : Add (RapidDecayLattice d E) where
  add f g :=
    { toFun := fun n ↦ f n + g n
      decay := fun q hq k ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay q hq k
        obtain ⟨Cg, hCg⟩ := g.decay q hq k
        refine ⟨Cf + Cg, fun n ↦ ?_⟩
        calc (1 + ‖n‖) ^ k * q (f n + g n)
            ≤ (1 + ‖n‖) ^ k * (q (f n) + q (g n)) :=
              mul_le_mul_of_nonneg_left (map_add_le_add q _ _) (by positivity)
          _ = (1 + ‖n‖) ^ k * q (f n) + (1 + ‖n‖) ^ k * q (g n) := by ring
          _ ≤ Cf + Cg := add_le_add (hCf n) (hCg n) }

@[simp] theorem add_apply (f g : RapidDecayLattice d E) (n : Fin d → ℤ) :
    (f + g) n = f n + g n := rfl

/-- Negation of rapidly decaying lattice functions. -/
instance instNeg : Neg (RapidDecayLattice d E) where
  neg f :=
    { toFun := fun n ↦ -f n
      decay := fun q hq k ↦ by
        obtain ⟨C, hC⟩ := f.decay q hq k
        exact ⟨C, fun n ↦ by rw [map_neg_eq_map]; exact hC n⟩ }

@[simp] theorem neg_apply (f : RapidDecayLattice d E) (n : Fin d → ℤ) : (-f) n = -f n := rfl

/-- Subtraction of rapidly decaying lattice functions. -/
instance instSub : Sub (RapidDecayLattice d E) where
  sub f g :=
    { toFun := fun n ↦ f n - g n
      decay := fun q hq k ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay q hq k
        obtain ⟨Cg, hCg⟩ := g.decay q hq k
        refine ⟨Cf + Cg, fun n ↦ ?_⟩
        calc (1 + ‖n‖) ^ k * q (f n - g n)
            ≤ (1 + ‖n‖) ^ k * (q (f n) + q (g n)) :=
              mul_le_mul_of_nonneg_left (map_sub_le_add q _ _) (by positivity)
          _ = (1 + ‖n‖) ^ k * q (f n) + (1 + ‖n‖) ^ k * q (g n) := by ring
          _ ≤ Cf + Cg := add_le_add (hCf n) (hCg n) }

@[simp] theorem sub_apply (f g : RapidDecayLattice d E) (n : Fin d → ℤ) :
    (f - g) n = f n - g n := rfl

/-- `ℂ`-scalar multiplication on `RapidDecayLattice d E`. -/
instance instSMulComplex : SMul ℂ (RapidDecayLattice d E) where
  smul c f :=
    { toFun := fun n ↦ c • f n
      decay := fun q hq k ↦ by
        obtain ⟨C, hC⟩ := f.decay q hq k
        refine ⟨‖c‖ * C, fun n ↦ ?_⟩
        rw [map_smul_eq_mul, ← mul_assoc, mul_comm ((1 + ‖n‖) ^ k), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg c) }

@[simp] theorem smul_apply (c : ℂ) (f : RapidDecayLattice d E) (n : Fin d → ℤ) :
    (c • f) n = c • f n := rfl

/-- `ℝ`-scalar multiplication on `RapidDecayLattice d E`. -/
instance instSMulReal : SMul ℝ (RapidDecayLattice d E) where
  smul r f := (r : ℂ) • f

@[simp] theorem smul_real_apply [Module ℝ E] [IsScalarTower ℝ ℂ E] (r : ℝ)
    (f : RapidDecayLattice d E) (n : Fin d → ℤ) : (r • f) n = r • f n := by
  change (r : ℂ) • f n = r • f n
  exact algebraMap_smul ℂ r (f n)

/-- `AddCommGroup` structure on `RapidDecayLattice d E`. -/
instance instAddCommGroup : AddCommGroup (RapidDecayLattice d E) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  add_comm _ _ := ext fun _ ↦ add_comm _ _

/-- `Module ℂ` structure on `RapidDecayLattice d E`. -/
instance instModuleComplex : Module ℂ (RapidDecayLattice d E) where
  one_smul _ := ext fun _ ↦ one_smul ℂ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul ℂ _

/-- `Module ℝ` structure on `RapidDecayLattice d E`. -/
instance instModuleReal : Module ℝ (RapidDecayLattice d E) where
  one_smul f := ext fun n ↦ by change (1 : ℂ) • f n = f n; exact one_smul ℂ _
  mul_smul r s f := ext fun n ↦ by
    change ((r * s : ℝ) : ℂ) • f n = (r : ℂ) • (s : ℂ) • f n
    rw [Complex.ofReal_mul, mul_smul]
  smul_zero r := ext fun _ ↦ by change (r : ℂ) • (0 : E) = 0; exact smul_zero _
  smul_add r f g := ext fun n ↦ by
    change (r : ℂ) • (f n + g n) = (r : ℂ) • f n + (r : ℂ) • g n; exact smul_add _ _ _
  add_smul r s f := ext fun n ↦ by
    change ((r + s : ℝ) : ℂ) • f n = (r : ℂ) • f n + (s : ℂ) • f n
    rw [Complex.ofReal_add, add_smul]
  zero_smul f := ext fun n ↦ by
    change ((0 : ℝ) : ℂ) • f n = 0; simp

/-- Scalar tower `ℝ → ℂ → RapidDecayLattice d E`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (RapidDecayLattice d E) where
  smul_assoc r c f := ext fun n ↦ by
    change ((r : ℂ) * c) • f n = (r : ℂ) • (c • f n)
    exact mul_smul _ _ _

end Algebraic

/-! ### Canonical seminorms, completeness, and Fréchet structure on `RapidDecayLattice d E` -/

/-- Index type for the canonical seminorm family on `RapidDecayLattice d E`. -/
abbrev SeminormIndex (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :=
  {q : Seminorm ℂ E // Continuous q} × ℕ

section Seminorms

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Weighted supremum `sSup { (1 + ‖n‖)^k * q (f n) | n : Fin d → ℤ }`. -/
noncomputable def seminormFun (q : Seminorm ℂ E) (k : ℕ) (f : RapidDecayLattice d E) : ℝ :=
  sSup (Set.range fun n : Fin d → ℤ ↦ (1 + ‖n‖) ^ k * q (f n))

theorem bddAbove_weighted (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ)
    (f : RapidDecayLattice d E) :
    BddAbove (Set.range fun n : Fin d → ℤ ↦ (1 + ‖n‖) ^ k * q (f n)) := by
  obtain ⟨C, hC⟩ := f.decay q hq k
  exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩

theorem seminormFun_nonneg (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ)
    (f : RapidDecayLattice d E) : 0 ≤ seminormFun q k f :=
  le_csSup_of_le (bddAbove_weighted q hq k f) ⟨0, rfl⟩ (by positivity)

theorem le_seminormFun (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ)
    (f : RapidDecayLattice d E) (n : Fin d → ℤ) :
    (1 + ‖n‖) ^ k * q (f n) ≤ seminormFun q k f :=
  le_csSup (bddAbove_weighted q hq k f) ⟨n, rfl⟩

theorem seminormFun_le_iff (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ)
    (f : RapidDecayLattice d E) {C : ℝ} :
    seminormFun q k f ≤ C ↔ ∀ n : Fin d → ℤ, (1 + ‖n‖) ^ k * q (f n) ≤ C := by
  refine ⟨fun h n ↦ (le_seminormFun q hq k f n).trans h, fun h ↦ ?_⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact h n)

/-- Canonical `ℂ`-seminorm `p_{q, k}(f) = sup_{n ∈ ℤᵈ} (1 + ‖n‖)^k * q (f n)`. -/
noncomputable def seminorm (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) :
    Seminorm ℂ (RapidDecayLattice d E) :=
  Seminorm.ofSMulLE (seminormFun q k)
    (le_antisymm ((seminormFun_le_iff q hq k 0).mpr fun _ ↦ by simp)
      (seminormFun_nonneg q hq k 0))
    (fun f g ↦ (seminormFun_le_iff q hq k (f + g)).mpr fun n ↦ by
      have hw : 0 ≤ (1 + ‖n‖) ^ k := by positivity
      calc (1 + ‖n‖) ^ k * q (f n + g n)
          ≤ (1 + ‖n‖) ^ k * (q (f n) + q (g n)) :=
            mul_le_mul_of_nonneg_left (map_add_le_add q _ _) hw
        _ = (1 + ‖n‖) ^ k * q (f n) + (1 + ‖n‖) ^ k * q (g n) := by ring
        _ ≤ seminormFun q k f + seminormFun q k g :=
            add_le_add (le_seminormFun q hq k f n) (le_seminormFun q hq k g n))
    (fun c f ↦ (seminormFun_le_iff q hq k (c • f)).mpr fun n ↦ by
      rw [smul_apply, map_smul_eq_mul, ← mul_assoc, mul_comm ((1 + ‖n‖) ^ k), mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_seminormFun q hq k f n) (norm_nonneg c))

@[simp] theorem seminorm_apply (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ)
    (f : RapidDecayLattice d E) : seminorm q hq k f = seminormFun q k f := rfl

theorem le_seminorm (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ)
    (f : RapidDecayLattice d E) (n : Fin d → ℤ) :
    (1 + ‖n‖) ^ k * q (f n) ≤ seminorm q hq k f :=
  le_seminormFun q hq k f n

theorem seminorm_le_iff (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ)
    (f : RapidDecayLattice d E) {C : ℝ} :
    seminorm q hq k f ≤ C ↔ ∀ n : Fin d → ℤ, (1 + ‖n‖) ^ k * q (f n) ≤ C :=
  seminormFun_le_iff q hq k f

theorem seminorm_eval_le (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ)
    (f : RapidDecayLattice d E) (n : Fin d → ℤ) : q (f n) ≤ seminorm q hq k f := by
  have h1 : (1 : ℝ) ≤ (1 + ‖n‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg n])
  calc q (f n) = 1 * q (f n) := (one_mul _).symm
    _ ≤ (1 + ‖n‖) ^ k * q (f n) := mul_le_mul_of_nonneg_right h1 (apply_nonneg q _)
    _ ≤ seminorm q hq k f := le_seminorm q hq k f n

end Seminorms

/-- Full canonical seminorm family on `RapidDecayLattice d E`. -/
noncomputable def seminormFamily (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] :
    SeminormFamily ℂ (RapidDecayLattice d E) (SeminormIndex E) :=
  fun i ↦ seminorm i.1.1 i.1.2 i.2

section SeminormsTopology

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

@[simp] theorem seminormFamily_apply (i : SeminormIndex E) :
    seminormFamily d E i = seminorm i.1.1 i.1.2 i.2 := rfl

/-- Canonical topological space structure on `RapidDecayLattice d E`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (RapidDecayLattice d E) :=
  (seminormFamily d E).moduleFilterBasis.topology

theorem withSeminorms : WithSeminorms (seminormFamily d E) := ⟨rfl⟩

noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (RapidDecayLattice d E) :=
  withSeminorms.isTopologicalAddGroup

/-- Canonical uniform space structure on `RapidDecayLattice d E`. -/
noncomputable instance instUniformSpace : UniformSpace (RapidDecayLattice d E) :=
  IsTopologicalAddGroup.rightUniformSpace (RapidDecayLattice d E)

instance instIsUniformAddGroup : IsUniformAddGroup (RapidDecayLattice d E) :=
  isUniformAddGroup_of_addCommGroup

instance instContinuousSMulComplex : ContinuousSMul ℂ (RapidDecayLattice d E) :=
  withSeminorms.continuousSMul

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (RapidDecayLattice d E) :=
  withSeminorms.toLocallyConvexSpace

instance instPolynormableSpace : PolynormableSpace ℂ (RapidDecayLattice d E) :=
  withSeminorms.toPolynormableSpace

instance instT2Space [PolynormableSpace ℂ E] [T2Space E] : T2Space (RapidDecayLattice d E) := by
  rw [t2Space_iff_disjoint_nhds]
  intro f g hne
  have hex : ∃ n, f n ≠ g n := by
    by_contra hall; push Not at hall; exact hne (ext hall)
  obtain ⟨n, hfn⟩ := hex
  have hE_ws := PolynormableSpace.withSeminorms ℂ E
  have hsep : ∃ (q : Seminorm ℂ E) (hq : Continuous q), 0 < q (f n - g n) := by
    by_contra hall
    push Not at hall
    have hsub0 : f n - g n = 0 := by
      have htend : Tendsto (fun _ : ℕ ↦ f n - g n) atTop (𝓝 (0 : E)) := by
        rw [hE_ws.tendsto_nhds _ _]
        rintro ⟨q, hq⟩ ε hε
        refine Eventually.of_forall fun _ ↦ ?_
        have hle : q (f n - g n) ≤ 0 := hall q hq
        simpa using hle.trans_lt hε
      exact tendsto_nhds_unique tendsto_const_nhds htend
    exact hfn (sub_eq_zero.mp hsub0)
  obtain ⟨q, hq, hq_pos⟩ := hsep
  let r : ℝ := q (f n - g n) / 2
  have hr : 0 < r := half_pos hq_pos
  let p : Seminorm ℂ (RapidDecayLattice d E) := seminorm q hq 0
  have hp_cont : Continuous p := withSeminorms.continuous_seminorm (⟨q, hq⟩, 0)
  refine Filter.disjoint_iff.mpr ⟨{h | p (h - f) < r}, ?_, {h | p (h - g) < r}, ?_, ?_⟩
  · exact (hp_cont.comp (continuous_sub_right f)).tendsto f
      (by simpa [sub_self] using Iio_mem_nhds hr)
  · exact (hp_cont.comp (continuous_sub_right g)).tendsto g
      (by simpa [sub_self] using Iio_mem_nhds hr)
  · rw [Set.disjoint_iff]
    rintro h ⟨hf_lt, hg_lt⟩
    change p (h - f) < r at hf_lt
    change p (h - g) < r at hg_lt
    have htri : q (f n - g n) ≤ p (f - g) := seminorm_eval_le q hq 0 (f - g) n
    have hfg : p (f - g) ≤ p (h - f) + p (h - g) := by
      have hrew : f - g = -(h - f) + (h - g) := by abel
      rw [hrew]; exact (map_add_le_add p _ _).trans (by rw [map_neg_eq_map])
    have : q (f n - g n) < 2 * r := by linarith
    dsimp only [r] at this
    linarith

theorem withSeminorms_of_withSeminorms {ι : Type*} {p : SeminormFamily ℂ E ι}
    (hp : WithSeminorms p) :
    WithSeminorms (fun j : ι × ℕ ↦
      seminorm (d := d) (p j.1) (hp.continuous_seminorm j.1) j.2) := by
  classical
  refine withSeminorms.congr ?_ ?_
  · rintro ⟨i, k⟩
    refine ⟨{(⟨p i, hp.continuous_seminorm i⟩, k)}, 1, ?_⟩
    simp [seminormFamily]
  · rintro ⟨⟨q, hq⟩, k⟩
    obtain ⟨s, C, _, hs⟩ := Seminorm.bound_of_continuous hp q hq
    refine ⟨s.image (fun i ↦ (i, k)), C, Seminorm.le_def.mpr fun f ↦ ?_⟩
    change seminormFun q k f ≤ _
    rw [seminormFun_le_iff q hq k f]
    intro n
    have hqn : q (f n) ≤ (C : ℝ) * (s.sup p) (f n) := hs (f n)
    have hw_pos : 0 < (1 + ‖n‖) ^ k := by positivity
    have hsup : (s.sup p) (f n) ≤
        (s.image (fun i ↦ (i, k))).sup
          (fun j : ι × ℕ ↦ seminorm (d := d) (p j.1) (hp.continuous_seminorm j.1) j.2) f /
          (1 + ‖n‖) ^ k := by
      refine Seminorm.finset_sup_apply_le (div_nonneg (apply_nonneg _ _) hw_pos.le) fun i₀ hi₀ ↦ ?_
      rw [le_div_iff₀ hw_pos, mul_comm]
      have hmem : (i₀, k) ∈ s.image (fun i ↦ (i, k)) :=
        Finset.mem_image_of_mem (fun i ↦ (i, k)) hi₀
      have hle_sup := Finset.le_sup
        (f := fun j : ι × ℕ ↦ seminorm (d := d) (p j.1) (hp.continuous_seminorm j.1) j.2) hmem
      exact (le_seminorm (p i₀) (hp.continuous_seminorm i₀) k f n).trans
        (Seminorm.le_def.mp hle_sup f)
    calc (1 + ‖n‖) ^ k * q (f n)
        ≤ (1 + ‖n‖) ^ k * ((C : ℝ) * (s.sup p) (f n)) :=
          mul_le_mul_of_nonneg_left hqn hw_pos.le
      _ ≤ (1 + ‖n‖) ^ k * ((C : ℝ) *
            ((s.image (fun i ↦ (i, k))).sup
              (fun j : ι × ℕ ↦ seminorm (d := d) (p j.1) (hp.continuous_seminorm j.1) j.2) f /
              (1 + ‖n‖) ^ k)) := by gcongr
      _ = (C : ℝ) * (s.image (fun i ↦ (i, k))).sup
            (fun j : ι × ℕ ↦ seminorm (d := d) (p j.1) (hp.continuous_seminorm j.1) j.2) f := by
          field_simp [hw_pos.ne']

end SeminormsTopology

section Completeness

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E]

/-- **Completeness of `RapidDecayLattice d E`**: if `E` is complete, Hausdorff, and polynormable
over `ℂ`, then `RapidDecayLattice d E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (RapidDecayLattice d E) := by
  have hE_ws := PolynormableSpace.withSeminorms ℂ E
  refine ⟨fun {l} hl ↦ ?_⟩
  have : l.NeBot := hl.1
  have hcauchy_pt : ∀ n : Fin d → ℤ, Cauchy (l.map fun f : RapidDecayLattice d E ↦ f n) := by
    intro n
    let ev : RapidDecayLattice d E →ₗ[ℂ] E :=
      { toFun := fun f ↦ f n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcont : Continuous ev :=
      WithSeminorms.continuous_of_isBounded withSeminorms hE_ws ev fun ⟨q, hq⟩ ↦ by
        refine ⟨{(⟨q, hq⟩, 0)}, 1, Seminorm.le_def.mpr fun f ↦ ?_⟩
        simpa [ev, seminormFamily] using seminorm_eval_le q hq 0 f n
    exact hl.map (uniformContinuous_of_continuousAt_zero ev.toAddMonoidHom hcont.continuousAt)
  choose g hg_lim using fun n ↦ CompleteSpace.complete (hcauchy_pt n)
  have hweighted_lim : ∀ (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) {ε : ℝ} (_ : 0 < ε),
      ∀ᶠ f in l, ∀ n : Fin d → ℤ, (1 + ‖n‖) ^ k * q (f n - g n) ≤ ε := by
    intro q hq k ε hε
    have hU : {p : RapidDecayLattice d E × RapidDecayLattice d E |
        seminorm q hq k (p.2 - p.1) < ε} ∈ uniformity (RapidDecayLattice d E) := by
      rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap]
      refine ⟨(seminorm q hq k).ball 0 ε, ?_, fun _ hp ↦ by
        rwa [Set.mem_preimage, Seminorm.mem_ball_zero] at hp⟩
      have hmem := (withSeminorms (d := d) (E := E)).hasBasis_zero_ball.mem_of_mem
        (i := ({(⟨q, hq⟩, k)}, ε)) hε
      simpa [seminormFamily, Finset.sup_singleton] using hmem
    obtain ⟨s, hs, hsub⟩ := (cauchy_iff.mp hl).2 _ hU
    filter_upwards [hs] with f hf n
    have htend : Tendsto (fun f' : RapidDecayLattice d E ↦ (1 + ‖n‖) ^ k * q (f n - f' n)) l
        (𝓝 ((1 + ‖n‖) ^ k * q (f n - g n))) :=
      tendsto_const_nhds.mul ((hq.tendsto _).comp (tendsto_const_nhds.sub (hg_lim n)))
    refine le_of_tendsto htend ?_
    filter_upwards [hs] with f' hf'
    exact (le_seminorm q hq k (f - f') n).trans (hsub (mk_mem_prod hf' hf)).le
  have hg_decay : ∀ (q : Seminorm ℂ E), Continuous q → ∀ k : ℕ,
      ∃ C : ℝ, ∀ n : Fin d → ℤ, (1 + ‖n‖) ^ k * q (g n) ≤ C := by
    intro q hq k
    obtain ⟨f₀, hf₀⟩ := (hweighted_lim q hq k one_pos).exists
    obtain ⟨C₀, hC₀⟩ := f₀.decay q hq k
    refine ⟨C₀ + 1, fun n ↦ ?_⟩
    have htri : q (g n) ≤ q (f₀ n) + q (f₀ n - g n) := by
      have hsub : g n = f₀ n - (f₀ n - g n) := by abel
      conv_lhs => rw [hsub]
      exact map_sub_le_add q _ _
    calc (1 + ‖n‖) ^ k * q (g n)
        ≤ (1 + ‖n‖) ^ k * (q (f₀ n) + q (f₀ n - g n)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (1 + ‖n‖) ^ k * q (f₀ n) + (1 + ‖n‖) ^ k * q (f₀ n - g n) := by ring
      _ ≤ C₀ + 1 := add_le_add (hC₀ n) (hf₀ n)
  let f_lim : RapidDecayLattice d E := ⟨g, hg_decay⟩
  refine ⟨f_lim, ?_⟩
  change Tendsto id l (𝓝 f_lim)
  rw [withSeminorms.tendsto_nhds _ _]
  rintro ⟨⟨q, hq⟩, k⟩ ε hε
  filter_upwards [hweighted_lim q hq k (half_pos hε)] with f hf
  exact lt_of_le_of_lt ((seminorm_le_iff q hq k (f - f_lim)).mpr hf) (half_lt_self hε)

/-- **Fréchet structure of `RapidDecayLattice d E`**: if `E` is a Fréchet space over `ℂ`, then
`RapidDecayLattice d E` is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace [hE : IsFrechetSpace ℂ E] :
    IsFrechetSpace ℂ (RapidDecayLattice d E) := by
  have : CompleteSpace E := hE.completeSpace
  obtain ⟨p, _, hp_ws⟩ := hE.exists_monotone_nat
  exact IsFrechetSpace.of_withSeminorms (withSeminorms_of_withSeminorms (d := d) hp_ws)

end Completeness

end RapidDecayLattice

end RapidDecayLatticeSpace

end LocallyConvex
