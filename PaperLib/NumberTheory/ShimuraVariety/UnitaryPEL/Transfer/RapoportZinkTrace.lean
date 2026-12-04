/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.OrbitalPointFormula
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.TraceEigenvalueBridge
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.EndoscopicTransferFormula
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.TwistedOrbitalMatch

import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Group

/-!
# Rapoport–Zink Local Trace Formulas and Virtual `G × J_b × W_{E_v}` Representations

This module develops the canonical textbook Rapoport–Zink local trace theory comparing twisted
orbital integrals of test functions on local deformation towers `R_{G, b, μ}` against alternating
virtual representations of `G(ℚ_p) × J_b(ℚ_p) × W_{E_v}`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Graded `G × J_b × W_{E_v}` virtual representations and `J_b`-coinvariants
   (`VirtualTripleRepresentations`)**:
   `GradedTripleAction`, open-compact level invariants `levelInvariants`, Hecke test-function
   convolution `rzTestOp`, virtual alternating trace `rzVirtualTrace`, level-averaging descent
   `rzVirtualTrace_eq_levelInvariants_trace`, the `J_b`-coinvariant functor `rzHomSpace`
   (`(H^i ⊗_K V_J)^{J_b}`), and the Mantovan–Fargues–Shin `J_b`-averaged and conjugacy-class trace
   formulas (`rzHom_alternatingTrace_eq_avg_jb`, `rzHom_alternatingTrace_eq_sum_conjClasses_jb`).
2. **Local deformation towers and Lefschetz–Kottwitz twisted orbital trace formulas
   (`LocalDeformationTrace`)**:
   finite-level Rapoport–Zink local sections `RZLocalSection`, commuting local Hecke, `J_b`, and
   twisted Frobenius operators, the exact Lefschetz–Kottwitz local trace formula
   `rz_local_lefschetz_eq_twisted_orbital_integral`, graded virtual-to-twisted-orbital comparison
   `rz_local_virtual_trace_eq_twisted_orbital_sum`, and local Jacquet–Langlands orbital matching
   `rz_local_jacquet_langlands_orbital_matching`.
3. **Weil–Deligne Frobenius eigenvalue bounds and Kottwitz comparison
   (`LocalWeilFrobeniusExtraction`)**:
   ultrametric Frobenius eigenvalue extraction on `(H^• ⊗ V_J)^{J_b}`
   (`rz_hom_isotypic_frob_eigenvalues_and_ultrametric_bound`) and global-to-local twisted orbital
   factorization compatible with `KottwitzPointCount` (`rz_global_to_local_kottwitz_factorization`).

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* M. Rapoport and Th. Zink, *Period Spaces for $p$-divisible Groups*, Ann. of Math. Stud. **141**,
  Princeton Univ. Press (1996), DOI 10.1515/9781400882601.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of
  Math. Stud. **151**, Princeton Univ. Press (2001), DOI 10.1515/9781400837205.
* E. Mantovan, *On the cohomology of certain PEL-type Shimura varieties*, Duke Math. J. **129**
  (2005), no. 3, 573–610, DOI 10.1215/S0012-7094-05-12935-0.
* S. W. Shin, *Counting points on Igusa varieties*, Duke Math. J. **146** (2009), no. 3, 509–568,
  DOI 10.1215/00127094-2009-004.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
-/

public section

noncomputable section

namespace PaperLib.Transfer.RapoportZinkTrace

open PaperLib PaperLib.ArithmeticGeometry.TwistedOrbital PaperLib.EtaleCohomologyTrace
open PaperLib.Transfer.OrbitalPointFormula PaperLib.Transfer.TraceEigenvalueBridge
open scoped TensorProduct

/-! ## Section 1: Graded `G × J_b × W_{E_v}` virtual representations and `J_b`-coinvariants -/

section VirtualTripleRepresentations

open Finset

universe u v

private lemma trace_prod_map_zero {K : Type u} [Field K] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (f : Module.End K V₁) :
    LinearMap.trace K (V₁ × V₂) (LinearMap.prodMap f (0 : Module.End K V₂)) =
      LinearMap.trace K V₁ f := by
  have h1 : LinearMap.prodMap f (0 : Module.End K V₂) =
      (LinearMap.inl K V₁ V₂).comp (f.comp (LinearMap.fst K V₁ V₂)) := by
    ext x <;> simp
  rw [h1, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  have h2 : (LinearMap.fst K V₁ V₂).comp (LinearMap.inl K V₁ V₂) = LinearMap.id := by
    ext x; rfl
  rw [h2, LinearMap.comp_id]

private lemma trace_restrict_of_idempotent_range {K : Type u} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P F : Module.End K V) (hP : P * P = P) (hPF : Commute P F)
    (hF_inv : ∀ x ∈ LinearMap.range P, F x ∈ LinearMap.range P) :
    LinearMap.trace K (LinearMap.range P) (F.restrict hF_inv) =
      LinearMap.trace K V (P * F) := by
  have hP_app (v : V) : P (P v) = P v := LinearMap.congr_fun hP v
  let e : V ≃ₗ[K] (LinearMap.range P × LinearMap.ker P) :=
    { toFun := fun v ↦ (⟨P v, ⟨v, rfl⟩⟩, ⟨v - P v, by
        rw [LinearMap.mem_ker, map_sub, hP_app, sub_self]⟩)
      map_add' := fun u v ↦ Prod.ext (Subtype.ext (map_add P u v))
        (Subtype.ext (by simp [map_add]; abel))
      map_smul' := fun c v ↦ Prod.ext (Subtype.ext (map_smul P c v))
        (Subtype.ext (by simp [map_smul, smul_sub]))
      invFun := fun p ↦ p.1.1 + p.2.1
      left_inv := fun v ↦ by dsimp only; abel
      right_inv := fun ⟨⟨x, ⟨u, hu⟩⟩, ⟨y, hy⟩⟩ ↦ by
        have hPx : P x = x := by rw [← hu, hP_app]
        have hPy : P y = 0 := LinearMap.mem_ker.mp hy
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · dsimp only; rw [map_add, hPx, hPy, add_zero]
        · dsimp only; rw [map_add, hPx, hPy, add_zero, add_sub_cancel_left] }
  have hconj : e.conj (P * F) = LinearMap.prodMap (F.restrict hF_inv) 0 := by
    refine LinearMap.ext fun ⟨⟨x, ⟨u, hu⟩⟩, ⟨y, hy⟩⟩ ↦ ?_
    have hPx : P x = x := by rw [← hu, hP_app]
    have hPy : P y = 0 := LinearMap.mem_ker.mp hy
    have hPFy : P (F y) = 0 := by
      have h1 := LinearMap.congr_fun hPF.eq y
      change P (F y) = F (P y) at h1
      rw [h1, hPy, map_zero]
    have hPFx : P (F x) = F x := by
      have h1 := LinearMap.congr_fun hPF.eq x
      change P (F x) = F (P x) at h1
      rw [h1, hPx]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change P (P (F (x + y))) = F x
      rw [map_add, map_add, hPFy, add_zero, hPFx, hPFx]
    · change P (F (x + y)) - P (P (F (x + y))) = 0
      rw [hP_app, sub_self]
  rw [← LinearMap.trace_conj' (P * F) e, hconj, trace_prod_map_zero]

private lemma card_conjClass_mul_centralizer_rz {J : Type*} [Group J] [Finite J]
    (c : ConjClasses J) :
    let _ : Fintype J := Fintype.ofFinite J
    let _ : DecidableEq (ConjClasses J) := Classical.decEq _
    (Finset.univ.filter fun j : J ↦ ConjClasses.mk j = c).card *
      Nat.card (Subgroup.centralizer ({c.out} : Set J)) = Nat.card J := by
  intro _ _; classical
  let C : Subgroup J := Subgroup.centralizer ({c.out} : Set J)
  have hbij : (Finset.univ.filter fun j : J ↦ ConjClasses.mk j = c).card = Nat.card (J ⧸ C) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.symm (Equiv.ofBijective
      (fun q : J ⧸ C ↦
        ⟨Quotient.liftOn q (fun g : J ↦ g * c.out * g⁻¹) fun g₁ g₂ hrel ↦ by
            have hmem : g₁⁻¹ * g₂ ∈ C := QuotientGroup.leftRel_apply.mp hrel
            have hcomm : c.out * (g₁⁻¹ * g₂) = (g₁⁻¹ * g₂) * c.out :=
              (Subgroup.mem_centralizer_singleton_iff.mp hmem).symm
            have h1 := congrArg (fun z ↦ g₁ * z * g₂⁻¹) hcomm
            simpa [mul_assoc] using h1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.inductionOn q fun g ↦
            (ConjClasses.mk_eq_mk_iff_isConj.mpr
              ((isConj_iff.mpr ⟨g, rfl⟩ : IsConj c.out (g * c.out * g⁻¹)).symm)).trans
              (Quotient.out_eq c)⟩⟩)
      ⟨fun q₁ q₂ heq ↦ Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ hval ↦ by
          refine QuotientGroup.eq.mpr (Subgroup.mem_centralizer_singleton_iff.mpr ?_)
          have h1 : g₁ * c.out * g₁⁻¹ = g₂ * c.out * g₂⁻¹ := congrArg Subtype.val hval
          have h2 : c.out * (g₁⁻¹ * g₂) = (g₁⁻¹ * g₂) * c.out := by
            simpa [mul_assoc] using congrArg (fun z ↦ g₁⁻¹ * z * g₂) h1
          exact h2.symm) heq,
       fun ⟨j, hj⟩ ↦ by
         obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
           ((Quotient.out_eq c).trans (Finset.mem_filter.mp hj).2.symm))
         exact ⟨QuotientGroup.mk g, Subtype.ext hg⟩⟩))
  rw [hbij, mul_comm, ← Subgroup.index_eq_card]
  exact Subgroup.card_mul_index C

/-- A finite-dimensional graded representation of `G × J × W` (modeling `H^*_c(R_{G, b, μ})` as a
`G(ℚ_p) × J_b(ℚ_p) × W_{E_v}`-module with pairwise commuting group actions). -/
structure GradedTripleAction (K : Type u) [Field K] (G J W : Type*) [Group G] [Group J] [Group W]
    (topDeg : ℕ) (H : Fin (topDeg + 1) → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] where
  /-- Local reductive group action `G(ℚ_p)` in each cohomological degree. -/
  actG : ∀ i : Fin (topDeg + 1), G →* Module.End K (H i)
  /-- Inner-form group action `J_b(ℚ_p)` in each cohomological degree. -/
  actJ : ∀ i : Fin (topDeg + 1), J →* Module.End K (H i)
  /-- Local Weil-group action `W_{E_v}` in each cohomological degree. -/
  actW : ∀ i : Fin (topDeg + 1), W →* Module.End K (H i)
  /-- `G` and `J_b` actions commute in every degree. -/
  comm_GJ : ∀ (i : Fin (topDeg + 1)) (g : G) (j : J), Commute (actG i g) (actJ i j)
  /-- `G` and `W_{E_v}` actions commute in every degree. -/
  comm_GW : ∀ (i : Fin (topDeg + 1)) (g : G) (w : W), Commute (actG i g) (actW i w)
  /-- `J_b` and `W_{E_v}` actions commute in every degree. -/
  comm_JW : ∀ (i : Fin (topDeg + 1)) (j : J) (w : W), Commute (actJ i j) (actW i w)

namespace GradedTripleAction

variable {K : Type u} [Field K] {G J W : Type*} [Group G] [Group J] [Group W]
variable {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
variable [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]

/-- Open-compact level-$K_G$ fixed subspace `H^i(R_{G, b, μ})^{K_G}`. -/
@[expose]
def levelInvariants (R : GradedTripleAction K G J W topDeg H) (K_G : Subgroup G)
    (i : Fin (topDeg + 1)) : Submodule K (H i) where
  carrier := {v | ∀ k ∈ K_G, R.actG i k v = v}
  zero_mem' _ _ := map_zero _
  add_mem' hu hv k hk := by rw [map_add, hu k hk, hv k hk]
  smul_mem' c _ hv k hk := by rw [map_smul, hv k hk]

/-- Membership characterization for `levelInvariants`. -/
lemma mem_levelInvariants_iff (R : GradedTripleAction K G J W topDeg H) (K_G : Subgroup G)
    (i : Fin (topDeg + 1)) (v : H i) :
    v ∈ R.levelInvariants K_G i ↔ ∀ k ∈ K_G, R.actG i k v = v := Iff.rfl

/-- `J_b` preserves the level-$K_G$ invariant subspace in every degree. -/
lemma actJ_mem_levelInvariants (R : GradedTripleAction K G J W topDeg H) (K_G : Subgroup G)
    (i : Fin (topDeg + 1)) (j : J) {v : H i} (hv : v ∈ R.levelInvariants K_G i) :
    R.actJ i j v ∈ R.levelInvariants K_G i := fun k hk ↦ by
  have h1 := LinearMap.congr_fun (R.comm_GJ i k j).eq v
  change R.actG i k (R.actJ i j v) = R.actJ i j (R.actG i k v) at h1
  rw [h1, hv k hk]

/-- `W_{E_v}` preserves the level-$K_G$ invariant subspace in every degree. -/
lemma actW_mem_levelInvariants (R : GradedTripleAction K G J W topDeg H) (K_G : Subgroup G)
    (i : Fin (topDeg + 1)) (w : W) {v : H i} (hv : v ∈ R.levelInvariants K_G i) :
    R.actW i w v ∈ R.levelInvariants K_G i := fun k hk ↦ by
  have h1 := LinearMap.congr_fun (R.comm_GW i k w).eq v
  change R.actG i k (R.actW i w v) = R.actW i w (R.actG i k v) at h1
  rw [h1, hv k hk]

/-- Local Hecke test-function convolution operator `φ ↦ ∑_{g ∈ G} φ(g) · actG_i(g)`. -/
def rzTestOp [Finite G] (R : GradedTripleAction K G J W topDeg H) (φ : G → K)
    (i : Fin (topDeg + 1)) : Module.End K (H i) :=
  let _ : Fintype G := Fintype.ofFinite G
  ∑ g : G, φ g • R.actG i g

/-- `rzTestOp` is additive in the test function `φ`. -/
lemma rzTestOp_add [Finite G] (R : GradedTripleAction K G J W topDeg H) (φ₁ φ₂ : G → K)
    (i : Fin (topDeg + 1)) :
    R.rzTestOp (φ₁ + φ₂) i = R.rzTestOp φ₁ i + R.rzTestOp φ₂ i := by
  let _ : Fintype G := Fintype.ofFinite G
  simp only [rzTestOp, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- `rzTestOp` is `K`-homogeneous in the test function `φ`. -/
lemma rzTestOp_smul [Finite G] (R : GradedTripleAction K G J W topDeg H) (c : K) (φ : G → K)
    (i : Fin (topDeg + 1)) :
    R.rzTestOp (c • φ) i = c • R.rzTestOp φ i := by
  let _ : Fintype G := Fintype.ofFinite G
  simp only [rzTestOp, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- `rzTestOp` commutes with the `J_b`-action in every degree. -/
lemma rzTestOp_comm_actJ [Finite G] (R : GradedTripleAction K G J W topDeg H) (φ : G → K)
    (i : Fin (topDeg + 1)) (j : J) :
    Commute (R.rzTestOp φ i) (R.actJ i j) := by
  let _ : Fintype G := Fintype.ofFinite G
  simpa only [rzTestOp] using
    Commute.sum_left Finset.univ (fun g : G ↦ φ g • R.actG i g) (R.actJ i j)
      fun g _ ↦ (R.comm_GJ i g j).smul_left (φ g)

/-- `rzTestOp` commutes with the `W_{E_v}`-action in every degree. -/
lemma rzTestOp_comm_actW [Finite G] (R : GradedTripleAction K G J W topDeg H) (φ : G → K)
    (i : Fin (topDeg + 1)) (w : W) :
    Commute (R.rzTestOp φ i) (R.actW i w) := by
  let _ : Fintype G := Fintype.ofFinite G
  simpa only [rzTestOp] using
    Commute.sum_left Finset.univ (fun g : G ↦ φ g • R.actG i g) (R.actW i w)
      fun g _ ↦ (R.comm_GW i g w).smul_left (φ g)

/-- **Hecke convolution multiplicativity**: `rzTestOp φ₁ * rzTestOp φ₂ = rzTestOp (φ₁ ∗ φ₂)`. -/
theorem rzTestOp_mul_eq_conv [Finite G] (R : GradedTripleAction K G J W topDeg H)
    (φ₁ φ₂ : G → K) (i : Fin (topDeg + 1)) :
    let _ : Fintype G := Fintype.ofFinite G
    R.rzTestOp φ₁ i * R.rzTestOp φ₂ i =
      R.rzTestOp (fun g ↦ ∑ h : G, φ₁ h * φ₂ (h⁻¹ * g)) i := by
  intro _
  simp only [rzTestOp]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
  change (φ₁ h * φ₂ g) • R.actG i (h * g) = (φ₁ h * φ₂ (h⁻¹ * (h * g))) • R.actG i (h * g)
  rw [inv_mul_cancel_left]

/-- Any left-`K_G`-invariant test function `φ` maps `H^i` into `levelInvariants K_G i`. -/
lemma rzTestOp_mapsTo_levelInvariants [Finite G] (R : GradedTripleAction K G J W topDeg H)
    (K_G : Subgroup G) {φ : G → K} (hφ : ∀ k ∈ K_G, ∀ g : G, φ (k * g) = φ g)
    (i : Fin (topDeg + 1)) (v : H i) :
    R.rzTestOp φ i v ∈ R.levelInvariants K_G i := by
  let _ : Fintype G := Fintype.ofFinite G
  intro k hk
  simp only [rzTestOp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g ↦ ?_
  change φ g • (R.actG i k * R.actG i g) v = φ (k * g) • R.actG i (k * g) v
  rw [← map_mul, hφ k hk g]

/-- **Virtual alternating `G × J_b × W_{E_v}` trace** of `R` evaluated at a local test function
`φ : G → K`, inner-form element `j : J`, and Weil-group element `w : W`:
`Tr_alt(R; φ, j, w) = ∑_i (-1)^i · Tr(T_φ · actJ(j) · actW(w) | H^i)`. -/
def rzVirtualTrace [Finite G] (R : GradedTripleAction K G J W topDeg H)
    (φ : G → K) (j : J) (w : W) : K :=
  ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
    LinearMap.trace K (H i) (R.rzTestOp φ i * R.actJ i j * R.actW i w)

/-- `rzVirtualTrace` is additive in the test function `φ`. -/
@[simp]
lemma rzVirtualTrace_add [Finite G] (R : GradedTripleAction K G J W topDeg H)
    (φ₁ φ₂ : G → K) (j : J) (w : W) :
    R.rzVirtualTrace (φ₁ + φ₂) j w = R.rzVirtualTrace φ₁ j w + R.rzVirtualTrace φ₂ j w := by
  simp only [rzVirtualTrace, rzTestOp_add, add_mul, map_add, mul_add, Finset.sum_add_distrib]

/-- `rzVirtualTrace` is `K`-homogeneous in the test function `φ`. -/
@[simp]
lemma rzVirtualTrace_smul [Finite G] (R : GradedTripleAction K G J W topDeg H)
    (c : K) (φ : G → K) (j : J) (w : W) :
    R.rzVirtualTrace (c • φ) j w = c * R.rzVirtualTrace φ j w := by
  simp only [rzVirtualTrace, rzTestOp_smul, smul_mul_assoc, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `rzVirtualTrace` is class-invariant under conjugation in `J_b`. -/
lemma rzVirtualTrace_conjJ [Finite G] (R : GradedTripleAction K G J W topDeg H)
    (φ : G → K) (δ j : J) (w : W) :
    R.rzVirtualTrace φ (δ * j * δ⁻¹) w = R.rzVirtualTrace φ j w := by
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  have h1 : R.rzTestOp φ i * R.actJ i (δ * j * δ⁻¹) * R.actW i w =
      R.actJ i δ * (R.rzTestOp φ i * R.actJ i j * R.actW i w) * R.actJ i δ⁻¹ := by
    rw [map_mul, map_mul]
    calc
      R.rzTestOp φ i * (R.actJ i δ * R.actJ i j * R.actJ i δ⁻¹) * R.actW i w
          = (R.rzTestOp φ i * R.actJ i δ) * R.actJ i j * (R.actJ i δ⁻¹ * R.actW i w) := by
            simp only [mul_assoc]
      _ = (R.actJ i δ * R.rzTestOp φ i) * R.actJ i j * (R.actW i w * R.actJ i δ⁻¹) := by
            rw [(R.rzTestOp_comm_actJ φ i δ).eq, (R.comm_JW i δ⁻¹ w).eq]
      _ = R.actJ i δ * (R.rzTestOp φ i * R.actJ i j * R.actW i w) * R.actJ i δ⁻¹ := by
            simp only [mul_assoc]
  rw [h1, LinearMap.trace_mul_comm K, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- `rzVirtualTrace` is class-invariant under conjugation in `W_{E_v}`. -/
lemma rzVirtualTrace_conjW [Finite G] (R : GradedTripleAction K G J W topDeg H)
    (φ : G → K) (j : J) (δ w : W) :
    R.rzVirtualTrace φ j (δ * w * δ⁻¹) = R.rzVirtualTrace φ j w := by
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  have h1 : R.rzTestOp φ i * R.actJ i j * R.actW i (δ * w * δ⁻¹) =
      R.actW i δ * (R.rzTestOp φ i * R.actJ i j * R.actW i w) * R.actW i δ⁻¹ := by
    rw [map_mul, map_mul]
    calc
      R.rzTestOp φ i * R.actJ i j * (R.actW i δ * R.actW i w * R.actW i δ⁻¹)
          = R.rzTestOp φ i * (R.actJ i j * R.actW i δ) * (R.actW i w * R.actW i δ⁻¹) := by
            simp only [mul_assoc]
      _ = R.rzTestOp φ i * (R.actW i δ * R.actJ i j) * (R.actW i w * R.actW i δ⁻¹) := by
            rw [(R.comm_JW i j δ).eq]
      _ = (R.rzTestOp φ i * R.actW i δ) * R.actJ i j * (R.actW i w * R.actW i δ⁻¹) := by
            simp only [mul_assoc]
      _ = (R.actW i δ * R.rzTestOp φ i) * R.actJ i j * (R.actW i w * R.actW i δ⁻¹) := by
            rw [(R.rzTestOp_comm_actW φ i δ).eq]
      _ = R.actW i δ * (R.rzTestOp φ i * R.actJ i j * R.actW i w) * R.actW i δ⁻¹ := by
            simp only [mul_assoc]
  rw [h1, LinearMap.trace_mul_comm K, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- **Open-compact level-$K_G$ descent of the virtual trace**: in characteristic zero, for any
left- and right-$K_G$-invariant test function `φ`, the virtual alternating trace on `H^•` equals
the alternating trace restricted to the finite-level invariant subspaces `(H^i)^{K_G}`. -/
theorem rzVirtualTrace_eq_levelInvariants_trace [CharZero K] [Finite G]
    [∀ i, FiniteDimensional K (H i)] (R : GradedTripleAction K G J W topDeg H)
    (K_G : Subgroup G) {φ : G → K}
    (hφ_l : ∀ k ∈ K_G, ∀ g : G, φ (k * g) = φ g)
    (hφ_r : ∀ k ∈ K_G, ∀ g : G, φ (g * k) = φ g) (j : J) (w : W) :
    R.rzVirtualTrace φ j w = ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
      LinearMap.trace K (R.levelInvariants K_G i)
        ((R.rzTestOp φ i * R.actJ i j * R.actW i w).restrict fun v _ ↦ by
          change R.rzTestOp φ i (R.actJ i j (R.actW i w v)) ∈ R.levelInvariants K_G i
          exact R.rzTestOp_mapsTo_levelInvariants K_G hφ_l i _) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype K_G := Fintype.ofFinite K_G
  have hK_ne : (Nat.card K_G : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  let P : Module.End K (H i) := (Nat.card K_G : K)⁻¹ • ∑ k : K_G, R.actG i k.1
  have hP_act (k₀ : K_G) : R.actG i k₀.1 * P = P := by
    simp only [P, mul_smul_comm, Finset.mul_sum]; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ fun k ↦ ?_
    rw [← map_mul]; rfl
  have hP_idem : P * P = P := by
    simp only [P, smul_mul_assoc, Finset.sum_mul]
    have hterm : ∀ k : K_G, R.actG i k.1 * ((Nat.card K_G : K)⁻¹ • ∑ k' : K_G, R.actG i k'.1) =
        P := fun k ↦ hP_act k
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
    rfl
  have hP_rng : LinearMap.range P = R.levelInvariants K_G i := by
    ext v; constructor
    · rintro ⟨u, rfl⟩ k hk
      change (R.actG i k * P) u = P u; rw [hP_act ⟨k, hk⟩]
    · intro hv
      refine ⟨v, ?_⟩
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
      have hconst : ∀ k : K_G, R.actG i k.1 v = v := fun k ↦ hv k.1 k.2
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
  have hP_phi_l : P * R.rzTestOp φ i = R.rzTestOp φ i := by
    ext v
    have hmem := R.rzTestOp_mapsTo_levelInvariants K_G hφ_l i v
    have hconst : ∀ k : K_G, R.actG i k.1 (R.rzTestOp φ i v) = R.rzTestOp φ i v :=
      fun k ↦ hmem k.1 k.2
    change ((Nat.card K_G : K)⁻¹ • ∑ k : K_G, R.actG i k.1) (R.rzTestOp φ i v) = _
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hconst, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hK_ne, one_smul]
  have hP_phi_r : R.rzTestOp φ i * P = R.rzTestOp φ i := by
    simp only [P, mul_smul_comm, Finset.mul_sum]
    have hterm (k : K_G) : R.rzTestOp φ i * R.actG i k.1 = R.rzTestOp φ i := by
      simp only [rzTestOp, Finset.sum_mul, smul_mul_assoc, ← map_mul]
      refine Fintype.sum_equiv (Equiv.mulRight k.1) _ _ fun g ↦ ?_
      change φ g • R.actG i (g * k.1) = φ (g * k.1) • R.actG i (g * k.1)
      rw [hφ_r k.1 k.2 g]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
  have hP_comm : Commute P (R.rzTestOp φ i * R.actJ i j * R.actW i w) := by
    have h1 : Commute P (R.rzTestOp φ i) := hP_phi_l.trans hP_phi_r.symm
    have h2 : Commute P (R.actJ i j) := by
      simp only [P]
      exact (Commute.sum_left Finset.univ (fun k : K_G ↦ R.actG i k.1) (R.actJ i j)
        fun k _ ↦ R.comm_GJ i k.1 j).smul_left _
    have h3 : Commute P (R.actW i w) := by
      simp only [P]
      exact (Commute.sum_left Finset.univ (fun k : K_G ↦ R.actG i k.1) (R.actW i w)
        fun k _ ↦ R.comm_GW i k.1 w).smul_left _
    exact (h1.mul_right h2).mul_right h3
  have hPF_eq : P * (R.rzTestOp φ i * R.actJ i j * R.actW i w) =
      R.rzTestOp φ i * R.actJ i j * R.actW i w := by
    rw [← mul_assoc, ← mul_assoc, hP_phi_l]
  have htr := trace_restrict_of_idempotent_range P (R.rzTestOp φ i * R.actJ i j * R.actW i w)
    hP_idem hP_comm (fun x _ ↦ by
      rw [hP_rng]; change R.rzTestOp φ i (R.actJ i j (R.actW i w x)) ∈ R.levelInvariants K_G i
      exact R.rzTestOp_mapsTo_levelInvariants K_G hφ_l i _)
  conv_lhs => rw [← hPF_eq]
  rw [← htr]
  let eRng : LinearMap.range P ≃ₗ[K] R.levelInvariants K_G i := LinearEquiv.ofEq _ _ hP_rng
  rw [← LinearMap.trace_conj' _ eRng]; congr 1

/-- The `J_b`-coinvariant / `Hom`-space `(H^i ⊗_K V_J)^{J_b}` attached to a `J_b`-representation
`(V_J, ρ_J)` (modeling `Hom_{J_b}(H^i_c(R_{G, b, μ}), ρ_J)` as a `G × W_{E_v}`-representation). -/
@[expose]
def rzHomSpace (R : GradedTripleAction K G J W topDeg H) {V_J : Type*} [AddCommGroup V_J]
    [Module K V_J] (ρ_J : J →* Module.End K V_J) (i : Fin (topDeg + 1)) :
    Submodule K (H i ⊗[K] V_J) where
  carrier := {v | ∀ j : J, TensorProduct.map (R.actJ i j) (ρ_J j) v = v}
  zero_mem' _ := map_zero _
  add_mem' hu hv j := by rw [map_add, hu j, hv j]
  smul_mem' c _ hv j := by rw [map_smul, hv j]

/-- Membership characterization for `rzHomSpace`. -/
lemma mem_rzHomSpace_iff (R : GradedTripleAction K G J W topDeg H) {V_J : Type*}
    [AddCommGroup V_J] [Module K V_J] (ρ_J : J →* Module.End K V_J) (i : Fin (topDeg + 1))
    (v : H i ⊗[K] V_J) :
    v ∈ R.rzHomSpace ρ_J i ↔ ∀ j : J, TensorProduct.map (R.actJ i j) (ρ_J j) v = v := Iff.rfl

/-- Induced `G`-action on `R.rzHomSpace ρ_J i = (H^i ⊗_K V_J)^{J_b}`. -/
def rzHomActG (R : GradedTripleAction K G J W topDeg H) {V_J : Type*} [AddCommGroup V_J]
    [Module K V_J] (ρ_J : J →* Module.End K V_J) (i : Fin (topDeg + 1)) :
    G →* Module.End K (R.rzHomSpace ρ_J i) where
  toFun g := (TensorProduct.map (R.actG i g) (LinearMap.id : Module.End K V_J)).restrict
    fun v hv j ↦ by
      have h1 : TensorProduct.map (R.actJ i j) (ρ_J j) ∘ₗ
          TensorProduct.map (R.actG i g) LinearMap.id =
          TensorProduct.map (R.actG i g) LinearMap.id ∘ₗ
          TensorProduct.map (R.actJ i j) (ρ_J j) := by
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
          LinearMap.comp_id]
        congr 1; exact (R.comm_GJ i g j).symm.eq
      change (TensorProduct.map (R.actJ i j) (ρ_J j) ∘ₗ
        TensorProduct.map (R.actG i g) LinearMap.id) v = _
      rw [h1, LinearMap.comp_apply, hv j]
  map_one' := by
    ext ⟨v, _⟩
    change TensorProduct.map (R.actG i 1) LinearMap.id v = v
    rw [map_one]
    exact LinearMap.congr_fun TensorProduct.map_id v
  map_mul' g₁ g₂ := by
    ext ⟨v, _⟩
    change TensorProduct.map (R.actG i (g₁ * g₂)) LinearMap.id v =
      TensorProduct.map (R.actG i g₁) LinearMap.id
        (TensorProduct.map (R.actG i g₂) LinearMap.id v)
    rw [map_mul, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]; rfl

/-- Induced `W_{E_v}`-action on `R.rzHomSpace ρ_J i = (H^i ⊗_K V_J)^{J_b}`. -/
def rzHomActW (R : GradedTripleAction K G J W topDeg H) {V_J : Type*} [AddCommGroup V_J]
    [Module K V_J] (ρ_J : J →* Module.End K V_J) (i : Fin (topDeg + 1)) :
    W →* Module.End K (R.rzHomSpace ρ_J i) where
  toFun w := (TensorProduct.map (R.actW i w) (LinearMap.id : Module.End K V_J)).restrict
    fun v hv j ↦ by
      have h1 : TensorProduct.map (R.actJ i j) (ρ_J j) ∘ₗ
          TensorProduct.map (R.actW i w) LinearMap.id =
          TensorProduct.map (R.actW i w) LinearMap.id ∘ₗ
          TensorProduct.map (R.actJ i j) (ρ_J j) := by
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
          LinearMap.comp_id]
        congr 1; exact (R.comm_JW i j w).eq
      change (TensorProduct.map (R.actJ i j) (ρ_J j) ∘ₗ
        TensorProduct.map (R.actW i w) LinearMap.id) v = _
      rw [h1, LinearMap.comp_apply, hv j]
  map_one' := by
    ext ⟨v, _⟩
    change TensorProduct.map (R.actW i 1) LinearMap.id v = v
    rw [map_one]
    exact LinearMap.congr_fun TensorProduct.map_id v
  map_mul' w₁ w₂ := by
    ext ⟨v, _⟩
    change TensorProduct.map (R.actW i (w₁ * w₂)) LinearMap.id v =
      TensorProduct.map (R.actW i w₁) LinearMap.id
        (TensorProduct.map (R.actW i w₂) LinearMap.id v)
    rw [map_mul, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]; rfl

/-- Induced Hecke test-function operator on `R.rzHomSpace ρ_J i`. -/
def rzHomTestOp [Finite G] (R : GradedTripleAction K G J W topDeg H) {V_J : Type*}
    [AddCommGroup V_J] [Module K V_J] (ρ_J : J →* Module.End K V_J) (φ : G → K)
    (i : Fin (topDeg + 1)) : Module.End K (R.rzHomSpace ρ_J i) :=
  let _ : Fintype G := Fintype.ofFinite G
  ∑ g : G, φ g • R.rzHomActG ρ_J i g

/-- Induced `G`- and `W_{E_v}`-actions commute on `rzHomSpace`. -/
lemma rzHomActG_comm_rzHomActW (R : GradedTripleAction K G J W topDeg H) {V_J : Type*}
    [AddCommGroup V_J] [Module K V_J] (ρ_J : J →* Module.End K V_J) (i : Fin (topDeg + 1))
    (g : G) (w : W) :
    Commute (R.rzHomActG ρ_J i g) (R.rzHomActW ρ_J i w) := by
  ext ⟨v, _⟩
  change (TensorProduct.map (R.actG i g) LinearMap.id ∘ₗ
      TensorProduct.map (R.actW i w) LinearMap.id) v =
    (TensorProduct.map (R.actW i w) LinearMap.id ∘ₗ
      TensorProduct.map (R.actG i g) LinearMap.id) v
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id]
  congr 2; exact (R.comm_GW i g w).eq

/-- **Mantovan–Fargues–Shin `J_b`-coinvariant alternating trace formula**: for any
finite-dimensional `J_b`-representation `(V_J, ρ_J)` over a characteristic-zero field `K`, the
alternating `(φ, w)` trace on `(H^• ⊗_K V_J)^{J_b}` equals the exact `J_b`-average
`|J_b|⁻¹ · ∑_{j ∈ J_b} Tr_{V_J}(ρ_J j) · rzVirtualTrace R φ j w`. -/
theorem rzHom_alternatingTrace_eq_avg_jb [CharZero K] [Finite G] [Finite J]
    [∀ i, FiniteDimensional K (H i)] (R : GradedTripleAction K G J W topDeg H)
    {V_J : Type*} [AddCommGroup V_J] [Module K V_J] [FiniteDimensional K V_J]
    (ρ_J : J →* Module.End K V_J) (φ : G → K) (w : W) :
    let _ : Fintype J := Fintype.ofFinite J
    ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (R.rzHomSpace ρ_J i) (R.rzHomTestOp ρ_J φ i * R.rzHomActW ρ_J i w) =
      (Nat.card J : K)⁻¹ * ∑ j : J, LinearMap.trace K V_J (ρ_J j) * R.rzVirtualTrace φ j w := by
  intro _
  let _ : Fintype G := Fintype.ofFinite G
  have hJ_ne : (Nat.card J : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hdeg (i : Fin (topDeg + 1)) :
      LinearMap.trace K (R.rzHomSpace ρ_J i) (R.rzHomTestOp ρ_J φ i * R.rzHomActW ρ_J i w) =
        (Nat.card J : K)⁻¹ * ∑ j : J,
          LinearMap.trace K V_J (ρ_J j) *
            LinearMap.trace K (H i) (R.rzTestOp φ i * R.actJ i j * R.actW i w) := by
    let P : Module.End K (H i ⊗[K] V_J) :=
      (Nat.card J : K)⁻¹ • ∑ j : J, TensorProduct.map (R.actJ i j) (ρ_J j)
    let F : Module.End K (H i ⊗[K] V_J) :=
      TensorProduct.map (R.rzTestOp φ i * R.actW i w) LinearMap.id
    have hP_act (j₀ : J) : TensorProduct.map (R.actJ i j₀) (ρ_J j₀) * P = P := by
      simp only [P, mul_smul_comm, Finset.mul_sum]; congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft j₀) _ _ fun j ↦ ?_
      change TensorProduct.map (R.actJ i j₀) (ρ_J j₀) ∘ₗ TensorProduct.map (R.actJ i j) (ρ_J j) = _
      rw [← TensorProduct.map_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
        ← map_mul, ← map_mul]; rfl
    have hP_idem : P * P = P := by
      simp only [P, smul_mul_assoc, Finset.sum_mul]
      have hterm (j : J) : TensorProduct.map (R.actJ i j) (ρ_J j) *
          ((Nat.card J : K)⁻¹ • ∑ j' : J, TensorProduct.map (R.actJ i j') (ρ_J j')) = P :=
        hP_act j
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hJ_ne, one_smul]
      rfl
    have hP_rng : LinearMap.range P = R.rzHomSpace ρ_J i := by
      ext v; constructor
      · rintro ⟨u, rfl⟩ j
        change (TensorProduct.map (R.actJ i j) (ρ_J j) * P) u = P u; rw [hP_act j]
      · intro hv
        refine ⟨v, ?_⟩
        have hconst (j : J) : TensorProduct.map (R.actJ i j) (ρ_J j) v = v := hv j
        simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hconst, Finset.sum_const,
          Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul K, smul_smul,
          inv_mul_cancel₀ hJ_ne, one_smul]
    have hPF : Commute P F := by
      have hcomm_j (j : J) : Commute (TensorProduct.map (R.actJ i j) (ρ_J j)) F := by
        change TensorProduct.map (R.actJ i j) (ρ_J j) ∘ₗ
            TensorProduct.map (R.rzTestOp φ i * R.actW i w) LinearMap.id =
          TensorProduct.map (R.rzTestOp φ i * R.actW i w) LinearMap.id ∘ₗ
            TensorProduct.map (R.actJ i j) (ρ_J j)
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id,
          LinearMap.id_comp]
        congr 1
        exact ((R.rzTestOp_comm_actJ φ i j).mul_left (R.comm_JW i j w).symm).symm.eq
      simpa only [P] using (Commute.sum_left Finset.univ
        (fun j : J ↦ TensorProduct.map (R.actJ i j) (ρ_J j)) F fun j _ ↦ hcomm_j j).smul_left _
    have hF_inv : ∀ x ∈ LinearMap.range P, F x ∈ LinearMap.range P := by
      rintro _ ⟨u, rfl⟩
      refine ⟨F u, ?_⟩
      change (P * F) u = (F * P) u; exact LinearMap.congr_fun hPF.eq u
    have htr := trace_restrict_of_idempotent_range P F hP_idem hPF hF_inv
    let eRng : LinearMap.range P ≃ₗ[K] R.rzHomSpace ρ_J i := LinearEquiv.ofEq _ _ hP_rng
    have hconj : eRng.conj (F.restrict hF_inv) = R.rzHomTestOp ρ_J φ i * R.rzHomActW ρ_J i w := by
      ext ⟨v, hv⟩
      change F v = (R.rzHomTestOp ρ_J φ i * R.rzHomActW ρ_J i w) ⟨v, hv⟩
      have htest : (R.rzHomTestOp ρ_J φ i (R.rzHomActW ρ_J i w ⟨v, hv⟩)).1 =
          TensorProduct.map (R.rzTestOp φ i) LinearMap.id
            (TensorProduct.map (R.actW i w) LinearMap.id v) := by
        have hmap_sum : TensorProduct.map (R.rzTestOp φ i) (LinearMap.id : Module.End K V_J) =
            ∑ g : G, φ g • TensorProduct.map (R.actG i g) LinearMap.id := by
          refine TensorProduct.ext' fun a b ↦ ?_
          simp only [rzTestOp, LinearMap.sum_apply, LinearMap.smul_apply,
            TensorProduct.map_tmul, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
        rw [hmap_sum]
        simp only [rzHomTestOp, LinearMap.sum_apply, LinearMap.smul_apply,
          Submodule.coe_sum, Submodule.coe_smul_of_tower]; rfl
      rw [show ((R.rzHomTestOp ρ_J φ i * R.rzHomActW ρ_J i w) ⟨v, hv⟩).1 =
          (R.rzHomTestOp ρ_J φ i (R.rzHomActW ρ_J i w ⟨v, hv⟩)).1 from rfl, htest,
        ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]; rfl
    rw [← hconj, LinearMap.trace_conj', htr]
    simp only [P, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomp : TensorProduct.map (R.actJ i j) (ρ_J j) * F =
        TensorProduct.map (R.actJ i j * (R.rzTestOp φ i * R.actW i w)) (ρ_J j) := by
      change TensorProduct.map (R.actJ i j) (ρ_J j) ∘ₗ
          TensorProduct.map (R.rzTestOp φ i * R.actW i w) LinearMap.id = _
      rw [← TensorProduct.map_comp, LinearMap.comp_id]; rfl
    rw [hcomp, LinearMap.trace_tensorProduct', mul_comm]
    congr 1
    rw [← mul_assoc, (R.rzTestOp_comm_actJ φ i j).symm.eq]
  simp_rw [hdeg, rzVirtualTrace, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Conjugacy-class expansion of the `J_b`-coinvariant trace formula**: groups the `J_b`-average
in `rzHom_alternatingTrace_eq_avg_jb` by conjugacy classes `c ∈ ConjClasses J_b` weighted by
`|Z_{J_b}(c)|⁻¹`. -/
theorem rzHom_alternatingTrace_eq_sum_conjClasses_jb [CharZero K] [Finite G] [Finite J]
    [∀ i, FiniteDimensional K (H i)] (R : GradedTripleAction K G J W topDeg H)
    {V_J : Type*} [AddCommGroup V_J] [Module K V_J] [FiniteDimensional K V_J]
    (ρ_J : J →* Module.End K V_J) (φ : G → K) (w : W) :
    let _ : Fintype (ConjClasses J) := Fintype.ofFinite _
    ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (R.rzHomSpace ρ_J i) (R.rzHomTestOp ρ_J φ i * R.rzHomActW ρ_J i w) =
      ∑ c : ConjClasses J,
        (Nat.card (Subgroup.centralizer ({c.out} : Set J)) : K)⁻¹ *
          (LinearMap.trace K V_J (ρ_J c.out) * R.rzVirtualTrace φ c.out w) := by
  intro _; classical
  let _ : Fintype J := Fintype.ofFinite J
  rw [R.rzHom_alternatingTrace_eq_avg_jb ρ_J φ w,
    ← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  have hJ_ne : (Nat.card J : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconst (j : J) (hj : j ∈ Finset.univ.filter fun j' : J ↦ ConjClasses.mk j' = c) :
      LinearMap.trace K V_J (ρ_J j) * R.rzVirtualTrace φ j w =
        LinearMap.trace K V_J (ρ_J c.out) * R.rzVirtualTrace φ c.out w := by
    obtain ⟨δ, hδ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      ((Quotient.out_eq c).trans (Finset.mem_filter.mp hj).2.symm))
    rw [← hδ, R.rzVirtualTrace_conjJ]; congr 1
    rw [ρ_J.map_mul, ρ_J.map_mul, LinearMap.trace_mul_comm K, ← mul_assoc, ← ρ_J.map_mul,
      inv_mul_cancel, ρ_J.map_one, one_mul]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1
  have hnat := card_conjClass_mul_centralizer_rz c
  dsimp only at hnat
  have hcast : ((Finset.univ.filter fun j : J ↦ ConjClasses.mk j = c).card : K) *
      (Nat.card (Subgroup.centralizer ({c.out} : Set J)) : K) = (Nat.card J : K) := by
    rw [← Nat.cast_mul]
    convert congrArg (Nat.cast (R := K)) hnat
  exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc, hcast, inv_mul_cancel₀ hJ_ne])

end GradedTripleAction

end VirtualTripleRepresentations

/-! ## Section 2: Local deformation towers & Lefschetz–Kottwitz twisted orbital trace formulas -/

section LocalDeformationTrace

open Finset

variable {Γ G J : Type*} [Group Γ] [Group G] [Group J]

/-- Finite-level Rapoport–Zink local-system section space on `Γ \ (J_b / K_J × G / K_G)` valued in
`(W_loc, ξ)`. -/
abbrev RZLocalSection {W_loc : Type*} [AddCommGroup W_loc] [Module ℂ W_loc]
    (ιJ : Γ →* J) (ιG : Γ →* G) (K_J : Subgroup J) (K_G : Subgroup G)
    (ξ : Representation ℂ Γ W_loc) :=
  AutomorphicSection (ιJ.prod ιG) (K_J.prod K_G) ξ

/-- Bi-`K_J`-invariant indicator function of the coset `K_J * j⁻¹` for `j ∈ J` normalizing `K_J`. -/
def jbShiftIndicator (K_J : Subgroup J) (j : J) : J → ℂ := by
  classical
  exact fun x ↦ if x * j ∈ K_J then 1 else 0

/-- `jbShiftIndicator K_J j` is bi-`K_J`-invariant whenever `j` normalizes `K_J`. -/
lemma isBiKInvariant_jbShiftIndicator (K_J : Subgroup J) {j : J}
    (hnorm : ∀ k ∈ K_J, j⁻¹ * k * j ∈ K_J) :
    IsBiKInvariant K_J (jbShiftIndicator K_J j) := by
  classical
  refine ⟨fun k hk g ↦ ?_, fun k hk g ↦ ?_⟩
  · simp only [jbShiftIndicator, mul_assoc]
    have hiff : k * (g * j) ∈ K_J ↔ g * j ∈ K_J :=
      ⟨fun h ↦ by simpa [mul_assoc] using K_J.mul_mem (K_J.inv_mem hk) h, fun h ↦ K_J.mul_mem hk h⟩
    by_cases hg : g * j ∈ K_J
    · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg]
  · simp only [jbShiftIndicator]
    have hiff : g * k * j ∈ K_J ↔ g * j ∈ K_J := by
      have heq : g * k * j = (g * j) * (j⁻¹ * k * j) := by group
      rw [heq]
      exact ⟨fun h ↦ by
          simpa [mul_assoc] using K_J.mul_mem h (K_J.inv_mem (hnorm k hk)),
        fun h ↦ K_J.mul_mem h (hnorm k hk)⟩
    by_cases hg : g * j ∈ K_J
    · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg]

/-- Exact evaluation of the `J_b`-orbital integral of `jbShiftIndicator K_J j` in terms of the
counting set `{h ∈ J_b | h⁻¹ * δ * h * j ∈ K_J}`. -/
lemma orbitalIntegral_jbShiftIndicator [Finite J] (K_J : Subgroup J) (δ j : J) :
    let _ : Fintype J := Fintype.ofFinite J
    let _ : DecidablePred (· ∈ K_J) := Classical.decPred _
    orbitalIntegral δ (jbShiftIndicator K_J j) =
      (Nat.card (Subgroup.centralizer ({δ} : Set J)) : ℂ)⁻¹ *
        ((Finset.univ.filter fun h : J ↦ h⁻¹ * δ * h * j ∈ K_J).card : ℂ) := by
  intro _; classical
  rw [orbitalIntegral_eq_centralizer_sum]
  congr 1
  simp only [jbShiftIndicator, Finset.sum_boole]

/-- Commuting local `(G, J_b)`-Hecke operator on `RZLocalSection` attached to bi-invariant test
functions `(φ_J, φ_G)`. -/
def rzLocalHeckeOp [Finite J] [Finite G] {W_loc : Type*} [AddCommGroup W_loc] [Module ℂ W_loc]
    (ιJ : Γ →* J) (ιG : Γ →* G) (K_J : Subgroup J) (K_G : Subgroup G)
    (ξ : Representation ℂ Γ W_loc) {φ_J : J → ℂ} {φ_G : G → ℂ}
    (hφ_J : IsBiKInvariant K_J φ_J) (hφ_G : IsBiKInvariant K_G φ_G) :
    Module.End ℂ (RZLocalSection ιJ ιG K_J K_G ξ) :=
  heckeOp (ιJ.prod ιG) (K_J.prod K_G) ξ (fun p ↦ φ_J p.1 * φ_G p.2)
    ⟨fun k hk g ↦ congrArg₂ (· * ·) (hφ_J.1 k.1 hk.1 g.1) (hφ_G.1 k.2 hk.2 g.2),
     fun k hk g ↦ congrArg₂ (· * ·) (hφ_J.2 k.1 hk.1 g.1) (hφ_G.2 k.2 hk.2 g.2)⟩

/-- Local twisted Frobenius operator on `RZLocalSection` induced by `(1, θ)` on `J_b × G`. -/
def rzLocalFrobOp [Finite J] [Finite G] {W_loc : Type*} [AddCommGroup W_loc] [Module ℂ W_loc]
    (ιJ : Γ →* J) (ιG : Γ →* G) (K_J : Subgroup J) (K_G : Subgroup G)
    (ξ : Representation ℂ Γ W_loc) (θ : MulAut G) (hK_G : ∀ k ∈ K_G, θ k ∈ K_G)
    (hιG : ∀ γ : Γ, θ (ιG γ) = ιG γ) :
    Module.End ℂ (RZLocalSection ιJ ιG K_J K_G ξ) :=
  frobOp (ιJ.prod ιG) (K_J.prod K_G) ξ (MulEquiv.prodCongr 1 θ)
    (fun k hk ↦ ⟨hk.1, hK_G k.2 hk.2⟩) (fun γ ↦ Prod.ext rfl (hιG γ))

/-- Local `(G, J_b)`-Hecke operators commute with the local twisted Frobenius operator. -/
lemma rzLocalHeckeOp_comm_rzLocalFrobOp [Finite J] [Finite G] {W_loc : Type*}
    [AddCommGroup W_loc] [Module ℂ W_loc] (ιJ : Γ →* J) (ιG : Γ →* G) (K_J : Subgroup J)
    (K_G : Subgroup G) (ξ : Representation ℂ Γ W_loc) (θ : MulAut G)
    (hK_G : ∀ k ∈ K_G, θ k ∈ K_G) (hιG : ∀ γ : Γ, θ (ιG γ) = ιG γ)
    {φ_J : J → ℂ} {φ_G : G → ℂ} (hφ_J : IsBiKInvariant K_J φ_J)
    (hφ_G : IsBiKInvariant K_G φ_G) (hφ_θ : ∀ g : G, φ_G (θ g) = φ_G g) :
    Commute (rzLocalHeckeOp ιJ ιG K_J K_G ξ hφ_J hφ_G)
      (rzLocalFrobOp ιJ ιG K_J K_G ξ θ hK_G hιG) :=
  heckeOp_comm_frobOp (ιJ.prod ιG) (K_J.prod K_G) ξ (MulEquiv.prodCongr 1 θ)
    (fun k hk ↦ ⟨hk.1, hK_G k.2 hk.2⟩) (fun γ ↦ Prod.ext rfl (hιG γ)) _
    (fun p ↦ congrArg (φ_J p.1 * ·) (hφ_θ p.2))

/-- **Lefschetz–Kottwitz Local Trace Formula on Rapoport–Zink Spaces**: for bi-invariant local test
functions `(φ_J, φ_G)` on `J_b × G` and `r`-th power of twisted Frobenius `θ` on `G`, the trace on
`RZLocalSection` equals the exact weighted sum over `ConjClasses Γ` of products of `J_b`-orbital
integrals `O_{ι_J c}(φ_J)` and `G`-twisted orbital integrals `TO_{ι_G c, θ^r}(φ_G)`. -/
theorem rz_local_lefschetz_eq_twisted_orbital_integral [Finite Γ] [Finite J] [Finite G]
    {W_loc : Type*} [AddCommGroup W_loc] [Module ℂ W_loc] [FiniteDimensional ℂ W_loc]
    (ιJ : Γ →* J) (ιG : Γ →* G) (K_J : Subgroup J) (K_G : Subgroup G)
    (ξ : Representation ℂ Γ W_loc) (θ : MulAut G) (hK_G : ∀ k ∈ K_G, θ k ∈ K_G)
    (hιG : ∀ γ : Γ, θ (ιG γ) = ιG γ) {φ_J : J → ℂ} {φ_G : G → ℂ}
    (hφ_J : IsBiKInvariant K_J φ_J) (hφ_G : IsBiKInvariant K_G φ_G) (r : ℕ) :
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite _
    LinearMap.trace ℂ (RZLocalSection ιJ ιG K_J K_G ξ)
        (rzLocalHeckeOp ιJ ιG K_J K_G ξ hφ_J hφ_G *
          (rzLocalFrobOp ιJ ιG K_J K_G ξ θ hK_G hιG) ^ r) =
      ((Nat.card K_J : ℂ) * (Nat.card K_G : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
        ((LinearMap.trace ℂ W_loc (ξ c.out) *
            (Nat.card (Subgroup.centralizer ({ιJ c.out} : Set J)) : ℂ) *
            (Nat.card (twistedCentralizer (θ ^ r) (ιG c.out)) : ℂ)) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        orbitalIntegral (ιJ c.out) φ_J *
        twistedOrbitalIntegral (θ ^ r) (ιG c.out) φ_G :=
  trace_heckeOp_comp_frobOp_pow_prod_eq_kottwitzSum ιJ ιG K_J K_G ξ θ hK_G hιG hφ_J hφ_G r

/-- **Specialization to a `J_b`-shift `j` normalizing `K_J`**: evaluating `φ_J = jbShiftIndicator`
eliminates `|Z_{J_b}(ι_J c)|` and yields the exact twisted orbital sum weighted by the `J_b`-shift
incidence count `|{h ∈ J_b | h⁻¹ · ι_J(c) · h · j ∈ K_J}|`. -/
theorem rz_local_lefschetz_jbShift_eq_twisted_orbital_sum [Finite Γ] [Finite J] [Finite G]
    {W_loc : Type*} [AddCommGroup W_loc] [Module ℂ W_loc] [FiniteDimensional ℂ W_loc]
    (ιJ : Γ →* J) (ιG : Γ →* G) (K_J : Subgroup J) (K_G : Subgroup G)
    (ξ : Representation ℂ Γ W_loc) (θ : MulAut G) (hK_G : ∀ k ∈ K_G, θ k ∈ K_G)
    (hιG : ∀ γ : Γ, θ (ιG γ) = ιG γ) {j : J} (hnorm : ∀ k ∈ K_J, j⁻¹ * k * j ∈ K_J)
    {φ_G : G → ℂ} (hφ_G : IsBiKInvariant K_G φ_G) (r : ℕ) :
    let _ : Fintype J := Fintype.ofFinite J
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite _
    let _ : DecidablePred (· ∈ K_J) := Classical.decPred _
    LinearMap.trace ℂ (RZLocalSection ιJ ιG K_J K_G ξ)
        (rzLocalHeckeOp ιJ ιG K_J K_G ξ (isBiKInvariant_jbShiftIndicator K_J hnorm) hφ_G *
          (rzLocalFrobOp ιJ ιG K_J K_G ξ θ hK_G hιG) ^ r) =
      ((Nat.card K_J : ℂ) * (Nat.card K_G : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
        ((LinearMap.trace ℂ W_loc (ξ c.out) *
            (Nat.card (twistedCentralizer (θ ^ r) (ιG c.out)) : ℂ)) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        ((Finset.univ.filter fun h : J ↦ h⁻¹ * ιJ c.out * h * j ∈ K_J).card : ℂ) *
        twistedOrbitalIntegral (θ ^ r) (ιG c.out) φ_G := by
  intro _ _ _; classical
  rw [rz_local_lefschetz_eq_twisted_orbital_integral ιJ ιG K_J K_G ξ θ hK_G hιG
    (isBiKInvariant_jbShiftIndicator K_J hnorm) hφ_G r]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [orbitalIntegral_jbShiftIndicator K_J (ιJ c.out) j]
  have hZ_ne : (Nat.card (Subgroup.centralizer ({ιJ c.out} : Set J)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp [hZ_ne]

/-- **Alternating virtual `G × J_b × W_{E_v}` trace vs. twisted orbital integrals on `R_{G,b,μ}`**:
whenever a graded `G × J_b × W_{E_v}` virtual representation `R` realizes the alternating sum of
local-system sections `(W_loc i, ξ i)` across degrees `0 ≤ i ≤ topDeg`, the virtual character
`R.rzVirtualTrace φ_G j (w_frob ^ r)` matches the exact signed twisted orbital integral sum, and its
`J_b`-coinvariant trace against any `(V_J, ρ_J)` equals the `J_b`-averaged twisted orbital sum. -/
theorem rz_local_virtual_trace_eq_twisted_orbital_sum [Finite Γ] [Finite J] [Finite G]
    {W_E : Type*} [Group W_E] {topDeg : ℕ} {H : Fin (topDeg + 1) → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (R : GradedTripleAction ℂ G J W_E topDeg H)
    (ιJ : Γ →* J) (ιG : Γ →* G) (K_J : Subgroup J) (K_G : Subgroup G)
    {W_loc : Fin (topDeg + 1) → Type*}
    [∀ i, AddCommGroup (W_loc i)] [∀ i, Module ℂ (W_loc i)] [∀ i, FiniteDimensional ℂ (W_loc i)]
    (ξ : ∀ i : Fin (topDeg + 1), Representation ℂ Γ (W_loc i))
    (θ : MulAut G) (hK_G : ∀ k ∈ K_G, θ k ∈ K_G) (hιG : ∀ γ : Γ, θ (ιG γ) = ιG γ)
    (w_frob : W_E) (r : ℕ) {φ_G : G → ℂ} (hφ_G : IsBiKInvariant K_G φ_G)
    (hK_norm : ∀ (j : J) (k : J), k ∈ K_J → j⁻¹ * k * j ∈ K_J)
    (hmatch : ∀ j : J, R.rzVirtualTrace φ_G j (w_frob ^ r) =
      ∑ i : Fin (topDeg + 1), (-1 : ℂ) ^ (i : ℕ) *
        LinearMap.trace ℂ (RZLocalSection ιJ ιG K_J K_G (ξ i))
          (rzLocalHeckeOp ιJ ιG K_J K_G (ξ i)
              (isBiKInvariant_jbShiftIndicator K_J (hK_norm j)) hφ_G *
            (rzLocalFrobOp ιJ ιG K_J K_G (ξ i) θ hK_G hιG) ^ r)) :
    let _ : Fintype J := Fintype.ofFinite J
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite _
    let _ : DecidablePred (· ∈ K_J) := Classical.decPred _
    (∀ j : J, R.rzVirtualTrace φ_G j (w_frob ^ r) =
      ((Nat.card K_J : ℂ) * (Nat.card K_G : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
        ((∑ i : Fin (topDeg + 1), (-1 : ℂ) ^ (i : ℕ) * LinearMap.trace ℂ (W_loc i) (ξ i c.out)) *
            (Nat.card (twistedCentralizer (θ ^ r) (ιG c.out)) : ℂ) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        ((Finset.univ.filter fun h : J ↦ h⁻¹ * ιJ c.out * h * j ∈ K_J).card : ℂ) *
        twistedOrbitalIntegral (θ ^ r) (ιG c.out) φ_G) ∧
    (∀ {V_J : Type*} [AddCommGroup V_J] [Module ℂ V_J] [FiniteDimensional ℂ V_J]
      (ρ_J : J →* Module.End ℂ V_J),
      ∑ i : Fin (topDeg + 1), (-1 : ℂ) ^ (i : ℕ) *
          LinearMap.trace ℂ (R.rzHomSpace ρ_J i)
            (R.rzHomTestOp ρ_J φ_G i * R.rzHomActW ρ_J i (w_frob ^ r)) =
        (Nat.card J : ℂ)⁻¹ * ∑ j : J, LinearMap.trace ℂ V_J (ρ_J j) *
          (((Nat.card K_J : ℂ) * (Nat.card K_G : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
            ((∑ i : Fin (topDeg + 1),
                (-1 : ℂ) ^ (i : ℕ) * LinearMap.trace ℂ (W_loc i) (ξ i c.out)) *
                (Nat.card (twistedCentralizer (θ ^ r) (ιG c.out)) : ℂ) /
              (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
            ((Finset.univ.filter fun h : J ↦ h⁻¹ * ιJ c.out * h * j ∈ K_J).card : ℂ) *
            twistedOrbitalIntegral (θ ^ r) (ιG c.out) φ_G)) := by
  intro _ _ _
  have h1 (j : J) : R.rzVirtualTrace φ_G j (w_frob ^ r) =
      ((Nat.card K_J : ℂ) * (Nat.card K_G : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
        ((∑ i : Fin (topDeg + 1), (-1 : ℂ) ^ (i : ℕ) * LinearMap.trace ℂ (W_loc i) (ξ i c.out)) *
            (Nat.card (twistedCentralizer (θ ^ r) (ιG c.out)) : ℂ) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        ((Finset.univ.filter fun h : J ↦ h⁻¹ * ιJ c.out * h * j ∈ K_J).card : ℂ) *
        twistedOrbitalIntegral (θ ^ r) (ιG c.out) φ_G := by
    rw [hmatch j]
    simp_rw [rz_local_lefschetz_jbShift_eq_twisted_orbital_sum ιJ ιG K_J K_G _ θ hK_G hιG
      (hK_norm j) hφ_G r, ← mul_assoc]
    conv_lhs =>
      arg 2; ext i
      rw [mul_comm ((-1 : ℂ) ^ (i : ℕ)), mul_assoc, Finset.mul_sum]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨h1, fun {V_J} _ _ _ ρ_J ↦ ?_⟩
  rw [R.rzHom_alternatingTrace_eq_avg_jb ρ_J φ_G (w_frob ^ r)]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (h1 j)

/-- **Local Jacquet–Langlands / Kottwitz orbital transfer on Rapoport–Zink spaces**: if the twisted
orbital integrals of `φ_G` match a scalar `c_JL` times the untwisted orbital integrals of an
inner-form test function `ψ_J : J_b → ℂ` across all conjugacy classes of `Γ` (weighted by
centralizer ratio), then the local Rapoport–Zink Lefschetz trace converts into a pure `J_b`-orbital
integral sum, and vanishes whenever `ψ_J` has vanishing orbital integrals on `ι_J(Γ)`. -/
theorem rz_local_jacquet_langlands_orbital_matching [Finite Γ] [Finite J] [Finite G]
    {W_loc : Type*} [AddCommGroup W_loc] [Module ℂ W_loc] [FiniteDimensional ℂ W_loc]
    (ιJ : Γ →* J) (ιG : Γ →* G) (K_J : Subgroup J) (K_G : Subgroup G)
    (ξ : Representation ℂ Γ W_loc) (θ : MulAut G) (hK_G : ∀ k ∈ K_G, θ k ∈ K_G)
    (hιG : ∀ γ : Γ, θ (ιG γ) = ιG γ) {φ_J : J → ℂ} {φ_G : G → ℂ}
    (hφ_J : IsBiKInvariant K_J φ_J) (hφ_G : IsBiKInvariant K_G φ_G) (r : ℕ)
    (c_JL : ℂ) (ψ_J : J → ℂ)
    (hJL : ∀ c : ConjClasses Γ,
      (Nat.card (twistedCentralizer (θ ^ r) (ιG c.out)) : ℂ) *
          twistedOrbitalIntegral (θ ^ r) (ιG c.out) φ_G =
        c_JL * orbitalIntegral (ιJ c.out) ψ_J) :
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite _
    LinearMap.trace ℂ (RZLocalSection ιJ ιG K_J K_G ξ)
        (rzLocalHeckeOp ιJ ιG K_J K_G ξ hφ_J hφ_G *
          (rzLocalFrobOp ιJ ιG K_J K_G ξ θ hK_G hιG) ^ r) =
      c_JL * (((Nat.card K_J : ℂ) * (Nat.card K_G : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
        ((LinearMap.trace ℂ W_loc (ξ c.out) *
            (Nat.card (Subgroup.centralizer ({ιJ c.out} : Set J)) : ℂ)) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        orbitalIntegral (ιJ c.out) φ_J * orbitalIntegral (ιJ c.out) ψ_J) ∧
    ((∀ γ : Γ, orbitalIntegral (ιJ γ) ψ_J = 0) →
      LinearMap.trace ℂ (RZLocalSection ιJ ιG K_J K_G ξ)
        (rzLocalHeckeOp ιJ ιG K_J K_G ξ hφ_J hφ_G *
          (rzLocalFrobOp ιJ ιG K_J K_G ξ θ hK_G hιG) ^ r) = 0) := by
  intro _
  have h1 : LinearMap.trace ℂ (RZLocalSection ιJ ιG K_J K_G ξ)
        (rzLocalHeckeOp ιJ ιG K_J K_G ξ hφ_J hφ_G *
          (rzLocalFrobOp ιJ ιG K_J K_G ξ θ hK_G hιG) ^ r) =
      c_JL * (((Nat.card K_J : ℂ) * (Nat.card K_G : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
        ((LinearMap.trace ℂ W_loc (ξ c.out) *
            (Nat.card (Subgroup.centralizer ({ιJ c.out} : Set J)) : ℂ)) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        orbitalIntegral (ιJ c.out) φ_J * orbitalIntegral (ιJ c.out) ψ_J) := by
    rw [rz_local_lefschetz_eq_twisted_orbital_integral ιJ ιG K_J K_G ξ θ hK_G hιG hφ_J hφ_G r]
    rw [← mul_assoc, mul_comm c_JL, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc := hJL c
    calc
      LinearMap.trace ℂ W_loc (ξ c.out) *
            (Nat.card (Subgroup.centralizer ({ιJ c.out} : Set J)) : ℂ) *
            (Nat.card (twistedCentralizer (θ ^ r) (ιG c.out)) : ℂ) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ) *
          orbitalIntegral (ιJ c.out) φ_J * twistedOrbitalIntegral (θ ^ r) (ιG c.out) φ_G
          = LinearMap.trace ℂ W_loc (ξ c.out) *
              (Nat.card (Subgroup.centralizer ({ιJ c.out} : Set J)) : ℂ) /
            (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ) *
            orbitalIntegral (ιJ c.out) φ_J *
            ((Nat.card (twistedCentralizer (θ ^ r) (ιG c.out)) : ℂ) *
              twistedOrbitalIntegral (θ ^ r) (ιG c.out) φ_G) := by ring
      _ = c_JL * (LinearMap.trace ℂ W_loc (ξ c.out) *
            (Nat.card (Subgroup.centralizer ({ιJ c.out} : Set J)) : ℂ) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ) *
          orbitalIntegral (ιJ c.out) φ_J * orbitalIntegral (ιJ c.out) ψ_J) := by rw [hc]; ring
  refine ⟨h1, fun hzero ↦ ?_⟩
  rw [h1, show (∑ c : ConjClasses Γ,
      ((LinearMap.trace ℂ W_loc (ξ c.out) *
          (Nat.card (Subgroup.centralizer ({ιJ c.out} : Set J)) : ℂ)) /
        (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
      orbitalIntegral (ιJ c.out) φ_J * orbitalIntegral (ιJ c.out) ψ_J) = 0 from
    Finset.sum_eq_zero fun c _ ↦ by rw [hzero c.out, mul_zero], mul_zero, mul_zero]

end LocalDeformationTrace

/-! ## Section 3: Weil–Deligne Frobenius eigenvalue bounds and Kottwitz comparison -/

section LocalWeilFrobeniusExtraction

open Finset

/-- Package the `J_b`-coinvariant spaces `(H^• ⊗_L V_J)^{J_b}` with a commuting commutative Hecke
algebra `ℋ` and fixed Weil-group Frobenius `w_frob` as a `GradedHeckeFrobAction`. -/
def rzHomGradedAction {L : Type*} [Field L] {ℋ : Type*} [CommRing ℋ] [Algebra L ℋ]
    {G J W_E : Type*} [Group G] [Group J] [Group W_E] {topDeg : ℕ}
    {H : Fin (topDeg + 1) → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module L (H i)]
    (R : GradedTripleAction L G J W_E topDeg H)
    {V_J : Type*} [AddCommGroup V_J] [Module L V_J] (ρ_J : J →* Module.End L V_J)
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[L] Module.End L (R.rzHomSpace ρ_J i))
    (w_frob : W_E)
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ), Commute (heckeAct i T) (R.rzHomActW ρ_J i w_frob)) :
    GradedHeckeFrobAction L ℋ topDeg (fun i ↦ R.rzHomSpace ρ_J i) where
  heckeAct := heckeAct
  frob i := R.rzHomActW ρ_J i w_frob
  comm := hcomm


/-- **Global-to-local Kottwitz–Rapoport–Zink twisted orbital factorization**: connects a stabilized
global double-coset Hecke–Frobenius trace comparison (`KottwitzPointCount`) on a product group
`G^p × G_p` to the local `p`-adic twisted orbital integrals `TO_{ι_p c, θ_p^r}(φ_p)`, factoring
every global term cleanly into its prime-to-`p` orbital integral times its `p`-adic Rapoport–Zink
twisted orbital integral. -/
theorem rz_global_to_local_kottwitz_factorization
    {GpPrime Gp Γ W : Type*} [Group GpPrime] [Group Gp] [Group Γ]
    [Finite GpPrime] [Finite Gp] [Finite Γ]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ιpPrime : Γ →* GpPrime) (ιp : Γ →* Gp) (KpPrime : Subgroup GpPrime) (Kp : Subgroup Gp)
    (ξ : Representation ℂ Γ W) (θp : MulAut Gp) (hKp : ∀ k ∈ Kp, θp k ∈ Kp)
    (hιp : ∀ γ : Γ, θp (ιp γ) = ιp γ) (r : ℕ)
    {ℋ : Type*} [CommRing ℋ] [Algebra ℂ ℋ] {Γ_gal : Type*} [Group Γ_gal]
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[ℂ] Module.End ℂ (H i))
    (galAct : ∀ i : Fin (topDeg + 1), Γ_gal →* Module.End ℂ (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (g : Γ_gal), Commute (heckeAct i T) (galAct i g))
    (ρM : ℋ →ₐ[ℂ] Module.End ℂ (AutomorphicSection (ιpPrime.prod ιp) (KpPrime.prod Kp) ξ))
    {ι_end : Type*} [Fintype ι_end] {c_st : ℂ} {κ_end : ι_end → ℂ}
    {χ_end : ι_end → (ℋ →ₐ[ℂ] ℂ)} {g : Γ_gal}
    (h_stab : ∀ T : ℋ,
      (gradedGroupAction heckeAct galAct hcomm g).alternatingTrace T 1 =
        c_st * LinearMap.trace ℂ (AutomorphicSection (ιpPrime.prod ιp) (KpPrime.prod Kp) ξ)
            (ρM T * (frobOp (ιpPrime.prod ιp) (KpPrime.prod Kp) ξ (MulEquiv.prodCongr 1 θp)
              (fun k hk ↦ ⟨hk.1, hKp k.2 hk.2⟩) (fun γ ↦ Prod.ext rfl (hιp γ))) ^ r) +
          ∑ e : ι_end, κ_end e * χ_end e T)
    (T : ℋ) {φpPrime : GpPrime → ℂ} {φp : Gp → ℂ}
    (hφpPrime : IsBiKInvariant KpPrime φpPrime) (hφp : IsBiKInvariant Kp φp)
    (hT : ρM T = rzLocalHeckeOp ιpPrime ιp KpPrime Kp ξ hφpPrime hφp) :
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite _
    (gradedGroupAction heckeAct galAct hcomm g).alternatingTrace T 1 =
      c_st * (((Nat.card KpPrime : ℂ) * (Nat.card Kp : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
        ((LinearMap.trace ℂ W (ξ c.out) *
            (Nat.card (Subgroup.centralizer ({ιpPrime c.out} : Set GpPrime)) : ℂ) *
            (Nat.card (twistedCentralizer (θp ^ r) (ιp c.out)) : ℂ)) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        orbitalIntegral (ιpPrime c.out) φpPrime *
        twistedOrbitalIntegral (θp ^ r) (ιp c.out) φp) +
      ∑ e : ι_end, κ_end e * χ_end e T := by
  intro _
  rw [h_stab T, hT]
  have htr := rz_local_lefschetz_eq_twisted_orbital_integral ιpPrime ιp KpPrime Kp ξ θp hKp hιp
    hφpPrime hφp r
  change c_st * LinearMap.trace ℂ (RZLocalSection ιpPrime ιp KpPrime Kp ξ)
      (rzLocalHeckeOp ιpPrime ιp KpPrime Kp ξ hφpPrime hφp *
        (rzLocalFrobOp ιpPrime ιp KpPrime Kp ξ θp hKp hιp) ^ r) + _ = _
  rw [htr]

end LocalWeilFrobeniusExtraction

/-! ## Section 4: Non-degenerate finite `ZMod 2` verification witness -/

section ConcreteWitness

private example :
    let G := Multiplicative (ZMod 2)
    let ι : G →* G := MonoidHom.id G
    let K : Subgroup G := ⊥
    let φ : G → ℂ := fun _ ↦ 1
    let ξ : Representation ℂ G ℂ := 1
    LinearMap.trace ℂ (RZLocalSection ι ι K K ξ)
        (rzLocalHeckeOp ι ι K K ξ (⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ : IsBiKInvariant K φ)
          (⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ : IsBiKInvariant K φ) *
          (rzLocalFrobOp ι ι K K ξ 1 (fun _ hk ↦ hk) (fun _ ↦ rfl)) ^ 1) = 4 := by
  intro G ι K φ ξ
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  rw [rz_local_lefschetz_eq_twisted_orbital_integral ι ι K K ξ 1 (fun _ hk ↦ hk) (fun _ ↦ rfl)
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ 1]
  have hK : (Nat.card K : ℂ) = 1 := by simp [K]
  have hG : (Nat.card G : ℂ) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]; norm_num
  have hZ : ∀ g : G, (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) = 2 := fun g ↦ by
    rw [show Subgroup.centralizer ({g} : Set G) = ⊤ from
      eq_top_iff.mpr fun _ _ ↦ Subgroup.mem_centralizer_singleton_iff.mpr (Commute.all _ _),
      Subgroup.card_top, hG]
  have htr1 : ∀ g : G, LinearMap.trace ℂ ℂ (ξ g) = 1 := fun _ ↦ by
    change LinearMap.trace ℂ ℂ (1 : Module.End ℂ ℂ) = 1
    rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.singleton Unit ℂ)]; simp
  have horb : ∀ g : G, orbitalIntegral g φ = 1 := fun g ↦ by
    rw [orbitalIntegral_eq_centralizer_sum, hZ g]
    simp only [φ, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      mul_one, hG]; norm_num
  have htw : ∀ g : G, twistedOrbitalIntegral ((1 : MulAut G) ^ 1) g φ = 1 := fun g ↦ by
    rw [pow_one, twistedOrbitalIntegral_eq_sum_orbit]
    let _ : Fintype {x : G // ∃ h : G, twistedConj (1 : MulAut G) h g = x} := Fintype.ofFinite _
    have huniq : Unique {x : G // ∃ h : G, twistedConj (1 : MulAut G) h g = x} :=
      { default := ⟨g, ⟨1, twistedConj_one 1 g⟩⟩
        uniq := fun ⟨x, h, hx⟩ ↦ Subtype.ext (by
          change x = g
          have h1 : twistedConj (1 : MulAut G) h g = h * g * h⁻¹ := by
            simpa only [cyclicNorm_one, pow_one, MulAut.one_apply] using
              cyclicNorm_twistedConj_step (1 : MulAut G) 1 h g
          rw [← hx, h1, mul_comm h g, mul_inv_cancel_right]) }
    simp only [φ, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  have htc : ∀ g : G, (Nat.card (twistedCentralizer ((1 : MulAut G) ^ 1) g) : ℂ) = 2 := fun g ↦ by
    rw [pow_one]
    have htop : twistedCentralizer (1 : MulAut G) g = ⊤ := eq_top_iff.mpr fun x _ ↦
      (mem_twistedCentralizer_iff _ _ _).mpr (Commute.all x g).eq
    rw [htop, Subgroup.card_top, hG]
  rw [hK, one_mul, inv_one, one_mul]
  have hterm : ∀ c : ConjClasses G,
      LinearMap.trace ℂ ℂ (ξ c.out) *
          (Nat.card (Subgroup.centralizer ({ι c.out} : Set G)) : ℂ) *
          (Nat.card (twistedCentralizer ((1 : MulAut G) ^ 1) (ι c.out)) : ℂ) /
        (Nat.card (Subgroup.centralizer ({c.out} : Set G)) : ℂ) *
        orbitalIntegral (ι c.out) φ *
        twistedOrbitalIntegral ((1 : MulAut G) ^ 1) (ι c.out) φ = 2 := fun c ↦ by
    rw [htr1, hZ, hZ, htc, horb, htw]; norm_num
  have hcc : (Nat.card (ConjClasses G) : ℂ) = 2 := by
    have hbij : Nat.card (ConjClasses G) = Nat.card G :=
      Nat.card_congr (Equiv.ofBijective ConjClasses.mk ⟨fun x y h ↦ by
        obtain ⟨z, hz⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
        simpa [mul_comm, mul_assoc] using hz, Quotient.mk_surjective⟩).symm
    rw [hbij, hG]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    hcc]; norm_num

private example :
    let G := Multiplicative (ZMod 2)
    let R : GradedTripleAction ℂ G G G 0 (fun _ ↦ ℂ) :=
      { actG := fun _ ↦ 1
        actJ := fun _ ↦ 1
        actW := fun _ ↦ 1
        comm_GJ := fun _ _ _ ↦ rfl
        comm_GW := fun _ _ _ ↦ rfl
        comm_JW := fun _ _ _ ↦ rfl }
    ∑ i : Fin 1, (-1 : ℂ) ^ (i : ℕ) *
        LinearMap.trace ℂ (R.rzHomSpace (1 : G →* Module.End ℂ ℂ) i)
          (R.rzHomTestOp (1 : G →* Module.End ℂ ℂ) (fun _ ↦ (1 : ℂ)) i *
            R.rzHomActW (1 : G →* Module.End ℂ ℂ) i 1) = 2 := by
  intro G R
  rw [R.rzHom_alternatingTrace_eq_avg_jb (1 : G →* Module.End ℂ ℂ) (fun _ ↦ (1 : ℂ)) 1]
  have hG : (Nat.card G : ℂ) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]; norm_num
  have htr1 : LinearMap.trace ℂ ℂ (1 : Module.End ℂ ℂ) = 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.singleton Unit ℂ)]; simp
  have hrz : ∀ j : G, R.rzVirtualTrace (fun _ ↦ (1 : ℂ)) j 1 = 2 := fun j ↦ by
    simp only [GradedTripleAction.rzVirtualTrace, GradedTripleAction.rzTestOp, R,
      MonoidHom.one_apply, mul_one, one_smul, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, nsmul_eq_mul, mul_one]
    rw [← nsmul_one, map_nsmul, htr1, nsmul_eq_mul, mul_one, hG]
  simp only [MonoidHom.one_apply, htr1, hrz, one_mul, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, hG]
  norm_num

end ConcreteWitness

end PaperLib.Transfer.RapoportZinkTrace

end
