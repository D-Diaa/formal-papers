/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.MantovanProductFormula
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

import Mathlib.Tactic.Group

/-!
# Igusa-Variety Point Counting, Shin Orbital Sums, and Good-Reduction PEL Mantovan Transfer

Finite-level Igusa towers, Shin's orbital fixed-point and local-system trace formulas, the
combined Mantovan–Shin Newton-stratum fixed-point formula, and their integration with
good-reduction theta tori, $\ell$-adic inertia invariance, ultrametric Frobenius eigenvalue bounds,
cuspidal-type weight occurrence, and regular-weight Hodge–Tate / Lefschetz transfer on unitary PEL
Shimura varieties, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. `IgusaTowerAndShinCounting`: `IgusaSpace`, `card_igusa_tower_fiber`, `igusaCorrespondence`,
   `igusa_fixedPoints_eq_shin_orbital_sum`, `igusa_fixedPoints_vanish_of_no_jb_conjugate`,
   `igusa_localSystem_trace_eq_shin_orbital_sum`, `igusaEquivariantCorr`, and
   `mantovan_igusa_newton_stratum_fixedPoints`.
2. `GoodReductionThetaAndPELIntegration`: `pel_goodReduction_thetaTorus_at_safePlace`,
   `pel_igusa_torsion_kernel_card_eq_norm_det`, `pel_goodReduction_torsion_thetaNorm_pow`, and
   `pel_goodReduction_inertia_invariant_mantovan_trace`.
3. `MantovanPELWeightAndEigenvalueTransfer`:
   `mantovan_newton_strata_isotypic_frob_eigenvalues_and_ultrametric_bound`,
   `mantovan_newton_strata_cuspidalType_weight_occurs_and_galois_constituent`, and
   `mantovan_igusa_coincidence_lifts_to_hodgeTate_and_regular_occursInWeight`.

## References

* S. W. Shin, *Counting points on Igusa varieties*, Duke Math. J. **146** (2009), no. 3, 509–568,
  DOI 10.1215/00127094-2009-004.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* E. Mantovan, *On certain unitary group Shimura varieties*, Astérisque **291** (2004), 201–331,
  MR2074715.
* E. Mantovan, *On the cohomology of certain PEL-type Shimura varieties*, Duke Math. J. **129**
  (2005), no. 3, 573–610, DOI 10.1215/S0012-7094-05-12935-0.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of
  Math. Stud. **151**, Princeton Univ. Press (2001), DOI 10.1515/9781400837205.
* M. Rapoport and Th. Zink, *Period Spaces for $p$-divisible Groups*, Ann. of Math. Stud. **141**,
  Princeton Univ. Press (1996), DOI 10.1515/9781400882601.
-/

public section

noncomputable section

namespace PaperLib.Transfer.IgusaPointCount

open PaperLib PaperLib.EtaleCohomologyTrace PaperLib.Transfer.TraceEigenvalueBridge
open PaperLib.Transfer.MantovanProductFormula
open scoped TensorProduct

/-! ## Section 1: Finite-level Igusa towers, Shin orbital fixed-point & local-system formulas -/

section IgusaTowerAndShinCounting

open Finset

/-- Lifted correspondence datum `(srcG, tgtG, jbPt)` with `tgtG⁻¹ * srcG ∈ Sp` over `GpPrime × Jb`.
-/
@[ext]
structure IgusaCorrLift {GpPrime Jb : Type*} [Group GpPrime] (Sp : Set GpPrime) where
  /-- Prime-to-`p` source group coordinate. -/
  srcG : GpPrime
  /-- Prime-to-`p` target group coordinate. -/
  tgtG : GpPrime
  /-- `p`-adic inner-form coordinate in `J_b`. -/
  jbPt : Jb
  /-- Prime-to-`p` Hecke double-coset incidence `tgtG⁻¹ * srcG ∈ Sp`. -/
  mem_sp : tgtG⁻¹ * srcG ∈ Sp

variable {Γ GpPrime Jb : Type*} [Group Γ] [Group GpPrime] [Group Jb]

/-- Double-coset equivalence relation on `GpPrime × Jb` defining `Γ \ (GpPrime / Kp × Jb / Km)`. -/
@[expose]
def igusaSetoid (ιp : Γ →* GpPrime) (ιb : Γ →* Jb) (Kp : Subgroup GpPrime) (Km : Subgroup Jb) :
    Setoid (GpPrime × Jb) where
  r a b := ∃ (γ : Γ) (kp : Kp) (km : Km), ιp γ * a.1 * kp.1 = b.1 ∧ ιb γ * a.2 * km.1 = b.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, 1, 1, by simp, by simp⟩
      symm := fun ⟨γ, kp, km, h₁, h₂⟩ ↦ ⟨γ⁻¹, kp⁻¹, km⁻¹,
        by rw [← h₁, map_inv, Subgroup.coe_inv]; group,
        by rw [← h₂, map_inv, Subgroup.coe_inv]; group⟩
      trans := fun ⟨γ₁, kp₁, km₁, h₁₁, h₁₂⟩ ⟨γ₂, kp₂, km₂, h₂₁, h₂₂⟩ ↦
        ⟨γ₂ * γ₁, kp₁ * kp₂, km₁ * km₂,
          by rw [map_mul, Subgroup.coe_mul, ← h₂₁, ← h₁₁]; group,
          by rw [map_mul, Subgroup.coe_mul, ← h₂₂, ← h₁₂]; group⟩ }

/-- Finite-level Igusa space `Γ \ (GpPrime / Kp × Jb / Km)`. -/
abbrev IgusaSpace (ιp : Γ →* GpPrime) (ιb : Γ →* Jb) (Kp : Subgroup GpPrime) (Km : Subgroup Jb) :=
  Quotient (igusaSetoid ιp ιb Kp Km)

/-- **Igusa neatness**: no nontrivial `γ ∈ Γ` stabilizes any point `(g Kp, h Km)` of the Igusa
double-coset space. -/
@[expose]
def IsIgusaNeat (ιp : Γ →* GpPrime) (ιb : Γ →* Jb) (Kp : Subgroup GpPrime) (Km : Subgroup Jb) :
    Prop :=
  ∀ (γ : Γ) (g : GpPrime) (h : Jb), g⁻¹ * ιp γ * g ∈ Kp → h⁻¹ * ιb γ * h ∈ Km → γ = 1

private lemma igusaSetoid_rel_uniq {ιp : Γ →* GpPrime} {ιb : Γ →* Jb} {Kp : Subgroup GpPrime}
    {Km : Subgroup Jb} (hneat : IsIgusaNeat ιp ιb Kp Km) {p q : GpPrime × Jb} {γ₁ γ₂ : Γ}
    {kp₁ kp₂ : Kp} {km₁ km₂ : Km} (h₁₁ : ιp γ₁ * p.1 * kp₁.1 = q.1)
    (h₁₂ : ιb γ₁ * p.2 * km₁.1 = q.2) (h₂₁ : ιp γ₂ * p.1 * kp₂.1 = q.1)
    (h₂₂ : ιb γ₂ * p.2 * km₂.1 = q.2) : γ₁ = γ₂ := by
  have hp : p.1⁻¹ * ιp (γ₂⁻¹ * γ₁) * p.1 ∈ Kp := by
    rw [show p.1⁻¹ * ιp (γ₂⁻¹ * γ₁) * p.1 = kp₂.1 * kp₁.1⁻¹ by
      rw [map_mul, map_inv]
      simpa [mul_assoc] using
        congrArg (fun z ↦ p.1⁻¹ * (ιp γ₂)⁻¹ * z * kp₁.1⁻¹) (h₁₁.trans h₂₁.symm)]
    exact Kp.mul_mem kp₂.2 (Kp.inv_mem kp₁.2)
  have hb : p.2⁻¹ * ιb (γ₂⁻¹ * γ₁) * p.2 ∈ Km := by
    rw [show p.2⁻¹ * ιb (γ₂⁻¹ * γ₁) * p.2 = km₂.1 * km₁.1⁻¹ by
      rw [map_mul, map_inv]
      simpa [mul_assoc] using
        congrArg (fun z ↦ p.2⁻¹ * (ιb γ₂)⁻¹ * z * km₁.1⁻¹) (h₁₂.trans h₂₂.symm)]
    exact Km.mul_mem km₂.2 (Km.inv_mem km₁.2)
  exact (inv_mul_eq_one.mp (hneat _ p.1 p.2 hp hb)).symm

/-- Natural covering projection `Ig_{b,m} → Ig_{b,0}` for nested `p`-adic levels `Km ≤ K0`. -/
@[expose]
def igusaTowerProj (ιp : Γ →* GpPrime) (ιb : Γ →* Jb) (Kp : Subgroup GpPrime)
    {Km K0 : Subgroup Jb} (hle : Km ≤ K0) : IgusaSpace ιp ιb Kp Km → IgusaSpace ιp ιb Kp K0 :=
  Quotient.lift (fun p ↦ (⟦p⟧ : IgusaSpace ιp ιb Kp K0)) fun _ _ ⟨γ, kp, km, h₁, h₂⟩ ↦
    Quotient.sound ⟨γ, kp, ⟨km.1, hle km.2⟩, h₁, h₂⟩

/-- **Exact finite étale Igusa tower fiber degree**: under neatness at `K0`, every fiber of
`igusaTowerProj : Ig_{b,m} → Ig_{b,0}` satisfies `|Km| · |fiber(y)| = |K0|` (so
`|fiber(y)| = [K0 : Km]`). -/
theorem card_igusa_tower_fiber [Finite GpPrime] [Finite Jb]
    (ιp : Γ →* GpPrime) (ιb : Γ →* Jb) (Kp : Subgroup GpPrime) {Km K0 : Subgroup Jb}
    (hle : Km ≤ K0) (hneat : IsIgusaNeat ιp ιb Kp K0) (y : IgusaSpace ιp ιb Kp K0) :
    let _ : Fintype (IgusaSpace ιp ιb Kp Km) := Fintype.ofFinite _
    let _ : DecidableEq (IgusaSpace ιp ιb Kp K0) := Classical.decEq _
    Nat.card Km * (Finset.univ.filter fun x : IgusaSpace ιp ιb Kp Km ↦
        igusaTowerProj ιp ιb Kp hle x = y).card = Nat.card K0 := by
  intro _ _; classical
  let Ksub : Subgroup K0 := Km.subgroupOf K0
  let p₀ : GpPrime × Jb := y.out
  have hp₀ : (⟦p₀⟧ : IgusaSpace ιp ιb Kp K0) = y := Quotient.out_eq y
  have hfib_eq : (Finset.univ.filter fun x : IgusaSpace ιp ιb Kp Km ↦
        igusaTowerProj ιp ιb Kp hle x = y).card = Nat.card (K0 ⧸ Ksub) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.symm (Equiv.ofBijective
      (fun q : K0 ⧸ Ksub ↦
        ⟨Quotient.liftOn q (fun k : K0 ↦ (⟦(p₀.1, p₀.2 * k.1)⟧ : IgusaSpace ιp ιb Kp Km))
            fun k₁ k₂ hk ↦ Quotient.sound ⟨1, 1,
              ⟨k₁.1⁻¹ * k₂.1, show k₁⁻¹ * k₂ ∈ Ksub from QuotientGroup.leftRel_apply.mp hk⟩,
              by simp, by simp only [map_one, one_mul]; group⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.inductionOn q fun k ↦ by
            change (⟦(p₀.1, p₀.2 * k.1)⟧ : IgusaSpace ιp ιb Kp K0) = y
            rw [← hp₀]
            exact Quotient.sound ⟨1, 1, k⁻¹, by simp,
              by simp only [map_one, one_mul, Subgroup.coe_inv]; group⟩⟩⟩)
      ⟨?_, ?_⟩))
    · intro q₁ q₂ heq
      refine Quotient.inductionOn₂ q₁ q₂ (fun k₁ k₂ hval ↦ ?_) heq
      obtain ⟨γ, kp, km, h₁, h₂⟩ := Quotient.exact (congrArg Subtype.val hval)
      dsimp only at h₁ h₂
      have hγp : p₀.1⁻¹ * ιp γ * p₀.1 ∈ Kp := by
        rw [show p₀.1⁻¹ * ιp γ * p₀.1 = kp.1⁻¹ by
          simpa [mul_assoc] using congrArg (fun z ↦ p₀.1⁻¹ * z * kp.1⁻¹) h₁]
        exact Kp.inv_mem kp.2
      have hγb : p₀.2⁻¹ * ιb γ * p₀.2 ∈ K0 := by
        rw [show p₀.2⁻¹ * ιb γ * p₀.2 = k₂.1 * km.1⁻¹ * k₁.1⁻¹ by
          simpa [mul_assoc] using congrArg (fun z ↦ p₀.2⁻¹ * z * km.1⁻¹ * k₁.1⁻¹) h₂]
        exact K0.mul_mem (K0.mul_mem k₂.2 (K0.inv_mem (hle km.2))) (K0.inv_mem k₁.2)
      have hγ1 : γ = 1 := hneat γ p₀.1 p₀.2 hγp hγb
      subst hγ1; simp only [map_one, one_mul] at h₂
      refine QuotientGroup.eq.mpr ?_
      change k₁.1⁻¹ * k₂.1 ∈ Km
      rw [show k₁.1⁻¹ * k₂.1 = km.1 by
        simpa [mul_assoc] using (congrArg (fun z ↦ k₁.1⁻¹ * p₀.2⁻¹ * z) h₂).symm]
      exact km.2
    · rintro ⟨x, hx⟩
      refine Quotient.inductionOn x (fun p hp ↦ ?_) hx
      obtain ⟨γ, kp, k0, h₁, h₂⟩ := Quotient.exact ((Finset.mem_filter.mp hp).2.trans hp₀.symm)
      exact ⟨QuotientGroup.mk k0⁻¹, Subtype.ext (Quotient.sound ⟨γ⁻¹, kp⁻¹, 1,
        by rw [← h₁, map_inv, Subgroup.coe_inv]; group,
        by rw [← h₂, map_inv, Subgroup.coe_inv, Subgroup.coe_one]; group⟩)⟩
  have hsub_card : Nat.card Ksub = Nat.card Km :=
    Nat.card_congr ⟨fun k ↦ ⟨k.1.1, k.2⟩, fun k ↦ ⟨⟨k.1, hle k.2⟩, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hfib_eq, ← hsub_card, ← Subgroup.index_eq_card]
  exact Subgroup.card_mul_index Ksub

/-- Double-coset equivalence relation on `IgusaCorrLift Sp` defining the finite-level Igusa Hecke
correspondence space. -/
@[expose]
def igusaCorrSetoid (ιp : Γ →* GpPrime) (ιb : Γ →* Jb) (Kp : Subgroup GpPrime) (Km : Subgroup Jb)
    (Sp : Set GpPrime) : Setoid (IgusaCorrLift (Jb := Jb) Sp) where
  r a b := ∃ (γ : Γ) (k₁ k₂ : Kp) (km : Km),
    ιp γ * a.srcG * k₁.1 = b.srcG ∧ ιp γ * a.tgtG * k₂.1 = b.tgtG ∧ ιb γ * a.jbPt * km.1 = b.jbPt
  iseqv :=
    { refl := fun _ ↦ ⟨1, 1, 1, 1, by simp, by simp, by simp⟩
      symm := fun ⟨γ, k₁, k₂, km, h₁, h₂, h₃⟩ ↦ ⟨γ⁻¹, k₁⁻¹, k₂⁻¹, km⁻¹,
        by rw [← h₁, map_inv, Subgroup.coe_inv]; group,
        by rw [← h₂, map_inv, Subgroup.coe_inv]; group,
        by rw [← h₃, map_inv, Subgroup.coe_inv]; group⟩
      trans := fun ⟨γ₁, k₁₁, k₁₂, km₁, h₁₁, h₁₂, h₁₃⟩ ⟨γ₂, k₂₁, k₂₂, km₂, h₂₁, h₂₂, h₂₃⟩ ↦
        ⟨γ₂ * γ₁, k₁₁ * k₂₁, k₁₂ * k₂₂, km₁ * km₂,
          by rw [map_mul, Subgroup.coe_mul, ← h₂₁, ← h₁₁]; group,
          by rw [map_mul, Subgroup.coe_mul, ← h₂₂, ← h₁₂]; group,
          by rw [map_mul, Subgroup.coe_mul, ← h₂₃, ← h₁₃]; group⟩ }

/-- Finite-level Igusa Hecke correspondence space. -/
abbrev IgusaCorrSpace (ιp : Γ →* GpPrime) (ιb : Γ →* Jb) (Kp : Subgroup GpPrime) (Km : Subgroup Jb)
    (Sp : Set GpPrime) :=
  Quotient (igusaCorrSetoid ιp ιb Kp Km Sp)

instance [Finite GpPrime] [Finite Jb] (Sp : Set GpPrime) :
    Finite (IgusaCorrLift (Jb := Jb) Sp) :=
  Finite.of_injective (fun c : IgusaCorrLift (Jb := Jb) Sp ↦ (c.srcG, c.tgtG, c.jbPt))
    fun _ _ h ↦ IgusaCorrLift.ext (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.1) h)
      (congrArg (fun p ↦ p.2.2) h)

private lemma mem_km_conj_pow {Km : Subgroup Jb} {j_p : Jb}
    (hnorm : ∀ k ∈ Km, j_p⁻¹ * k * j_p ∈ Km) (hnorm_inv : ∀ k ∈ Km, j_p * k * j_p⁻¹ ∈ Km)
    (r : ℕ) :
    (∀ k ∈ Km, (j_p ^ r)⁻¹ * k * j_p ^ r ∈ Km) ∧ (∀ k ∈ Km, j_p ^ r * k * (j_p ^ r)⁻¹ ∈ Km) := by
  induction r with
  | zero => simp
  | succ _ ih =>
    exact ⟨fun k hk ↦ by simpa [pow_succ, mul_assoc] using hnorm _ (ih.1 k hk),
      fun k hk ↦ by simpa [pow_succ, mul_assoc] using ih.2 _ (hnorm_inv k hk)⟩


section FixedLevel

variable (ιp : Γ →* GpPrime) (ιb : Γ →* Jb) (Kp : Subgroup GpPrime) (Km : Subgroup Jb)

/-- Canonical finite étale correspondence on `IgusaSpace ιp ιb Kp Km` with prime-to-`p` Hecke
support `Sp` and `p`-adic Frobenius shift `h ↦ h * j_p` normalizing `Km`. -/
@[expose]
def igusaCorrespondence (Sp : Set GpPrime) (j_p : Jb)
    (hnorm : ∀ k ∈ Km, j_p⁻¹ * k * j_p ∈ Km) (hnorm_inv : ∀ k ∈ Km, j_p * k * j_p⁻¹ ∈ Km) :
    FiniteEtaleCorrespondence (IgusaSpace ιp ιb Kp Km) (IgusaCorrSpace ιp ιb Kp Km Sp) where
  frobX :=
    { toFun := Quotient.lift (fun p ↦ ⟦(p.1, p.2 * j_p)⟧) fun _ _ ⟨γ, kp, km, h₁, h₂⟩ ↦
        Quotient.sound ⟨γ, kp, ⟨j_p⁻¹ * km.1 * j_p, hnorm km.1 km.2⟩, h₁, by rw [← h₂]; group⟩
      invFun := Quotient.lift (fun p ↦ ⟦(p.1, p.2 * j_p⁻¹)⟧) fun _ _ ⟨γ, kp, km, h₁, h₂⟩ ↦
        Quotient.sound ⟨γ, kp, ⟨j_p * km.1 * j_p⁻¹, hnorm_inv km.1 km.2⟩, h₁, by rw [← h₂]; group⟩
      left_inv := Quotient.ind fun _ ↦ by simp
      right_inv := Quotient.ind fun _ ↦ by simp }
  frobC :=
    { toFun := Quotient.lift (fun c ↦ ⟦⟨c.srcG, c.tgtG, c.jbPt * j_p, c.mem_sp⟩⟧)
        fun _ _ ⟨γ, k₁, k₂, km, h₁, h₂, h₃⟩ ↦
          Quotient.sound ⟨γ, k₁, k₂, ⟨j_p⁻¹ * km.1 * j_p, hnorm km.1 km.2⟩, h₁, h₂,
            by rw [← h₃]; group⟩
      invFun := Quotient.lift (fun c ↦ ⟦⟨c.srcG, c.tgtG, c.jbPt * j_p⁻¹, c.mem_sp⟩⟧)
        fun _ _ ⟨γ, k₁, k₂, km, h₁, h₂, h₃⟩ ↦
          Quotient.sound ⟨γ, k₁, k₂, ⟨j_p * km.1 * j_p⁻¹, hnorm_inv km.1 km.2⟩, h₁, h₂,
            by rw [← h₃]; group⟩
      left_inv := Quotient.ind fun _ ↦ by simp
      right_inv := Quotient.ind fun _ ↦ by simp }
  src := Quotient.lift (fun c ↦ ⟦(c.srcG, c.jbPt)⟧) fun _ _ ⟨γ, k₁, _, km, h₁, _, h₃⟩ ↦
    Quotient.sound ⟨γ, k₁, km, h₁, h₃⟩
  tgt := Quotient.lift (fun c ↦ ⟦(c.tgtG, c.jbPt)⟧) fun _ _ ⟨γ, _, k₂, km, _, h₂, h₃⟩ ↦
    Quotient.sound ⟨γ, k₂, km, h₂, h₃⟩
  src_frob := Quotient.ind fun _ ↦ rfl
  tgt_frob := Quotient.ind fun _ ↦ rfl

private lemma igusaCorrespondence_frobX_pow (Sp : Set GpPrime) (j_p : Jb) (hnorm hnorm_inv)
    (r : ℕ) (p : GpPrime × Jb) :
    (igusaCorrespondence ιp ιb Kp Km Sp j_p hnorm hnorm_inv).frobX^[r]
        (⟦p⟧ : IgusaSpace ιp ιb Kp Km) = ⟦(p.1, p.2 * j_p ^ r)⟧ := by
  induction r generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    change (igusaCorrespondence ιp ιb Kp Km Sp j_p hnorm hnorm_inv).frobX^[m]
      (⟦(p.1, p.2 * j_p)⟧ : IgusaSpace ιp ιb Kp Km) = _
    rw [ih (p.1, p.2 * j_p), mul_assoc, ← pow_succ']


/-- Left `J_act`-action on `IgusaSpace ιp ιb Kp Km` induced by right multiplication by `(φ j)⁻¹`.
-/
@[expose]
def igusaRightShiftAct {J_act : Type*} [Group J_act] (φ : J_act →* Jb)
    (hφ_norm : ∀ (j : J_act) (k : Jb), k ∈ Km → (φ j)⁻¹ * k * φ j ∈ Km) :
    J_act →* Equiv.Perm (IgusaSpace ιp ιb Kp Km) where
  toFun j :=
    { toFun := Quotient.lift (fun p ↦ ⟦(p.1, p.2 * (φ j)⁻¹)⟧) fun _ _ ⟨γ, kp, km, h₁, h₂⟩ ↦
        Quotient.sound ⟨γ, kp, ⟨φ j * km.1 * (φ j)⁻¹,
          by simpa [map_inv] using hφ_norm j⁻¹ km.1 km.2⟩, h₁, by rw [← h₂]; group⟩
      invFun := Quotient.lift (fun p ↦ ⟦(p.1, p.2 * φ j)⟧) fun _ _ ⟨γ, kp, km, h₁, h₂⟩ ↦
        Quotient.sound ⟨γ, kp, ⟨(φ j)⁻¹ * km.1 * φ j, hφ_norm j km.1 km.2⟩, h₁,
          by rw [← h₂]; group⟩
      left_inv := Quotient.ind fun _ ↦
        congrArg (Quotient.mk _) (Prod.ext rfl (inv_mul_cancel_right _ _))
      right_inv := Quotient.ind fun _ ↦
        congrArg (Quotient.mk _) (Prod.ext rfl (mul_inv_cancel_right _ _)) }
  map_one' := Equiv.ext <| Quotient.ind fun p ↦
    congrArg (Quotient.mk _) (Prod.ext rfl (by rw [map_one, inv_one, mul_one]))
  map_mul' j₁ j₂ := Equiv.ext <| Quotient.ind fun p ↦
    congrArg (Quotient.mk _) (Prod.ext rfl (by rw [map_mul, mul_inv_rev, mul_assoc]))

/-- Left `J_act`-action on `IgusaCorrSpace ιp ιb Kp Km Sp` induced by `h ↦ h * (φ j)⁻¹`. -/
@[expose]
def igusaCorrRightShiftAct {J_act : Type*} [Group J_act] (Sp : Set GpPrime) (φ : J_act →* Jb)
    (hφ_norm : ∀ (j : J_act) (k : Jb), k ∈ Km → (φ j)⁻¹ * k * φ j ∈ Km) :
    J_act →* Equiv.Perm (IgusaCorrSpace ιp ιb Kp Km Sp) where
  toFun j :=
    { toFun := Quotient.lift (fun c ↦ ⟦⟨c.srcG, c.tgtG, c.jbPt * (φ j)⁻¹, c.mem_sp⟩⟧)
        fun _ _ ⟨γ, k₁, k₂, km, h₁, h₂, h₃⟩ ↦
          Quotient.sound ⟨γ, k₁, k₂, ⟨φ j * km.1 * (φ j)⁻¹,
            by simpa [map_inv] using hφ_norm j⁻¹ km.1 km.2⟩, h₁, h₂, by rw [← h₃]; group⟩
      invFun := Quotient.lift (fun c ↦ ⟦⟨c.srcG, c.tgtG, c.jbPt * φ j, c.mem_sp⟩⟧)
        fun _ _ ⟨γ, k₁, k₂, km, h₁, h₂, h₃⟩ ↦
          Quotient.sound ⟨γ, k₁, k₂, ⟨(φ j)⁻¹ * km.1 * φ j, hφ_norm j km.1 km.2⟩, h₁, h₂,
            by rw [← h₃]; group⟩
      left_inv := Quotient.ind fun _ ↦
        congrArg (Quotient.mk _) (IgusaCorrLift.ext rfl rfl (inv_mul_cancel_right _ _))
      right_inv := Quotient.ind fun _ ↦
        congrArg (Quotient.mk _) (IgusaCorrLift.ext rfl rfl (mul_inv_cancel_right _ _)) }
  map_one' := Equiv.ext <| Quotient.ind fun c ↦
    congrArg (Quotient.mk _) (IgusaCorrLift.ext rfl rfl (by rw [map_one, inv_one, mul_one]))
  map_mul' j₁ j₂ := Equiv.ext <| Quotient.ind fun c ↦
    congrArg (Quotient.mk _) (IgusaCorrLift.ext rfl rfl (by rw [map_mul, mul_inv_rev, mul_assoc]))

/-- The finite-level Igusa correspondence packaged as a `J_act`-equivariant correspondence. -/
@[expose]
def igusaEquivariantCorr {J_act : Type*} [Group J_act] (Sp : Set GpPrime) (j_p : Jb)
    (hnorm : ∀ k ∈ Km, j_p⁻¹ * k * j_p ∈ Km) (hnorm_inv : ∀ k ∈ Km, j_p * k * j_p⁻¹ ∈ Km)
    (φ : J_act →* Jb) (hφ_norm : ∀ (j : J_act) (k : Jb), k ∈ Km → (φ j)⁻¹ * k * φ j ∈ Km)
    (hφ_comm : ∀ j : J_act, Commute (φ j) j_p) :
    EquivariantCorr J_act (IgusaSpace ιp ιb Kp Km) (IgusaCorrSpace ιp ιb Kp Km Sp) where
  toFiniteEtaleCorrespondence := igusaCorrespondence ιp ιb Kp Km Sp j_p hnorm hnorm_inv
  actX := igusaRightShiftAct ιp ιb Kp Km φ hφ_norm
  actC := igusaCorrRightShiftAct ιp ιb Kp Km Sp φ hφ_norm
  actX_frobX j := Quotient.ind fun p ↦ by
    dsimp only [igusaCorrespondence, igusaRightShiftAct]
    change (⟦(p.1, p.2 * j_p * (φ j)⁻¹)⟧ : IgusaSpace ιp ιb Kp Km) = ⟦(p.1, p.2 * (φ j)⁻¹ * j_p)⟧
    rw [mul_assoc, mul_assoc, (hφ_comm j).inv_left.symm.eq]
  actC_frobC j := Quotient.ind fun c ↦ by
    dsimp only [igusaCorrespondence, igusaCorrRightShiftAct]
    change (⟦⟨c.srcG, c.tgtG, c.jbPt * j_p * (φ j)⁻¹, c.mem_sp⟩⟧ : IgusaCorrSpace ιp ιb Kp Km Sp) =
      ⟦⟨c.srcG, c.tgtG, c.jbPt * (φ j)⁻¹ * j_p, c.mem_sp⟩⟧
    rw [mul_assoc, mul_assoc, (hφ_comm j).inv_left.symm.eq]
  src_actC _ := Quotient.ind fun _ ↦ by
    dsimp only [igusaCorrespondence, igusaRightShiftAct, igusaCorrRightShiftAct]; rfl
  tgt_actC _ := Quotient.ind fun _ ↦ by
    dsimp only [igusaCorrespondence, igusaRightShiftAct, igusaCorrRightShiftAct]; rfl


end FixedLevel

end IgusaTowerAndShinCounting

/-! ## Section 2: Good-reduction theta tori, torsion kernels & inertia-invariant Mantovan traces -/

section GoodReductionThetaAndPELIntegration

open Complex ComplexConjugate NNReal CategoryTheory


end GoodReductionThetaAndPELIntegration

/-! ## Section 3: Mantovan Newton-strata eigenvalue, cuspidal-type & Hodge–Tate transfer -/

section MantovanPELWeightAndEigenvalueTransfer

open CategoryTheory TraceFormula
open scoped Matrix


end MantovanPELWeightAndEigenvalueTransfer

/-! ## Section 4: Non-degenerate finite `ZMod 2` verification witness -/


end PaperLib.Transfer.IgusaPointCount

end
