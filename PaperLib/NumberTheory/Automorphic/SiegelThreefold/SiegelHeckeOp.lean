/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Coset Hecke Operators on $S_{(k_1, k_2)}(\Gamma)$ and Fundamental-Domain Lifting

Constructs the canonical double-coset Hecke operator `doubleCosetHecke` on holomorphic genus-$2$
Siegel cusp forms, proves representative independence, double-coset invariance, preservation of
`PetSiegelCuspSpace`, scalar-weight specialization ($k_1 = k_2 = k$), and the fundamental-domain
lifting theorems (`isFundamentalDomain_liftedDomain` and `isFundamentalDomain_smul_sympInv`)
powering exact analytic Petersson adjointness in `SiegelHeckeAdjoint`.

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, Chapters 3--4.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983, Chapter IV.
-/

public section

noncomputable section

open Matrix Subgroup MeasureTheory
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset
open scoped BigOperators MatrixGroups Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeOp

/-! ### 1. Canonical Double-Coset Hecke Operator and Preservation of Cusp Forms -/

section DoubleCosetOperator

/-- Canonical double-coset Hecke operator
$(T(g) F)(Z) = \sum_{q \in \Gamma \⧸ \Gamma_g} (F \mid_w g a_q^{-1})(Z)$
for a finite-index double coset $\Gamma g \Gamma$. -/
@[expose]
def doubleCosetHecke (Γ : Subgroup (GSp4Pos ℝ)) (k₁ k₂ : ℕ) (g : GSp4Pos ℝ)
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    (F : SiegelUpperHalf → SymPow2 (k₁ - k₂)) :
    SiegelUpperHalf → SymPow2 (k₁ - k₂) :=
  fun Z ↦ ∑ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
    siegelSlash k₁ k₂ F (g * (Quotient.out q).1⁻¹) Z

@[simp] theorem doubleCosetHecke_apply (Γ : Subgroup (GSp4Pos ℝ)) (k₁ k₂ : ℕ) (g : GSp4Pos ℝ)
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    (F : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (Z : SiegelUpperHalf) :
    doubleCosetHecke Γ k₁ k₂ g F Z =
      ∑ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
        siegelSlash k₁ k₂ F (g * (Quotient.out q).1⁻¹) Z := rfl

theorem siegelSlash_finset_sum {ι : Type*} (s : Finset ι) (k₁ k₂ : ℕ)
    (f : ι → SiegelUpperHalf → SymPow2 (k₁ - k₂)) (g : GSp4Pos ℝ) :
    siegelSlash k₁ k₂ (fun Z ↦ ∑ i ∈ s, f i Z) g =
      fun Z ↦ ∑ i ∈ s, siegelSlash k₁ k₂ (f i) g Z := by
  induction s using Finset.cons_induction with
  | empty =>
    funext Z
    exact congrFun (siegelSlash_zero k₁ k₂ g) Z
  | cons a s ha ih =>
    have hfn : (fun Z ↦ ∑ i ∈ Finset.cons a s ha, f i Z) =
        f a + fun Z ↦ ∑ i ∈ s, f i Z := by
      funext Z; simp [Finset.sum_cons]
    rw [hfn, siegelSlash_add, ih]
    funext Z; simp [Finset.sum_cons]

theorem doubleCosetHecke_term_eq_of_mk_eq {Γ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ}
    {g : GSp4Pos ℝ} {F : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : ∀ γ ∈ Γ, siegelSlash k₁ k₂ F γ = F) {a b : Γ}
    (hab : QuotientGroup.mk (s := (gammaConjInter Γ g).subgroupOf Γ) a =
      QuotientGroup.mk (s := (gammaConjInter Γ g).subgroupOf Γ) b) :
    siegelSlash k₁ k₂ F (g * a.1⁻¹) = siegelSlash k₁ k₂ F (g * b.1⁻¹) := by
  rw [QuotientGroup.eq] at hab
  have hconj : g * (a.1⁻¹ * b.1) * g⁻¹ ∈ Γ := (mem_gammaConjInter_iff.mp hab).2
  have hrew : g * a.1⁻¹ = (g * (a.1⁻¹ * b.1) * g⁻¹) * (g * b.1⁻¹) := by group
  rw [hrew, ← siegelSlash_mul, hF _ hconj]

/-- Representative independence: `doubleCosetHecke` agrees with the sum over any section
`s : (Γ ⧸ Γ_g) → Γ`. -/
theorem doubleCosetHecke_eq_sum_section {Γ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ} {g : GSp4Pos ℝ}
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    {F : SiegelUpperHalf → SymPow2 (k₁ - k₂)} (hF : ∀ γ ∈ Γ, siegelSlash k₁ k₂ F γ = F)
    (s : (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ) → Γ)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    doubleCosetHecke Γ k₁ k₂ g F =
      fun Z ↦ ∑ q, siegelSlash k₁ k₂ F (g * (s q).1⁻¹) Z := by
  funext Z
  rw [doubleCosetHecke]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hterm := doubleCosetHecke_term_eq_of_mk_eq hF ((Quotient.out_eq q).trans (hs q).symm)
  exact congrFun hterm Z

/-- Equality with any complete system of right-coset representatives of $\Gamma g \Gamma$. -/
theorem doubleCosetHecke_eq_sum_reps {Γ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ} {g : GSp4Pos ℝ}
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    {F : SiegelUpperHalf → SymPow2 (k₁ - k₂)} (hF : ∀ γ ∈ Γ, siegelSlash k₁ k₂ F γ = F)
    {ι : Type*} [Fintype ι] (reps : ι → GSp4Pos ℝ)
    (hmem : ∀ i, ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ * g * γ₂ = reps i)
    (hdisj : ∀ i j, reps i * (reps j)⁻¹ ∈ Γ → i = j)
    (hexh : ∀ γ ∈ Γ, ∃ i, g * γ * (reps i)⁻¹ ∈ Γ) :
    doubleCosetHecke Γ k₁ k₂ g F = fun Z ↦ ∑ i : ι, siegelSlash k₁ k₂ F (reps i) Z := by
  let H := (gammaConjInter Γ g).subgroupOf Γ
  choose γ₁ hγ₁ γ₂ hγ₂ hfac using hmem
  let toQ : ι → (Γ ⧸ H) := fun i ↦ QuotientGroup.mk ⟨(γ₂ i)⁻¹, Γ.inv_mem (hγ₂ i)⟩
  have hbij : Function.Bijective toQ := by
    constructor
    · intro i j hij
      rw [QuotientGroup.eq] at hij
      have hgi : g * (γ₂ i * (γ₂ j)⁻¹) * g⁻¹ ∈ Γ := by
        have h := (mem_gammaConjInter_iff.mp hij).2
        simpa [mul_assoc] using h
      refine hdisj i j ?_
      rw [← hfac i, ← hfac j]
      have hrew : γ₁ i * g * γ₂ i * (γ₁ j * g * γ₂ j)⁻¹ =
          γ₁ i * (g * (γ₂ i * (γ₂ j)⁻¹) * g⁻¹) * (γ₁ j)⁻¹ := by group
      rw [hrew]; exact Γ.mul_mem (Γ.mul_mem (hγ₁ i) hgi) (Γ.inv_mem (hγ₁ j))
    · intro q
      induction q using QuotientGroup.induction_on with
      | H a =>
        obtain ⟨i, hi⟩ := hexh a.1⁻¹ (Γ.inv_mem a.2)
        refine ⟨i, ?_⟩
        rw [QuotientGroup.eq]
        change ((γ₂ i)⁻¹)⁻¹ * a.1 ∈ gammaConjInter Γ g
        rw [inv_inv, mem_gammaConjInter_iff]
        refine ⟨Γ.mul_mem (hγ₂ i) a.2, ?_⟩
        have hrew : g * (γ₂ i * a.1) * g⁻¹ = (γ₁ i)⁻¹ * (g * a.1⁻¹ * (reps i)⁻¹)⁻¹ := by
          rw [← hfac i]; group
        rw [hrew]; exact Γ.mul_mem (Γ.inv_mem (hγ₁ i)) (Γ.inv_mem hi)
  let e : ι ≃ (Γ ⧸ H) := Equiv.ofBijective toQ hbij
  funext Z
  rw [doubleCosetHecke, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm := doubleCosetHecke_term_eq_of_mk_eq hF (Quotient.out_eq (e i))
  have hterm' : siegelSlash k₁ k₂ F (g * (Quotient.out (e i)).1⁻¹) Z =
      siegelSlash k₁ k₂ F (g * γ₂ i) Z := by
    have := congrFun hterm Z
    simpa [e, toQ] using this
  rw [hterm']
  conv_rhs => rw [← hfac i, mul_assoc, ← siegelSlash_mul, hF _ (hγ₁ i)]

/-- `doubleCosetHecke` depends only on the double coset $\Gamma g \Gamma$: if
$g' = \gamma_1 g \gamma_2$ with $\gamma_1, \gamma_2 \in \Gamma$, then
$T(g') F = T(g) F$. -/
theorem doubleCosetHecke_eq_of_doubleCoset {Γ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ}
    {g g' : GSp4Pos ℝ}
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    [Fintype (Γ ⧸ (gammaConjInter Γ g').subgroupOf Γ)]
    {γ₁ γ₂ : GSp4Pos ℝ} (hγ₁ : γ₁ ∈ Γ) (hγ₂ : γ₂ ∈ Γ) (heq : γ₁ * g * γ₂ = g')
    {F : SiegelUpperHalf → SymPow2 (k₁ - k₂)} (hF : ∀ γ ∈ Γ, siegelSlash k₁ k₂ F γ = F) :
    doubleCosetHecke Γ k₁ k₂ g' F = doubleCosetHecke Γ k₁ k₂ g F := by
  let Hg := (gammaConjInter Γ g).subgroupOf Γ
  let Hg' := (gammaConjInter Γ g').subgroupOf Γ
  have hconj_iff : ∀ a b : Γ, a⁻¹ * b ∈ Hg' ↔
      (a * ⟨γ₂⁻¹, Γ.inv_mem hγ₂⟩)⁻¹ * (b * ⟨γ₂⁻¹, Γ.inv_mem hγ₂⟩) ∈ Hg := fun a b ↦ by
    simp only [Hg, Hg', Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      mem_gammaConjInter_iff]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨Γ.mul_mem (Γ.inv_mem (Γ.mul_mem a.2 (Γ.inv_mem hγ₂)))
        (Γ.mul_mem b.2 (Γ.inv_mem hγ₂)), ?_⟩
      have hrew : g * ((a.1 * γ₂⁻¹)⁻¹ * (b.1 * γ₂⁻¹)) * g⁻¹ =
          γ₁⁻¹ * (g' * (a.1⁻¹ * b.1) * g'⁻¹) * γ₁ := by rw [← heq]; group
      rw [hrew]; exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ₁) h) hγ₁
    · rintro ⟨_, h⟩
      refine ⟨Γ.mul_mem (Γ.inv_mem a.2) b.2, ?_⟩
      have hrew : g' * (a.1⁻¹ * b.1) * g'⁻¹ =
          γ₁ * (g * ((a.1 * γ₂⁻¹)⁻¹ * (b.1 * γ₂⁻¹)) * g⁻¹) * γ₁⁻¹ := by rw [← heq]; group
      rw [hrew]; exact Γ.mul_mem (Γ.mul_mem hγ₁ h) (Γ.inv_mem hγ₁)
  let toG : (Γ ⧸ Hg') → (Γ ⧸ Hg) :=
    Quotient.lift (fun a : Γ ↦ QuotientGroup.mk (s := Hg) (a * ⟨γ₂⁻¹, Γ.inv_mem hγ₂⟩))
      fun a b hab ↦ by
        change (QuotientGroup.leftRel Hg') a b at hab
        rw [QuotientGroup.leftRel_apply] at hab
        exact QuotientGroup.eq.mpr ((hconj_iff a b).mp hab)
  have hbij : Function.Bijective toG := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using QuotientGroup.induction_on with
      | H a =>
        induction q₂ using QuotientGroup.induction_on with
        | H b =>
          exact QuotientGroup.eq.mpr ((hconj_iff a b).mpr (QuotientGroup.eq.mp h))
    · intro q
      induction q using QuotientGroup.induction_on with
      | H a =>
        refine ⟨QuotientGroup.mk (a * ⟨γ₂, hγ₂⟩), ?_⟩
        change QuotientGroup.mk ((a * ⟨γ₂, hγ₂⟩) * ⟨γ₂⁻¹, Γ.inv_mem hγ₂⟩) = _
        congr 1; apply Subtype.ext; simp [mul_assoc]
  let e : (Γ ⧸ Hg') ≃ (Γ ⧸ Hg) := Equiv.ofBijective toG hbij
  funext Z
  rw [doubleCosetHecke, doubleCosetHecke, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  have hmk : QuotientGroup.mk (s := Hg) (Quotient.out q' * ⟨γ₂⁻¹, Γ.inv_mem hγ₂⟩) = e q' := by
    have := Quotient.out_eq q'
    conv_rhs => rw [← this]
    rfl
  have hterm := doubleCosetHecke_term_eq_of_mk_eq hF ((Quotient.out_eq (e q')).trans hmk.symm)
  rw [congrFun hterm Z]
  have hrew : g' * (Quotient.out q').1⁻¹ =
      γ₁ * (g * (Quotient.out q' * ⟨γ₂⁻¹, Γ.inv_mem hγ₂⟩ : Γ).1⁻¹) := by
    calc
      g' * (Quotient.out q').1⁻¹
          = (γ₁ * g * γ₂) * (Quotient.out q').1⁻¹ :=
            congrArg (· * (Quotient.out q').1⁻¹) heq.symm
      _ = γ₁ * (g * (Quotient.out q' * ⟨γ₂⁻¹, Γ.inv_mem hγ₂⟩ : Γ).1⁻¹) := by
            simp only [Subgroup.coe_mul, _root_.mul_inv_rev, inv_inv, mul_assoc]
  rw [hrew, ← siegelSlash_mul, hF _ hγ₁]

/-- `doubleCosetHecke` preserves the space of holomorphic genus-$2$ Siegel cusp forms. -/
theorem isSiegelCuspForm_doubleCosetHecke {Γ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    (g : GSp4Pos ℝ) [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    {F : SiegelUpperHalf → SymPow2 (k₁ - k₂)} (hF : IsSiegelCuspForm Γ k₁ k₂ F) :
    IsSiegelCuspForm Γ k₁ k₂ (doubleCosetHecke Γ k₁ k₂ g F) := by
  have hbot : ∀ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
      siegelSlash k₁ k₂ F (g * (Quotient.out q).1⁻¹) ∈ PetSiegelCuspSpace ⊥ k₁ k₂ := fun q ↦ by
    have hs := isSiegelCuspForm_slash hk hF (g * (Quotient.out q).1⁻¹)
    refine ⟨hs.1, fun γ hγ ↦ ?_, hs.2.2⟩
    rw [Subgroup.mem_bot.mp hγ]
    exact siegelSlash_one k₁ k₂ _
  have hsumMem : doubleCosetHecke Γ k₁ k₂ g F ∈ PetSiegelCuspSpace ⊥ k₁ k₂ := by
    have heq : doubleCosetHecke Γ k₁ k₂ g F =
        ∑ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
          siegelSlash k₁ k₂ F (g * (Quotient.out q).1⁻¹) := by
      funext Z; simp [doubleCosetHecke]
    rw [heq]
    exact Submodule.sum_mem _ fun q _ ↦ hbot q
  refine ⟨hsumMem.1, fun δ hδ ↦ ?_, hsumMem.2.2⟩
  let H := (gammaConjInter Γ g).subgroupOf Γ
  let actδ : (Γ ⧸ H) ≃ (Γ ⧸ H) :=
    MulAction.toPerm (⟨δ⁻¹, Γ.inv_mem hδ⟩ : Γ)
  have hdef : doubleCosetHecke Γ k₁ k₂ g F =
      fun Z ↦ ∑ q : Γ ⧸ H, siegelSlash k₁ k₂ F (g * (Quotient.out q).1⁻¹) Z := rfl
  rw [hdef, siegelSlash_finset_sum]
  funext Z
  conv_rhs => rw [← Equiv.sum_comp actδ]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [siegelSlash_mul]
  have hrew : g * (Quotient.out q).1⁻¹ * δ =
      g * (⟨δ⁻¹, Γ.inv_mem hδ⟩ * Quotient.out q : Γ).1⁻¹ := by
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, inv_inv, mul_assoc]
  rw [hrew]
  have hmk : QuotientGroup.mk (s := H) (⟨δ⁻¹, Γ.inv_mem hδ⟩ * Quotient.out q) = actδ q := by
    change (⟨δ⁻¹, Γ.inv_mem hδ⟩ : Γ) • QuotientGroup.mk (s := H) (Quotient.out q) = actδ q
    have hq : QuotientGroup.mk (s := H) (Quotient.out q) = q := Quotient.out_eq q
    rw [hq]; rfl
  exact congrFun (doubleCosetHecke_term_eq_of_mk_eq hF.2.1
    (hmk.trans (Quotient.out_eq (actδ q)).symm)) Z

/-- `doubleCosetHecke` as a $\mathbb{C}$-linear endomorphism of `PetSiegelCuspSpace Γ k₁ k₂`. -/
@[expose]
def heckeLinearMap (Γ : Subgroup (GSp4Pos ℝ)) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) (g : GSp4Pos ℝ)
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)] :
    PetSiegelCuspSpace Γ k₁ k₂ →ₗ[ℂ] PetSiegelCuspSpace Γ k₁ k₂ where
  toFun F := ⟨doubleCosetHecke Γ k₁ k₂ g F.1, isSiegelCuspForm_doubleCosetHecke hk g F.2⟩
  map_add' F₁ F₂ := by
    apply Subtype.ext; funext Z
    simp only [doubleCosetHecke, Submodule.coe_add, Pi.add_apply, siegelSlash_add,
      Finset.sum_add_distrib]
  map_smul' c F := by
    apply Subtype.ext; funext Z
    simp only [doubleCosetHecke, Submodule.coe_smul_of_tower, Pi.smul_apply, siegelSlash_smul,
      RingHom.id_apply, Finset.smul_sum]

/-- Rational double-coset Hecke endomorphism on $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$ for any
level $N \ge 1$ and $g \in \mathrm{GSp}_4^+(\mathbb{Q})$. -/
@[expose]
def heckeRatLinearMap (N : ℕ) (hN : 0 < N) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) (g : GSp4Pos ℚ) :
    PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂ →ₗ[ℂ]
      PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂ :=
  @heckeLinearMap (gamma0SiegelSubgroup N) k₁ k₂ hk (gsp4RatToReal g)
    (@Fintype.ofFinite _ (finite_quotient_gammaConjInter N hN g))

/-- The Andrianov degree-$p$ Hecke operator $T(p)$ on $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$. -/
@[expose]
def heckeOpT (N : ℕ) (hN : 0 < N) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) (p : ℕ) (hp : 0 < p) :
    PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂ →ₗ[ℂ]
      PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂ :=
  heckeRatLinearMap N hN k₁ k₂ hk (petDiagT p hp)

/-- The Andrianov degree-$p^2$ Hecke operator $T_1(p^2)$ on $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$. -/
@[expose]
def heckeOpT1 (N : ℕ) (hN : 0 < N) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) (p : ℕ) (hp : 0 < p) :
    PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂ →ₗ[ℂ]
      PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂ :=
  heckeRatLinearMap N hN k₁ k₂ hk (petDiagT1 p hp)

/-- Scalar-weight specialization ($k_1 = k_2 = k$): under `symPowZeroEquiv`, `doubleCosetHecke`
reduces entrywise to the classical scalar-weight Hecke sum $\sum_q f \mid_k g a_q^{-1}$. -/
theorem doubleCosetHecke_scalar_weight {Γ : Subgroup (GSp4Pos ℝ)} (k : ℕ) (g : GSp4Pos ℝ)
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    (F : SiegelUpperHalf → SymPow2 (k - k)) (Z : SiegelUpperHalf) :
    symPowZeroEquiv (Nat.sub_self k ▸ doubleCosetHecke Γ k k g F Z) =
      ∑ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
        siegelSlashScalar k (fun W ↦ symPowZeroEquiv (Nat.sub_self k ▸ F W))
          (g * (Quotient.out q).1⁻¹) Z := by
  have hcast : ∀ {n : ℕ} (hn : n = 0) {ι : Type} [Fintype ι] (v : ι → SymPow2 n),
      symPowZeroEquiv (hn ▸ ∑ i, v i) = ∑ i, symPowZeroEquiv (hn ▸ v i) := by
    intro n hn; subst hn; intro ι _ v; simp [map_sum]
  rw [doubleCosetHecke, hcast (Nat.sub_self k)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [siegelSlashScalar_eq_siegelSlash]
  have hF : (fun W ↦ Nat.sub_self k ▸ symPowZeroEquiv.symm
      (symPowZeroEquiv (Nat.sub_self k ▸ F W))) = F := by
    funext W
    have haux : ∀ {n : ℕ} (hn : n = 0) (v : SymPow2 n),
        hn ▸ symPowZeroEquiv.symm (symPowZeroEquiv (hn ▸ v)) = v := by
      intro n hn; subst hn; intro v; simp
    exact haux (Nat.sub_self k) (F W)
  rw [hF]

end DoubleCosetOperator

/-! ### 2. Fundamental-Domain Lifting and Exact Analytic Petersson Adjointness -/

section PeterssonAdjointness

private lemma proj_mk_mem_projSubgroup_gammaConjInter_iff {Γ : Subgroup (GSp4Pos ℝ)}
    (g : GSp4Pos ℝ) (a b : Γ) :
    (QuotientGroup.mk (s := centerGSp4Pos) a.1)⁻¹ * QuotientGroup.mk (s := centerGSp4Pos) b.1 ∈
      projSubgroup (gammaConjInter Γ g) ↔
      a⁻¹ * b ∈ (gammaConjInter Γ g).subgroupOf Γ := by
  constructor
  · rintro ⟨h, hh, hq⟩
    have hmul : QuotientGroup.mk (s := centerGSp4Pos) h =
        QuotientGroup.mk (s := centerGSp4Pos) (a.1⁻¹ * b.1) := by
      simpa [QuotientGroup.mk_inv, QuotientGroup.mk_mul] using hq
    have hc : h⁻¹ * (a.1⁻¹ * b.1) ∈ centerGSp4Pos := QuotientGroup.eq.mp hmul
    obtain ⟨r, _, hreq⟩ := hc
    have hcomm : g * (h⁻¹ * (a.1⁻¹ * b.1)) * g⁻¹ = h⁻¹ * (a.1⁻¹ * b.1) := by
      apply Subtype.ext
      rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hreq, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, show g.1 * g⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel g)]
    have hcΓ : h⁻¹ * (a.1⁻¹ * b.1) ∈ Γ :=
      Γ.mul_mem (Γ.inv_mem (mem_gammaConjInter_iff.mp hh).1) (Γ.mul_mem (Γ.inv_mem a.2) b.2)
    have hcConj : h⁻¹ * (a.1⁻¹ * b.1) ∈ gammaConjInter Γ g :=
      mem_gammaConjInter_iff.mpr ⟨hcΓ, by rw [hcomm]; exact hcΓ⟩
    have heq : a.1⁻¹ * b.1 = h * (h⁻¹ * (a.1⁻¹ * b.1)) := by group
    change a.1⁻¹ * b.1 ∈ gammaConjInter Γ g
    rw [heq]
    exact (gammaConjInter Γ g).mul_mem hh hcConj
  · intro hab
    exact ⟨a.1⁻¹ * b.1, hab, by simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩

/-- Lifted domain $D_g = \bigcup_{q \in \Gamma \⧸ \Gamma_g} a_q^{-1} \cdot D$ for the
finite-index subgroup $\Gamma_g = \Gamma \cap g^{-1} \Gamma g$. -/
@[expose]
def liftedFundamentalDomain (Γ : Subgroup (GSp4Pos ℝ)) (g : GSp4Pos ℝ)
    (D : Set SiegelUpperHalf) : Set SiegelUpperHalf :=
  ⋃ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ, (Quotient.out q).1⁻¹ • D

theorem liftedFundamentalDomain_eq (Γ : Subgroup (GSp4Pos ℝ)) (g : GSp4Pos ℝ)
    (D : Set SiegelUpperHalf) :
    liftedFundamentalDomain Γ g D =
      ⋃ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ, (Quotient.out q).1⁻¹ • D := rfl

theorem liftedDomain_pieces_aedisjoint {Γ : Subgroup (GSp4Pos ℝ)} (g : GSp4Pos ℝ)
    {D : Set SiegelUpperHalf} (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume) :
    Pairwise fun q₁ q₂ : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ ↦
      AEDisjoint siegelVolume ((Quotient.out q₁).1⁻¹ • D) ((Quotient.out q₂).1⁻¹ • D) := by
  intro q₁ q₂ hne
  let p₁ : projSubgroup Γ := ⟨QuotientGroup.mk (Quotient.out q₁).1⁻¹,
    ⟨(Quotient.out q₁).1⁻¹, Γ.inv_mem (Quotient.out q₁).2, rfl⟩⟩
  let p₂ : projSubgroup Γ := ⟨QuotientGroup.mk (Quotient.out q₂).1⁻¹,
    ⟨(Quotient.out q₂).1⁻¹, Γ.inv_mem (Quotient.out q₂).2, rfl⟩⟩
  have hpne : p₁ ≠ p₂ := by
    intro hp
    have hq := congrArg Subtype.val hp
    have hmem : (QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₁).1)⁻¹ *
        QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₂).1 ∈
        projSubgroup (gammaConjInter Γ g) := by
      have h1 : (QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₁).1)⁻¹ =
          (QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₂).1)⁻¹ := by
        simpa [p₁, p₂, QuotientGroup.mk_inv] using hq
      have h2 := inv_injective h1
      rw [h2, inv_mul_cancel]
      exact (projSubgroup (gammaConjInter Γ g)).one_mem
    have hsub := (proj_mk_mem_projSubgroup_gammaConjInter_iff g _ _).mp hmem
    have hmk : ⟦Quotient.out q₁⟧ = ⟦Quotient.out q₂⟧ := QuotientGroup.eq.mpr hsub
    rw [Quotient.out_eq, Quotient.out_eq] at hmk
    exact hne hmk
  have h1 : (Quotient.out q₁).1⁻¹ • D = p₁ • D := rfl
  have h2 : (Quotient.out q₂).1⁻¹ • D = p₂ • D := rfl
  rw [h1, h2]
  exact hD.aedisjoint hpne

/-- Lifting theorem for fundamental domains: if $D$ is a fundamental domain for
$\mathrm{proj}(\Gamma)$,
then $D_g = \bigcup_{q \in \Gamma \⧸ \Gamma_g} a_q^{-1} \cdot D$ is a fundamental domain for
$\mathrm{proj}(\Gamma_g)$. -/
theorem isFundamentalDomain_liftedDomain {Γ : Subgroup (GSp4Pos ℝ)} (g : GSp4Pos ℝ)
    [Countable (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    {D : Set SiegelUpperHalf} (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume) :
    IsFundamentalDomain (projSubgroup (gammaConjInter Γ g))
      (liftedFundamentalDomain Γ g D) siegelVolume where
  nullMeasurableSet := by
    refine NullMeasurableSet.iUnion fun q ↦ ?_
    let p : projSubgroup Γ := ⟨QuotientGroup.mk (Quotient.out q).1⁻¹,
      ⟨(Quotient.out q).1⁻¹, Γ.inv_mem (Quotient.out q).2, rfl⟩⟩
    exact hD.nullMeasurableSet_smul p
  ae_covers := by
    filter_upwards [hD.ae_covers] with Z ⟨p, hpZ⟩
    obtain ⟨γ, hγ, hpeq⟩ := p.2
    let q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ := QuotientGroup.mk ⟨γ, hγ⟩
    have hmem : (Quotient.out q)⁻¹ * (⟨γ, hγ⟩ : Γ) ∈ (gammaConjInter Γ g).subgroupOf Γ :=
      QuotientGroup.eq.mp (Quotient.out_eq q)
    have hh : (Quotient.out q).1⁻¹ * γ ∈ gammaConjInter Γ g := hmem
    refine ⟨⟨QuotientGroup.mk ((Quotient.out q).1⁻¹ * γ), ⟨_, hh, rfl⟩⟩, ?_⟩
    rw [liftedFundamentalDomain, Set.mem_iUnion]
    refine ⟨q, ?_⟩
    have h1 : (p : PGSp4Pos) • Z = γ • Z := by rw [← hpeq]; rfl
    have hact : (⟨QuotientGroup.mk ((Quotient.out q).1⁻¹ * γ), ⟨_, hh, rfl⟩⟩ :
        projSubgroup (gammaConjInter Γ g)) • Z = (Quotient.out q).1⁻¹ • (p • Z) := by
      change ((Quotient.out q).1⁻¹ * γ) • Z = (Quotient.out q).1⁻¹ • ((p : PGSp4Pos) • Z)
      rw [h1, mul_smul]
    rw [hact]
    exact Set.smul_mem_smul_set hpZ
  aedisjoint := by
    intro h₁ h₂ hne
    obtain ⟨g₁, hg₁, hh₁⟩ := h₁.2
    obtain ⟨g₂, hg₂, hh₂⟩ := h₂.2
    have hsmul : ∀ (h : projSubgroup (gammaConjInter Γ g)) (x : GSp4Pos ℝ),
        QuotientGroup.mk (s := centerGSp4Pos) x = h.1 →
        h • liftedFundamentalDomain Γ g D =
          ⋃ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
            (x * (Quotient.out q).1⁻¹) • D := fun h x hx ↦ by
      rw [liftedFundamentalDomain, Set.smul_set_iUnion]
      refine Set.iUnion_congr fun q ↦ ?_
      have hact : ∀ Z : SiegelUpperHalf, h • Z = x • Z := fun Z ↦ by
        change (h : PGSp4Pos) • Z = x • Z; rw [← hx]; rfl
      ext W; simp only [Set.mem_smul_set, hact, mul_smul]
    change siegelVolume ((h₁ • liftedFundamentalDomain Γ g D) ∩
      (h₂ • liftedFundamentalDomain Γ g D)) = 0
    rw [hsmul h₁ g₁ hh₁, hsmul h₂ g₂ hh₂]
    have hinter :
        (⋃ q₁ : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ, (g₁ * (Quotient.out q₁).1⁻¹) • D) ∩
          (⋃ q₂ : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ, (g₂ * (Quotient.out q₂).1⁻¹) • D) =
          ⋃ q₁ : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
            ⋃ q₂ : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
              ((g₁ * (Quotient.out q₁).1⁻¹) • D ∩ (g₂ * (Quotient.out q₂).1⁻¹) • D) := by
      ext Z; simp [Set.mem_iUnion]
    rw [hinter, measure_iUnion_null_iff]
    intro q₁
    rw [measure_iUnion_null_iff]
    intro q₂
    have hg₁Γ : g₁ ∈ Γ := (mem_gammaConjInter_iff.mp hg₁).1
    have hg₂Γ : g₂ ∈ Γ := (mem_gammaConjInter_iff.mp hg₂).1
    let p₁ : projSubgroup Γ := ⟨QuotientGroup.mk (g₁ * (Quotient.out q₁).1⁻¹),
      ⟨_, Γ.mul_mem hg₁Γ (Γ.inv_mem (Quotient.out q₁).2), rfl⟩⟩
    let p₂ : projSubgroup Γ := ⟨QuotientGroup.mk (g₂ * (Quotient.out q₂).1⁻¹),
      ⟨_, Γ.mul_mem hg₂Γ (Γ.inv_mem (Quotient.out q₂).2), rfl⟩⟩
    have hpne : p₁ ≠ p₂ := by
      intro hp
      have hval := congrArg Subtype.val hp
      have h1 : h₁.1 * (QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₁).1)⁻¹ =
          h₂.1 * (QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₂).1)⁻¹ := by
        simpa [p₁, p₂, ← hh₁, ← hh₂, QuotientGroup.mk'_apply, QuotientGroup.mk_mul,
          QuotientGroup.mk_inv] using hval
      have h2 : (QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₂).1)⁻¹ *
          QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₁).1 = h₂.1⁻¹ * h₁.1 := by
        have := congrArg (fun x ↦ h₂.1⁻¹ * x * QuotientGroup.mk (Quotient.out q₁).1) h1
        simpa [mul_assoc] using this.symm
      have hmem : (QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₂).1)⁻¹ *
          QuotientGroup.mk (s := centerGSp4Pos) (Quotient.out q₁).1 ∈
          projSubgroup (gammaConjInter Γ g) := by
        rw [h2]; exact (projSubgroup (gammaConjInter Γ g)).mul_mem
          ((projSubgroup (gammaConjInter Γ g)).inv_mem h₂.2) h₁.2
      have hsub := (proj_mk_mem_projSubgroup_gammaConjInter_iff g _ _).mp hmem
      have hqeq : q₂ = q₁ := by
        have hmk : ⟦Quotient.out q₂⟧ = ⟦Quotient.out q₁⟧ := QuotientGroup.eq.mpr hsub
        rwa [Quotient.out_eq, Quotient.out_eq] at hmk
      subst hqeq
      exact hne (Subtype.ext (mul_right_cancel h1))
    have h1 : (g₁ * (Quotient.out q₁).1⁻¹) • D = p₁ • D := rfl
    have h2 : (g₂ * (Quotient.out q₂).1⁻¹) • D = p₂ • D := rfl
    rw [h1, h2]
    exact hD.aedisjoint hpne

private lemma sympInv_conj_eq (g h : GSp4Pos ℝ) :
    sympInv g * (g * h * g⁻¹) * (sympInv g)⁻¹ = h := by
  have hsi : sympInv g = gspScalar (gspSimilitude g.1) g.2.1.ne' * g⁻¹ := by
    apply Subtype.ext
    rw [gsp4Pos_mul_val, gspScalar_val, gsp4Pos_inv_val, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, mul_inv_cancel₀ g.2.1.ne', one_smul]
    rfl
  rw [hsi, _root_.mul_inv_rev, inv_inv]
  have hcomm : gspScalar (gspSimilitude g.1) g.2.1.ne' * h =
      h * gspScalar (gspSimilitude g.1) g.2.1.ne' := by
    apply Subtype.ext
    rw [gsp4Pos_mul_val, gsp4Pos_mul_val, gspScalar_val, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  calc
    gspScalar (gspSimilitude g.1) g.2.1.ne' * g⁻¹ * (g * h * g⁻¹) *
        (g * (gspScalar (gspSimilitude g.1) g.2.1.ne')⁻¹)
        = (gspScalar (gspSimilitude g.1) g.2.1.ne' * h) *
            (gspScalar (gspSimilitude g.1) g.2.1.ne')⁻¹ := by group
    _ = h := by rw [hcomm]; group

private lemma conj_mem_gammaConjInter_sympInv {Γ : Subgroup (GSp4Pos ℝ)} (g : GSp4Pos ℝ)
    {h : GSp4Pos ℝ} (hh : h ∈ gammaConjInter Γ g) :
    g * h * g⁻¹ ∈ gammaConjInter Γ (sympInv g) := by
  rw [mem_gammaConjInter_iff] at hh ⊢
  refine ⟨hh.2, ?_⟩
  rw [sympInv_conj_eq]; exact hh.1

/-- Transport of a fundamental domain under $g \in \mathrm{GSp}_4^+(\mathbb{R})$: if $D_g$ is a
fundamental domain for $\mathrm{proj}(\Gamma_g)$, then $g \cdot D_g$ is a fundamental domain for
$\mathrm{proj}(\Gamma_{g^*})$. -/
theorem isFundamentalDomain_smul_sympInv {Γ : Subgroup (GSp4Pos ℝ)} (g : GSp4Pos ℝ)
    {D₀ : Set SiegelUpperHalf}
    (hD₀ : IsFundamentalDomain (projSubgroup (gammaConjInter Γ g)) D₀ siegelVolume) :
    IsFundamentalDomain (projSubgroup (gammaConjInter Γ (sympInv g))) (g • D₀) siegelVolume where
  nullMeasurableSet := by
    have hpre : g • D₀ = (g⁻¹ • ·) ⁻¹' D₀ := by
      ext Z; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [hpre]
    exact hD₀.nullMeasurableSet.preimage (measurePreserving_gspSmul g⁻¹).quasiMeasurePreserving
  ae_covers := by
    have hmp := (measurePreserving_gspSmul g⁻¹).quasiMeasurePreserving.ae hD₀.ae_covers
    filter_upwards [hmp] with Z ⟨p, hpZ⟩
    obtain ⟨h, hh, hpeq⟩ := p.2
    have hconj := conj_mem_gammaConjInter_sympInv g hh
    refine ⟨⟨QuotientGroup.mk (g * h * g⁻¹), ⟨_, hconj, rfl⟩⟩, ?_⟩
    have h1 : (p : PGSp4Pos) • (g⁻¹ • Z) = h • (g⁻¹ • Z) := by rw [← hpeq]; rfl
    have h2 : (⟨QuotientGroup.mk (g * h * g⁻¹), ⟨_, hconj, rfl⟩⟩ :
        projSubgroup (gammaConjInter Γ (sympInv g))) • Z = g • (p • (g⁻¹ • Z)) := by
      change (g * h * g⁻¹) • Z = g • ((p : PGSp4Pos) • (g⁻¹ • Z))
      rw [h1, mul_smul, mul_smul]
    rw [h2]
    exact Set.smul_mem_smul_set hpZ
  aedisjoint := by
    intro q₁ q₂ hne
    obtain ⟨x₁, hx₁, hq₁⟩ := q₁.2
    obtain ⟨x₂, hx₂, hq₂⟩ := q₂.2
    have hx₁' : g⁻¹ * x₁ * g ∈ gammaConjInter Γ g := by
      have h := conj_mem_gammaConjInter_sympInv (sympInv g) hx₁
      have hrew : sympInv g * x₁ * (sympInv g)⁻¹ = g⁻¹ * x₁ * g := by
        have := sympInv_conj_eq g (g⁻¹ * x₁ * g)
        have h1 : g * (g⁻¹ * x₁ * g) * g⁻¹ = x₁ := by group
        rw [h1] at this; exact this
      rwa [hrew, sympInv_sympInv] at h
    have hx₂' : g⁻¹ * x₂ * g ∈ gammaConjInter Γ g := by
      have h := conj_mem_gammaConjInter_sympInv (sympInv g) hx₂
      have hrew : sympInv g * x₂ * (sympInv g)⁻¹ = g⁻¹ * x₂ * g := by
        have := sympInv_conj_eq g (g⁻¹ * x₂ * g)
        have h1 : g * (g⁻¹ * x₂ * g) * g⁻¹ = x₂ := by group
        rw [h1] at this; exact this
      rwa [hrew, sympInv_sympInv] at h
    let p₁ : projSubgroup (gammaConjInter Γ g) := ⟨QuotientGroup.mk (g⁻¹ * x₁ * g), ⟨_, hx₁', rfl⟩⟩
    let p₂ : projSubgroup (gammaConjInter Γ g) := ⟨QuotientGroup.mk (g⁻¹ * x₂ * g), ⟨_, hx₂', rfl⟩⟩
    have hpne : p₁ ≠ p₂ := by
      intro hp
      have hval : (QuotientGroup.mk (s := centerGSp4Pos) (g⁻¹ * x₁ * g)) =
          QuotientGroup.mk (s := centerGSp4Pos) (g⁻¹ * x₂ * g) := congrArg Subtype.val hp
      have hqeq : q₁.1 = q₂.1 := by
        have h1 : (QuotientGroup.mk (s := centerGSp4Pos) g)⁻¹ * q₁.1 *
            QuotientGroup.mk (s := centerGSp4Pos) g =
            (QuotientGroup.mk (s := centerGSp4Pos) g)⁻¹ * q₂.1 *
            QuotientGroup.mk (s := centerGSp4Pos) g := by
          simpa only [← hq₁, ← hq₂, QuotientGroup.mk'_apply, QuotientGroup.mk_mul,
            QuotientGroup.mk_inv] using hval
        exact mul_left_cancel (mul_right_cancel h1)
      exact hne (Subtype.ext hqeq)
    have hset : ∀ (q : projSubgroup (gammaConjInter Γ (sympInv g))) (x : GSp4Pos ℝ)
        (p : projSubgroup (gammaConjInter Γ g)),
        QuotientGroup.mk (s := centerGSp4Pos) x = q.1 →
        QuotientGroup.mk (s := centerGSp4Pos) (g⁻¹ * x * g) = p.1 →
        q • (g • D₀) = (g⁻¹ • ·) ⁻¹' (p • D₀) := fun q x p hxq hxp ↦ by
      ext Z
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem]
      have hqZ : q⁻¹ • Z = x⁻¹ • Z := by
        change (q : PGSp4Pos)⁻¹ • Z = x⁻¹ • Z; rw [← hxq]; rfl
      have hpZ : p⁻¹ • (g⁻¹ • Z) = (g⁻¹ * x * g)⁻¹ • (g⁻¹ • Z) := by
        change (p : PGSp4Pos)⁻¹ • (g⁻¹ • Z) = _; rw [← hxp]; rfl
      rw [hqZ, hpZ, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_smul, mul_smul,
        smul_inv_smul]
    change siegelVolume ((q₁ • (g • D₀)) ∩ (q₂ • (g • D₀))) = 0
    rw [hset q₁ x₁ p₁ hq₁ rfl, hset q₂ x₂ p₂ hq₂ rfl, ← Set.preimage_inter]
    exact (measurePreserving_gspSmul g⁻¹).quasiMeasurePreserving.preimage_null
      (hD₀.aedisjoint hpne)

theorem integrableOn_peterssonIntegrand_of_bounded {k₁ k₂ : ℕ}
    {F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hFc : Continuous F) (hGc : Continuous G)
    (hFb : ∃ B : ℝ, ∀ Z, peterssonNormSq k₁ k₂ F Z ≤ B)
    (hGb : ∃ B : ℝ, ∀ Z, peterssonNormSq k₁ k₂ G Z ≤ B)
    {D : Set SiegelUpperHalf} (hDfin : siegelVolume D < ⊤) :
    IntegrableOn (peterssonIntegrand k₁ k₂ F G) D siegelVolume := by
  obtain ⟨BF, hBF⟩ := hFb
  obtain ⟨BG, hBG⟩ := hGb
  refine Measure.integrableOn_of_bounded hDfin.ne
    (continuous_peterssonIntegrand hFc hGc).aestronglyMeasurable
    (M := Real.sqrt (max BF 0 * max BG 0))
    (Filter.Eventually.of_forall fun Z ↦ ?_)
  refine (norm_peterssonIntegrand_le k₁ k₂ F G Z).trans ?_
  rw [← Real.sqrt_mul (peterssonNormSq_nonneg k₁ k₂ F Z)]
  exact Real.sqrt_le_sqrt (mul_le_mul ((hBF Z).trans (le_max_left _ _))
    ((hBG Z).trans (le_max_left _ _)) (peterssonNormSq_nonneg k₁ k₂ G Z) (le_max_right _ _))

theorem peterssonInner_finset_sum_left {ι : Type*} (s : Finset ι)
    {k₁ k₂ : ℕ} {D : Set SiegelUpperHalf} (hDfin : siegelVolume D < ⊤)
    (F : ι → SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (hF : ∀ i ∈ s, IsSiegelCuspForm ⊥ k₁ k₂ (F i))
    {G : SiegelUpperHalf → SymPow2 (k₁ - k₂)} (hG : IsSiegelCuspForm ⊥ k₁ k₂ G) :
    peterssonInner k₁ k₂ D (fun Z ↦ ∑ i ∈ s, F i Z) G =
      ∑ i ∈ s, peterssonInner k₁ k₂ D (F i) G := by
  induction s using Finset.cons_induction with
  | empty =>
    exact peterssonInner_zero_left k₁ k₂ D G
  | cons a s ha ih =>
    have hfn : (fun Z ↦ ∑ i ∈ Finset.cons a s ha, F i Z) =
        F a + fun Z ↦ ∑ i ∈ s, F i Z := by
      funext Z; simp [Finset.sum_cons]
    have hsumMem : IsSiegelCuspForm ⊥ k₁ k₂ (fun Z ↦ ∑ i ∈ s, F i Z) := by
      have heq : (fun Z ↦ ∑ i ∈ s, F i Z) = ∑ i ∈ s, F i := by funext Z; simp
      rw [heq]
      exact Submodule.sum_mem (PetSiegelCuspSpace ⊥ k₁ k₂) fun i hi ↦
        hF i (Finset.mem_cons_of_mem hi)
    rw [hfn, peterssonInner_add_left (hF a (Finset.mem_cons_self a s)) hsumMem hG hDfin,
      ih (fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)), Finset.sum_cons]

theorem peterssonInner_finset_sum_right {ι : Type*} (s : Finset ι)
    {k₁ k₂ : ℕ} {D : Set SiegelUpperHalf} (hDfin : siegelVolume D < ⊤)
    {F : SiegelUpperHalf → SymPow2 (k₁ - k₂)} (hF : IsSiegelCuspForm ⊥ k₁ k₂ F)
    (G : ι → SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (hG : ∀ i ∈ s, IsSiegelCuspForm ⊥ k₁ k₂ (G i)) :
    peterssonInner k₁ k₂ D F (fun Z ↦ ∑ i ∈ s, G i Z) =
      ∑ i ∈ s, peterssonInner k₁ k₂ D F (G i) := by
  have h1 := peterssonInner_finset_sum_left s hDfin G hG hF
  have h2 := congrArg star h1
  rw [star_sum, peterssonInner_conj_symm] at h2
  refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact peterssonInner_conj_symm k₁ k₂ D (G i) F

theorem setIntegral_finset_iUnion_ae {ι : Type*} (s : Finset ι)
    {f : SiegelUpperHalf → ℂ} {A : ι → Set SiegelUpperHalf}
    (hmeas : ∀ i ∈ s, NullMeasurableSet (A i) siegelVolume)
    (hdisj : Pairwise fun i j ↦ AEDisjoint siegelVolume (A i) (A j))
    (hint : ∀ i ∈ s, IntegrableOn f (A i) siegelVolume) :
    ∫ Z in ⋃ i ∈ s, A i, f Z ∂siegelVolume = ∑ i ∈ s, ∫ Z in A i, f Z ∂siegelVolume := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hunion : (⋃ i ∈ Finset.cons a s ha, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext Z; simp
    have hdisj' : AEDisjoint siegelVolume (A a) (⋃ i ∈ s, A i) := by
      change siegelVolume (A a ∩ ⋃ i ∈ s, A i) = 0
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff (Finset.countable_toSet s)).mpr fun i hi ↦ ?_
      exact hdisj (fun h ↦ ha (h ▸ hi))
    have hmeas' : NullMeasurableSet (⋃ i ∈ s, A i) siegelVolume :=
      NullMeasurableSet.biUnion (Finset.countable_toSet s) fun i hi ↦
        hmeas i (Finset.mem_cons_of_mem hi)
    have hint' : IntegrableOn f (⋃ i ∈ s, A i) siegelVolume :=
      integrableOn_finset_iUnion.mpr fun i hi ↦ hint i (Finset.mem_cons_of_mem hi)
    rw [hunion, setIntegral_union₀ hdisj' hmeas' (hint a (Finset.mem_cons_self a s)) hint',
      ih (fun i hi ↦ hmeas i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hint i (Finset.mem_cons_of_mem hi)),
      Finset.sum_cons]


end PeterssonAdjointness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeOp
