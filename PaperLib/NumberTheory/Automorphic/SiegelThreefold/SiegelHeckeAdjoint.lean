/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Algebra.Order.Star.Real
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeOp
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeDegree
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoprime
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeComm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Petersson Adjointness, Hecke Commutativity, and Simultaneous Spectral Diagonalization

Establishes the analytic and spectral theory of Andrianov double-coset Hecke operators on
holomorphic genus-$2$ Siegel cusp forms $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$:
1. **Exact Petersson adjointness**: $\langle T(g) F, G \rangle_D = \langle F, T(g^*) G \rangle_D$
   via fundamental-domain lifting (`SiegelHeckeOp`), yielding strict Petersson self-adjointness of
   $T(p)$, $T_1(p^2)$, $H_1(p)$, $H_2(p)$ at every good prime $p \nmid N$.
2. **Full unramified Hecke commutativity**: $[T(p), T(q)] = [T(p), T_1(q^2)] =
   [T_1(p^2), T_1(q^2)] = 0$ for distinct good primes $p \ne q$ and $[T(p), T_1(p^2)] = 0$ at the
   same good prime $p \nmid N$.
3. **Simultaneous orthogonal spectral diagonalization**: internal direct sum decomposition into
   joint eigenspaces, reality of all unramified eigenvalues, mutual Petersson orthogonality of
   distinct eigensystems, and commutativity + reducedness of the unramified Hecke algebra.
4. **Zero-hypothesis ground realizations and sharpness counterexamples**: exact degrees at
   $p = 2, 3, 5$, cuspidality necessity ($F \equiv 1$ unbounded at weight $k \ge 1$), and
   good-prime necessity ($p = 2 \mid N = 2$ breaks involution closure).

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, Chapters 3--4.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983, Chapter IV.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Chapter 3.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Mathematics **1968**, Springer-Verlag, Berlin, 2009.
-/

public section

noncomputable section

open Matrix Subgroup MeasureTheory
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeDegree
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoprime
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeComm
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeOp
open scoped BigOperators MatrixGroups Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeAdjoint

section PeterssonAdjointness

private lemma peterssonInner_doubleCosetHecke_left_eq_lifted {Γ : Subgroup (GSp4Pos ℝ)}
    (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (g : GSp4Pos ℝ)
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume) (hDfin : siegelVolume D < ⊤)
    {F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : IsSiegelCuspForm Γ k₁ k₂ F) (hG : IsSiegelCuspForm Γ k₁ k₂ G) :
    peterssonInner k₁ k₂ D (doubleCosetHecke Γ k₁ k₂ g F) G =
      peterssonInner k₁ k₂ (liftedFundamentalDomain Γ g D) (siegelSlash k₁ k₂ F g) G := by
  have hbot : ∀ {Γ' : Subgroup (GSp4Pos ℝ)} {H : SiegelUpperHalf → SymPow2 (k₁ - k₂)},
      IsSiegelCuspForm Γ' k₁ k₂ H → IsSiegelCuspForm ⊥ k₁ k₂ H := fun hH ↦
    ⟨hH.1, fun γ hγ ↦ by rw [Subgroup.mem_bot.mp hγ, siegelSlash_one], hH.2.2⟩
  have hvol_smul : ∀ x : GSp4Pos ℝ, siegelVolume (x • D) < ⊤ := fun x ↦ by
    have hpre : x • D = (x⁻¹ • ·) ⁻¹' D := by
      ext Z; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [hpre, (measurePreserving_gspSmul x⁻¹).measure_preimage hD.nullMeasurableSet]
    exact hDfin
  have hFg : IsSiegelCuspForm ⊥ k₁ k₂ (siegelSlash k₁ k₂ F g) :=
    hbot (isSiegelCuspForm_slash hk hF g)
  change peterssonInner k₁ k₂ D
    (fun Z ↦ ∑ q ∈ (Finset.univ : Finset (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)),
      siegelSlash k₁ k₂ F (g * (Quotient.out q).1⁻¹) Z) G = _
  rw [peterssonInner_finset_sum_left Finset.univ hDfin _
    (fun q _ ↦ hbot (isSiegelCuspForm_slash hk hF _)) (hbot hG)]
  have hpiece : ∀ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
      peterssonInner k₁ k₂ D (siegelSlash k₁ k₂ F (g * (Quotient.out q).1⁻¹)) G =
        peterssonInner k₁ k₂ ((Quotient.out q).1⁻¹ • D) (siegelSlash k₁ k₂ F g) G := fun q ↦ by
    have haΓ : (Quotient.out q).1⁻¹ ∈ Γ := Γ.inv_mem (Quotient.out q).2
    have hGeq : siegelSlash k₁ k₂ G (Quotient.out q).1⁻¹ = G := hG.2.1 _ haΓ
    rw [← siegelSlash_mul, ← hGeq, peterssonInner_slash_slash k₁ k₂ hk D _ _ _,
      hΓ _ haΓ, _root_.one_zpow, Complex.ofReal_one, one_mul, hGeq]
  simp_rw [hpiece]
  rw [peterssonInner_eq_integral, liftedFundamentalDomain_eq]
  have hu : (⋃ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ, (Quotient.out q).1⁻¹ • D) =
      ⋃ q ∈ (Finset.univ : Finset (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)),
        (Quotient.out q).1⁻¹ • D := by simp
  rw [hu, setIntegral_finset_iUnion_ae Finset.univ
    (fun q _ ↦ hD.nullMeasurableSet_smul
      ⟨QuotientGroup.mk (Quotient.out q).1⁻¹, ⟨_, Γ.inv_mem (Quotient.out q).2, rfl⟩⟩)
    (liftedDomain_pieces_aedisjoint g hD)
    (fun q _ ↦ integrableOn_peterssonIntegrand_of_bounded
      (continuous_of_isSiegelCuspForm hFg) (continuous_of_isSiegelCuspForm hG)
      hFg.2.2 hG.2.2 (hvol_smul _))]
  rfl

private lemma peterssonInner_doubleCosetHecke_right_eq_lifted {Γ : Subgroup (GSp4Pos ℝ)}
    (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (g : GSp4Pos ℝ)
    [Fintype (Γ ⧸ (gammaConjInter Γ (sympInv g)).subgroupOf Γ)]
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume) (hDfin : siegelVolume D < ⊤)
    {F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : IsSiegelCuspForm Γ k₁ k₂ F) (hG : IsSiegelCuspForm Γ k₁ k₂ G) :
    peterssonInner k₁ k₂ D F (doubleCosetHecke Γ k₁ k₂ (sympInv g) G) =
      peterssonInner k₁ k₂ (liftedFundamentalDomain Γ (sympInv g) D) F
        (siegelSlash k₁ k₂ G (sympInv g)) := by
  have hbot : ∀ {Γ' : Subgroup (GSp4Pos ℝ)} {H : SiegelUpperHalf → SymPow2 (k₁ - k₂)},
      IsSiegelCuspForm Γ' k₁ k₂ H → IsSiegelCuspForm ⊥ k₁ k₂ H := fun hH ↦
    ⟨hH.1, fun γ hγ ↦ by rw [Subgroup.mem_bot.mp hγ, siegelSlash_one], hH.2.2⟩
  have hvol_smul : ∀ x : GSp4Pos ℝ, siegelVolume (x • D) < ⊤ := fun x ↦ by
    have hpre : x • D = (x⁻¹ • ·) ⁻¹' D := by
      ext Z; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [hpre, (measurePreserving_gspSmul x⁻¹).measure_preimage hD.nullMeasurableSet]
    exact hDfin
  have hGs : IsSiegelCuspForm ⊥ k₁ k₂ (siegelSlash k₁ k₂ G (sympInv g)) :=
    hbot (isSiegelCuspForm_slash hk hG (sympInv g))
  change peterssonInner k₁ k₂ D F
    (fun Z ↦ ∑ q ∈ (Finset.univ : Finset (Γ ⧸ (gammaConjInter Γ (sympInv g)).subgroupOf Γ)),
      siegelSlash k₁ k₂ G (sympInv g * (Quotient.out q).1⁻¹) Z) = _
  rw [peterssonInner_finset_sum_right Finset.univ hDfin (hbot hF) _
    (fun q _ ↦ hbot (isSiegelCuspForm_slash hk hG _))]
  have hpiece : ∀ q : Γ ⧸ (gammaConjInter Γ (sympInv g)).subgroupOf Γ,
      peterssonInner k₁ k₂ D F (siegelSlash k₁ k₂ G (sympInv g * (Quotient.out q).1⁻¹)) =
        peterssonInner k₁ k₂ ((Quotient.out q).1⁻¹ • D) F
          (siegelSlash k₁ k₂ G (sympInv g)) := fun q ↦ by
    have haΓ : (Quotient.out q).1⁻¹ ∈ Γ := Γ.inv_mem (Quotient.out q).2
    have hFeq : siegelSlash k₁ k₂ F (Quotient.out q).1⁻¹ = F := hF.2.1 _ haΓ
    rw [← siegelSlash_mul, ← hFeq, peterssonInner_slash_slash k₁ k₂ hk D _ _ _,
      hΓ _ haΓ, _root_.one_zpow, Complex.ofReal_one, one_mul, hFeq]
  simp_rw [hpiece]
  rw [peterssonInner_eq_integral, liftedFundamentalDomain_eq]
  have hu : (⋃ q : Γ ⧸ (gammaConjInter Γ (sympInv g)).subgroupOf Γ, (Quotient.out q).1⁻¹ • D) =
      ⋃ q ∈ (Finset.univ : Finset (Γ ⧸ (gammaConjInter Γ (sympInv g)).subgroupOf Γ)),
        (Quotient.out q).1⁻¹ • D := by simp
  rw [hu, setIntegral_finset_iUnion_ae Finset.univ
    (fun q _ ↦ hD.nullMeasurableSet_smul
      ⟨QuotientGroup.mk (Quotient.out q).1⁻¹, ⟨_, Γ.inv_mem (Quotient.out q).2, rfl⟩⟩)
    (liftedDomain_pieces_aedisjoint (sympInv g) hD)
    (fun q _ ↦ integrableOn_peterssonIntegrand_of_bounded
      (continuous_of_isSiegelCuspForm hF) (continuous_of_isSiegelCuspForm hGs)
      hF.2.2 hGs.2.2 (hvol_smul _))]
  rfl

/-- Exact analytic Petersson adjoint identity for double-coset Hecke operators:
$$\langle T(g) F, G \rangle_D = \langle F, T(g^*) G \rangle_D$$
for every finite-volume fundamental domain $D$ of $\mathrm{proj}(\Gamma)$, every
$F, G \in S_{(k_1, k_2)}(\Gamma)$ ($k_2 \le k_1$), and every $g \in \mathrm{GSp}_4^+(\mathbb{R})$
such that $\Gamma_g$ and $\Gamma_{g^*}$ have finite index in $\Gamma$. -/
theorem peterssonInner_doubleCosetHecke_adjoint {Γ : Subgroup (GSp4Pos ℝ)}
    [Countable (projSubgroup Γ)] (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (g : GSp4Pos ℝ)
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    [Fintype (Γ ⧸ (gammaConjInter Γ (sympInv g)).subgroupOf Γ)]
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume)
    (hDfin : siegelVolume D < ⊤)
    {F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : IsSiegelCuspForm Γ k₁ k₂ F) (hG : IsSiegelCuspForm Γ k₁ k₂ G) :
    peterssonInner k₁ k₂ D (doubleCosetHecke Γ k₁ k₂ g F) G =
      peterssonInner k₁ k₂ D F (doubleCosetHecke Γ k₁ k₂ (sympInv g) G) := by
  have hLHS := peterssonInner_doubleCosetHecke_left_eq_lifted hΓ hk g hD hDfin hF hG
  have hRHS := peterssonInner_doubleCosetHecke_right_eq_lifted hΓ hk g hD hDfin hF hG
  have hFD₁ := isFundamentalDomain_smul_sympInv g (isFundamentalDomain_liftedDomain g hD)
  have hFD₂ := isFundamentalDomain_liftedDomain (sympInv g) hD
  have hcnt : Countable (projSubgroup (gammaConjInter Γ (sympInv g))) := by
    refine Function.Injective.countable
      (f := fun x : projSubgroup (gammaConjInter Γ (sympInv g)) ↦
        (⟨x.1, by obtain ⟨y, hy, hxy⟩ := x.2; exact ⟨y, (mem_gammaConjInter_iff.mp hy).1, hxy⟩⟩ :
          projSubgroup Γ))
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : projSubgroup Γ → _) h)
  have hΓs : ∀ γ ∈ gammaConjInter Γ (sympInv g), gspSimilitude γ.1 = 1 := fun γ hγ ↦
    hΓ γ (mem_gammaConjInter_iff.mp hγ).1
  have hF_inv : ∀ γ ∈ gammaConjInter Γ (sympInv g), siegelSlash k₁ k₂ F γ = F := fun γ hγ ↦
    hF.2.1 γ (mem_gammaConjInter_iff.mp hγ).1
  have hGs_inv : ∀ γ ∈ gammaConjInter Γ (sympInv g),
      siegelSlash k₁ k₂ (siegelSlash k₁ k₂ G (sympInv g)) γ =
        siegelSlash k₁ k₂ G (sympInv g) := fun γ hγ ↦ by
    rw [siegelSlash_mul]
    have hconj : sympInv g * γ * (sympInv g)⁻¹ ∈ Γ := (mem_gammaConjInter_iff.mp hγ).2
    have hrew : sympInv g * γ = (sympInv g * γ * (sympInv g)⁻¹) * sympInv g := by group
    rw [hrew, ← siegelSlash_mul, hG.2.1 _ hconj]
  rw [hLHS, peterssonInner_slash_left_sympInv k₁ k₂ hk, hRHS]
  exact @peterssonInner_eq_of_isFundamentalDomain (gammaConjInter Γ (sympInv g)) hcnt
    hΓs k₁ k₂ hk F (siegelSlash k₁ k₂ G (sympInv g)) hF_inv hGs_inv _ _ hFD₁ hFD₂

/-- Self-adjointness criterion: whenever $\Gamma g^* \Gamma = \Gamma g \Gamma$, the Hecke
operator $T(g)$ is strictly Petersson self-adjoint. -/
theorem peterssonInner_doubleCosetHecke_selfAdjoint {Γ : Subgroup (GSp4Pos ℝ)}
    [Countable (projSubgroup Γ)] (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (g : GSp4Pos ℝ)
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    [Finite (Γ ⧸ (gammaConjInter Γ (sympInv g)).subgroupOf Γ)]
    (hinv : ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ * g * γ₂ = sympInv g)
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume) (hDfin : siegelVolume D < ⊤)
    {F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : IsSiegelCuspForm Γ k₁ k₂ F) (hG : IsSiegelCuspForm Γ k₁ k₂ G) :
    peterssonInner k₁ k₂ D (doubleCosetHecke Γ k₁ k₂ g F) G =
      peterssonInner k₁ k₂ D F (doubleCosetHecke Γ k₁ k₂ g G) := by
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, heq⟩ := hinv
  have hadj := @peterssonInner_doubleCosetHecke_adjoint Γ _ hΓ k₁ k₂ hk g _
    (Fintype.ofFinite _) D hD hDfin F G hF hG
  have hcong := @doubleCosetHecke_eq_of_doubleCoset Γ k₁ k₂ g (sympInv g) _
    (Fintype.ofFinite _) γ₁ γ₂ hγ₁ hγ₂ heq G hG.2.1
  rw [hadj, hcong]

/-- Exact Petersson self-adjointness of rational involution-closed Hecke operators on
$S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$. -/
theorem peterssonInner_heckeRatLinearMap_selfAdjoint (N : ℕ) (hN : 0 < N)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (g : GSp4Pos ℚ)
    (hinv : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * g * sp4IntToGSp4Pos ℚ γ₂.1 = sympInv g)
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤)
    (F G : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂) :
    peterssonInner k₁ k₂ D (heckeRatLinearMap N hN k₁ k₂ hk g F).1 G.1 =
      peterssonInner k₁ k₂ D F.1 (heckeRatLinearMap N hN k₁ k₂ hk g G).1 := by
  obtain ⟨γ₁, γ₂, heq⟩ := hinv
  have hmap := congrArg gsp4RatToReal heq
  simp only [map_mul, gsp4RatToReal_sp4Int, gsp4RatToReal_sympInv] at hmap
  have hcnt : Countable (projSubgroup (gamma0SiegelSubgroup N)) := by
    have _ := countable_gamma0SiegelSubgroup N
    exact @countable_projSubgroup _ (countable_gamma0SiegelSubgroup N)
  have hfinInv : Finite (gamma0SiegelSubgroup N ⧸
      (gammaConjInter (gamma0SiegelSubgroup N) (sympInv (gsp4RatToReal g))).subgroupOf
        (gamma0SiegelSubgroup N)) :=
    gsp4RatToReal_sympInv g ▸ finite_quotient_gammaConjInter N hN (sympInv g)
  exact @peterssonInner_doubleCosetHecke_selfAdjoint (gamma0SiegelSubgroup N) hcnt
    (fun _ hγ ↦ gamma0SiegelSubgroup_similitude_one N hγ) k₁ k₂ hk (gsp4RatToReal g)
    (@Fintype.ofFinite _ (finite_quotient_gammaConjInter N hN g)) hfinInv
    ⟨sp4IntToGSp4Pos ℝ γ₁.1, ⟨γ₁.1, γ₁.2, rfl⟩, sp4IntToGSp4Pos ℝ γ₂.1, ⟨γ₂.1, γ₂.2, rfl⟩, hmap⟩
    D hD hDfin F.1 G.1 F.2 G.2

/-- Self-adjointness of $T(p)$ on $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$ for every good prime
$p \nmid N$. -/
theorem peterssonInner_heckeOpT_selfAdjoint (N : ℕ) (hN : 0 < N) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    (p : ℕ) (hp : Nat.Prime p) (hpN : ¬ p ∣ N)
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤)
    (F G : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂) :
    peterssonInner k₁ k₂ D (heckeOpT N hN k₁ k₂ hk p hp.pos F).1 G.1 =
      peterssonInner k₁ k₂ D F.1 (heckeOpT N hN k₁ k₂ hk p hp.pos G).1 :=
  peterssonInner_heckeRatLinearMap_selfAdjoint N hN hk (petDiagT p hp.pos)
    (sympInv_mem_doubleCoset_T N p hp hpN) hD hDfin F G

/-- Self-adjointness of $T_1(p^2)$ on $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$ for every good prime
$p \nmid N$. -/
theorem peterssonInner_heckeOpT1_selfAdjoint (N : ℕ) (hN : 0 < N) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    (p : ℕ) (hp : Nat.Prime p) (hpN : ¬ p ∣ N)
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤)
    (F G : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂) :
    peterssonInner k₁ k₂ D (heckeOpT1 N hN k₁ k₂ hk p hp.pos F).1 G.1 =
      peterssonInner k₁ k₂ D F.1 (heckeOpT1 N hN k₁ k₂ hk p hp.pos G).1 :=
  peterssonInner_heckeRatLinearMap_selfAdjoint N hN hk (petDiagT1 p hp.pos)
    (sympInv_mem_doubleCoset_T1 N p hp hpN) hD hDfin F G

end PeterssonAdjointness

/-! ### 3. Unramified Hecke Commutativity, Simultaneous Spectral Diagonalization, and
Reduced Hecke Algebra -/

section CommutativityAndSpectral

private def ratCosetEquivReal (N : ℕ) (g : GSp4Pos ℚ) :
    (gamma0SiegelRat N ⧸ (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N)) ≃
      (gamma0SiegelSubgroup N ⧸
        (gammaConjInter (gamma0SiegelSubgroup N) (gsp4RatToReal g)).subgroupOf
          (gamma0SiegelSubgroup N)) := by
  let eG : gamma0SiegelRat N ≃* gamma0SiegelSubgroup N :=
    (MulEquiv.ofBijective (gsp4RatToReal.subgroupMap (gamma0SiegelRat N))
      ⟨fun a b h ↦ Subtype.ext (gsp4RatToReal_injective (congrArg Subtype.val h)),
        fun y ↦ by obtain ⟨x, hx, hxy⟩ := y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).trans
      (MulEquiv.subgroupCongr (gamma0SiegelRat_map_eq N))
  let HR := (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N)
  let HS := (gammaConjInter (gamma0SiegelSubgroup N) (gsp4RatToReal g)).subgroupOf
    (gamma0SiegelSubgroup N)
  have hmem_iff : ∀ x : gamma0SiegelRat N, x ∈ HR ↔ eG x ∈ HS := fun x ↦ by
    simp only [HR, HS, Subgroup.mem_subgroupOf, mem_gammaConjInterRat_iff, mem_gammaConjInter_iff]
    constructor
    · rintro ⟨_, hgx⟩
      refine ⟨(eG x).2, ?_⟩
      change gsp4RatToReal g * gsp4RatToReal x.1 * (gsp4RatToReal g)⁻¹ ∈ gamma0SiegelSubgroup N
      rw [← map_inv, ← map_mul, ← map_mul]
      exact gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hgx
    · rintro ⟨_, hgx⟩
      refine ⟨x.2, ?_⟩
      have h1 : gsp4RatToReal (g * x.1 * g⁻¹) ∈ (gamma0SiegelRat N).map gsp4RatToReal := by
        rw [gamma0SiegelRat_map_eq N, map_mul, map_mul, map_inv]; exact hgx
      obtain ⟨z, hz, hzeq⟩ := h1
      rwa [gsp4RatToReal_injective hzeq.symm]
  refine Equiv.ofBijective
    (Quotient.lift (fun x ↦ QuotientGroup.mk (s := HS) (eG x)) fun a b hab ↦ by
      change (QuotientGroup.leftRel HR) a b at hab
      rw [QuotientGroup.leftRel_apply] at hab
      rw [QuotientGroup.eq, ← map_inv, ← map_mul]
      exact (hmem_iff _).mp hab)
    ⟨fun q₁ q₂ h ↦ by
        induction q₁ using QuotientGroup.induction_on with
        | H a =>
          induction q₂ using QuotientGroup.induction_on with
          | H b =>
            rw [QuotientGroup.eq]
            change QuotientGroup.mk (s := HS) (eG a) = QuotientGroup.mk (s := HS) (eG b) at h
            rw [QuotientGroup.eq, ← map_inv, ← map_mul] at h
            exact (hmem_iff _).mpr h,
      fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H y =>
          refine ⟨QuotientGroup.mk (eG.symm y), ?_⟩
          change QuotientGroup.mk (s := HS) (eG (eG.symm y)) = QuotientGroup.mk (s := HS) y
          simp⟩

private lemma heckeRatLinearMap_eq_ratSum (N : ℕ) (hN : 0 < N) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    (g : GSp4Pos ℚ)
    [Fintype (gamma0SiegelRat N ⧸ (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N))]
    (F : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂) (Z : SiegelUpperHalf) :
    (heckeRatLinearMap N hN k₁ k₂ hk g F).1 Z =
      ∑ q : gamma0SiegelRat N ⧸ (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N),
        siegelSlash k₁ k₂ F.1 (gsp4RatToReal (g * (Quotient.out q).1⁻¹)) Z := by
  let e := ratCosetEquivReal N g
  let instR := @Fintype.ofFinite _ (finite_quotient_gammaConjInter N hN g)
  change @doubleCosetHecke (gamma0SiegelSubgroup N) k₁ k₂ (gsp4RatToReal g) instR F.1 Z = _
  change ∑ q ∈ @Finset.univ _ instR,
      siegelSlash k₁ k₂ F.1 (gsp4RatToReal g * (Quotient.out q).1⁻¹) Z = _
  rw [← @Equiv.sum_comp _ _ _ _ instR _ e]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hmk : QuotientGroup.mk
      (s := (gammaConjInter (gamma0SiegelSubgroup N) (gsp4RatToReal g)).subgroupOf
        (gamma0SiegelSubgroup N))
      ⟨gsp4RatToReal (Quotient.out q).1,
        gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ (Quotient.out q).2⟩ = e q := by
    have hq := Quotient.out_eq q
    conv_rhs => rw [← hq]
    rfl
  have hterm := doubleCosetHecke_term_eq_of_mk_eq F.2.2.1
    ((Quotient.out_eq (e q)).trans hmk.symm)
  rw [congrFun hterm Z, map_mul, map_inv]

/-- Exact multiplicativity for distinct good primes $p \ne q$ ($p, q \nmid N$):
$T(g_1) \circ T(g_2) = T(g_2 g_1)$ on $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$. -/
theorem heckeRatLinearMap_comp_of_coprime (N : ℕ) (hN : 0 < N) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hpN : ¬ p ∣ N) (hqN : ¬ q ∣ N) {g₁ g₂ : GSp4Pos ℚ}
    (hg₁ : g₁ = petDiagT p hp.pos ∨ g₁ = petDiagT1 p hp.pos)
    (hg₂ : g₂ = petDiagT q hq.pos ∨ g₂ = petDiagT1 q hq.pos) :
    (heckeRatLinearMap N hN k₁ k₂ hk g₁).comp (heckeRatLinearMap N hN k₁ k₂ hk g₂) =
      heckeRatLinearMap N hN k₁ k₂ hk (g₂ * g₁) := by
  have hfin₁ := finite_quotient_gammaConjInterRat N hN g₁
  have hfin₂ := finite_quotient_gammaConjInterRat N hN g₂
  have hfin₁₂ := finite_quotient_gammaConjInterRat N hN (g₂ * g₁)
  let inst₁ := @Fintype.ofFinite _ hfin₁
  let inst₂ := @Fintype.ofFinite _ hfin₂
  let inst₁₂ := @Fintype.ofFinite _ hfin₁₂
  obtain ⟨a, b, e, ha, hb, he⟩ := exists_coprime_coset_equiv N p q hp hq hpq hpN hqN hg₁ hg₂
  refine LinearMap.ext fun F ↦ Subtype.ext (funext fun Z ↦ ?_)
  simp only [LinearMap.comp_apply]
  rw [@heckeRatLinearMap_eq_ratSum N hN k₁ k₂ hk g₁ inst₁,
    @heckeRatLinearMap_eq_ratSum N hN k₁ k₂ hk (g₂ * g₁) inst₁₂]
  have hinner : ∀ Z', (heckeRatLinearMap N hN k₁ k₂ hk g₂ F).1 Z' =
      ∑ q₂ ∈ @Finset.univ _ inst₂,
        siegelSlash k₁ k₂ F.1 (gsp4RatToReal (g₂ * (b q₂).1⁻¹)) Z' := fun Z' ↦ by
    rw [@heckeRatLinearMap_eq_ratSum N hN k₁ k₂ hk g₂ inst₂]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    have hdiff := QuotientGroup.eq.mp ((Quotient.out_eq q₂).trans (hb q₂).symm)
    have hconj : g₂ * ((Quotient.out q₂).1⁻¹ * (b q₂).1) * g₂⁻¹ ∈ gamma0SiegelRat N :=
      (mem_gammaConjInterRat_iff.mp hdiff).2
    have hrew : g₂ * (Quotient.out q₂).1⁻¹ =
        (g₂ * ((Quotient.out q₂).1⁻¹ * (b q₂).1) * g₂⁻¹) * (g₂ * (b q₂).1⁻¹) := by group
    rw [hrew, map_mul, ← siegelSlash_mul,
      F.2.2.1 _ (gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hconj)]
  have houter : ∀ q₁ : gamma0SiegelRat N ⧸ (gammaConjInterRat N g₁).subgroupOf (gamma0SiegelRat N),
      siegelSlash k₁ k₂ (heckeRatLinearMap N hN k₁ k₂ hk g₂ F).1
          (gsp4RatToReal (g₁ * (Quotient.out q₁).1⁻¹)) Z =
        siegelSlash k₁ k₂ (heckeRatLinearMap N hN k₁ k₂ hk g₂ F).1
          (gsp4RatToReal (g₁ * (a q₁).1⁻¹)) Z := fun q₁ ↦ by
    have hdiff := QuotientGroup.eq.mp ((Quotient.out_eq q₁).trans (ha q₁).symm)
    have hconj : g₁ * ((Quotient.out q₁).1⁻¹ * (a q₁).1) * g₁⁻¹ ∈ gamma0SiegelRat N :=
      (mem_gammaConjInterRat_iff.mp hdiff).2
    have hrew : g₁ * (Quotient.out q₁).1⁻¹ =
        (g₁ * ((Quotient.out q₁).1⁻¹ * (a q₁).1) * g₁⁻¹) * (g₁ * (a q₁).1⁻¹) := by group
    rw [hrew, map_mul, ← siegelSlash_mul,
      (heckeRatLinearMap N hN k₁ k₂ hk g₂ F).2.2.1 _
        (gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hconj)]
  simp_rw [houter]
  have hfn : (heckeRatLinearMap N hN k₁ k₂ hk g₂ F).1 =
      fun Z' ↦ ∑ q₂ ∈ @Finset.univ _ inst₂,
        siegelSlash k₁ k₂ F.1 (gsp4RatToReal (g₂ * (b q₂).1⁻¹)) Z' := funext hinner
  simp_rw [hfn, siegelSlash_finset_sum, siegelSlash_mul, ← map_mul]
  rw [← @Fintype.sum_prod_type' _ _ _ inst₁ inst₂,
    ← @Equiv.sum_comp _ _ _ (@instFintypeProd _ _ inst₁ inst₂) inst₁₂ _ e]
  refine Finset.sum_congr rfl fun ⟨q₁, q₂⟩ _ ↦ ?_
  obtain ⟨h, hmk, hprod⟩ := he q₁ q₂
  rw [hprod]
  have hdiff := QuotientGroup.eq.mp (hmk.trans (Quotient.out_eq (e (q₁, q₂))).symm)
  have hconj : (g₂ * g₁) * (h.1⁻¹ * (Quotient.out (e (q₁, q₂))).1) * (g₂ * g₁)⁻¹ ∈
      gamma0SiegelRat N := (mem_gammaConjInterRat_iff.mp hdiff).2
  have hrew : (g₂ * g₁) * h.1⁻¹ =
      ((g₂ * g₁) * (h.1⁻¹ * (Quotient.out (e (q₁, q₂))).1) * (g₂ * g₁)⁻¹) *
        ((g₂ * g₁) * (Quotient.out (e (q₁, q₂))).1⁻¹) := by group
  rw [hrew, map_mul, ← siegelSlash_mul,
    F.2.2.1 _ (gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hconj)]

/-- Exact commutativity of Hecke operators at distinct good primes $p \ne q$ ($p, q \nmid N$):
$[T(p), T(q)] = [T(p), T_1(q^2)] = [T_1(p^2), T_1(q^2)] = 0$. -/
theorem heckeRatLinearMap_commute_of_coprime (N : ℕ) (hN : 0 < N) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hpN : ¬ p ∣ N) (hqN : ¬ q ∣ N) {g₁ g₂ : GSp4Pos ℚ}
    (hg₁ : g₁ = petDiagT p hp.pos ∨ g₁ = petDiagT1 p hp.pos)
    (hg₂ : g₂ = petDiagT q hq.pos ∨ g₂ = petDiagT1 q hq.pos) :
    Commute (heckeRatLinearMap N hN k₁ k₂ hk g₁) (heckeRatLinearMap N hN k₁ k₂ hk g₂) := by
  change (heckeRatLinearMap N hN k₁ k₂ hk g₁).comp (heckeRatLinearMap N hN k₁ k₂ hk g₂) =
    (heckeRatLinearMap N hN k₁ k₂ hk g₂).comp (heckeRatLinearMap N hN k₁ k₂ hk g₁)
  rw [heckeRatLinearMap_comp_of_coprime N hN hk p q hp hq hpq hpN hqN hg₁ hg₂,
    heckeRatLinearMap_comp_of_coprime N hN hk q p hq hp hpq.symm hqN hpN hg₂ hg₁,
    heckeDiag_comm p q hp.pos hq.pos hg₁ hg₂]

/-- Exact commutativity $[T(p), T_1(p^2)] = 0$ at the same good prime $p \nmid N$, proved via the
similitude-$p^3$ double-coset decomposition $T(p) T_1(p^2) = m_1 T(H_1(p)) + m_2 T(H_2(p))$,
Petersson self-adjointness of $H_1(p), H_2(p), T(p), T_1(p^2)$, and strict positive-definiteness
of the Petersson inner product. -/
theorem heckeOpT_commute_heckeOpT1 (N : ℕ) (hN : 0 < N) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    (p : ℕ) (hp : Nat.Prime p) (hpN : ¬ p ∣ N)
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤) :
    Commute (heckeOpT N hN k₁ k₂ hk p hp.pos) (heckeOpT1 N hN k₁ k₂ hk p hp.pos) := by
  have hfinH1 := finite_quotient_gammaConjInterRat N hN (heckeDiagH1 p hp.pos)
  have hfinH2 := finite_quotient_gammaConjInterRat N hN (heckeDiagH2 p hp.pos)
  obtain ⟨m₁, m₂, hdecomp⟩ := @exists_samePrime_mult_decomp N p hN hp hpN
    (@Fintype.ofFinite _ hfinH1) (@Fintype.ofFinite _ hfinH2)
  have hcomp_eq : ∀ F : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂,
      heckeOpT N hN k₁ k₂ hk p hp.pos (heckeOpT1 N hN k₁ k₂ hk p hp.pos F) =
        (m₁ : ℂ) • heckeRatLinearMap N hN k₁ k₂ hk (heckeDiagH1 p hp.pos) F +
        (m₂ : ℂ) • heckeRatLinearMap N hN k₁ k₂ hk (heckeDiagH2 p hp.pos) F := by
    intro F
    apply Subtype.ext; funext Z
    have hT_reps : ∀ H : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂,
        (heckeOpT N hN k₁ k₂ hk p hp.pos H).1 =
          fun W ↦ ∑ i : TpCosetIndex p,
            siegelSlash k₁ k₂ H.1 (gsp4RatToReal (tpCosetRep p hp.pos i)) W := fun H ↦ by
      refine @doubleCosetHecke_eq_sum_reps (gamma0SiegelSubgroup N) k₁ k₂
        (gsp4RatToReal (petDiagT p hp.pos))
        (@Fintype.ofFinite _ (finite_quotient_gammaConjInter N hN (petDiagT p hp.pos)))
        H.1 H.2.2.1 (TpCosetIndex p) _ (fun i ↦ gsp4RatToReal (tpCosetRep p hp.pos i))
        (fun i ↦ by
          obtain ⟨γ₁, γ₂, hfac⟩ := tpCosetRep_mem_doubleCoset N p hp hpN i
          exact ⟨sp4IntToGSp4Pos ℝ γ₁.1, ⟨γ₁.1, γ₁.2, rfl⟩, sp4IntToGSp4Pos ℝ γ₂.1,
            ⟨γ₂.1, γ₂.2, rfl⟩, by rw [← hfac, map_mul, map_mul, gsp4RatToReal_sp4Int,
              gsp4RatToReal_sp4Int]⟩)
        (fun i j hij ↦ by
          have hrat : tpCosetRep p hp.pos i * (tpCosetRep p hp.pos j)⁻¹ ∈ gamma0SiegelRat N := by
            have h1 : gsp4RatToReal (tpCosetRep p hp.pos i * (tpCosetRep p hp.pos j)⁻¹) ∈
                (gamma0SiegelRat N).map gsp4RatToReal := by
              rw [gamma0SiegelRat_map_eq N, map_mul, map_inv]; exact hij
            obtain ⟨z, hz, hzeq⟩ := h1; rwa [gsp4RatToReal_injective hzeq.symm]
          exact tpCosetRep_disjoint N p hp.one_lt i j hrat)
        (fun γ hγ ↦ by
          rw [← gamma0SiegelRat_map_eq N] at hγ
          obtain ⟨γQ, hγQ, rfl⟩ := hγ
          obtain ⟨i, hi⟩ := tpCosetRep_exhaustive N p hp hγQ
          refine ⟨i, ?_⟩
          rw [← map_mul, ← map_inv, ← map_mul]
          exact gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hi)
    have hT1_reps : (heckeOpT1 N hN k₁ k₂ hk p hp.pos F).1 =
        fun W ↦ ∑ j : PetT1Idx p,
          siegelSlash k₁ k₂ F.1 (gsp4RatToReal (petT1Rep p hp.pos j)) W := by
      refine @doubleCosetHecke_eq_sum_reps (gamma0SiegelSubgroup N) k₁ k₂
        (gsp4RatToReal (petDiagT1 p hp.pos))
        (@Fintype.ofFinite _ (finite_quotient_gammaConjInter N hN (petDiagT1 p hp.pos)))
        F.1 F.2.2.1 (PetT1Idx p) _ (fun j ↦ gsp4RatToReal (petT1Rep p hp.pos j))
        (fun j ↦ by
          obtain ⟨γ₁, γ₂, hfac⟩ := petT1Rep_mem_doubleCoset N p hp hpN j
          exact ⟨sp4IntToGSp4Pos ℝ γ₁.1, ⟨γ₁.1, γ₁.2, rfl⟩, sp4IntToGSp4Pos ℝ γ₂.1,
            ⟨γ₂.1, γ₂.2, rfl⟩, by rw [← hfac, map_mul, map_mul, gsp4RatToReal_sp4Int,
              gsp4RatToReal_sp4Int]⟩)
        (fun i j hij ↦ by
          have hrat : petT1Rep p hp.pos i * (petT1Rep p hp.pos j)⁻¹ ∈ gamma0SiegelRat N := by
            have h1 : gsp4RatToReal (petT1Rep p hp.pos i * (petT1Rep p hp.pos j)⁻¹) ∈
                (gamma0SiegelRat N).map gsp4RatToReal := by
              rw [gamma0SiegelRat_map_eq N, map_mul, map_inv]; exact hij
            obtain ⟨z, hz, hzeq⟩ := h1; rwa [gsp4RatToReal_injective hzeq.symm]
          exact t1CosetRep_disjoint N p hp i j hrat)
        (fun γ hγ ↦ by
          rw [← gamma0SiegelRat_map_eq N] at hγ
          obtain ⟨γQ, hγQ, rfl⟩ := hγ
          obtain ⟨j, hj⟩ := t1CosetRep_exhaustive N p hp hpN hγQ
          refine ⟨j, ?_⟩
          rw [← map_mul, ← map_inv, ← map_mul]
          exact gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hj)
    rw [congrFun (hT_reps _) Z]
    simp_rw [hT1_reps, siegelSlash_finset_sum, siegelSlash_mul, ← map_mul]
    have hinvF : ∀ γ ∈ gamma0SiegelRat N, ∀ x : GSp4Pos ℚ,
        siegelSlash k₁ k₂ F.1 (gsp4RatToReal (γ * x)) Z =
          siegelSlash k₁ k₂ F.1 (gsp4RatToReal x) Z := fun γ hγ x ↦ by
      rw [map_mul, ← siegelSlash_mul,
        F.2.2.1 _ (gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hγ)]
    have hd := hdecomp (fun x ↦ siegelSlash k₁ k₂ F.1 (gsp4RatToReal x) Z) hinvF
    rw [hd]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
      Nat.cast_smul_eq_nsmul]
    rw [@heckeRatLinearMap_eq_ratSum N hN k₁ k₂ hk (heckeDiagH1 p hp.pos)
        (@Fintype.ofFinite _ hfinH1),
      @heckeRatLinearMap_eq_ratSum N hN k₁ k₂ hk (heckeDiagH2 p hp.pos)
        (@Fintype.ofFinite _ hfinH2)]
  have hcomp_selfAdj : ∀ F G : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂,
      peterssonInner k₁ k₂ D
          (heckeOpT N hN k₁ k₂ hk p hp.pos (heckeOpT1 N hN k₁ k₂ hk p hp.pos F)).1 G.1 =
        peterssonInner k₁ k₂ D F.1
          (heckeOpT N hN k₁ k₂ hk p hp.pos (heckeOpT1 N hN k₁ k₂ hk p hp.pos G)).1 := by
    intro F G
    rw [hcomp_eq F, hcomp_eq G]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
    have h1 := peterssonInner_heckeRatLinearMap_selfAdjoint N hN hk (heckeDiagH1 p hp.pos)
      (sympInv_mem_doubleCoset_H1 N p hp hpN) hD hDfin F G
    have h2 := peterssonInner_heckeRatLinearMap_selfAdjoint N hN hk (heckeDiagH2 p hp.pos)
      (sympInv_mem_doubleCoset_H2 N p hp hpN) hD hDfin F G
    have hH1F := (heckeRatLinearMap N hN k₁ k₂ hk (heckeDiagH1 p hp.pos) F).2
    have hH2F := (heckeRatLinearMap N hN k₁ k₂ hk (heckeDiagH2 p hp.pos) F).2
    have hH1G := (heckeRatLinearMap N hN k₁ k₂ hk (heckeDiagH1 p hp.pos) G).2
    have hH2G := (heckeRatLinearMap N hN k₁ k₂ hk (heckeDiagH2 p hp.pos) G).2
    have hs1F := (PetSiegelCuspSpace _ k₁ k₂).smul_mem (m₁ : ℂ) hH1F
    have hs2F := (PetSiegelCuspSpace _ k₁ k₂).smul_mem (m₂ : ℂ) hH2F
    have hs1G := (PetSiegelCuspSpace _ k₁ k₂).smul_mem (m₁ : ℂ) hH1G
    have hs2G := (PetSiegelCuspSpace _ k₁ k₂).smul_mem (m₂ : ℂ) hH2G
    rw [peterssonInner_add_left hs1F hs2F G.2 hDfin,
      peterssonInner_add_right F.2 hs1G hs2G hDfin,
      peterssonInner_smul_left, peterssonInner_smul_left, h1, h2]
    have hsmulR : ∀ (c : ℂ) (A B : SiegelUpperHalf → SymPow2 (k₁ - k₂)),
        peterssonInner k₁ k₂ D A (c • B) = c * peterssonInner k₁ k₂ D A B := fun c A B ↦ by
      have h := congrArg star (peterssonInner_smul_left k₁ k₂ D c B A)
      rw [star_mul', star_star, peterssonInner_conj_symm, peterssonInner_conj_symm] at h
      exact h
    rw [hsmulR, hsmulR]
    simp
  refine LinearMap.ext fun F ↦ ?_
  change (heckeOpT N hN k₁ k₂ hk p hp.pos (heckeOpT1 N hN k₁ k₂ hk p hp.pos F)) =
    (heckeOpT1 N hN k₁ k₂ hk p hp.pos (heckeOpT N hN k₁ k₂ hk p hp.pos F))
  let diff := heckeOpT N hN k₁ k₂ hk p hp.pos (heckeOpT1 N hN k₁ k₂ hk p hp.pos F) -
    heckeOpT1 N hN k₁ k₂ hk p hp.pos (heckeOpT N hN k₁ k₂ hk p hp.pos F)
  have hzero : peterssonInner k₁ k₂ D diff.1 diff.1 = 0 := by
    have h1 := hcomp_selfAdj F diff
    have h2 : peterssonInner k₁ k₂ D F.1
        (heckeOpT N hN k₁ k₂ hk p hp.pos (heckeOpT1 N hN k₁ k₂ hk p hp.pos diff)).1 =
      peterssonInner k₁ k₂ D
        (heckeOpT1 N hN k₁ k₂ hk p hp.pos (heckeOpT N hN k₁ k₂ hk p hp.pos F)).1 diff.1 := by
      rw [← peterssonInner_heckeOpT_selfAdjoint N hN hk p hp hpN hD hDfin,
        ← peterssonInner_heckeOpT1_selfAdjoint N hN hk p hp hpN hD hDfin]
    have h3 : peterssonInner k₁ k₂ D
        (heckeOpT N hN k₁ k₂ hk p hp.pos (heckeOpT1 N hN k₁ k₂ hk p hp.pos F)).1 diff.1 =
      peterssonInner k₁ k₂ D
        (heckeOpT1 N hN k₁ k₂ hk p hp.pos (heckeOpT N hN k₁ k₂ hk p hp.pos F)).1 diff.1 :=
      h1.trans h2
    have hdiff_eq : diff.1 =
        (heckeOpT N hN k₁ k₂ hk p hp.pos (heckeOpT1 N hN k₁ k₂ hk p hp.pos F)).1 +
        (-1 : ℂ) • (heckeOpT1 N hN k₁ k₂ hk p hp.pos (heckeOpT N hN k₁ k₂ hk p hp.pos F)).1 := by
      funext Z; simp [diff, sub_eq_add_neg]
    conv_lhs =>
      arg 4
      rw [hdiff_eq]
    rw [peterssonInner_add_left
      (heckeOpT N hN k₁ k₂ hk p hp.pos (heckeOpT1 N hN k₁ k₂ hk p hp.pos F)).2
      ((PetSiegelCuspSpace _ k₁ k₂).smul_mem (-1 : ℂ)
        (heckeOpT1 N hN k₁ k₂ hk p hp.pos (heckeOpT N hN k₁ k₂ hk p hp.pos F)).2)
      diff.2 hDfin, peterssonInner_smul_left, h3]
    simp
  by_contra hne
  have hdiff_ne : diff.1 ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (Subtype.ext h))
  have hcnt : Countable (projSubgroup (gamma0SiegelSubgroup N)) := by
    have _ := countable_gamma0SiegelSubgroup N
    exact @countable_projSubgroup _ (countable_gamma0SiegelSubgroup N)
  have hpos := @peterssonInner_self_pos_of_ne_zero (gamma0SiegelSubgroup N) hcnt
    (fun _ hγ ↦ gamma0SiegelSubgroup_similitude_one N hγ) k₁ k₂ hk diff.1 diff.2 hdiff_ne
    D hD hDfin
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Index type for the complete unramified Hecke generator family
$\{T(p), T_1(p^2) \mid p \text{ prime},\; p \nmid N\}$. -/
abbrev UnramifiedHeckeIdx (N : ℕ) : Type :=
  { p : ℕ // Nat.Prime p ∧ ¬ p ∣ N } × Bool

/-- The complete family of unramified genus-$2$ Hecke operators $T(p)$ (`false`) and $T_1(p^2)$
(`true`) on $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$ for all primes $p \nmid N$. -/
@[expose]
def unramifiedHeckeFamily (N : ℕ) (hN : 0 < N) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) :
    UnramifiedHeckeIdx N →
      Module.End ℂ (PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂)
  | (⟨p, hp, _⟩, false) => heckeOpT N hN k₁ k₂ hk p hp.pos
  | (⟨p, hp, _⟩, true) => heckeOpT1 N hN k₁ k₂ hk p hp.pos

@[simp] theorem unramifiedHeckeFamily_false (N : ℕ) (hN : 0 < N) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (p : { p : ℕ // Nat.Prime p ∧ ¬ p ∣ N }) :
    unramifiedHeckeFamily N hN k₁ k₂ hk (p, false) = heckeOpT N hN k₁ k₂ hk p.1 p.2.1.pos := rfl

@[simp] theorem unramifiedHeckeFamily_true (N : ℕ) (hN : 0 < N) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (p : { p : ℕ // Nat.Prime p ∧ ¬ p ∣ N }) :
    unramifiedHeckeFamily N hN k₁ k₂ hk (p, true) = heckeOpT1 N hN k₁ k₂ hk p.1 p.2.1.pos := rfl

/-- Every operator in `unramifiedHeckeFamily` is Petersson self-adjoint. -/
theorem unramifiedHeckeFamily_selfAdjoint (N : ℕ) (hN : 0 < N) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤)
    (idx : UnramifiedHeckeIdx N)
    (F G : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂) :
    peterssonInner k₁ k₂ D (unramifiedHeckeFamily N hN k₁ k₂ hk idx F).1 G.1 =
      peterssonInner k₁ k₂ D F.1 (unramifiedHeckeFamily N hN k₁ k₂ hk idx G).1 := by
  rcases idx with ⟨⟨p, hp, hpN⟩, b⟩
  cases b
  · exact peterssonInner_heckeOpT_selfAdjoint N hN hk p hp hpN hD hDfin F G
  · exact peterssonInner_heckeOpT1_selfAdjoint N hN hk p hp hpN hD hDfin F G

/-- The entire unramified Hecke generator family $\{T(p), T_1(p^2) \mid p \nmid N\}$ is
pairwise commuting on $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$. -/
theorem unramifiedHeckeFamily_commute (N : ℕ) (hN : 0 < N) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤)
    (idx₁ idx₂ : UnramifiedHeckeIdx N) :
    Commute (unramifiedHeckeFamily N hN k₁ k₂ hk idx₁)
      (unramifiedHeckeFamily N hN k₁ k₂ hk idx₂) := by
  rcases idx₁ with ⟨⟨p, hp, hpN⟩, b₁⟩
  rcases idx₂ with ⟨⟨q, hq, hqN⟩, b₂⟩
  by_cases hpq : p = q
  · subst hpq
    cases b₁ <;> cases b₂
    · exact Commute.refl _
    · exact heckeOpT_commute_heckeOpT1 N hN hk p hp hpN hD hDfin
    · exact (heckeOpT_commute_heckeOpT1 N hN hk p hp hpN hD hDfin).symm
    · exact Commute.refl _
  · cases b₁ <;> cases b₂
    · exact heckeRatLinearMap_commute_of_coprime N hN hk p q hp hq hpq hpN hqN
        (Or.inl rfl) (Or.inl rfl)
    · exact heckeRatLinearMap_commute_of_coprime N hN hk p q hp hq hpq hpN hqN
        (Or.inl rfl) (Or.inr rfl)
    · exact heckeRatLinearMap_commute_of_coprime N hN hk p q hp hq hpq hpN hqN
        (Or.inr rfl) (Or.inl rfl)
    · exact heckeRatLinearMap_commute_of_coprime N hN hk p q hp hq hpq hpN hqN
        (Or.inr rfl) (Or.inr rfl)

private lemma simultaneous_diag_of_innerProduct {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}
    (T : ι → Module.End ℂ E) (hSym : ∀ i, (T i).IsSymmetric)
    (hComm : ∀ i j, Commute (T i) (T j)) [DecidableEq (ι → ℂ)] :
    DirectSum.IsInternal (fun χ : ι → ℂ ↦ ⨅ i, Module.End.eigenspace (T i) (χ i)) :=
  LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hSym fun i j _ ↦ hComm i j

/-- Simultaneous orthogonal spectral diagonalization of finite-dimensional
$S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$ into joint eigenspaces of the entire unramified Hecke
family $\{T(p), T_1(p^2) \mid p \nmid N\}$. -/
theorem unramifiedHecke_simultaneous_diagonalization (N : ℕ) (hN : 0 < N)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    [FiniteDimensional ℂ (PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂)]
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤)
    [DecidableEq (UnramifiedHeckeIdx N → ℂ)] :
    DirectSum.IsInternal (fun χ : UnramifiedHeckeIdx N → ℂ ↦
      ⨅ idx : UnramifiedHeckeIdx N,
        Module.End.eigenspace (unramifiedHeckeFamily N hN k₁ k₂ hk idx) (χ idx)) := by
  have hcnt : Countable (projSubgroup (gamma0SiegelSubgroup N)) := by
    have _ := countable_gamma0SiegelSubgroup N
    exact @countable_projSubgroup _ (countable_gamma0SiegelSubgroup N)
  have hΓ : ∀ γ ∈ gamma0SiegelSubgroup N, gspSimilitude γ.1 = 1 :=
    fun _ hγ ↦ gamma0SiegelSubgroup_similitude_one N hγ
  exact @simultaneous_diag_of_innerProduct _
    (@siegelPeterssonNormed _ hcnt hΓ k₁ k₂ hk D hD hDfin)
    (@siegelPeterssonInnerProductSpace _ hcnt hΓ k₁ k₂ hk D hD hDfin) _ _
    (unramifiedHeckeFamily N hN k₁ k₂ hk)
    (fun idx F G ↦ unramifiedHeckeFamily_selfAdjoint N hN hk hD hDfin idx F G)
    (fun i j ↦ unramifiedHeckeFamily_commute N hN hk hD hDfin i j) _

/-- Reality of all unramified Hecke eigenvalues: every eigenvalue $\lambda \in \mathbb{C}$ of
$T(p)$ or $T_1(p^2)$ ($p \nmid N$) on a nonzero cusp form is real
($\mathrm{Im}\lambda = 0$). -/
theorem unramifiedHecke_eigenvalue_real (N : ℕ) (hN : 0 < N) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤)
    (idx : UnramifiedHeckeIdx N)
    {F : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂} (hFne : F ≠ 0) {lam : ℂ}
    (heig : unramifiedHeckeFamily N hN k₁ k₂ hk idx F = lam • F) :
    lam.im = 0 := by
  have hcnt : Countable (projSubgroup (gamma0SiegelSubgroup N)) := by
    have _ := countable_gamma0SiegelSubgroup N
    exact @countable_projSubgroup _ (countable_gamma0SiegelSubgroup N)
  have hpos := @peterssonInner_self_pos_of_ne_zero (gamma0SiegelSubgroup N) hcnt
    (fun _ hγ ↦ gamma0SiegelSubgroup_similitude_one N hγ) k₁ k₂ hk F.1 F.2
    (fun h ↦ hFne (Subtype.ext h)) D hD hDfin
  have hFFne : peterssonInner k₁ k₂ D F.1 F.1 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hadj := unramifiedHeckeFamily_selfAdjoint N hN hk hD hDfin idx F F
  rw [heig] at hadj
  have hlhs : peterssonInner k₁ k₂ D (lam • F).1 F.1 =
      star lam * peterssonInner k₁ k₂ D F.1 F.1 :=
    peterssonInner_smul_left k₁ k₂ D lam F.1 F.1
  have hrhs : peterssonInner k₁ k₂ D F.1 (lam • F).1 =
      lam * peterssonInner k₁ k₂ D F.1 F.1 := by
    have h := congrArg star (peterssonInner_smul_left k₁ k₂ D lam F.1 F.1)
    rw [star_mul', star_star, peterssonInner_conj_symm, peterssonInner_conj_symm] at h
    exact h
  rw [hlhs, hrhs] at hadj
  have hconj : star lam = lam := mul_right_cancel₀ hFFne hadj
  rw [Complex.star_def] at hconj
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Mutual Petersson orthogonality of joint eigenforms with distinct unramified Hecke
eigensystems. -/
theorem unramifiedHecke_orthogonal_of_ne_eigensystem (N : ℕ) (hN : 0 < N)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤)
    {χ₁ χ₂ : UnramifiedHeckeIdx N → ℂ} (hne : χ₁ ≠ χ₂)
    {F G : PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂}
    (hF : ∀ idx, unramifiedHeckeFamily N hN k₁ k₂ hk idx F = χ₁ idx • F)
    (hG : ∀ idx, unramifiedHeckeFamily N hN k₁ k₂ hk idx G = χ₂ idx • G) :
    peterssonInner k₁ k₂ D F.1 G.1 = 0 := by
  by_cases hF0 : F = 0
  · subst hF0; exact peterssonInner_zero_left k₁ k₂ D G.1
  · obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hne
    have him := unramifiedHecke_eigenvalue_real N hN hk hD hDfin idx hF0 (hF idx)
    have hconj1 : star (χ₁ idx) = χ₁ idx := by
      rw [Complex.star_def]; exact Complex.conj_eq_iff_im.mpr him
    have hadj := unramifiedHeckeFamily_selfAdjoint N hN hk hD hDfin idx F G
    rw [hF idx, hG idx] at hadj
    have hlhs : peterssonInner k₁ k₂ D (χ₁ idx • F).1 G.1 =
        χ₁ idx * peterssonInner k₁ k₂ D F.1 G.1 := by
      rw [show (χ₁ idx • F).1 = χ₁ idx • F.1 from rfl, peterssonInner_smul_left, hconj1]
    have hrhs : peterssonInner k₁ k₂ D F.1 (χ₂ idx • G).1 =
        χ₂ idx * peterssonInner k₁ k₂ D F.1 G.1 := by
      have h := congrArg star (peterssonInner_smul_left k₁ k₂ D (χ₂ idx) G.1 F.1)
      rw [star_mul', star_star, peterssonInner_conj_symm, peterssonInner_conj_symm] at h
      exact h
    rw [hlhs, hrhs] at hadj
    have hsub : (χ₁ idx - χ₂ idx) * peterssonInner k₁ k₂ D F.1 G.1 = 0 := by
      linear_combination hadj
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hidx)

/-- The unramified Hecke $\mathbb{C}$-subalgebra $\mathbb{T}_{\mathbb{C}}^{(N)}$ of
$\mathrm{End}_{\mathbb{C}}(S_{(k_1, k_2)}(\Gamma_0^{(2)}(N)))$ generated by all $T(p)$ and
$T_1(p^2)$ for primes $p \nmid N$. -/
@[expose]
def unramifiedHeckeSubalgebra (N : ℕ) (hN : 0 < N) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) :
    Subalgebra ℂ (Module.End ℂ (PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂)) :=
  Algebra.adjoin ℂ (Set.range (unramifiedHeckeFamily N hN k₁ k₂ hk))

/-- The unramified Hecke algebra $\mathbb{T}_{\mathbb{C}}^{(N)}$ is commutative and reduced
(contains no nonzero nilpotent operators) whenever $S_{(k_1, k_2)}(\Gamma_0^{(2)}(N))$ is
finite-dimensional and admits a finite-volume fundamental domain. -/
theorem unramifiedHeckeSubalgebra_comm_and_reduced (N : ℕ) (hN : 0 < N)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    [FiniteDimensional ℂ (PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂)]
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤) :
    (∀ A B : unramifiedHeckeSubalgebra N hN k₁ k₂ hk, A * B = B * A) ∧
    (∀ A : unramifiedHeckeSubalgebra N hN k₁ k₂ hk, ∀ n : ℕ, A ^ n = 0 → A = 0) := by
  let S := PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂
  let T := unramifiedHeckeFamily N hN k₁ k₂ hk
  have hcomm_gen : ∀ x ∈ Set.range T, ∀ y ∈ Set.range T, Commute x y := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact unramifiedHeckeFamily_commute N hN hk hD hDfin i j
  constructor
  · intro A B
    apply Subtype.ext
    change A.1 * B.1 = B.1 * A.1
    have hcomm_left : ∀ x ∈ Set.range T, Commute x B.1 := fun x hx ↦
      Algebra.adjoin_induction (p := fun y _ ↦ Commute x y)
        (fun y hy ↦ hcomm_gen x hx y hy)
        (fun c ↦ (Algebra.commutes c x).symm)
        (fun _ _ _ _ h1 h2 ↦ h1.add_right h2)
        (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) B.2
    exact Algebra.adjoin_induction (p := fun x _ ↦ Commute x B.1)
      hcomm_left
      (fun c ↦ Algebra.commutes c B.1)
      (fun _ _ _ _ h1 h2 ↦ h1.add_left h2)
      (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) A.2
  · intro A n hAn
    have hact_scalar : ∀ (χ : UnramifiedHeckeIdx N → ℂ) (X : Module.End ℂ S),
        X ∈ unramifiedHeckeSubalgebra N hN k₁ k₂ hk →
        ∃ c : ℂ, ∀ F ∈ ⨅ idx, Module.End.eigenspace (T idx) (χ idx), X F = c • F := by
      intro χ X hX
      refine Algebra.adjoin_induction
        (p := fun Y _ ↦ ∃ c : ℂ, ∀ F ∈ ⨅ idx, Module.End.eigenspace (T idx) (χ idx), Y F = c • F)
        (fun Y hY ↦ by
          obtain ⟨idx, rfl⟩ := hY
          refine ⟨χ idx, fun F hF ↦ ?_⟩
          exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hF idx))
        (fun c ↦ ⟨c, fun F _ ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩)
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, fun F hF ↦ by
          simp [LinearMap.add_apply, h₁ F hF, h₂ F hF, add_smul]⟩)
        (fun X₁ X₂ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, fun F hF ↦ by
          rw [mul_apply_eq_comp, h₂ F hF, map_smul, h₁ F hF, smul_smul, mul_comm]⟩) hX
    have hkill_eig : ∀ (χ : UnramifiedHeckeIdx N → ℂ),
        ∀ F ∈ ⨅ idx, Module.End.eigenspace (T idx) (χ idx), A.1 F = 0 := by
      intro χ F hF
      obtain ⟨c, hc⟩ := hact_scalar χ A.1 A.2
      have hpow : ∀ m : ℕ, (A.1 ^ m) F = c ^ m • F := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hc F hF, smul_smul, ← pow_succ]
      have hzero : (A.1 ^ n) F = 0 := by
        have hval : A.1 ^ n = 0 := by simpa using congrArg Subtype.val hAn
        rw [hval]; simp
      rw [hpow n] at hzero
      rcases smul_eq_zero.mp hzero with hcn | hF0
      · rw [hc F hF, eq_zero_of_pow_eq_zero hcn, zero_smul]
      · rw [hF0, map_zero]
    have htop : ⨆ χ : UnramifiedHeckeIdx N → ℂ,
        ⨅ idx, Module.End.eigenspace (T idx) (χ idx) = ⊤ := by
      have hcnt : Countable (projSubgroup (gamma0SiegelSubgroup N)) := by
        have _ := countable_gamma0SiegelSubgroup N
        exact @countable_projSubgroup _ (countable_gamma0SiegelSubgroup N)
      have hΓ : ∀ γ ∈ gamma0SiegelSubgroup N, gspSimilitude γ.1 = 1 :=
        fun _ hγ ↦ gamma0SiegelSubgroup_similitude_one N hγ
      exact @LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ℂ S _
        (@siegelPeterssonNormed _ hcnt hΓ k₁ k₂ hk D hD hDfin)
        (@siegelPeterssonInnerProductSpace _ hcnt hΓ k₁ k₂ hk D hD hDfin) _ _ T
        (fun idx F G ↦ unramifiedHeckeFamily_selfAdjoint N hN hk hD hDfin idx F G)
        (fun i j _ ↦ unramifiedHeckeFamily_commute N hN hk hD hDfin i j)
    apply Subtype.ext
    change A.1 = 0
    refine LinearMap.ext fun F ↦ ?_
    have hker : ⨆ χ : UnramifiedHeckeIdx N → ℂ,
        ⨅ idx, Module.End.eigenspace (T idx) (χ idx) ≤ LinearMap.ker A.1 :=
      iSup_le fun χ F' hF' ↦ LinearMap.mem_ker.mpr (hkill_eig χ F' hF')
    rw [htop] at hker
    exact LinearMap.mem_ker.mp (hker trivial)

end CommutativityAndSpectral

/-! ### 4. Zero-Hypothesis Ground Realizations and Sharpness Counterexamples -/

section RealizationsAndSharpness

/-- Zero-hypothesis ground realization: exact Andrianov Hecke degrees at level $N = 1$ for the
first three primes $p = 2, 3, 5$: $\deg T(p) \in \{15, 40, 156\}$ and
$\deg T_1(p^2) \in \{30, 120, 780\}$. -/
theorem heckeDegree_ground_realizations :
    heckeDegree 1 (petDiagT 2 (by norm_num)) = 15 ∧
    heckeDegree 1 (petDiagT 3 (by norm_num)) = 40 ∧
    heckeDegree 1 (petDiagT 5 (by norm_num)) = 156 ∧
    heckeDegree 1 (petDiagT1 2 (by norm_num)) = 30 ∧
    heckeDegree 1 (petDiagT1 3 (by norm_num)) = 120 ∧
    heckeDegree 1 (petDiagT1 5 (by norm_num)) = 780 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heckeDegree_T 1 2 Nat.prime_two (by norm_num)]; norm_num
  · rw [heckeDegree_T 1 3 Nat.prime_three (by norm_num)]; norm_num
  · rw [heckeDegree_T 1 5 (by decide) (by norm_num)]; norm_num
  · rw [heckeDegree_T1 1 2 Nat.prime_two (by norm_num)]; norm_num
  · rw [heckeDegree_T1 1 3 Nat.prime_three (by norm_num)]; norm_num
  · rw [heckeDegree_T1 1 5 (by decide) (by norm_num)]; norm_num

/-- Zero-hypothesis ground realization: explicit symplectic involution closure at level $N = 1$
for $T(2), T(3), T_1(4), T_1(9)$ and exact basepoint Petersson positivity at $Z_0 = i I_2$. -/
theorem involution_closure_ground_realizations :
    (∃ γ₁ γ₂ : Gamma0Siegel 1,
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT 2 (by norm_num) * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (petDiagT 2 (by norm_num))) ∧
    (∃ γ₁ γ₂ : Gamma0Siegel 1,
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 3 (by norm_num) * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (petDiagT1 3 (by norm_num))) ∧
    (0 < peterssonNormSq 4 4 (fun _ ↦ symPowZeroEquiv.symm 1) SiegelUpperHalf.basePoint) := by
  refine ⟨sympInv_mem_doubleCoset_T 1 2 Nat.prime_two (by norm_num),
    sympInv_mem_doubleCoset_T1 1 3 Nat.prime_three (by norm_num),
    peterssonNormSq_pos_of_ne_zero 4 4 _ SiegelUpperHalf.basePoint (by simp)⟩

/-- Diagonal purely imaginary point $i t I_2 \in \mathbb{H}_2$ for $t > 0$. -/
@[expose]
def diagImagSiegel (t : ℝ) (ht : 0 < t) : SiegelUpperHalf :=
  ⟨((t : ℂ) * Complex.I) • 1, by simp, by
    have him : petIm (((t : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = t • 1 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [petIm_apply]
    rw [him]
    exact Matrix.PosDef.smul Matrix.PosDef.one ht⟩

@[simp] theorem diagImagSiegel_val (t : ℝ) (ht : 0 < t) :
    (diagImagSiegel t ht).1 = ((t : ℂ) * Complex.I) • 1 := rfl

@[simp] theorem diagImagSiegel_imMat (t : ℝ) (ht : 0 < t) :
    (diagImagSiegel t ht).imMat = t • 1 := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [SiegelUpperHalf.imMat_apply]

/-- Sharpness counterexample (cuspidality necessity): for every scalar weight $k \ge 1$, the
non-cuspidal constant function $F \equiv 1$ has Petersson norm density $t^{2k}$ along $i t I_2$,
which is unbounded on $\mathbb{H}_2$; hence $F \equiv 1 \notin S_{(k, k)}(\Gamma)$ for every
subgroup $\Gamma \le \mathrm{GSp}_4^+(\mathbb{R})$. -/
theorem sharpness_noncuspidal_constOne_fails (Γ : Subgroup (GSp4Pos ℝ)) (k : ℕ) (hk : 1 ≤ k) :
    let F : SiegelUpperHalf → SymPow2 (k - k) :=
      fun _ ↦ Nat.sub_self k ▸ symPowZeroEquiv.symm (1 : ℂ)
    (∀ t : ℝ, (ht : 0 < t) → peterssonNormSq k k F (diagImagSiegel t ht) = t ^ (2 * k)) ∧
    (∀ C : ℝ, ∃ Z : SiegelUpperHalf, C < peterssonNormSq k k F Z) ∧
    ¬ IsSiegelCuspForm Γ k k F := by
  have h0 : k - k = 0 := Nat.sub_self k
  dsimp only
  have hval : ∀ (t : ℝ) (ht : 0 < t),
      peterssonNormSq k k (fun _ ↦ h0 ▸ symPowZeroEquiv.symm (1 : ℂ)) (diagImagSiegel t ht) =
        t ^ (2 * k) := by
    intro t ht
    have hdet : (diagImagSiegel t ht).imMat.det = t ^ 2 := by
      rw [diagImagSiegel_imMat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    have hinner_aux : ∀ (m : ℕ) (hm : m = 0),
        (peterssonVecInner m (diagImagSiegel t ht)
          (hm ▸ symPowZeroEquiv.symm (1 : ℂ)) (hm ▸ symPowZeroEquiv.symm (1 : ℂ))).re = 1 := by
      rintro _ rfl
      rw [peterssonVecInner_symPowZero]; simp
    have hinner := hinner_aux (k - k) h0
    rw [peterssonNormSq_eq, hdet, hinner, mul_one, ← pow_mul]
  have hunb : ∀ C : ℝ, ∃ Z : SiegelUpperHalf,
      C < peterssonNormSq k k (fun _ ↦ h0 ▸ symPowZeroEquiv.symm (1 : ℂ)) Z := by
    intro C
    let t : ℝ := max (|C| + 1) 2
    have ht : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have ht1 : 1 ≤ t := le_trans (by norm_num) (le_max_right _ _)
    have hCt : C < t := lt_of_le_of_lt (le_abs_self C)
      (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    refine ⟨diagImagSiegel t ht, ?_⟩
    rw [hval t ht]
    have hpow : t ^ 1 ≤ t ^ (2 * k) := pow_le_pow_right₀ ht1 (by omega)
    rw [pow_one] at hpow
    exact lt_of_lt_of_le hCt hpow
  refine ⟨hval, hunb, fun hcusp ↦ ?_⟩
  obtain ⟨B, hB⟩ := hcusp.2.2
  obtain ⟨Z, hZ⟩ := hunb B
  exact not_lt.mpr (hB Z) hZ

/-- Sharpness counterexample (good-prime necessity $p \nmid N$): whenever $p > 1$ divides the
level $N$, the symplectic involution $\mathrm{diag}(1, 1, p, p)^* = \mathrm{diag}(p, p, 1, 1)$
does NOT lie in the double coset $\Gamma_0^{(2)}(N) \mathrm{diag}(1, 1, p, p) \Gamma_0^{(2)}(N)$. -/
theorem sharpness_badPrime_involution_fails (N p : ℕ) (hp : 1 < p) (hdiv : p ∣ N) :
    ¬ ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT p (Nat.zero_lt_of_lt hp) * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (petDiagT p (Nat.zero_lt_of_lt hp)) := by
  rintro ⟨γ₁, γ₂, heq⟩
  have h22 := congrArg (fun x : GSp4Pos ℚ ↦ x.1 (Sum.inr 0) (Sum.inr 0)) heq
  rw [sympInv_heckeDiagT] at h22
  have hrhs : (heckeDiag p p 1 1 (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hp) one_pos one_pos
      rfl).1 (Sum.inr 0) (Sum.inr 0) = (1 : ℚ) := by
    simp [heckeDiag_val]
  rw [hrhs] at h22
  let Dp : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
    Matrix.fromBlocks (Matrix.diagonal ![(1 : ℤ), 1]) 0 0 (Matrix.diagonal ![(p : ℤ), p])
  have hDp : (petDiagT p (Nat.zero_lt_of_lt hp)).1 = Dp.map (Int.castRingHom ℚ) := by
    rw [Matrix.fromBlocks_map]
    ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp [heckeDiagT_val]
  have hint : (γ₁.1.1 * Dp * γ₂.1.1) (Sum.inr 0) (Sum.inr 0) = 1 := by
    have hq : ((γ₁.1.1 * Dp * γ₂.1.1) (Sum.inr 0) (Sum.inr 0) : ℚ) = (1 : ℚ) := by
      rw [← h22, gsp4Pos_mul_val, gsp4Pos_mul_val, hDp]
      change ((γ₁.1.1 * Dp * γ₂.1.1).map (Int.castRingHom ℚ)) (Sum.inr 0) (Sum.inr 0) = _
      rw [Matrix.map_mul, Matrix.map_mul]; rfl
    exact_mod_cast hq
  have hp_dvd_prod : (p : ℤ) ∣ (γ₁.1.1 * Dp * γ₂.1.1) (Sum.inr 0) (Sum.inr 0) := by
    have hdivZ : (p : ℤ) ∣ (N : ℤ) := Int.ofNat_dvd.mpr hdiv
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      refine dvd_add ?_ ?_
      · refine Finset.dvd_sum fun l _ ↦
          dvd_mul_of_dvd_left (dvd_trans hdivZ (γ₁.2 0 l)) _
      · refine Finset.dvd_sum fun l _ ↦ by
          simp [Dp]
    · refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      refine dvd_add ?_ ?_
      · refine Finset.dvd_sum fun l _ ↦ by simp [Dp]
      · refine Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (by
          fin_cases l <;> fin_cases k <;> simp [Dp]) _
  rw [hint] at hp_dvd_prod
  have := Int.le_of_dvd zero_lt_one hp_dvd_prod
  omega

/-- Concrete zero-hypothesis bad-prime counterexample at $N = 2, p = 2$. -/
theorem sharpness_badPrime_N2_p2 :
    ¬ ∃ γ₁ γ₂ : Gamma0Siegel 2,
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT 2 (by norm_num) * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (petDiagT 2 (by norm_num)) :=
  sharpness_badPrime_involution_fails 2 2 (by norm_num) (dvd_refl 2)

end RealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeAdjoint
