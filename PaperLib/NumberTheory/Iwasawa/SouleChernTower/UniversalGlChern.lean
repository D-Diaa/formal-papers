/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlChernBase
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# Universal Mod-$r^m$ Galois and Étale Chern Classes on $B\mathrm{GL}_N(\mathcal{O}_{F_0}[1/r])$

Following A. Grothendieck (*Bull. Soc. Math. France* **86** (1958), 137–154; *Dix Exposés sur la
Cohomologie des Schémas*, North-Holland, 1968, 215–305), J. W. Milnor and J. D. Stasheff
(*Characteristic Classes*, Princeton Univ. Press, 1974, §16), and C. Soulé (*Invent. Math.* **55**
(1979), 251–295, §II), this module builds on `GlChernBase` to construct Soulé's universal
mod-$r^m$ Galois/étale Chern classes `univEtaleChern` on $B\mathrm{GL}_N(\mathcal{O}_{F_0}[1/r])$
and prove stability, Whitney sum, mod-$r^m$ tower coherence, the Kronecker tensor-product formula,
line-bundle twist, Soulé's exact Bott coefficient $(-1)^{i-1}(i - 1)!$, concrete ground
verification over $\mathbb{Q}$ ($r = 5, m = 2$), and sharpness counterexamples.
-/

public noncomputable section

open CategoryTheory Matrix MvPolynomial NumberField Polynomial
open PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlChernBase
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.UniversalGlChern

universe u

/-! ### 1. Universal Mod-$r^m$ Étale Cohomology of $BT_N$ & $B\mathrm{GL}_N$ -/

section UniversalEtaleChern

/-- Minimal-locus $r$-adic cyclotomic character on $G_{F_0, S_r}$
(`\label{def:sct-ugc-univ-chern}`). -/
abbrev awayPrimeCycloChar (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] :
    unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r) →ₜ* ℤ_[r]ˣ :=
  unramifiedOutsideCyclotomicChar r F₀ (primesAboveSet F₀ r) Set.Subset.rfl

variable {r : ℕ} [Fact r.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Universal mod-$r^m$ étale cohomology ring of $BT_N$: $\mathcal{A}_m(G, \chi)[t_1, \dots, t_N]$
(`\label{def:sct-ugc-univ-chern}`). -/
abbrev EtaleTorusCohomRing (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ) : Type u :=
  MvPolynomial (Fin N) (TateEvenCohomRing χ m)

/-- Universal mod-$r^m$ étale cohomology ring of $B\mathrm{GL}_N$: Weyl $S_N$-invariants
$\bigl(\mathcal{A}_m(G, \chi)[t_1, \dots, t_N]\bigr)^{S_N}$ (`\label{def:sct-ugc-univ-chern}`). -/
abbrev EtaleGlCohomRing (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ) : Type u :=
  MvPolynomial.symmetricSubalgebra (Fin N) (TateEvenCohomRing χ m)

/-- Grothendieck–Borel–Soulé fundamental isomorphism
$\mathcal{A}_m(G, \chi)[c_1, \dots, c_N] \simeq_{\mathrm{alg}} H^{2\bullet}(B\mathrm{GL}_N)$
(`\label{def:sct-ugc-univ-chern}`). -/
@[expose] def etaleGlEsymmEquiv (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ) :
    MvPolynomial (Fin N) (TateEvenCohomRing χ m) ≃ₐ[TateEvenCohomRing χ m]
      EtaleGlCohomRing χ m N :=
  MvPolynomial.esymmAlgEquiv (Fin N) (TateEvenCohomRing χ m) (Fintype.card_fin N)

/-- Universal $i$-th mod-$r^m$ Chern class $c_i^{(N)} = e_i(t_1, \dots, t_N)$
(`\label{def:sct-ugc-univ-chern}`). -/
@[expose] def univChernClass (χ : G →ₜ* ℤ_[r]ˣ) (m N i : ℕ) : EtaleGlCohomRing χ m N :=
  ⟨MvPolynomial.esymm (Fin N) (TateEvenCohomRing χ m) i, MvPolynomial.esymm_isSymmetric _ _ _⟩

end UniversalEtaleChern

/-- **Soulé's Universal Mod-$r^m$ Étale Chern Class on $B\mathrm{GL}_N(\mathcal{O}_{F_0}[1/r])$**
(`\label{def:sct-ugc-univ-chern}`). -/
@[expose] def univEtaleChern (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime]
    (m N i : ℕ) : EtaleGlCohomRing (awayPrimeCycloChar F₀ r) m N :=
  univChernClass (awayPrimeCycloChar F₀ r) m N i

section UniversalEtaleChernEval

variable {r : ℕ} [Fact r.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Zeroth universal Chern class $c_0^{(N)} = 1$ (`\label{thm:sct-ugc-eval}`). -/
@[simp] theorem univChernClass_zero (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ) :
    univChernClass χ m N 0 = 1 :=
  Subtype.ext (MvPolynomial.esymm_zero (Fin N) (TateEvenCohomRing χ m))

/-- Vanishing above rank: $c_i^{(N)} = 0$ for $i > N$ (`\label{thm:sct-ugc-eval}`). -/
theorem univChernClass_eq_zero_of_lt (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {N i : ℕ} (hi : N < i) :
    univChernClass χ m N i = 0 := by
  apply Subtype.ext; change MvPolynomial.esymm (Fin N) (TateEvenCohomRing χ m) i = 0
  rw [← AlgebraicTopology.chernClass_X_eq_esymm]
  exact AlgebraicTopology.chernClass_eq_zero_of_card_lt _ (by simpa using hi)

/-- Splitting-principle evaluation sending $t_j \mapsto L_j \in H^2(G, \mathbb{Z}/r^m(1))$
(`\label{def:sct-ugc-univ-chern}`). -/
@[expose] def evalTorusCohom (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {N : ℕ}
    (L : Fin N → TateEvenCohom χ m 1) :
    EtaleTorusCohomRing χ m N →ₐ[TateEvenCohomRing χ m] TateEvenCohomRing χ m :=
  MvPolynomial.aeval (fun j ↦ TateEvenCohomRing.ofHomog χ m 1 (L j))

/-- Evaluated $i$-th mod-$r^m$ Chern class in $H^{2i}_{\mathrm{cont}}(G, (\mathbb{Z}/r^m)(i))$
(`\label{def:sct-ugc-univ-chern}`). -/
@[expose] def splitEtaleChern (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {N : ℕ}
    (L : Fin N → TateEvenCohom χ m 1) (i : ℕ) : TateEvenCohom χ m i :=
  TateEvenCohomRing.degProj χ m i (evalTorusCohom χ m L (univChernClass χ m N i).1)

private theorem prod_ofHomog_one (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {N : ℕ}
    (L : Fin N → TateEvenCohom χ m 1) (s : Finset (Fin N)) :
    ∃ z : TateEvenCohom χ m s.card,
      (∏ j ∈ s, TateEvenCohomRing.ofHomog χ m 1 (L j)) =
        TateEvenCohomRing.ofHomog χ m s.card z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨tateEvenOne χ m, by simp; rfl⟩
  | insert a t ha ih =>
    obtain ⟨z, hz⟩ := ih
    rw [Finset.prod_insert ha, hz, TateEvenCohomRing.ofHomog_mul_ofHomog,
      Finset.card_insert_of_notMem ha]
    have h1 : 1 + t.card = t.card + 1 := Nat.add_comm 1 t.card
    refine ⟨(eqToHom (congrArg (TateEvenCohom χ m) h1)).hom (tateEvenCup χ m (L a) z), ?_⟩
    generalize hq : t.card + 1 = k at h1 ⊢
    subst h1; rfl

/-- **Pure Homogeneity of `evalTorusCohom`**: evaluating `univChernClass χ m N i` at degree-$2$
line-bundle classes lands purely in degree $2i$, recovering `splitEtaleChern χ m L i`
(`\label{thm:sct-ugc-eval}`). -/
theorem evalTorusCohom_univChernClass_eq_ofHomog (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {N : ℕ}
    (L : Fin N → TateEvenCohom χ m 1) (i : ℕ) :
    evalTorusCohom χ m L (univChernClass χ m N i).1 =
      TateEvenCohomRing.ofHomog χ m i (splitEtaleChern χ m L i) := by
  have hex : ∃ z : TateEvenCohom χ m i,
      evalTorusCohom χ m L (univChernClass χ m N i).1 = TateEvenCohomRing.ofHomog χ m i z := by
    have hterm : ∀ t ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
        ∃ z : TateEvenCohom χ m i,
          MvPolynomial.aeval (R := TateEvenCohomRing χ m)
              (fun j ↦ TateEvenCohomRing.ofHomog χ m 1 (L j))
              (∏ j ∈ t, MvPolynomial.X j) = TateEvenCohomRing.ofHomog χ m i z := fun t ht ↦ by
      have hcard : t.card = i := (Finset.mem_powersetCard.mp ht).2
      rw [map_prod]; simp only [MvPolynomial.aeval_X]
      obtain ⟨z, hz⟩ := prod_ofHomog_one χ m L t
      subst hcard; exact ⟨z, hz⟩
    choose f hf using hterm
    refine ⟨∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
        if ht : t ∈ (Finset.univ : Finset (Fin N)).powersetCard i then f t ht else 0, ?_⟩
    rw [evalTorusCohom, univChernClass]
    unfold MvPolynomial.esymm
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun t ht ↦ by simp only [ht, ↓reduceDIte, hf t ht]
  obtain ⟨z, hz⟩ := hex
  rw [splitEtaleChern, hz, TateEvenCohomRing.degProj_ofHomog_same]

/-- Compatibility with `SimplicialChern.torusUniversalChernClass` (`\label{thm:sct-ugc-eval}`). -/
theorem evalTorusCohom_eq_torusUniversalChernClass {Γ R : Type*} [Monoid Γ] [CommRing R]
    (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {N : ℕ}
    (κ₁ : KummerLineHom Γ R (TateEvenCohomRing χ m)) (u : Fin N → (Γ →* Rˣ))
    (L : Fin N → TateEvenCohom χ m 1)
    (hκL : ∀ j : Fin N, κ₁ (u j) = TateEvenCohomRing.ofHomog χ m 1 (L j)) (i : ℕ) :
    evalTorusCohom χ m L (univChernClass χ m N i).1 = torusUniversalChernClass κ₁ i u := by
  change MvPolynomial.aeval (R := TateEvenCohomRing χ m)
      (fun j ↦ TateEvenCohomRing.ofHomog χ m 1 (L j))
      (MvPolynomial.esymm (Fin N) (TateEvenCohomRing χ m) i) =
    AlgebraicTopology.chernClass (fun j ↦ κ₁ (u j)) i
  rw [AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := TateEvenCohomRing χ m)]
  congr 2; funext j; exact (hκL j).symm

end UniversalEtaleChernEval

/-! ### 2. Stability, Whitney Sum, Tower Coherence, Kronecker Product & Bott Coefficient -/

section UniversalAxioms

variable {r : ℕ} [Fact r.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! #### 2(a). Stability under $\mathrm{GL}_N \hookrightarrow \mathrm{GL}_{N+1}$ -/

/-- Universal torus stabilization pullback sending $t_j \mapsto t_j$ ($j < N$) and $t_N \mapsto 0$
(`\label{def:sct-ugc-pullbacks}`). -/
@[expose] def stabilizeTorusCohomHom (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ) :
    EtaleTorusCohomRing χ m (N + 1) →ₐ[TateEvenCohomRing χ m] EtaleTorusCohomRing χ m N :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (0 : Fin 1 → EtaleTorusCohomRing χ m N) ∘
    finSumFinEquiv.symm)

private theorem stabilizeTorusCohomHom_esymm (χ : G →ₜ* ℤ_[r]ˣ) (m N i : ℕ) :
    stabilizeTorusCohomHom χ m N (MvPolynomial.esymm (Fin (N + 1)) (TateEvenCohomRing χ m) i) =
      MvPolynomial.esymm (Fin N) (TateEvenCohomRing χ m) i := by
  rw [stabilizeTorusCohomHom, ← AlgebraicTopology.chernClass_eq_aeval_esymm,
    AlgebraicTopology.chernClass_comp_equiv, AlgebraicTopology.chernClass_sumElim_zero_right,
    AlgebraicTopology.chernClass_X_eq_esymm]

/-- Universal $\mathrm{GL}_N$-stabilization pullback homomorphism
$H^{2\bullet}_{\mathrm{ét}}(B\mathrm{GL}_{N+1}) \to H^{2\bullet}_{\mathrm{ét}}(B\mathrm{GL}_N)$
(`\label{def:sct-ugc-pullbacks}`). -/
def stabilizeGlCohomHom (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ) :
    EtaleGlCohomRing χ m (N + 1) →ₐ[TateEvenCohomRing χ m] EtaleGlCohomRing χ m N :=
  AlgHom.codRestrict
    ((stabilizeTorusCohomHom χ m N).comp
      (MvPolynomial.symmetricSubalgebra (Fin (N + 1)) (TateEvenCohomRing χ m)).val)
    (MvPolynomial.symmetricSubalgebra (Fin N) (TateEvenCohomRing χ m))
    (fun p ↦ by
      obtain ⟨q, rfl⟩ := (etaleGlEsymmEquiv χ m (N + 1)).surjective p
      rw [AlgHom.comp_apply, Subalgebra.coe_val, etaleGlEsymmEquiv,
        MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply, ← AlgHom.comp_apply,
        MvPolynomial.comp_aeval]
      have hfun : (fun j : Fin (N + 1) ↦ stabilizeTorusCohomHom χ m N
            (MvPolynomial.esymm (Fin (N + 1)) (TateEvenCohomRing χ m) (j + 1))) =
          (fun j : Fin (N + 1) ↦ MvPolynomial.esymm (Fin N) (TateEvenCohomRing χ m) (j + 1)) :=
        funext fun j ↦ stabilizeTorusCohomHom_esymm χ m N (j + 1)
      rw [hfun, ← MvPolynomial.esymmAlgHom_apply]
      exact (MvPolynomial.esymmAlgHom (Fin N) (TateEvenCohomRing χ m) (N + 1) q).2)

end UniversalAxioms

/-- **(a) Universal Stability**: `stabilizeGlCohomHom` carries `c_i^{(N+1)}` to `c_i^{(N)}`
(`\label{thm:sct-ugc-stability-whitney-tower}`). -/
theorem univEtaleChern_stabilize (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (m N i : ℕ) :
    stabilizeGlCohomHom (awayPrimeCycloChar F₀ r) m N (univEtaleChern F₀ r m (N + 1) i) =
      univEtaleChern F₀ r m N i :=
  Subtype.ext (stabilizeTorusCohomHom_esymm (awayPrimeCycloChar F₀ r) m N i)

section UniversalAxioms2

variable {r : ℕ} [Fact r.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Evaluated stability in continuous Galois cohomology
(`\label{thm:sct-ugc-stability-whitney-tower}`). -/
theorem splitEtaleChern_stabilize (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {N : ℕ}
    (L : Fin N → TateEvenCohom χ m 1) (i : ℕ) :
    splitEtaleChern χ m (Sum.elim L (0 : Fin 1 → TateEvenCohom χ m 1) ∘ finSumFinEquiv.symm) i =
      splitEtaleChern χ m L i := by
  have hcomp : evalTorusCohom χ m
      (Sum.elim L (0 : Fin 1 → TateEvenCohom χ m 1) ∘ finSumFinEquiv.symm) =
      (evalTorusCohom χ m L).comp (stabilizeTorusCohomHom χ m N) := by
    apply MvPolynomial.algHom_ext; intro j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    rcases s with a | b <;> simp [evalTorusCohom, stabilizeTorusCohomHom]
  simp only [splitEtaleChern, hcomp, AlgHom.comp_apply, univChernClass,
    stabilizeTorusCohomHom_esymm]

/-! #### 2(b). Whitney Sum along $\mathrm{GL}_N \times \mathrm{GL}_M \to \mathrm{GL}_{N+M}$ -/

/-- Block direct-sum torus pullback (`\label{def:sct-ugc-pullbacks}`). -/
@[expose] def blockSumTorusCohomHom (χ : G →ₜ* ℤ_[r]ˣ) (m N M : ℕ) :
    EtaleTorusCohomRing χ m (N + M) →ₐ[TateEvenCohomRing χ m]
      MvPolynomial (Fin N ⊕ Fin M) (TateEvenCohomRing χ m) :=
  MvPolynomial.aeval (MvPolynomial.X ∘ finSumFinEquiv.symm)

/-- First-factor projection pullback (`\label{def:sct-ugc-pullbacks}`). -/
@[expose] def inlTorusCohomHom (χ : G →ₜ* ℤ_[r]ˣ) (m N M : ℕ) :
    EtaleTorusCohomRing χ m N →ₐ[TateEvenCohomRing χ m]
      MvPolynomial (Fin N ⊕ Fin M) (TateEvenCohomRing χ m) := MvPolynomial.rename Sum.inl

/-- Second-factor projection pullback (`\label{def:sct-ugc-pullbacks}`). -/
@[expose] def inrTorusCohomHom (χ : G →ₜ* ℤ_[r]ˣ) (m N M : ℕ) :
    EtaleTorusCohomRing χ m M →ₐ[TateEvenCohomRing χ m]
      MvPolynomial (Fin N ⊕ Fin M) (TateEvenCohomRing χ m) := MvPolynomial.rename Sum.inr

end UniversalAxioms2

/-- **(b) Universal Whitney Sum Formula**: $c_i(E \oplus F) = \sum_{a+b=i} c_a(E) \cup c_b(F)$
(`\label{thm:sct-ugc-stability-whitney-tower}`). -/
theorem univEtaleChern_whitney (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (m N M i : ℕ) :
    blockSumTorusCohomHom (awayPrimeCycloChar F₀ r) m N M (univEtaleChern F₀ r m (N + M) i).1 =
      ∑ p ∈ Finset.antidiagonal i,
        inlTorusCohomHom (awayPrimeCycloChar F₀ r) m N M (univEtaleChern F₀ r m N p.1).1 *
          inrTorusCohomHom (awayPrimeCycloChar F₀ r) m N M (univEtaleChern F₀ r m M p.2).1 := by
  let A := TateEvenCohomRing (awayPrimeCycloChar F₀ r) m
  have hL : blockSumTorusCohomHom (awayPrimeCycloChar F₀ r) m N M
        (univEtaleChern F₀ r m (N + M) i).1 =
      AlgebraicTopology.chernClass (Sum.elim (fun a : Fin N ↦ (MvPolynomial.X (Sum.inl a) :
        MvPolynomial (Fin N ⊕ Fin M) A)) (fun b : Fin M ↦ MvPolynomial.X (Sum.inr b))) i := by
    rw [blockSumTorusCohomHom, univEtaleChern, univChernClass,
      ← AlgebraicTopology.chernClass_eq_aeval_esymm, AlgebraicTopology.chernClass_comp_equiv]
    congr 1; funext s; cases s <;> rfl
  rw [hL, AlgebraicTopology.chernClass_sumElim]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := A),
    AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := A), inlTorusCohomHom, inrTorusCohomHom,
    univEtaleChern, univChernClass, MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; rfl

section UniversalAxioms3

variable {r : ℕ} [Fact r.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Evaluated Whitney sum formula with Alexander–Whitney cup products
(`\label{thm:sct-ugc-stability-whitney-tower}`). -/
theorem splitEtaleChern_whitney (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {N M : ℕ}
    (LE : Fin N → TateEvenCohom χ m 1) (LF : Fin M → TateEvenCohom χ m 1) (i : ℕ) :
    TateEvenCohomRing.ofHomog χ m i
        (splitEtaleChern χ m (Sum.elim LE LF ∘ finSumFinEquiv.symm) i) =
      ∑ p ∈ Finset.antidiagonal i,
        TateEvenCohomRing.ofHomog χ m (p.1 + p.2)
          (tateEvenCup χ m (splitEtaleChern χ m LE p.1) (splitEtaleChern χ m LF p.2)) := by
  rw [← evalTorusCohom_univChernClass_eq_ofHomog]
  have h1 : evalTorusCohom χ m (Sum.elim LE LF ∘ finSumFinEquiv.symm)
      (univChernClass χ m (N + M) i).1 =
      AlgebraicTopology.chernClass (Sum.elim (fun a ↦ TateEvenCohomRing.ofHomog χ m 1 (LE a))
        (fun b ↦ TateEvenCohomRing.ofHomog χ m 1 (LF b))) i := by
    change MvPolynomial.aeval _ (MvPolynomial.esymm (Fin (N + M)) (TateEvenCohomRing χ m) i) = _
    rw [← AlgebraicTopology.chernClass_eq_aeval_esymm]
    have hfun : (fun j : Fin (N + M) ↦
        TateEvenCohomRing.ofHomog χ m 1 ((Sum.elim LE LF ∘ finSumFinEquiv.symm) j)) =
        Sum.elim (fun a ↦ TateEvenCohomRing.ofHomog χ m 1 (LE a))
          (fun b ↦ TateEvenCohomRing.ofHomog χ m 1 (LF b)) ∘ finSumFinEquiv.symm := by
      funext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; cases s <;> simp
    rw [hfun, AlgebraicTopology.chernClass_comp_equiv]
  rw [h1, AlgebraicTopology.chernClass_sumElim]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← TateEvenCohomRing.ofHomog_mul_ofHomog, ← evalTorusCohom_univChernClass_eq_ofHomog,
    ← evalTorusCohom_univChernClass_eq_ofHomog,
    AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := TateEvenCohomRing χ m),
    AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := TateEvenCohomRing χ m)]; rfl

/-! #### 2(c). Mod-$r^m$ Tower Coherence -/

/-- Level-reduction homomorphism on universal torus cohomology (`\label{def:sct-ugc-pullbacks}`). -/
@[expose] def torusCohomReduceHom (χ : G →ₜ* ℤ_[r]ˣ) {m n : ℕ} (h : m ≤ n) (N : ℕ) :
    EtaleTorusCohomRing χ n N →+* EtaleTorusCohomRing χ m N :=
  MvPolynomial.map (tateEvenReduceRingHom χ h)

/-- Level-reduction homomorphism on universal $\mathrm{GL}_N$ cohomology
(`\label{def:sct-ugc-pullbacks}`). -/
@[expose] def glCohomReduceHom (χ : G →ₜ* ℤ_[r]ˣ) {m n : ℕ} (h : m ≤ n) (N : ℕ) :
    EtaleGlCohomRing χ n N →+* EtaleGlCohomRing χ m N where
  toFun p := ⟨torusCohomReduceHom χ h N p.1, fun w ↦ by
    change MvPolynomial.rename w (MvPolynomial.map _ p.1) = _
    rw [← MvPolynomial.map_rename, p.2 w]; rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' p q := Subtype.ext (map_mul _ p.1 q.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' p q := Subtype.ext (map_add _ p.1 q.1)

end UniversalAxioms3

/-- **(c) Universal Tower Coherence**: reduction $\mathbb{Z}/r^n(i) \to \mathbb{Z}/r^m(i)$
carries `univEtaleChern F₀ r n N i` to `univEtaleChern F₀ r m N i`
(`\label{thm:sct-ugc-stability-whitney-tower}`). -/
theorem univEtaleChern_tower_coherence (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] {m n : ℕ} (h : m ≤ n) (N i : ℕ) :
    glCohomReduceHom (awayPrimeCycloChar F₀ r) h N (univEtaleChern F₀ r n N i) =
      univEtaleChern F₀ r m N i := by
  apply Subtype.ext
  change MvPolynomial.map (tateEvenReduceRingHom (awayPrimeCycloChar F₀ r) h)
      (MvPolynomial.esymm (Fin N) (TateEvenCohomRing (awayPrimeCycloChar F₀ r) n) i) =
    MvPolynomial.esymm (Fin N) (TateEvenCohomRing (awayPrimeCycloChar F₀ r) m) i
  simp only [MvPolynomial.map_esymm]

/-- One-step specialization `m + 1 → m` (`\label{thm:sct-ugc-stability-whitney-tower}`). -/
theorem univEtaleChern_tower_step (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (m N i : ℕ) :
    glCohomReduceHom (awayPrimeCycloChar F₀ r) (Nat.le_succ m) N
        (univEtaleChern F₀ r (m + 1) N i) =
      univEtaleChern F₀ r m N i :=
  univEtaleChern_tower_coherence F₀ r (Nat.le_succ m) N i

section UniversalAxioms4

variable {r : ℕ} [Fact r.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Evaluated tower coherence in continuous Galois cohomology
(`\label{thm:sct-ugc-stability-whitney-tower}`). -/
theorem splitEtaleChern_tower_coherence (χ : G →ₜ* ℤ_[r]ˣ) {m n : ℕ} (h : m ≤ n) {N : ℕ}
    (Ln : Fin N → TateEvenCohom χ n 1) (Lm : Fin N → TateEvenCohom χ m 1)
    (hred : ∀ j : Fin N, tateEvenReduceDeg χ h 1 (Ln j) = Lm j) (i : ℕ) :
    tateEvenReduceDeg χ h i (splitEtaleChern χ n Ln i) = splitEtaleChern χ m Lm i := by
  have h1 : tateEvenReduceRingHom χ h (evalTorusCohom χ n Ln (univChernClass χ n N i).1) =
      evalTorusCohom χ m Lm (univChernClass χ m N i).1 := by
    rw [evalTorusCohom, evalTorusCohom, univChernClass, univChernClass]
    unfold MvPolynomial.esymm
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [map_prod, hred]
  rw [evalTorusCohom_univChernClass_eq_ofHomog, evalTorusCohom_univChernClass_eq_ofHomog,
    tateEvenReduceRingHom_ofHomog] at h1
  simpa only [TateEvenCohomRing.degProj_ofHomog_same] using
    congrArg (TateEvenCohomRing.degProj χ m i) h1

/-! #### 2(d). Kronecker Tensor Product, Line-Bundle Twist & Bott Coefficient -/

/-- Universal Kronecker tensor-product pullback
$H^{2\bullet}_{\mathrm{ét}}(BT_{NM}) \to H^{2\bullet}_{\mathrm{ét}}(BT_N \times BT_M)$
sending $t_{(a, b)} \mapsto t_a^{(1)} + t_b^{(2)}$ (`\label{def:sct-ugc-pullbacks}`). -/
@[expose] def kroneckerTorusCohomHom (χ : G →ₜ* ℤ_[r]ˣ) (m N M : ℕ) :
    EtaleTorusCohomRing χ m (N * M) →ₐ[TateEvenCohomRing χ m]
      MvPolynomial (Fin N ⊕ Fin M) (TateEvenCohomRing χ m) :=
  MvPolynomial.aeval (fun k ↦
    MvPolynomial.X (Sum.inl (finProdFinEquiv.symm k).1) +
      MvPolynomial.X (Sum.inr (finProdFinEquiv.symm k).2))

end UniversalAxioms4

private def tensorEsymmIter (N M i : ℕ) :
    MvPolynomial (Fin M) (MvPolynomial (Fin N) ℤ) :=
  MvPolynomial.aeval (fun k : Fin (N * M) ↦
      MvPolynomial.C (MvPolynomial.X (finProdFinEquiv.symm k).1) +
        MvPolynomial.X (finProdFinEquiv.symm k).2)
    (MvPolynomial.esymm (Fin (N * M)) ℤ i)

private theorem tensorEsymmIter_isSymmetric_right (N M i : ℕ) :
    (tensorEsymmIter N M i).IsSymmetric := fun w ↦ by
  rw [tensorEsymmIter, ← AlgebraicTopology.chernClass_eq_aeval_esymm]
  let e : Fin (N * M) ≃ Fin (N * M) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin N)) w).trans finProdFinEquiv)
  conv_rhs => rw [← AlgebraicTopology.chernClass_comp_equiv e]
  rw [AlgebraicTopology.chernClass_eq_sum_powersetCard,
    AlgebraicTopology.chernClass_eq_sum_powersetCard, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [map_prod, map_add, MvPolynomial.rename_C, MvPolynomial.rename_X, Function.comp_apply,
    e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    Equiv.symm_apply_apply]

private def tensorEsymmRightPoly (N M i : ℕ) :
    MvPolynomial (Fin M) (MvPolynomial (Fin N) ℤ) :=
  (MvPolynomial.esymmAlgEquiv (Fin M) (MvPolynomial (Fin N) ℤ) (Fintype.card_fin M)).symm
    ⟨tensorEsymmIter N M i, tensorEsymmIter_isSymmetric_right N M i⟩

private theorem tensorEsymmRightPoly_coeff_isSymmetric (N M i : ℕ) (d : Fin M →₀ ℕ) :
    ((tensorEsymmRightPoly N M i).coeff d).IsSymmetric := fun σ ↦ by
  have hsym : MvPolynomial.map (MvPolynomial.rename σ).toRingHom (tensorEsymmRightPoly N M i) =
      tensorEsymmRightPoly N M i := by
    apply MvPolynomial.esymmAlgHom_injective (MvPolynomial (Fin N) ℤ)
      (le_of_eq (Fintype.card_fin M).symm)
    apply Subtype.ext
    rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply]
    have hcomm : ∀ p : MvPolynomial (Fin M) (MvPolynomial (Fin N) ℤ),
        MvPolynomial.aeval (fun b : Fin M ↦
            MvPolynomial.esymm (Fin M) (MvPolynomial (Fin N) ℤ) (b + 1))
          (MvPolynomial.map (MvPolynomial.rename σ).toRingHom p) =
        MvPolynomial.map (MvPolynomial.rename σ).toRingHom
          (MvPolynomial.aeval (fun b : Fin M ↦
            MvPolynomial.esymm (Fin M) (MvPolynomial (Fin N) ℤ) (b + 1)) p) := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p₁ b ih =>
        simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, ih, MvPolynomial.map_esymm]
    rw [hcomm]
    have hval : MvPolynomial.aeval (fun b : Fin M ↦
          MvPolynomial.esymm (Fin M) (MvPolynomial (Fin N) ℤ) (b + 1))
        (tensorEsymmRightPoly N M i) = tensorEsymmIter N M i := by
      have h := congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin M) (MvPolynomial (Fin N) ℤ)
        (Fintype.card_fin M)).apply_symm_apply
        ⟨tensorEsymmIter N M i, tensorEsymmIter_isSymmetric_right N M i⟩)
      rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at h
      exact h
    rw [hval, tensorEsymmIter, ← AlgebraicTopology.chernClass_eq_aeval_esymm]
    let e : Fin (N * M) ≃ Fin (N * M) :=
      finProdFinEquiv.symm.trans ((Equiv.prodCongr σ (Equiv.refl (Fin M))).trans finProdFinEquiv)
    conv_rhs => rw [← AlgebraicTopology.chernClass_comp_equiv e]
    rw [AlgebraicTopology.chernClass_eq_sum_powersetCard,
      AlgebraicTopology.chernClass_eq_sum_powersetCard, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [map_prod, map_add, MvPolynomial.map_C, MvPolynomial.map_X, Function.comp_apply,
      e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
      Equiv.symm_apply_apply]
    exact Finset.prod_congr rfl fun x _ ↦ by simp [MvPolynomial.rename_X]
  simpa [MvPolynomial.coeff_map] using congrArg (fun p ↦ p.coeff d) hsym

/-- **Universal integral tensor-product Chern polynomial**
$P_{N, M, i}(a_1, \dots, a_N; b_1, \dots, b_M) \in \mathbb{Z}[a_1, \dots, a_N, b_1, \dots, b_M]$
expressing $c_i(E \otimes F)$ canonically in terms of $(c_1(E), \dots, c_N(E))$ and
$(c_1(F), \dots, c_M(F))$ (`\label{def:sct-ugc-pullbacks}`). -/
def tensorChernPoly (N M i : ℕ) : MvPolynomial (Fin N ⊕ Fin M) ℤ :=
  MvPolynomial.rename Sum.swap ((MvPolynomial.sumAlgEquiv ℤ (Fin M) (Fin N)).symm
    (∑ d ∈ (tensorEsymmRightPoly N M i).support,
      MvPolynomial.monomial d
        ((MvPolynomial.esymmAlgEquiv (Fin N) ℤ (Fintype.card_fin N)).symm
          ⟨(tensorEsymmRightPoly N M i).coeff d,
            tensorEsymmRightPoly_coeff_isSymmetric N M i d⟩)))

private theorem aeval_tensorChernPoly {A : Type*} [CommRing A] (N M i : ℕ)
    (x : Fin N → A) (y : Fin M → A) :
    MvPolynomial.aeval (Sum.elim (fun a : Fin N ↦ AlgebraicTopology.chernClass x (a + 1))
        (fun b : Fin M ↦ AlgebraicTopology.chernClass y (b + 1))) (tensorChernPoly N M i) =
      AlgebraicTopology.chernClass
        (fun k : Fin (N * M) ↦ x (finProdFinEquiv.symm k).1 + y (finProdFinEquiv.symm k).2) i := by
  let fA : MvPolynomial (Fin N) ℤ →+* A := (MvPolynomial.aeval x).toRingHom
  let eB : MvPolynomial (Fin M) (MvPolynomial (Fin N) ℤ) →+* A := MvPolynomial.eval₂Hom fA y
  have hinner : ∀ d : Fin M →₀ ℕ,
      MvPolynomial.aeval (fun a : Fin N ↦ AlgebraicTopology.chernClass x (a + 1))
        ((MvPolynomial.esymmAlgEquiv (Fin N) ℤ (Fintype.card_fin N)).symm
          ⟨(tensorEsymmRightPoly N M i).coeff d,
            tensorEsymmRightPoly_coeff_isSymmetric N M i d⟩) =
        fA ((tensorEsymmRightPoly N M i).coeff d) := fun d ↦ by
    have heq := congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin N) ℤ
      (Fintype.card_fin N)).apply_symm_apply
      ⟨(tensorEsymmRightPoly N M i).coeff d, tensorEsymmRightPoly_coeff_isSymmetric N M i d⟩)
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at heq
    have hf := congrArg (MvPolynomial.aeval x) heq
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at hf
    simp_rw [← AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := ℤ)] at hf
    exact hf
  rw [tensorChernPoly, MvPolynomial.aeval_rename]
  have hswap : (Sum.elim (fun a : Fin N ↦ AlgebraicTopology.chernClass x (a + 1))
      (fun b : Fin M ↦ AlgebraicTopology.chernClass y (b + 1)) ∘ Sum.swap) =
      Sum.elim (fun b : Fin M ↦ AlgebraicTopology.chernClass y (b + 1))
        (fun a : Fin N ↦ AlgebraicTopology.chernClass x (a + 1)) :=
      funext fun s ↦ by cases s <;> rfl
  rw [hswap]
  have hiter : ∀ p : MvPolynomial (Fin M) (MvPolynomial (Fin N) ℤ),
      MvPolynomial.aeval
          (Sum.elim (fun b : Fin M ↦ AlgebraicTopology.chernClass y (b + 1))
            (fun a : Fin N ↦ AlgebraicTopology.chernClass x (a + 1)))
          ((MvPolynomial.sumAlgEquiv ℤ (Fin M) (Fin N)).symm p) =
        MvPolynomial.eval₂Hom
          (MvPolynomial.aeval (fun a : Fin N ↦ AlgebraicTopology.chernClass x (a + 1))).toRingHom
          (fun b : Fin M ↦ AlgebraicTopology.chernClass y (b + 1)) p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c =>
      induction c using MvPolynomial.induction_on with
      | C z => simp
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p₁ a ih => simp [map_mul, ih]
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p₁ b ih => simp [map_mul, ih]
  rw [hiter, map_sum]
  have hQ_eval : ∑ d ∈ (tensorEsymmRightPoly N M i).support,
        MvPolynomial.eval₂Hom
          (MvPolynomial.aeval (fun a : Fin N ↦ AlgebraicTopology.chernClass x (a + 1))).toRingHom
          (fun b : Fin M ↦ AlgebraicTopology.chernClass y (b + 1))
          (MvPolynomial.monomial d
            ((MvPolynomial.esymmAlgEquiv (Fin N) ℤ (Fintype.card_fin N)).symm
              ⟨(tensorEsymmRightPoly N M i).coeff d,
                tensorEsymmRightPoly_coeff_isSymmetric N M i d⟩)) =
      MvPolynomial.eval₂Hom fA (fun b : Fin M ↦ AlgebraicTopology.chernClass y (b + 1))
        (tensorEsymmRightPoly N M i) := by
    conv_rhs => rw [(tensorEsymmRightPoly N M i).as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [MvPolynomial.eval₂Hom_monomial]; congr 1; exact hinner d
  rw [hQ_eval]
  have houter : MvPolynomial.aeval
      (fun b : Fin M ↦ MvPolynomial.esymm (Fin M) (MvPolynomial (Fin N) ℤ) (b + 1))
      (tensorEsymmRightPoly N M i) = tensorEsymmIter N M i := by
    have h := congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin M) (MvPolynomial (Fin N) ℤ)
      (Fintype.card_fin M)).apply_symm_apply
      ⟨tensorEsymmIter N M i, tensorEsymmIter_isSymmetric_right N M i⟩)
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at h
    exact h
  have hLHS : eB (MvPolynomial.aeval
        (fun b : Fin M ↦ MvPolynomial.esymm (Fin M) (MvPolynomial (Fin N) ℤ) (b + 1))
        (tensorEsymmRightPoly N M i)) =
      MvPolynomial.eval₂Hom fA (fun b : Fin M ↦ AlgebraicTopology.chernClass y (b + 1))
        (tensorEsymmRightPoly N M i) := by
    induction (tensorEsymmRightPoly N M i) using MvPolynomial.induction_on with
    | C c => simp [eB]
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p₁ b ih =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', ih]
      congr 1
      rw [AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := ℤ), MvPolynomial.esymm,
        MvPolynomial.esymm, map_sum, map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [eB, map_prod]
  rw [← hLHS, congrArg eB houter, tensorEsymmIter,
    AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := ℤ), MvPolynomial.esymm, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [map_prod, eB, fA]

/-- **(d.1) Universal Kronecker Tensor-Product Formula**: pullback of
`univEtaleChern F₀ r m (N * M) i` along $\otimes : \mathrm{GL}_N \times \mathrm{GL}_M \to
\mathrm{GL}_{NM}$ equals the universal integral symmetric polynomial `tensorChernPoly N M i`
evaluated at the universal Chern classes of $E$ and $F$ (`\label{thm:sct-ugc-kronecker-bott}`). -/
theorem univEtaleChern_kronecker (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (m N M i : ℕ) :
    kroneckerTorusCohomHom (awayPrimeCycloChar F₀ r) m N M
        (univEtaleChern F₀ r m (N * M) i).1 =
      MvPolynomial.aeval
        (Sum.elim
          (fun a : Fin N ↦ inlTorusCohomHom (awayPrimeCycloChar F₀ r) m N M
            (univEtaleChern F₀ r m N (a + 1)).1)
          (fun b : Fin M ↦ inrTorusCohomHom (awayPrimeCycloChar F₀ r) m N M
            (univEtaleChern F₀ r m M (b + 1)).1))
        (tensorChernPoly N M i) := by
  let A := TateEvenCohomRing (awayPrimeCycloChar F₀ r) m
  let x : Fin N → MvPolynomial (Fin N ⊕ Fin M) A := fun a ↦ MvPolynomial.X (Sum.inl a)
  let y : Fin M → MvPolynomial (Fin N ⊕ Fin M) A := fun b ↦ MvPolynomial.X (Sum.inr b)
  rw [kroneckerTorusCohomHom, univEtaleChern, univChernClass,
    ← AlgebraicTopology.chernClass_eq_aeval_esymm]
  refine (aeval_tensorChernPoly N M i x y).symm.trans
    (congrArg (fun f ↦ MvPolynomial.aeval f (tensorChernPoly N M i)) ?_)
  funext s
  cases s with
  | inl a =>
    simp only [Sum.elim_inl, inlTorusCohomHom, univEtaleChern, univChernClass,
      AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := A), MvPolynomial.rename_eq_aeval, x]; rfl
  | inr b =>
    simp only [Sum.elim_inr, inrTorusCohomHom, univEtaleChern, univChernClass,
      AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := A), MvPolynomial.rename_eq_aeval, y]; rfl

/-- **Exact Closed-Form Rank-$1$ Line-Bundle Twist Formula**: for any commutative ring `A`,
rank-$N$ root family `x : Fin N → A`, and line-bundle root `y : A`,
$c_i(E \otimes L) = \sum_{k=0}^i \binom{N - k}{i - k} c_k(E) y^{i - k}$
(`\label{thm:sct-ugc-kronecker-bott}`). -/
theorem chernClass_lineTwist {A : Type*} [CommRing A] {N : ℕ} (x : Fin N → A) (y : A) (i : ℕ) :
    AlgebraicTopology.chernClass (fun j : Fin N ↦ x j + y) i =
      ∑ k ∈ Finset.range (i + 1),
        ((N - k).choose (i - k) : A) * AlgebraicTopology.chernClass x k * y ^ (i - k) := by
  have hpoly : AlgebraicTopology.totalChernPoly (fun j : Fin N ↦ x j + y) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C (AlgebraicTopology.chernClass x k) * Polynomial.X ^ k *
          (1 + Polynomial.C y * Polynomial.X) ^ (N - k) := by
    rw [AlgebraicTopology.totalChernPoly_def,
      show (∏ j : Fin N, (1 + Polynomial.C (x j + y) * Polynomial.X)) =
        ∏ j : Fin N, (Polynomial.C (x j) * Polynomial.X + (1 + Polynomial.C y * Polynomial.X))
        from Finset.prod_congr rfl fun j _ ↦ by rw [map_add]; ring,
      Fintype.prod_add, ← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ,
      Fintype.card_fin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AlgebraicTopology.chernClass_eq_sum_powersetCard, map_sum, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard, Finset.card_compl,
      Fintype.card_fin, hcard, map_prod]
  have hcoeff := congrArg (fun p : Polynomial A ↦ p.coeff i) hpoly
  rw [← AlgebraicTopology.chernClass_def, Polynomial.finsetSum_coeff] at hcoeff
  rw [hcoeff]
  have hterm : ∀ k : ℕ,
      (Polynomial.C (AlgebraicTopology.chernClass x k) * Polynomial.X ^ k *
        (1 + Polynomial.C y * Polynomial.X) ^ (N - k)).coeff i =
      if k ≤ i then
        ((N - k).choose (i - k) : A) * AlgebraicTopology.chernClass x k * y ^ (i - k)
      else 0 := fun k ↦ by
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow']
    split_ifs with hki
    · rw [add_comm 1, add_pow]
      simp only [one_pow, mul_one, mul_pow, ← map_pow Polynomial.C, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_mul_natCast]
      rw [Finset.sum_eq_single (i - k)]
      · simp only [ite_true]; ring
      · intro b _ hne; simp [hne.symm]
      · intro hnot
        have hlt : N - k < i - k := by rw [Finset.mem_range] at hnot; omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    · exact mul_zero _
  simp only [hterm, ← Finset.sum_filter]
  rw [Finset.sum_congr (by ext k; simp; omega :
      (Finset.range (N + 1)).filter (· ≤ i) = (Finset.range (i + 1)).filter (· ≤ N))
      fun _ _ ↦ rfl]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
  have hNk : N < k := by simp only [Finset.mem_filter, Finset.mem_range] at hk hnot; omega
  rw [AlgebraicTopology.chernClass_eq_zero_of_card_lt x (by simpa using hNk), mul_zero, zero_mul]

/-- **(d.2) Universal Rank-$1$ Line-Bundle Twist Formula** for
`univEtaleChern F₀ r m (N * 1) i`:
$c_i(E \otimes L) = \sum_{k=0}^i \binom{N - k}{i - k} c_k(E) \cup c_1(L)^{i - k}$
(`\label{thm:sct-ugc-kronecker-bott}`). -/
theorem univEtaleChern_lineTwist (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (m N i : ℕ) :
    kroneckerTorusCohomHom (awayPrimeCycloChar F₀ r) m N 1 (univEtaleChern F₀ r m (N * 1) i).1 =
      ∑ k ∈ Finset.range (i + 1),
        ((N - k).choose (i - k) : MvPolynomial (Fin N ⊕ Fin 1)
          (TateEvenCohomRing (awayPrimeCycloChar F₀ r) m)) *
          inlTorusCohomHom (awayPrimeCycloChar F₀ r) m N 1 (univEtaleChern F₀ r m N k).1 *
          (inrTorusCohomHom (awayPrimeCycloChar F₀ r) m N 1
            (univEtaleChern F₀ r m 1 1).1) ^ (i - k) := by
  let A := TateEvenCohomRing (awayPrimeCycloChar F₀ r) m
  let x : Fin N → MvPolynomial (Fin N ⊕ Fin 1) A := fun j ↦ MvPolynomial.X (Sum.inl j)
  let y : MvPolynomial (Fin N ⊕ Fin 1) A := MvPolynomial.X (Sum.inr 0)
  have h1 : kroneckerTorusCohomHom (awayPrimeCycloChar F₀ r) m N 1
        (univEtaleChern F₀ r m (N * 1) i).1 =
      AlgebraicTopology.chernClass (fun j : Fin N ↦ x j + y) i := by
    rw [kroneckerTorusCohomHom, univEtaleChern, univChernClass,
      ← AlgebraicTopology.chernClass_eq_aeval_esymm]
    let e : Fin (N * 1) ≃ Fin N :=
      finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin N) (Fin 1))
    have hfun : (fun k : Fin (N * 1) ↦
          MvPolynomial.X (Sum.inl (finProdFinEquiv.symm k).1) +
            MvPolynomial.X (Sum.inr (finProdFinEquiv.symm k).2)) =
        (fun j : Fin N ↦ x j + y) ∘ e := funext fun k ↦ by
      simp [e, x, y, Fin.eq_zero]
    rw [hfun, AlgebraicTopology.chernClass_comp_equiv]
  have hy : inrTorusCohomHom (awayPrimeCycloChar F₀ r) m N 1 (univEtaleChern F₀ r m 1 1).1 = y := by
    simp [inrTorusCohomHom, univEtaleChern, univChernClass, MvPolynomial.esymm,
      Finset.powersetCard_one, y]
  rw [h1, chernClass_lineTwist x y i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hy, AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := A), inlTorusCohomHom, univEtaleChern,
    univChernClass, MvPolynomial.rename_eq_aeval]
  rfl

/-! #### 2(d.3). Soulé's Exact Bott-Multiplication Coefficient `(-1)^(i - 1) * (i - 1)!` -/

private theorem totalChernPoly_shift_of_sq_zero {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (x : ι → A) {y : A} (hy : y ^ 2 = 0) :
    AlgebraicTopology.totalChernPoly (fun j ↦ x j + y) =
      AlgebraicTopology.totalChernPoly x *
          (1 + Polynomial.C ((Fintype.card ι : A) * y) * Polynomial.X) -
        Polynomial.C y * Polynomial.X ^ 2 *
          Polynomial.derivative (AlgebraicTopology.totalChernPoly x) := by
  classical
  have hgen : ∀ s : Finset ι,
      (∏ j ∈ s, (1 + Polynomial.C (x j + y) * Polynomial.X)) =
        (∏ j ∈ s, (1 + Polynomial.C (x j) * Polynomial.X)) *
            (1 + Polynomial.C ((s.card : A) * y) * Polynomial.X) -
          Polynomial.C y * Polynomial.X ^ 2 *
            Polynomial.derivative (∏ j ∈ s, (1 + Polynomial.C (x j) * Polynomial.X)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one, ih, Polynomial.derivative_mul, Polynomial.derivative_add,
        Polynomial.derivative_one, Polynomial.derivative_C_mul_X, zero_add]
      set P := ∏ j ∈ t, (1 + Polynomial.C (x j) * Polynomial.X)
      have hyP : Polynomial.C y * Polynomial.C y = 0 := by rw [← map_mul, ← sq, hy, map_zero]
      have hcard : Polynomial.C (((t.card : A) + 1) * y) =
          Polynomial.C (t.card : A) * Polynomial.C y + Polynomial.C y := by
        rw [add_mul, one_mul, map_add, map_mul]
      rw [map_add Polynomial.C (x a) y, hcard, map_mul Polynomial.C]
      linear_combination
        (Polynomial.C (t.card : A) * Polynomial.X ^ 2 * P -
          Polynomial.X ^ 3 * Polynomial.derivative P) * hyP
  simpa [AlgebraicTopology.totalChernPoly_def, Finset.card_univ] using hgen Finset.univ

/-- Subsets $S \subseteq \mathrm{Fin}\,k$ with prescribed cardinality parity $|S| \equiv p \pmod 2$
(`\label{def:sct-ugc-bott}`). -/
abbrev bottParitySubsets (k p : ℕ) : Type :=
  { s : Finset (Fin k) // s.card % 2 = p % 2 }

/-- Positive-sign subsets in the $k$-fold external Bott product
$(L_1 - 1) \otimes \cdots \otimes (L_k - 1)$ (`\label{def:sct-ugc-bott}`). -/
abbrev bottPosSubsets (k : ℕ) : Type := bottParitySubsets k k

/-- Negative-sign subsets in the $k$-fold external Bott product
$(L_1 - 1) \otimes \cdots \otimes (L_k - 1)$ (`\label{def:sct-ugc-bott}`). -/
abbrev bottNegSubsets (k : ℕ) : Type := bottParitySubsets k (k + 1)

/-- Parity-`p` total Chern polynomial $c_t(E_{k,p}(y)) = \prod_{|S| \equiv p \bmod 2}
(1 + (\sum_{j \in S} y_j) t)$ (`\label{def:sct-ugc-bott}`). -/
@[expose] def bottParityPoly {A : Type*} [CommRing A] {k : ℕ} (p : ℕ) (y : Fin k → A) :
    Polynomial A :=
  AlgebraicTopology.totalChernPoly (fun s : bottParitySubsets k p ↦ ∑ j ∈ s.1, y j)

/-- Positive total Chern polynomial $c_t(E_k^+(y))$ of the $k$-fold Bott product
(`\label{def:sct-ugc-bott}`). -/
abbrev bottPosPoly {A : Type*} [CommRing A] {k : ℕ} (y : Fin k → A) : Polynomial A :=
  bottParityPoly k y

/-- Negative total Chern polynomial $c_t(E_k^-(y))$ of the $k$-fold Bott product
(`\label{def:sct-ugc-bott}`). -/
abbrev bottNegPoly {A : Type*} [CommRing A] {k : ℕ} (y : Fin k → A) : Polynomial A :=
  bottParityPoly (k + 1) y

private theorem card_bottPosSubsets_eq_neg {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (bottPosSubsets k) = Fintype.card (bottNegSubsets k) := by
  let j0 : Fin k := ⟨0, by omega⟩
  have hcard_sd : ∀ s : Finset (Fin k), (symmDiff s {j0}).card % 2 = (s.card + 1) % 2 := fun s ↦ by
    by_cases hj : j0 ∈ s
    · have hsd : symmDiff s {j0} = s.erase j0 := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hx : x = j0 <;> simp [hx, hj]
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨j0, hj⟩
      rw [hsd, Finset.card_erase_of_mem hj]; omega
    · have hsd : symmDiff s {j0} = insert j0 s := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hx : x = j0 <;> simp [hx, hj]
      rw [hsd, Finset.card_insert_of_notMem hj]
  exact Fintype.card_congr
    { toFun := fun s ↦ ⟨symmDiff s.1 {j0}, by rw [hcard_sd]; have hs := s.2; omega⟩
      invFun := fun s ↦ ⟨symmDiff s.1 {j0}, by rw [hcard_sd]; have hs := s.2; omega⟩
      left_inv := fun s ↦ Subtype.ext (symmDiff_symmDiff_cancel_right {j0} s.1)
      right_inv := fun s ↦ Subtype.ext (symmDiff_symmDiff_cancel_right {j0} s.1) }

private theorem bottParityPoly_succ {A : Type*} [CommRing A] {k : ℕ} (p : ℕ)
    (y : Fin (k + 1) → A) :
    bottParityPoly (p + 1) y =
      AlgebraicTopology.totalChernPoly (fun s : bottParitySubsets k p ↦
          (∑ j ∈ s.1, y j.castSucc) + y (Fin.last k)) *
        bottParityPoly (p + 1) (fun j : Fin k ↦ y j.castSucc) := by
  let drop (s : Finset (Fin (k + 1))) : Finset (Fin k) :=
    Finset.univ.filter (fun j : Fin k ↦ j.castSucc ∈ s)
  have hnot_map : ∀ u : Finset (Fin k), Fin.last k ∉ u.map Fin.castSuccEmb := fun _ ↦ by
    simp [Fin.castSucc_ne_last]
  have hmap_drop : ∀ s : Finset (Fin (k + 1)),
      (drop s).map Fin.castSuccEmb = s.erase (Fin.last k) := fun s ↦ by
    ext x; simp only [drop, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.coe_castSuccEmb, Finset.mem_erase]
    refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨h ▸ Fin.castSucc_ne_last a, h ▸ ha⟩, fun ⟨hne, hx⟩ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hne; exact ⟨a, hx, rfl⟩
  have hcard_drop : ∀ s : Finset (Fin (k + 1)), (drop s).card = (s.erase (Fin.last k)).card :=
    fun s ↦ by rw [← hmap_drop s, Finset.card_map]
  let e : bottParitySubsets (k + 1) (p + 1) ≃
      bottParitySubsets k p ⊕ bottParitySubsets k (p + 1) :=
    { toFun := fun s ↦
        if hl : Fin.last k ∈ s.1 then
          Sum.inl ⟨drop s.1, by
            rw [hcard_drop, Finset.card_erase_of_mem hl]
            have hpos : 0 < s.1.card := Finset.card_pos.mpr ⟨Fin.last k, hl⟩
            have hs := s.2; omega⟩
        else Sum.inr ⟨drop s.1, by rw [hcard_drop, Finset.erase_eq_of_notMem hl]; exact s.2⟩
      invFun := Sum.elim
        (fun s ↦ ⟨insert (Fin.last k) (s.1.map Fin.castSuccEmb), by
          rw [Finset.card_insert_of_notMem (hnot_map s.1), Finset.card_map]; have hs := s.2; omega⟩)
        (fun s ↦ ⟨s.1.map Fin.castSuccEmb, by rw [Finset.card_map]; exact s.2⟩)
      left_inv := fun s ↦ Subtype.ext <| by
        by_cases hl : Fin.last k ∈ s.1
        · simp only [hl, ↓reduceDIte, Sum.elim_inl, hmap_drop, Finset.insert_erase hl]
        · simp only [hl, ↓reduceDIte, Sum.elim_inr, hmap_drop, Finset.erase_eq_of_notMem hl]
      right_inv := fun t ↦ by
        rcases t with s | s
        · simp only [Sum.elim_inl, Finset.mem_insert_self, ↓reduceDIte]
          exact congrArg Sum.inl (Subtype.ext (by ext a; simp [drop, Fin.castSucc_ne_last]))
        · simp only [Sum.elim_inr, hnot_map s.1, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext (by ext a; simp [drop])) }
  rw [bottParityPoly, bottParityPoly, ← AlgebraicTopology.totalChernPoly_sumElim,
    ← AlgebraicTopology.totalChernPoly_comp_equiv e]
  congr 1; funext s
  have hsum : ∀ t : bottParitySubsets k p ⊕ bottParitySubsets k (p + 1),
      (∑ j ∈ (e.symm t).1, y j) =
        Sum.elim (fun u : bottParitySubsets k p ↦ (∑ j ∈ u.1, y j.castSucc) + y (Fin.last k))
          (fun u : bottParitySubsets k (p + 1) ↦ ∑ j ∈ u.1, y j.castSucc) t := by
    rintro (u | u)
    · change ∑ j ∈ insert (Fin.last k) (u.1.map Fin.castSuccEmb), y j = _
      rw [Finset.sum_insert (hnot_map u.1), Finset.sum_map, add_comm]; rfl
    · change ∑ j ∈ u.1.map Fin.castSuccEmb, y j = _; rw [Finset.sum_map]; rfl
  simpa using hsum (e s)

private theorem bottParityPoly_mod_two {A : Type*} [CommRing A] {k : ℕ} (p : ℕ)
    (y : Fin k → A) : bottParityPoly (p + 2) y = bottParityPoly p y := by
  let e : bottParitySubsets k (p + 2) ≃ bottParitySubsets k p :=
    { toFun := fun s ↦ ⟨s.1, by simpa [Nat.add_mod] using s.2⟩
      invFun := fun s ↦ ⟨s.1, by simpa [Nat.add_mod] using s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact AlgebraicTopology.totalChernPoly_comp_equiv e
    (fun s : bottParitySubsets k p ↦ ∑ j ∈ s.1, y j)

private theorem prod_mul_totalChernPoly_bott {A : Type*} [CommRing A] {k : ℕ} {ι : Type*}
    [Fintype ι] {y : Fin k → A} (hy : ∀ j : Fin k, y j ^ 2 = 0) (S : ι → Finset (Fin k)) :
    Polynomial.C (∏ j : Fin k, y j) *
        AlgebraicTopology.totalChernPoly (fun a : ι ↦ ∑ j ∈ S a, y j) =
      Polynomial.C (∏ j : Fin k, y j) := by
  classical
  have hkill : ∀ s : Finset (Fin k), (∏ j : Fin k, y j) * (∑ j ∈ s, y j) = 0 := fun s ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ a)]
    calc (y a * ∏ x ∈ Finset.univ.erase a, y x) * y a
        = y a ^ 2 * ∏ x ∈ Finset.univ.erase a, y x := by ring
      _ = 0 := by rw [hy a, zero_mul]
  have hgen : ∀ t : Finset ι,
      Polynomial.C (∏ j : Fin k, y j) *
          (∏ a ∈ t, (1 + Polynomial.C (∑ j ∈ S a, y j) * Polynomial.X)) =
        Polynomial.C (∏ j : Fin k, y j) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha, ← mul_assoc, mul_add, mul_one, ← mul_assoc, ← map_mul Polynomial.C,
        hkill (S a), map_zero, zero_mul, add_zero, ih]
  simpa [AlgebraicTopology.totalChernPoly_def] using hgen Finset.univ

/-- **(d.3) Soulé's Exact Polynomial Bott-Multiplication Identity**: over any commutative ring `A`,
for any $i \ge 1$ and square-zero classes $y_1, \dots, y_i \in A$ ($y_j^2 = 0$),
$$c_t(E_i^+(y)) = c_t(E_i^-(y)) \cdot \bigl(1 + (-1)^{i-1}(i - 1)!\, (y_1 \cdots y_i)\, t^i\bigr)$$
holds identically in `Polynomial A` with zero characteristic-zero assumption
(`\label{thm:sct-ugc-kronecker-bott}`). -/
theorem bott_chernPoly_identity {A : Type*} [CommRing A] {i : ℕ} (hi : 1 ≤ i)
    (y : Fin i → A) (hy : ∀ j : Fin i, y j ^ 2 = 0) :
    bottPosPoly y =
      bottNegPoly y *
        (1 + Polynomial.C ((-1 : A) ^ (i - 1) * ((i - 1).factorial : A) * ∏ j : Fin i, y j) *
          Polynomial.X ^ i) := by
  induction i, hi using Nat.le_induction with
  | base =>
    have hpos : bottPosPoly y = 1 + Polynomial.C (y 0) * Polynomial.X := by
      rw [bottPosPoly, bottParityPoly, AlgebraicTopology.totalChernPoly_def,
        show (Finset.univ : Finset (bottPosSubsets 1)) = {⟨{0}, rfl⟩} by
          ext ⟨s, hs⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have hle : s.card ≤ 1 := by simpa using s.card_le_univ
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
          exact Subtype.ext (by rw [Fin.eq_zero a]),
        Finset.prod_singleton]; simp
    have hneg : bottNegPoly y = 1 := by
      rw [bottNegPoly, bottParityPoly, AlgebraicTopology.totalChernPoly_def,
        show (Finset.univ : Finset (bottNegSubsets 1)) = {⟨∅, rfl⟩} by
          ext ⟨s, hs⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have hle : s.card ≤ 1 := by simpa using s.card_le_univ
          exact Subtype.ext (Finset.card_eq_zero.mp (by omega : s.card = 0)),
        Finset.prod_singleton]; simp
    rw [hpos, hneg, Fin.prod_univ_one]; simp
  | succ k hk ih =>
    let y' : Fin k → A := fun j ↦ y j.castSucc
    have hy' : ∀ j : Fin k, y' j ^ 2 = 0 := fun j ↦ hy j.castSucc
    have hylast : y (Fin.last k) ^ 2 = 0 := hy (Fin.last k)
    let P : Polynomial A := bottPosPoly y'
    let Q : Polynomial A := bottNegPoly y'
    let α : A := (-1 : A) ^ (k - 1) * ((k - 1).factorial : A) * ∏ j : Fin k, y' j
    have hPQ : P = Q * (1 + Polynomial.C α * Polynomial.X ^ k) := ih y' hy'
    have hαQ : Polynomial.C α * Q = Polynomial.C α := by
      dsimp only [α, Q, bottNegPoly, bottParityPoly]
      rw [map_mul, mul_assoc, prod_mul_totalChernPoly_bott hy']
    have hαQ' : Polynomial.C α * Polynomial.derivative Q = 0 := by
      have hd := congrArg Polynomial.derivative hαQ
      rwa [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add] at hd
    have hP_add : P = Q + Polynomial.C α * Polynomial.X ^ k := by
      rw [hPQ, mul_add, mul_one, ← mul_assoc, mul_comm Q, hαQ]
    have hP'_add : Polynomial.derivative P =
        Polynomial.derivative Q +
          Polynomial.C (k : A) * Polynomial.C α * Polynomial.X ^ (k - 1) := by
      rw [hP_add, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X_pow]
      ring
    have hpos_s : bottPosPoly y =
        (P * (1 + Polynomial.C ((Fintype.card (bottNegSubsets k) : A) * y (Fin.last k)) *
            Polynomial.X) -
          Polynomial.C (y (Fin.last k)) * Polynomial.X ^ 2 * Polynomial.derivative P) * Q := by
      rw [bottPosPoly, bottParityPoly_succ k y, totalChernPoly_shift_of_sq_zero _ hylast,
        card_bottPosSubsets_eq_neg hk]
      rfl
    have hneg_s : bottNegPoly y =
        (Q * (1 + Polynomial.C ((Fintype.card (bottNegSubsets k) : A) * y (Fin.last k)) *
            Polynomial.X) -
          Polynomial.C (y (Fin.last k)) * Polynomial.X ^ 2 * Polynomial.derivative Q) * P := by
      rw [bottNegPoly, bottParityPoly_succ (k + 1) y, totalChernPoly_shift_of_sq_zero _ hylast,
        bottParityPoly_mod_two k y']
      rfl
    have hcoeff_eq : (-1 : A) ^ k * (k.factorial : A) * ∏ j : Fin (k + 1), y j =
        -(k : A) * α * y (Fin.last k) := by
      rw [Fin.prod_univ_castSucc, ← Nat.mul_factorial_pred (by omega : k ≠ 0), Nat.cast_mul,
        show (-1 : A) ^ k = -(-1 : A) ^ (k - 1) by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [pow_succ]]
      dsimp only [α]; ring
    have hkill_neg : Polynomial.C ((-1 : A) ^ k * (k.factorial : A) * ∏ j : Fin (k + 1), y j) *
        bottNegPoly y =
        Polynomial.C ((-1 : A) ^ k * (k.factorial : A) * ∏ j : Fin (k + 1), y j) := by
      rw [map_mul, mul_assoc, bottNegPoly, bottParityPoly, prod_mul_totalChernPoly_bott hy]
    simp only [Nat.add_sub_cancel]
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (bottNegPoly y), hkill_neg, hcoeff_eq,
      map_mul, map_mul, map_neg, hpos_s, hneg_s]
    have hXk : Polynomial.X ^ 2 * (Polynomial.X : Polynomial A) ^ (k - 1) =
        Polynomial.X ^ (k + 1) := by rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
    have hXk2 : Polynomial.X ^ 2 * (Polynomial.X : Polynomial A) ^ k = Polynomial.X ^ (k + 2) := by
      rw [← pow_add]; ring_nf
    have hdiff : (Polynomial.C (y (Fin.last k)) * Polynomial.X ^ 2 * Polynomial.derivative Q) * P -
        (Polynomial.C (y (Fin.last k)) * Polynomial.X ^ 2 * Polynomial.derivative P) * Q =
        -Polynomial.C (k : A) * Polynomial.C α * Polynomial.C (y (Fin.last k)) *
          Polynomial.X ^ (k + 1) := by
      rw [hP'_add, hP_add]
      calc _ = Polynomial.C (y (Fin.last k)) * (Polynomial.X ^ 2 * Polynomial.X ^ k) *
              (Polynomial.C α * Polynomial.derivative Q) -
            Polynomial.C (y (Fin.last k)) * Polynomial.C (k : A) *
              (Polynomial.X ^ 2 * Polynomial.X ^ (k - 1)) * (Polynomial.C α * Q) := by ring
        _ = _ := by rw [hαQ', hαQ, hXk, hXk2]; ring
    linear_combination hdiff

/-- Virtual Bott total Chern power series $c_t(E_i^+(y)) \cdot c_t(E_i^-(y))^{-1} \in A[[t]]$
(`\label{def:sct-ugc-bott}`). -/
@[expose] def bottVirtualTotalChern {A : Type*} [CommRing A] {i : ℕ} (y : Fin i → A) :
    PowerSeries A :=
  (bottPosPoly y : PowerSeries A) * Ring.inverse (bottNegPoly y : PowerSeries A)

/-- **(d.4) Soulé's Exact Bott-Multiplication Coefficient Theorem**: over any commutative ring `A`,
for any $i \ge 1$ and square-zero classes $y : \mathrm{Fin}\,i \to A$, the virtual $i$-fold Bott
total Chern series equals $1 + (-1)^{i-1}(i - 1)! (\prod_j y_j) t^i$, so its $i$-th Chern class
carries Soulé's exact Bott coefficient $(-1)^{i-1}(i - 1)!$ (`\label{thm:sct-ugc-kronecker-bott}`).
-/
theorem bott_etaleChern_coeff {A : Type*} [CommRing A] {i : ℕ} (hi : 1 ≤ i)
    (y : Fin i → A) (hy : ∀ j : Fin i, y j ^ 2 = 0) :
    bottVirtualTotalChern y =
      ((1 + Polynomial.C ((-1 : A) ^ (i - 1) * ((i - 1).factorial : A) * ∏ j : Fin i, y j) *
        Polynomial.X ^ i : Polynomial A) : PowerSeries A) ∧
    PowerSeries.coeff i (bottVirtualTotalChern y) =
      (-1 : A) ^ (i - 1) * ((i - 1).factorial : A) * ∏ j : Fin i, y j := by
  have hu : IsUnit (bottNegPoly y : PowerSeries A) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, bottNegPoly, bottParityPoly,
        AlgebraicTopology.totalChernPoly_def, Polynomial.eval_prod]
      have h1 : (∏ x : bottNegSubsets i, Polynomial.eval 0
          (1 + Polynomial.C (∑ j ∈ x.1, y j) * Polynomial.X)) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by simp
      rw [h1]; exact isUnit_one)
  have hpoly : (bottPosPoly y : PowerSeries A) =
      (bottNegPoly y : PowerSeries A) *
        ((1 + Polynomial.C ((-1 : A) ^ (i - 1) * ((i - 1).factorial : A) * ∏ j : Fin i, y j) *
          Polynomial.X ^ i : Polynomial A) : PowerSeries A) := by
    exact_mod_cast bott_chernPoly_identity hi y hy
  have hser : bottVirtualTotalChern y =
      ((1 + Polynomial.C ((-1 : A) ^ (i - 1) * ((i - 1).factorial : A) * ∏ j : Fin i, y j) *
        Polynomial.X ^ i : Polynomial A) : PowerSeries A) := by
    rw [bottVirtualTotalChern, hpoly, mul_comm (bottNegPoly y : PowerSeries A), mul_assoc,
      Ring.mul_inverse_cancel _ hu, mul_one]
  refine ⟨hser, ?_⟩
  rw [hser, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X_pow]
  simp [show i ≠ 0 by omega]

/-- Specialization of `bott_etaleChern_coeff` to square-zero degree-$2$ continuous Galois
cohomology classes $L : \mathrm{Fin}\,i \to H^2_{\mathrm{cont}}(G_{F_0, S_r}, (\mathbb{Z}/r^m)(1))$
(`\label{thm:sct-ugc-kronecker-bott}`). -/
theorem bott_galoisCohom_coeff (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (m : ℕ) {i : ℕ} (hi : 1 ≤ i)
    (L : Fin i → TateEvenCohom (awayPrimeCycloChar F₀ r) m 1)
    (hsq : ∀ j : Fin i, tateEvenCup (awayPrimeCycloChar F₀ r) m (L j) (L j) = 0) :
    PowerSeries.coeff i
        (bottVirtualTotalChern (fun j : Fin i ↦
          TateEvenCohomRing.ofHomog (awayPrimeCycloChar F₀ r) m 1 (L j))) =
      ((-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ)) •
        (∏ j : Fin i, TateEvenCohomRing.ofHomog (awayPrimeCycloChar F₀ r) m 1 (L j)) := by
  have hy : ∀ j : Fin i,
      (TateEvenCohomRing.ofHomog (awayPrimeCycloChar F₀ r) m 1 (L j)) ^ 2 = 0 := fun j ↦ by
    rw [sq, TateEvenCohomRing.ofHomog_mul_ofHomog, hsq j, map_zero]
  rw [(bott_etaleChern_coeff hi _ hy).2, zsmul_eq_mul]
  push_cast; rfl

/-! ### 3. Concrete Non-Vacuous Ground Verification & Sharpness Counterexamples -/

section GroundAndSharpness

/-- Exact mod-$r$ invertibility criterion: $(-1)^{i-1}(i - 1)! \in (\mathbb{Z}/r\mathbb{Z})^\times$
iff $i \le r$ (`\label{thm:sct-ugc-sharpness}`). -/
theorem bott_coeff_isUnit_zmod_iff (r : ℕ) [hr : Fact r.Prime] {i : ℕ} (hi : 1 ≤ i) :
    IsUnit (((-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ) : ℤ) : ZMod r) ↔ i ≤ r := by
  have hcast : (((-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ) : ℤ) : ZMod r) =
      (-1 : ZMod r) ^ (i - 1) * ((i - 1).factorial : ZMod r) := by push_cast; rfl
  rw [hcast, IsUnit.mul_iff, and_iff_right ((isUnit_one.neg).pow (i - 1))]
  have _ : NeZero r := ⟨hr.out.ne_zero⟩
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hr.out.coprime_iff_not_dvd, hr.out.dvd_factorial]
  omega

/-- **Sharpness 1 (Small-Prime Bott Vanishing)**: at $r = 3, i = 4$, $(-1)^3 \cdot 3! = 0$ in
`ZMod 3` (`\label{thm:sct-ugc-sharpness}`). -/
theorem bott_coeff_vanishes_mod_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ¬ IsUnit (((-1 : ℤ) ^ (4 - 1) * ((4 - 1).factorial : ℤ) : ℤ) : ZMod 3) ∧
      (((-1 : ℤ) ^ (4 - 1) * ((4 - 1).factorial : ℤ) : ℤ) : ZMod 3) = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨by rw [bott_coeff_isUnit_zmod_iff 3 (by omega : 1 ≤ 4)]; omega, by decide⟩

/-- **Sharpness 2 (Square-Zero Necessity)**: dropping $y_j^2 = 0$ breaks `bott_chernPoly_identity`
at $y = ![1, 1]$ over $\mathbb{Z}$ (`\label{thm:sct-ugc-sharpness}`). -/
theorem not_bott_poly_identity_of_sq_ne_zero :
    bottPosPoly (![1, 1] : Fin 2 → ℤ) ≠
      bottNegPoly (![1, 1] : Fin 2 → ℤ) *
        (1 + Polynomial.C ((-1 : ℤ) ^ (2 - 1) * ((2 - 1).factorial : ℤ) *
          ∏ j : Fin 2, (![1, 1] : Fin 2 → ℤ) j) * Polynomial.X ^ 2) := by
  intro heq
  have hpos : bottPosPoly (![1, 1] : Fin 2 → ℤ) = 1 + 2 * Polynomial.X := by
    have hset : (Finset.univ : Finset (bottPosSubsets 2)) = {⟨∅, rfl⟩, ⟨{0, 1}, by decide⟩} := by
      ext ⟨s, hs⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hle : s.card ≤ 2 := by simpa using s.card_le_univ
      rcases (by omega : s.card = 0 ∨ s.card = 2) with h0 | h2
      · exact Or.inl (Subtype.ext (Finset.card_eq_zero.mp h0))
      · refine Or.inr (Subtype.ext ?_); dsimp only
        rw [Finset.eq_univ_of_card s (by simpa using h2)]; decide
    rw [bottPosPoly, bottParityPoly, AlgebraicTopology.totalChernPoly_def, hset,
      Finset.prod_pair (by decide : (⟨∅, rfl⟩ : bottPosSubsets 2) ≠ ⟨{0, 1}, by decide⟩)]
    have hsum : (∑ j ∈ ({0, 1} : Finset (Fin 2)), (![1, 1] : Fin 2 → ℤ) j) = 2 := by decide
    simp only [Finset.sum_empty, map_zero, zero_mul, add_zero, one_mul, hsum, map_ofNat]
  have hneg : bottNegPoly (![1, 1] : Fin 2 → ℤ) = (1 + Polynomial.X) ^ 2 := by
    have hset : (Finset.univ : Finset (bottNegSubsets 2)) = {⟨{0}, rfl⟩, ⟨{1}, rfl⟩} := by
      ext ⟨s, hs⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hle : s.card ≤ 2 := by simpa using s.card_le_univ
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1); fin_cases a <;> simp
    rw [bottNegPoly, bottParityPoly, AlgebraicTopology.totalChernPoly_def, hset,
      Finset.prod_pair (by decide : (⟨{0}, rfl⟩ : bottNegSubsets 2) ≠ ⟨{1}, rfl⟩)]; simp [sq]
  rw [hpos, hneg] at heq
  have hev := congrArg (Polynomial.eval 1) heq; norm_num [Fin.prod_univ_two] at hev

/-- **Sharpness 3 (Weyl Symmetry Obstruction)**: at any positive level `1 ≤ m`, $t_0$ does not
descend to `EtaleGlCohomRing` (`\label{thm:sct-ugc-sharpness}`). -/
theorem torusRoot_not_mem_etaleGlCohomRing (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] {m : ℕ} (hm : 1 ≤ m) :
    (MvPolynomial.X (0 : Fin 2) : EtaleTorusCohomRing (awayPrimeCycloChar F₀ r) m 2) ∉
      MvPolynomial.symmetricSubalgebra (Fin 2) (TateEvenCohomRing (awayPrimeCycloChar F₀ r) m) := by
  intro hmem
  have heval := congrArg (fun p ↦ p.coeff (Finsupp.single (1 : Fin 2) 1))
    (hmem (Equiv.swap (0 : Fin 2) 1))
  have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  rw [MvPolynomial.rename_X, Equiv.swap_apply_left, MvPolynomial.coeff_X,
    MvPolynomial.coeff_X, ite_eq_right (fun h ↦ absurd h hne)] at heval
  simp only [ite_true] at heval
  exact TateEvenCohomRing.one_ne_zero (awayPrimeCycloChar F₀ r) hm heval

/-- **Concrete Non-Vacuous Ground Verification** over $\mathbb{Q}$ at $r = 5$, $m = 2$, exercising
`univEtaleChern`, `stabilizeGlCohomHom`, `glCohomReduceHom`, `kroneckerGLHom`, and a non-vanishing
$3$-fold Bott product over iterated dual numbers on `ZMod 25` (`\label{prop:sct-ugc-ground}`). -/
theorem ground_univ_gl_chern_classes :
    (∀ [Fact (Nat.Prime 5)],
      stabilizeGlCohomHom (awayPrimeCycloChar ℚ 5) 2 2 (univEtaleChern ℚ 5 2 3 2) =
          univEtaleChern ℚ 5 2 2 2 ∧
        glCohomReduceHom (awayPrimeCycloChar ℚ 5) (Nat.le_succ 1) 3 (univEtaleChern ℚ 5 2 3 2) =
          univEtaleChern ℚ 5 1 3 2 ∧
        univEtaleChern ℚ 5 2 2 3 = 0) ∧
      (GeneralLinearGroup.det (kroneckerGLHom ℚ 2 2
        (diagonalTorusHom ℚ 2 ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)],
          diagonalTorusHom ℚ 2 ![Units.mk0 5 (by norm_num), Units.mk0 7 (by norm_num)])) : ℚ) =
        44100 ∧
      ∃ (A : Type) (_ : CommRing A) (y : Fin 3 → A),
        (∀ j, y j ^ 2 = 0) ∧ PowerSeries.coeff 3 (bottVirtualTotalChern y) ≠ 0 := by
  refine ⟨by
    intro _
    exact ⟨univEtaleChern_stabilize ℚ 5 2 2 2, univEtaleChern_tower_step ℚ 5 1 3 2,
      univChernClass_eq_zero_of_lt (awayPrimeCycloChar ℚ 5) 2 (by omega)⟩, ?_, ?_⟩
  · rw [det_kroneckerGLHom, det_diagonalTorusHom, det_diagonalTorusHom, Fin.prod_univ_two,
      Fin.prod_univ_two]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Units.val_mk0]; norm_num
  · let A₁ := DualNumber (ZMod 25); let A₂ := DualNumber A₁; let A₃ := DualNumber A₂
    let y₀ : A₃ := TrivSqZeroExt.inl (TrivSqZeroExt.inl (DualNumber.eps : A₁))
    let y₁ : A₃ := TrivSqZeroExt.inl (DualNumber.eps : A₂); let y₂ : A₃ := (DualNumber.eps : A₃)
    let y : Fin 3 → A₃ := ![y₀, y₁, y₂]
    have hsq : ∀ j : Fin 3, y j ^ 2 = 0 := fun j ↦ by
      fin_cases j
      · change TrivSqZeroExt.inl (TrivSqZeroExt.inl (DualNumber.eps : A₁)) ^ 2 = 0
        rw [sq, ← TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps,
          TrivSqZeroExt.inl_zero, TrivSqZeroExt.inl_zero]
      · change TrivSqZeroExt.inl (DualNumber.eps : A₂) ^ 2 = 0
        rw [sq, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]
      · change (DualNumber.eps : A₃) ^ 2 = 0; rw [sq, DualNumber.eps_mul_eps]
    refine ⟨A₃, inferInstance, y, hsq, ?_⟩
    rw [(bott_etaleChern_coeff (by omega : 1 ≤ 3) y hsq).2]; intro h0
    have hcoeff := congrArg (fun a : A₃ ↦
      TrivSqZeroExt.snd (TrivSqZeroExt.snd (TrivSqZeroExt.snd a))) h0
    rw [Fin.prod_univ_three] at hcoeff
    have hy0 : y 0 = y₀ := rfl; have hy1 : y 1 = y₁ := rfl; have hy2 : y 2 = y₂ := rfl
    have h1 : (-1 : A₃) ^ (3 - 1) = 1 := by norm_num
    have h2 : (((3 - 1).factorial : ℕ) : A₃) = 2 := by norm_num
    rw [hy0, hy1, hy2, h1, h2, one_mul] at hcoeff
    have hprod : y₀ * y₁ * y₂ =
        TrivSqZeroExt.inr (TrivSqZeroExt.inr (TrivSqZeroExt.inr (1 : ZMod 25))) := by
      change (TrivSqZeroExt.inl (TrivSqZeroExt.inl (TrivSqZeroExt.inr (1 : ZMod 25))) *
          TrivSqZeroExt.inl (TrivSqZeroExt.inr (1 : A₁))) * TrivSqZeroExt.inr (1 : A₂) = _
      rw [← TrivSqZeroExt.inl_mul, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inl_mul_inr,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rw [hprod, two_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_zero] at hcoeff
    exact absurd hcoeff (by decide)

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.UniversalGlChern
