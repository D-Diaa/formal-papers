/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SplitPlaceSatake
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SplitHeckeTrace

import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.StabilizedTwistedTrace
import PaperLib.NumberTheory.Automorphic.SphericalSatake.CartanTranspose
import PaperLib.NumberTheory.Automorphic.SphericalSatake.SchubertCosets
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split-Place Spherical Hecke Transfer and Contragredient Satake Pairing

Building on the split semilocal involution `splitUnitaryInvolution J`, the fixed-point unitary
subgroup `splitUnitarySubgroup J`, and the CM split-place adelic embedding developed in
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SplitPlaceSatake`, this module
establishes the local spherical Hecke eigenvalue inversion and contragredient Satake pairing
theorems for unramified representations at split places of CM extensions (Satake 1963; Rogawski
1990, §2.1; Labesse 2011, §2.5 & §4.3; Mínguez 2011).

This module establishes three unconditional pillars under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Local split spherical Satake parameters and companion eigenvalue inversion**: defines
   `HasSplitLocalSatakeParameter` and the companion pullback `splitCompanionContRep J ρ`, proves
   exact equivalence with adelic `AutomorphicForm.HasUnramifiedSatakeParameter`, establishes
   uniqueness of inverse Satake polynomials and multisets on shared spherical eigenvectors, and
   proves that for every rank $n \ge 1$ and unramified $J \in K_v$, pulling back a local spherical
   representation along `splitUnitaryCompanion J` inverts the Satake parameter
   ($\alpha \mapsto \alpha^{-1}$) on the same spherical eigenvector.
2. **External product pullback, $\theta_J$-intertwining, and CM split-place Satake pairing**:
   constructs `splitProdContRep` ($\rho_1 \boxtimes \rho_2$) and `splitUnitaryPullbackContRep`,
   proves that $\theta_J$-intertwining forces contragredient Satake pairing
   ($P_{\alpha_2}(X) = P_{\alpha_1^{-1}}(X)$ and equal Satake multisets), proves that dual-factor
   pullback matching on `splitUnitarySubgroup J` identifies $(\alpha_1, \alpha_2)$ with
   `splitSatakeBaseChange α_U` $= (\alpha_U, \alpha_U^{-1})$, and connects directly to global
   `cmConjContragredientContRep` at split primes $(w, \bar{w})$ of a CM number field $E$.
3. **Infinite-dimensional realization and sharpness of contragredient Satake pairing**: constructs
   an all-rank ($n \ge 1$) infinite-dimensional Hilbert-space realization on $\ell^2(\mathbb{N})$
   with an infinite orthonormal family of $K_{\bar{w}}$-fixed vectors (showing the adelic pairing
   holds without any finite-dimensionality or $\dim H^{K_{\bar{w}}} \le 1$ restriction), and
   exhibits an explicit rank-$2$ non-self-dual Satake pair $((2, 3), (2, 3))$ failing both
   `IsSplitSatakeSelfDualPair` and inverse Satake polynomial duality, demonstrating that
   $\theta_J$-intertwining or dual-factor matching is essential.

## Main definitions

* `HasSplitLocalSatakeParameter`, `splitCompanionContRep`, `splitProdContRep`,
  `splitUnitaryPullbackContRep`.

## Main results

* `hasSplitLocalSatakeParameter_of_adelic_iff`,
  `splitLocalSatake_unramifiedSatakeInvPoly_eq_of_shared_vector`,
  `splitCompanionContRep_sphericalCosetSum`, `hasSplitLocalSatakeParameter_splitCompanionContRep`.
* `splitUnitary_thetaIntertwiner_forces_contragredientSatake`,
  `splitUnitary_factorPullback_matching_satake`,
  `cmSplitPlace_adelic_contragredientSatake_pairing`,
  `cmSplitPlace_adelic_contragredientSatake_pairing_of_isTopologicallyIrreducible`.
* `exists_infiniteDim_cmSplitPlace_contragredientSatake_realization`,
  `exists_nonSelfDual_splitSatakePair_rankTwo`.

## References

* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011),
  ISBN 978-2-85629-304-1, §2.5 & §4.3.
* A. Mínguez, *Unramified representations of unitary groups*, in *On the stabilization of the trace
  formula*, Vol. 1, International Press, Somerville, MA (2011), ISBN 978-1-57146-227-5, 389–410.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies **123**, Princeton University Press (1990), ISBN 978-0-691-08586-9, §2.1.
* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. Inst. Hautes Études Sci. **18** (1963), 5–69, `doi:10.1007/BF02684781`.

## Tags

spherical Hecke operator, Satake parameter, contragredient representation, split unitary group,
base change
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields
open PaperLib.NumberTheory.Automorphic.SphericalSatake
open scoped BigOperators InnerProductSpace MatrixGroups NumberField

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### Section 1: Local Split Spherical Hecke Eigenvalues and Companion Satake Inversion -/

section LocalSatakeAndCompanion

variable {F : Type*} [Field F] [NumberField F]

private lemma sphericalHeckeScalar_eq_esymm (q n k : ℕ) (α : Fin n → ℂ) :
    sphericalHeckeScalar q n k α =
      (q : ℂ) ^ ((((k : ℝ) * ((n - k : ℕ) : ℝ)) / 2 : ℝ) : ℂ) *
        MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) ℂ k) := by
  rw [sphericalHeckeScalar_eq_cpow_mul_sign_coeff, AutomorphicForm.coeff_unramifiedSatakeInvPoly,
    ← mul_assoc ((-1 : ℂ) ^ k), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Local unramified spherical Satake parameter predicate for a continuous representation
`ρ : ContRepresentation ℂ (GL (Fin n) (v.adicCompletion F)) H` at a finite place $v$ of $F$:
there exists a nonzero $K_v$-invariant vector $x_0 \in H$ on which every fundamental spherical
Hecke coset sum acts by `sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1) α`. -/
def HasSplitLocalSatakeParameter {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : ContRepresentation ℂ (GL (Fin n) (v.adicCompletion F)) H)
    (α : Fin n → ℂˣ) : Prop :=
  ∃ (x₀ : H) (hinv : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v, ρ k x₀ = x₀),
    x₀ ≠ 0 ∧
    ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n,
        ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
            AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
          (@Finset.univ (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
              AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
            (@Fintype.ofFinite _ hfin)).sum
            (AutomorphicForm.sphericalCosetTerm ρ (MonoidHom.id _) x₀ hinv ϖ (k.1 + 1)) =
            sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
              (fun j : Fin n ↦ (α j : ℂ)) • x₀

/-- Restriction of an adelic representation `π` to $\mathrm{GL}_n(F_v)$ via `glOfAdicCompletion`
satisfies `HasSplitLocalSatakeParameter` if and only if `π` satisfies
`AutomorphicForm.HasUnramifiedSatakeParameter π v α`. -/
theorem hasSplitLocalSatakeParameter_of_adelic_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (α : Fin n → ℂˣ) :
    HasSplitLocalSatakeParameter
        (ContRepresentation.ofMonoidHom
          (π.toMonoidHom.comp (AutomorphicForm.glOfAdicCompletion F n v))) α ↔
      AutomorphicForm.HasUnramifiedSatakeParameter π v α := by
  rw [HasSplitLocalSatakeParameter, AutomorphicForm.hasUnramifiedSatakeParameter_iff]
  refine exists_congr fun x₀ ↦ ⟨?_, ?_⟩
  · rintro ⟨hinv, hx₀, heig⟩
    have hinv' : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v,
        π (AutomorphicForm.glOfAdicCompletion F n v k) x₀ = x₀ := fun k hk ↦ hinv k hk
    refine ⟨hinv', hx₀, fun ϖ hϖ k ↦ ?_⟩
    obtain ⟨hfin, hsum⟩ := heig ϖ hϖ k
    refine ⟨hfin, ?_⟩
    have hterm : ∀ q,
        AutomorphicForm.sphericalCosetTerm π (AutomorphicForm.glOfAdicCompletion F n v)
            x₀ hinv' ϖ (k.1 + 1) q =
          AutomorphicForm.sphericalCosetTerm
            (ContRepresentation.ofMonoidHom
              (π.toMonoidHom.comp (AutomorphicForm.glOfAdicCompletion F n v)))
            (MonoidHom.id _) x₀ hinv ϖ (k.1 + 1) q := fun q ↦
      Quotient.inductionOn q fun u ↦ by
        rw [AutomorphicForm.sphericalCosetTerm_mk, AutomorphicForm.sphericalCosetTerm_mk]
        rfl
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, hsum, sphericalHeckeScalar_eq_esymm]
  · rintro ⟨hinv, hx₀, heig⟩
    have hinv' : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v,
        ContRepresentation.ofMonoidHom
          (π.toMonoidHom.comp (AutomorphicForm.glOfAdicCompletion F n v)) k x₀ = x₀ :=
      fun k hk ↦ hinv k hk
    refine ⟨hinv', hx₀, fun ϖ hϖ k ↦ ?_⟩
    obtain ⟨hfin, hsum⟩ := heig ϖ hϖ k
    refine ⟨hfin, ?_⟩
    have hterm : ∀ q,
        AutomorphicForm.sphericalCosetTerm
            (ContRepresentation.ofMonoidHom
              (π.toMonoidHom.comp (AutomorphicForm.glOfAdicCompletion F n v)))
            (MonoidHom.id _) x₀ hinv' ϖ (k.1 + 1) q =
          AutomorphicForm.sphericalCosetTerm π (AutomorphicForm.glOfAdicCompletion F n v)
            x₀ hinv ϖ (k.1 + 1) q := fun q ↦
      Quotient.inductionOn q fun u ↦ by
        rw [AutomorphicForm.sphericalCosetTerm_mk, AutomorphicForm.sphericalCosetTerm_mk]
        rfl
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, hsum, sphericalHeckeScalar_eq_esymm]

/-- Pullback of a local representation `ρ` of $\mathrm{GL}_n(R)$ along `splitUnitaryCompanion J`. -/
def splitCompanionContRep {n : ℕ} {R H : Type*} [CommRing R] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (J : GL (Fin n) R)
    (ρ : ContRepresentation ℂ (GL (Fin n) R) H) :
    ContRepresentation ℂ (GL (Fin n) R) H :=
  ContRepresentation.ofMonoidHom (ρ.toMonoidHom.comp (splitUnitaryCompanion J).toMonoidHom)

/-- Evaluation of `splitCompanionContRep J ρ` at $g \in \mathrm{GL}_n(R)$. -/
theorem splitCompanionContRep_apply {n : ℕ} {R H : Type*} [CommRing R] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (J : GL (Fin n) R)
    (ρ : ContRepresentation ℂ (GL (Fin n) R) H) (g : GL (Fin n) R) (x : H) :
    splitCompanionContRep J ρ g x = ρ (splitUnitaryCompanion J g) x := by
  rfl

/-- Double companion pullback cancels via `transposeGL J`:
`splitCompanionContRep (transposeGL J) (splitCompanionContRep J ρ) g x = ρ g x`. -/
@[simp]
theorem splitCompanionContRep_transposeGL_apply {n : ℕ} {R H : Type*} [CommRing R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : GL (Fin n) R)
    (ρ : ContRepresentation ℂ (GL (Fin n) R) H) (g : GL (Fin n) R) (x : H) :
    splitCompanionContRep (transposeGL J) (splitCompanionContRep J ρ) g x = ρ g x := by
  rw [splitCompanionContRep_apply, splitCompanionContRep_apply,
    ← splitUnitaryCompanion_symm_eq, MulEquiv.apply_symm_apply]

/-- Uniqueness of local spherical inverse Satake polynomial on a shared nonzero spherical vector
$x_0 \neq 0$ (combining `sphericalHeckeScalar_units_rigidity_of_coset_eq` with existence of a
uniformizer in $F_v$). -/
theorem splitLocalSatake_unramifiedSatakeInvPoly_eq_of_shared_vector {n : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : ContRepresentation ℂ (GL (Fin n) (v.adicCompletion F)) H)
    {x₀ : H} (hx₀ : x₀ ≠ 0)
    (hinv : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v, ρ k x₀ = x₀)
    {α₁ α₂ : Fin n → ℂˣ}
    (heig₁ : ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
          AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (AutomorphicForm.sphericalCosetTerm ρ (MonoidHom.id _) x₀ hinv ϖ (k.1 + 1)) =
          sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
            (fun j ↦ (α₁ j : ℂ)) • x₀)
    (heig₂ : ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
          AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (AutomorphicForm.sphericalCosetTerm ρ (MonoidHom.id _) x₀ hinv ϖ (k.1 + 1)) =
          sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
            (fun j ↦ (α₂ j : ℂ)) • x₀) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₁ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) ∧
    splitSatakeMultiset α₁ = splitSatakeMultiset α₂ := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  refine sphericalHeckeScalar_units_rigidity_of_coset_eq v hx₀ fun k ↦ ?_
  obtain ⟨hfin₁, h₁⟩ := heig₁ ϖ hϖ k
  obtain ⟨hfin₂, h₂⟩ := heig₂ ϖ hϖ k
  have hf : @Fintype.ofFinite _ hfin₁ = @Fintype.ofFinite _ hfin₂ := Subsingleton.elim _ _
  rw [← h₁, ← h₂, hf]

/-- Local spherical eigenvalue transport along `splitUnitaryCompanion J` on a fixed $K_v$-invariant
vector $x_0$: if $x_0$ realizes $\alpha$ under `ρ`, then for $n \ge 1$ and $J \in K_v$, the same
vector $x_0$ realizes $\alpha^{-1}$ under `splitCompanionContRep J ρ`. -/
theorem splitCompanionContRep_sphericalCosetSum {n : ℕ} (hn : 1 ≤ n)
    {v : HeightOneSpectrum (𝓞 F)} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v)
    (ρ : ContRepresentation ℂ (GL (Fin n) (v.adicCompletion F)) H)
    {x₀ : H} (hinv : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v, ρ k x₀ = x₀)
    {α : Fin n → ℂˣ}
    (heig : ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
          AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (AutomorphicForm.sphericalCosetTerm ρ (MonoidHom.id _) x₀ hinv ϖ (k.1 + 1)) =
          sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
            (fun j ↦ (α j : ℂ)) • x₀)
    (hinv_comp : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v,
      splitCompanionContRep J ρ k x₀ = x₀)
    (ϖ : (v.adicCompletion F)ˣ) (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (k : Fin n) :
    ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
        AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
      (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
        (AutomorphicForm.sphericalCosetTerm (splitCompanionContRep J ρ) (MonoidHom.id _)
          x₀ hinv_comp ϖ (k.1 + 1)) =
        sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
          (fun j ↦ (((α j)⁻¹ : ℂˣ) : ℂ)) • x₀ := by
  -- Step 1: Handle the degenerate zero-vector case.
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    have hfin := finite_quotient_sphericalDoubleCosetStab (n := n) hϖ (k.1 + 1)
    refine ⟨hfin, ?_⟩
    rw [smul_zero]
    refine Finset.sum_eq_zero fun q _ ↦ Quotient.inductionOn q fun u ↦ ?_
    rw [AutomorphicForm.sphericalCosetTerm_mk, map_zero]
  -- Step 2: Set up the anti-diagonal Cartan-Weyl companion `cw` and conjugator `C = w₀ * J ∈ K`.
  · let K := AutomorphicForm.localHyperspecialSubgroup F n v
    let w₀ : GL (Fin n) (v.adicCompletion F) := permGL Fin.revPerm
    let cw : GL (Fin n) (v.adicCompletion F) ≃* GL (Fin n) (v.adicCompletion F) :=
      splitUnitaryCompanion w₀
    have hw₀ : w₀ ∈ K := permGL_mem_localHyperspecialSubgroup v Fin.revPerm
    let C : GL (Fin n) (v.adicCompletion F) := w₀ * J
    have hC : C ∈ K := Subgroup.mul_mem _ hw₀ hJ
    let r := k.1 + 1
    have hr_le : r ≤ n := Nat.succ_le_of_lt k.2
    let Zϖ := AutomorphicForm.diagonalGL (Function.const (Fin n) ϖ)
    have hZ_cent : ∀ g : GL (Fin n) (v.adicCompletion F), g * Zϖ = Zϖ * g := fun g ↦ by
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      simp only [Zϖ, Units.val_mul, AutomorphicForm.coe_diagonalGL, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Function.const_apply]
      exact mul_comm _ _
    -- Step 3: Extract the central scalar action `ρ Zϖ⁻¹ x₀ = (∏ α_j)⁻¹ • x₀` from `r = n`.
    have hZ_inv_x : ρ Zϖ⁻¹ x₀ = (∏ j : Fin n, (α j : ℂ))⁻¹ • x₀ := by
      let k_top : Fin n := ⟨n - 1, by omega⟩
      have hk_top : k_top.1 + 1 = n := by dsimp only [k_top]; omega
      obtain ⟨hfin_t, hk_eq⟩ := heig ϖ hϖ k_top
      have htr_top : AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k_top.1 + 1) = Zϖ := by
        rw [hk_top]
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        rw [AutomorphicForm.coe_fundamentalCoweightDiag, AutomorphicForm.coe_diagonalGL]
        simp
      have hstab_top : AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k_top.1 + 1) = ⊤ := by
        rw [eq_top_iff]
        intro u _
        rw [AutomorphicForm.mem_sphericalDoubleCosetStab_iff, htr_top, mul_assoc, hZ_cent,
          inv_mul_cancel_left]
        exact u.2
      have hsub : Subsingleton
          (K ⧸ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k_top.1 + 1)) :=
        ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ Quotient.sound <|
          QuotientGroup.leftRel_apply.mpr (by rw [hstab_top]; exact Subgroup.mem_top _)⟩
      let q₀ : K ⧸ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k_top.1 + 1) :=
        Quotient.mk (QuotientGroup.leftRel _) 1
      have huniv : @Finset.univ _ (@Fintype.ofFinite _ hfin_t) = {q₀} := by
        ext q; simp [Subsingleton.elim q q₀]
      rw [huniv, Finset.sum_singleton, AutomorphicForm.sphericalCosetTerm_mk, Subgroup.coe_one,
        MonoidHom.id_apply, one_mul, htr_top, hk_top, sphericalHeckeScalar_self] at hk_eq
      have hD_ne : (∏ j : Fin n, (α j : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ (α j).ne_zero
      have h1 : ρ Zϖ⁻¹ (ρ Zϖ x₀) = x₀ := by
        change (ρ Zϖ⁻¹ * ρ Zϖ) x₀ = x₀
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [hk_eq, ContinuousLinearMap.map_smul] at h1
      calc ρ Zϖ⁻¹ x₀
          = (∏ j : Fin n, (α j : ℂ))⁻¹ • ((∏ j : Fin n, (α j : ℂ)) • ρ Zϖ⁻¹ x₀) := by
            rw [smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
        _ = (∏ j : Fin n, (α j : ℂ))⁻¹ • x₀ := by rw [h1]
    have hcw_inv : ∀ u ∈ K, splitCompanionContRep w₀ ρ u x₀ = x₀ := fun u hu ↦
      hinv _ ((splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hw₀ u).mpr hu)
    -- Step 4: Relate `cw` of fundamental coweight matrices to complementary coweights times `Zϖ⁻¹`.
    have hfd_cw : ∀ {s : ℕ}, s ≤ n →
        cw (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ s) * Zϖ =
          AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (n - s) := by
      intro s hs
      have hfd_inv : (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ s)⁻¹ =
          AutomorphicForm.diagonalGL (fun l : Fin n ↦ if l.1 < s then ϖ⁻¹ else 1) :=
        inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun i j ↦ by
          rw [Units.val_mul, AutomorphicForm.coe_fundamentalCoweightDiag,
            AutomorphicForm.coe_diagonalGL]
          by_cases hij : i = j
          · subst hij
            rw [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq]
            split_ifs
            · exact Units.mul_inv ϖ
            · simp
          · rw [Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hij, zero_mul, Units.val_one,
              Matrix.one_apply_ne hij]
      have hcw_diag : cw (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ s) =
          AutomorphicForm.diagonalGL (fun i : Fin n ↦ if (Fin.rev i).1 < s then ϖ⁻¹ else 1) := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        rw [splitUnitaryCompanion_revPerm_val_apply, hfd_inv, AutomorphicForm.coe_diagonalGL,
          AutomorphicForm.coe_diagonalGL]
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        · have hne : Fin.rev j ≠ Fin.rev i := fun h ↦ hij (Fin.rev_inj.mp h).symm
          rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hij]
      rw [hcw_diag]
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      rw [Units.val_mul, AutomorphicForm.coe_diagonalGL, AutomorphicForm.coe_diagonalGL,
        AutomorphicForm.coe_fundamentalCoweightDiag, Matrix.mul_diagonal, Function.const_apply]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        have hrev : (Fin.rev i).1 < s ↔ ¬ (i.1 < n - s) := by rw [Fin.val_rev]; omega
        by_cases hlt : i.1 < n - s
        · have hnrev : ¬ ((Fin.rev i).1 < s) := by rwa [hrev, not_not]
          simp only [hlt, hnrev, ↓reduceIte, Units.val_one, one_mul]
        · simp only [hlt, hrev.mpr hlt, ↓reduceIte]
          exact Units.inv_mul ϖ
      · rw [Matrix.diagonal_apply_ne _ hij, zero_mul, Matrix.diagonal_apply_ne _ hij]
    -- Step 5: Conjugate the coset sum from `splitUnitaryCompanion J` to `cw` via `C ∈ K`.
    have hfin_r := finite_quotient_sphericalDoubleCosetStab (n := n) hϖ r
    refine ⟨hfin_r, ?_⟩
    have hterm_C : ∀ q,
        AutomorphicForm.sphericalCosetTerm (splitCompanionContRep J ρ) (MonoidHom.id _)
            x₀ hinv_comp ϖ r q =
          ρ C⁻¹ (AutomorphicForm.sphericalCosetTerm (splitCompanionContRep w₀ ρ)
            (MonoidHom.id _) x₀ hcw_inv ϖ r q) := fun q ↦
      Quotient.inductionOn q fun u ↦ by
        rw [AutomorphicForm.sphericalCosetTerm_mk, AutomorphicForm.sphericalCosetTerm_mk]
        simp only [MonoidHom.id_apply, splitCompanionContRep_apply]
        rw [splitUnitaryCompanion_eq_conj_revPerm]
        change ρ (C⁻¹ * cw (u.1 * AutomorphicForm.fundamentalCoweightDiag ϖ r) * C) x₀ = _
        rw [map_mul, map_mul]
        change ρ C⁻¹ (ρ (cw (u.1 * AutomorphicForm.fundamentalCoweightDiag ϖ r)) (ρ C x₀)) = _
        rw [hinv C hC]
    rw [Finset.sum_congr rfl fun q _ ↦ hterm_C q, ← map_sum]
    -- Step 6: Evaluate the `cw` coset sum for `r = n` and `1 ≤ r < n`.
    by_cases hrn : r = n
    · have htr_r : AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ r = Zϖ := by
        rw [hrn]
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        rw [AutomorphicForm.coe_fundamentalCoweightDiag, AutomorphicForm.coe_diagonalGL]
        simp
      have hstab_top : AutomorphicForm.sphericalDoubleCosetStab F n v ϖ r = ⊤ := by
        rw [eq_top_iff]
        intro u _
        rw [AutomorphicForm.mem_sphericalDoubleCosetStab_iff, htr_r, mul_assoc, hZ_cent,
          inv_mul_cancel_left]
        exact u.2
      have hsub : Subsingleton (K ⧸ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ r) :=
        ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ Quotient.sound <|
          QuotientGroup.leftRel_apply.mpr (by rw [hstab_top]; exact Subgroup.mem_top _)⟩
      let q₀ : K ⧸ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ r :=
        Quotient.mk (QuotientGroup.leftRel _) 1
      have huniv : @Finset.univ _ (@Fintype.ofFinite _ hfin_r) = {q₀} := by
        ext q; simp [Subsingleton.elim q q₀]
      rw [huniv, Finset.sum_singleton, AutomorphicForm.sphericalCosetTerm_mk, Subgroup.coe_one,
        MonoidHom.id_apply, one_mul, htr_r, splitCompanionContRep_apply]
      have hcw_Z : cw Zϖ = Zϖ⁻¹ := by
        have h := hfd_cw (le_refl n)
        rw [Nat.sub_self] at h
        have htr0 : AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ 0 = 1 :=
          Units.ext <| Matrix.ext fun i j ↦ by
            rw [AutomorphicForm.coe_fundamentalCoweightDiag]
            by_cases hij : i = j <;> simp [hij]
        have htr_n : AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ n = Zϖ := by
          simpa only [hrn] using htr_r
        rw [htr_n, htr0] at h
        exact eq_inv_of_mul_eq_one_left h
      have hkn : k.1 + 1 = n := hrn
      rw [hcw_Z, hZ_inv_x, ContinuousLinearMap.map_smul, hinv C⁻¹ (Subgroup.inv_mem _ hC),
        hkn, sphericalHeckeScalar_self]
      congr 1
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (Units.val_inv_eq_inv_val (α j)).symm
    · have hr_lt : r < n := lt_of_le_of_ne hr_le hrn
      let k' : Fin n := ⟨n - r - 1, by omega⟩
      have hk' : k'.1 + 1 = n - r := by dsimp only [k']; omega
      obtain ⟨hfin', hsum'⟩ := heig ϖ hϖ k'
      let _ : Fintype (K ⧸ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ r) :=
        @Fintype.ofFinite _ hfin_r
      let _ : Fintype (K ⧸ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k'.1 + 1)) :=
        @Fintype.ofFinite _ hfin'
      let cwK : K ≃* K :=
        { toFun := fun u ↦ ⟨cw u.1,
            (splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hw₀ u.1).mpr u.2⟩
          invFun := fun u ↦ ⟨cw u.1,
            (splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hw₀ u.1).mpr u.2⟩
          left_inv := fun u ↦ Subtype.ext (splitUnitaryCompanion_revPerm_involutive u.1)
          right_inv := fun u ↦ Subtype.ext (splitUnitaryCompanion_revPerm_involutive u.1)
          map_mul' := fun a b ↦ Subtype.ext (map_mul cw a.1 b.1) }
      have hcw_fd_eq : cw (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ r) =
          AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k'.1 + 1) * Zϖ⁻¹ := by
        rw [hk', ← hfd_cw hr_le, mul_inv_cancel_right]
      have hstab_iff : ∀ u : K,
          cwK u ∈ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k'.1 + 1) ↔
            u ∈ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ r := fun u ↦ by
        rw [AutomorphicForm.mem_sphericalDoubleCosetStab_iff,
          AutomorphicForm.mem_sphericalDoubleCosetStab_iff]
        have hconj : (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k'.1 + 1))⁻¹ *
              (cwK u).1 * AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k'.1 + 1) =
            cw ((AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * u.1 *
              AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ r) := by
          rw [map_mul, map_mul, map_inv, hcw_fd_eq, _root_.mul_inv_rev, inv_inv]
          let A := (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k'.1 + 1))⁻¹ * cw u.1 *
            AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k'.1 + 1)
          have h1 : Zϖ * (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k'.1 + 1))⁻¹ *
                cw u.1 *
                (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k'.1 + 1) * Zϖ⁻¹) = A := by
            calc Zϖ * (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k'.1 + 1))⁻¹ *
                  cw u.1 *
                  (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ (k'.1 + 1) * Zϖ⁻¹)
                = (Zϖ * A) * Zϖ⁻¹ := by dsimp only [A]; group
              _ = (A * Zϖ) * Zϖ⁻¹ := by rw [← hZ_cent A]
              _ = A := by group
          exact h1.symm
        rw [hconj]
        exact splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hw₀ _
      let qEquiv : (K ⧸ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ r) ≃
          (K ⧸ AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k'.1 + 1)) :=
        { toFun := Quotient.lift (fun u ↦ Quotient.mk (QuotientGroup.leftRel _) (cwK u))
            fun a b hab ↦ Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
              rw [← map_inv, ← map_mul]
              exact (hstab_iff _).mpr (QuotientGroup.leftRel_apply.mp hab)
          invFun := Quotient.lift (fun u ↦ Quotient.mk (QuotientGroup.leftRel _) (cwK.symm u))
            fun a b hab ↦ Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
              rw [← hstab_iff, map_mul, map_inv, cwK.apply_symm_apply, cwK.apply_symm_apply]
              exact QuotientGroup.leftRel_apply.mp hab
          left_inv := fun q ↦ Quotient.inductionOn q fun u ↦
            congrArg (Quotient.mk _) (cwK.symm_apply_apply u)
          right_inv := fun q ↦ Quotient.inductionOn q fun u ↦
            congrArg (Quotient.mk _) (cwK.apply_symm_apply u) }
      have hterm_cw : ∀ q,
          AutomorphicForm.sphericalCosetTerm (splitCompanionContRep w₀ ρ)
              (MonoidHom.id _) x₀ hcw_inv ϖ r q =
            ρ Zϖ⁻¹ (AutomorphicForm.sphericalCosetTerm ρ (MonoidHom.id _) x₀ hinv ϖ
              (k'.1 + 1) (qEquiv q)) := fun q ↦
        Quotient.inductionOn q fun u ↦ by
          have hq : qEquiv (Quotient.mk (QuotientGroup.leftRel _) u) =
              Quotient.mk (QuotientGroup.leftRel _) (cwK u) := rfl
          rw [hq, AutomorphicForm.sphericalCosetTerm_mk, AutomorphicForm.sphericalCosetTerm_mk]
          simp only [MonoidHom.id_apply, splitCompanionContRep_apply]
          rw [map_mul, hcw_fd_eq]
          change ρ ((cwK u).1 * (AutomorphicForm.fundamentalCoweightDiag ϖ (k'.1 + 1) * Zϖ⁻¹)) x₀ =
            (ρ Zϖ⁻¹ * ρ ((cwK u).1 * AutomorphicForm.fundamentalCoweightDiag ϖ (k'.1 + 1))) x₀
          rw [← map_mul, ← mul_assoc]
          have hcomm_inv : ((cwK u).1 * AutomorphicForm.fundamentalCoweightDiag ϖ (k'.1 + 1)) *
              Zϖ⁻¹ =
              Zϖ⁻¹ * ((cwK u).1 * AutomorphicForm.fundamentalCoweightDiag ϖ (k'.1 + 1)) := by
            have hz := hZ_cent ((cwK u).1 * AutomorphicForm.fundamentalCoweightDiag ϖ (k'.1 + 1))
            calc _ = Zϖ⁻¹ * (Zϖ * ((cwK u).1 * AutomorphicForm.fundamentalCoweightDiag ϖ
                  (k'.1 + 1))) * Zϖ⁻¹ := by group
              _ = Zϖ⁻¹ * (((cwK u).1 * AutomorphicForm.fundamentalCoweightDiag ϖ
                  (k'.1 + 1)) * Zϖ) * Zϖ⁻¹ := by rw [hz]
              _ = _ := by group
          rw [hcomm_inv]
      have hsum_cw :
          (@Finset.univ _ (@Fintype.ofFinite _ hfin_r)).sum
              (AutomorphicForm.sphericalCosetTerm (splitCompanionContRep w₀ ρ)
                (MonoidHom.id _) x₀ hcw_inv ϖ r) =
            ρ Zϖ⁻¹ ((@Finset.univ _ (@Fintype.ofFinite _ hfin')).sum
              (AutomorphicForm.sphericalCosetTerm ρ (MonoidHom.id _) x₀ hinv ϖ (k'.1 + 1))) := by
        simp_rw [hterm_cw]
        rw [← map_sum]
        congr 1
        exact Equiv.sum_comp qEquiv _
      have hesymm_inv :
          MvPolynomial.aeval (fun j : Fin n ↦ (((α j)⁻¹ : ℂˣ) : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ r) =
            (∏ j : Fin n, (α j : ℂ))⁻¹ *
              MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                (MvPolynomial.esymm (Fin n) ℂ (n - r)) := by
        rw [MvPolynomial.esymm, MvPolynomial.esymm, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_bij (fun s _ ↦ sᶜ)
          (fun s hs ↦ by
            rw [Finset.mem_powersetCard] at hs ⊢
            exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hs.2]⟩)
          (fun _ _ _ _ heq ↦ compl_inj_iff.mp heq)
          (fun t ht ↦ by
            rw [Finset.mem_powersetCard] at ht
            exact ⟨tᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              by rw [Finset.card_compl, Fintype.card_fin, ht.2, Nat.sub_sub_self hr_le]⟩,
              compl_compl t⟩)
          (fun s _ ↦ by
            simp only [map_prod, MvPolynomial.aeval_X, Units.val_inv_eq_inv_val]
            have hsp := (Finset.prod_compl_mul_prod s (fun j : Fin n ↦ (α j : ℂ))).symm
            have hne : (∏ j ∈ sᶜ, (α j : ℂ)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j _ ↦ (α j).ne_zero
            rw [hsp, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hne, mul_one,
              Finset.prod_inv_distrib])
      rw [hsum_cw, hsum', ContinuousLinearMap.map_smul, hZ_inv_x, smul_smul,
        ContinuousLinearMap.map_smul, hinv C⁻¹ (Subgroup.inv_mem _ hC)]
      congr 1
      rw [sphericalHeckeScalar_eq_esymm, sphericalHeckeScalar_eq_esymm, hesymm_inv, hk']
      have hexp : (((n - r : ℕ) : ℝ) * ((n - (n - r) : ℕ) : ℝ) / 2 : ℝ) =
          (((r : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) / 2 : ℝ) := by
        rw [Nat.sub_sub_self hr_le, mul_comm]
      rw [hexp]
      ring

/-- **Split Companion Unramified Satake Inversion**: for $n \ge 1$ and any unramified matrix
$J \in K_v$, if a local representation `ρ` of $\mathrm{GL}_n(F_v)$ has unramified Satake parameter
$\alpha$, then `splitCompanionContRep J ρ` has unramified Satake parameter $\alpha^{-1}$ (with the
exact same spherical eigenvector $x_0$ and identical spherical Hecke eigenvalues as the
Cartan–Weyl contragredient). -/
theorem hasSplitLocalSatakeParameter_splitCompanionContRep {n : ℕ} (hn : 1 ≤ n)
    {v : HeightOneSpectrum (𝓞 F)} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v)
    {ρ : ContRepresentation ℂ (GL (Fin n) (v.adicCompletion F)) H} {α : Fin n → ℂˣ}
    (hα : HasSplitLocalSatakeParameter ρ α) :
    HasSplitLocalSatakeParameter (splitCompanionContRep J ρ) (fun j ↦ (α j)⁻¹) := by
  obtain ⟨x₀, hinv, hx₀, heig⟩ := hα
  have hinv_comp : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v,
      splitCompanionContRep J ρ k x₀ = x₀ := fun k hk ↦
    hinv _ ((splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hJ k).mpr hk)
  exact ⟨x₀, hinv_comp, hx₀,
    splitCompanionContRep_sphericalCosetSum hn hJ ρ hinv heig hinv_comp⟩

end LocalSatakeAndCompanion

/-! ### Section 2: Split Product Pullback, $\theta_J$-Intertwining, and Contragredient Pairing -/

section ProductPullbackAndContragredientPairing

/-- External product representation $\rho_1 \boxtimes \rho_2$ of $G_1 \times G_2$ on a shared
Hilbert space $H$ built from two commuting representations $\rho_1$ and $\rho_2$. -/
def splitProdContRep {G₁ G₂ H : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ₁ : ContRepresentation ℂ G₁ H) (ρ₂ : ContRepresentation ℂ G₂ H)
    (hcomm : ∀ (g₁ : G₁) (g₂ : G₂), ρ₁ g₁ * ρ₂ g₂ = ρ₂ g₂ * ρ₁ g₁) :
    ContRepresentation ℂ (G₁ × G₂) H :=
  ContRepresentation.ofMonoidHom
    { toFun := fun p ↦ ρ₁ p.1 * ρ₂ p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        change ρ₁ (p.1 * q.1) * ρ₂ (p.2 * q.2) = (ρ₁ p.1 * ρ₂ p.2) * (ρ₁ q.1 * ρ₂ q.2)
        rw [map_mul, map_mul, mul_assoc, ← mul_assoc (ρ₁ q.1), hcomm q.1 p.2]
        simp only [mul_assoc] }

/-- Evaluation of `splitProdContRep ρ₁ ρ₂ hcomm` at $(g_1, g_2)$. -/
theorem splitProdContRep_apply {G₁ G₂ H : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ₁ : ContRepresentation ℂ G₁ H) (ρ₂ : ContRepresentation ℂ G₂ H)
    (hcomm : ∀ (g₁ : G₁) (g₂ : G₂), ρ₁ g₁ * ρ₂ g₂ = ρ₂ g₂ * ρ₁ g₁)
    (g₁ : G₁) (g₂ : G₂) (x : H) :
    splitProdContRep ρ₁ ρ₂ hcomm (g₁, g₂) x = ρ₁ g₁ (ρ₂ g₂ x) := by
  rfl

/-- Evaluation of `splitProdContRep ρ₁ ρ₂ hcomm` on the second factor `(1, g₂)`. -/
@[simp]
theorem splitProdContRep_one_fst {G₁ G₂ H : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ₁ : ContRepresentation ℂ G₁ H) (ρ₂ : ContRepresentation ℂ G₂ H)
    (hcomm : ∀ (g₁ : G₁) (g₂ : G₂), ρ₁ g₁ * ρ₂ g₂ = ρ₂ g₂ * ρ₁ g₁)
    (g₂ : G₂) (x : H) :
    splitProdContRep ρ₁ ρ₂ hcomm (1, g₂) x = ρ₂ g₂ x := by
  rw [splitProdContRep_apply, map_one, one_apply_eq_self]

/-- Evaluation of `splitProdContRep ρ₁ ρ₂ hcomm` on the first factor `(g₁, 1)`. -/
@[simp]
theorem splitProdContRep_one_snd {G₁ G₂ H : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ₁ : ContRepresentation ℂ G₁ H) (ρ₂ : ContRepresentation ℂ G₂ H)
    (hcomm : ∀ (g₁ : G₁) (g₂ : G₂), ρ₁ g₁ * ρ₂ g₂ = ρ₂ g₂ * ρ₁ g₁)
    (g₁ : G₁) (x : H) :
    splitProdContRep ρ₁ ρ₂ hcomm (g₁, 1) x = ρ₁ g₁ x := by
  rw [splitProdContRep_apply, map_one, one_apply_eq_self]

/-- Pullback of `splitProdContRep ρ₁ ρ₂ hcomm` to `splitUnitarySubgroup J` and across
`splitUnitaryEquivGL J` onto $\mathrm{GL}_n(R)$: $g \mapsto \rho_1(g) \circ \rho_2(\phi_J(g))$. -/
def splitUnitaryPullbackContRep {n : ℕ} {R H : Type*} [CommRing R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : GL (Fin n) R)
    (ρ₁ ρ₂ : ContRepresentation ℂ (GL (Fin n) R) H)
    (hcomm : ∀ g₁ g₂, ρ₁ g₁ * ρ₂ g₂ = ρ₂ g₂ * ρ₁ g₁) :
    ContRepresentation ℂ (GL (Fin n) R) H :=
  ContRepresentation.ofMonoidHom
    ((splitProdContRep ρ₁ ρ₂ hcomm).toMonoidHom.comp
      ((splitUnitarySubgroup J).subtype.comp (splitUnitaryEquivGL J).symm.toMonoidHom))

/-- Evaluation of `splitUnitaryPullbackContRep J ρ₁ ρ₂ hcomm`. -/
theorem splitUnitaryPullbackContRep_apply {n : ℕ} {R H : Type*} [CommRing R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : GL (Fin n) R)
    (ρ₁ ρ₂ : ContRepresentation ℂ (GL (Fin n) R) H)
    (hcomm : ∀ g₁ g₂, ρ₁ g₁ * ρ₂ g₂ = ρ₂ g₂ * ρ₁ g₁) (g : GL (Fin n) R) (x : H) :
    splitUnitaryPullbackContRep J ρ₁ ρ₂ hcomm g x =
      ρ₁ g (ρ₂ (splitUnitaryCompanion J g) x) := by
  change splitProdContRep ρ₁ ρ₂ hcomm
    ((splitUnitaryEquivGL J).symm g : GL (Fin n) R × GL (Fin n) R) x = _
  rw [splitUnitaryEquivGL_symm_apply, splitProdContRep_apply]

/-- **$\theta_J$-Intertwining Forces Contragredient Satake Pairing**: let $n \ge 1$, $v$ a finite
place of a number field $F$, $J \in K_v$ unramified, and $\rho_1, \rho_2$ commuting representations
of $\mathrm{GL}_n(F_v)$ on $H$ with a shared nonzero $(K_v \times K_v)$-spherical vector $x_0$
having Satake parameters $\alpha_1$ and $\alpha_2$ respectively. If a continuous linear operator
$I_\theta : H \to_L[\mathbb{C}] H$ intertwines `splitProdContRep ρ₁ ρ₂ hcomm` with its
`splitUnitaryInvolution J`-twist and acts on $x_0$ by a nonzero scalar $c \neq 0$, then
$\rho_2$ has the contragredient Satake parameter of $\rho_1$:
$$P_{\alpha_2}(X) = P_{\alpha_1^{-1}}(X), \qquad
  \{\!\{\alpha_2\}\!\} = \{\!\{\alpha_1^{-1}\}\!\}.$$ -/
theorem splitUnitary_thetaIntertwiner_forces_contragredientSatake
    {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    {v : HeightOneSpectrum (𝓞 F)} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v)
    (ρ₁ ρ₂ : ContRepresentation ℂ (GL (Fin n) (v.adicCompletion F)) H)
    (hcomm : ∀ g₁ g₂, ρ₁ g₁ * ρ₂ g₂ = ρ₂ g₂ * ρ₁ g₁)
    {x₀ : H} (hx₀ : x₀ ≠ 0)
    (hinv₁ : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v, ρ₁ k x₀ = x₀)
    (hinv₂ : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v, ρ₂ k x₀ = x₀)
    {α₁ α₂ : Fin n → ℂˣ}
    (heig₁ : ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
          AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (AutomorphicForm.sphericalCosetTerm ρ₁ (MonoidHom.id _) x₀ hinv₁ ϖ (k.1 + 1)) =
          sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
            (fun j ↦ (α₁ j : ℂ)) • x₀)
    (heig₂ : ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
          AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (AutomorphicForm.sphericalCosetTerm ρ₂ (MonoidHom.id _) x₀ hinv₂ ϖ (k.1 + 1)) =
          sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
            (fun j ↦ (α₂ j : ℂ)) • x₀)
    (I_θ : H →L[ℂ] H)
    (hinter : ∀ (p : GL (Fin n) (v.adicCompletion F) × GL (Fin n) (v.adicCompletion F)) (x : H),
      I_θ (splitProdContRep ρ₁ ρ₂ hcomm p x) =
        splitProdContRep ρ₁ ρ₂ hcomm (splitUnitaryInvolution J p) (I_θ x))
    {c : ℂ} (hc : c ≠ 0) (hI_x₀ : I_θ x₀ = c • x₀) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α₁ j)⁻¹ : ℂˣ) : ℂ)) ∧
    splitSatakeMultiset α₂ = splitSatakeMultiset (fun j ↦ (α₁ j)⁻¹) := by
  have hJtr : transposeGL J ∈ AutomorphicForm.localHyperspecialSubgroup F n v := by
    have heq : transposeGL J = glTranspose J :=
      Units.ext (by rw [coe_transposeGL, coe_glTranspose])
    rw [heq]
    exact glTranspose_mem_localHyperspecialSubgroup hJ
  have hinv₁_comp : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v,
      splitCompanionContRep (transposeGL J) ρ₁ k x₀ = x₀ := fun k hk ↦
    hinv₁ _ ((splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hJtr k).mpr hk)
  have hinter₂ : ∀ (g : GL (Fin n) (v.adicCompletion F)) (x : H),
      I_θ (ρ₂ g x) = splitCompanionContRep (transposeGL J) ρ₁ g (I_θ x) := fun g x ↦ by
    have h := hinter (1, g) x
    simpa only [splitProdContRep_apply, splitUnitaryInvolution_apply, map_one,
      one_apply_eq_self, splitCompanionContRep_apply] using h
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  have hcoset_eq : ∀ k : Fin n,
      sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1) (fun j ↦ (α₂ j : ℂ)) • x₀ =
        sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
          (fun j ↦ (((α₁ j)⁻¹ : ℂˣ) : ℂ)) • x₀ := by
    intro k
    obtain ⟨hfin₂, h₂⟩ := heig₂ ϖ hϖ k
    obtain ⟨hfin₁, h₁⟩ :=
      splitCompanionContRep_sphericalCosetSum hn hJtr ρ₁ hinv₁ heig₁ hinv₁_comp ϖ hϖ k
    have hf : @Fintype.ofFinite _ hfin₂ = @Fintype.ofFinite _ hfin₁ := Subsingleton.elim _ _
    have hI_sum : I_θ ((@Finset.univ _ (@Fintype.ofFinite _ hfin₂)).sum
        (AutomorphicForm.sphericalCosetTerm ρ₂ (MonoidHom.id _) x₀ hinv₂ ϖ (k.1 + 1))) =
        c • (@Finset.univ _ (@Fintype.ofFinite _ hfin₁)).sum
          (AutomorphicForm.sphericalCosetTerm (splitCompanionContRep (transposeGL J) ρ₁)
            (MonoidHom.id _) x₀ hinv₁_comp ϖ (k.1 + 1)) := by
      rw [map_sum, hf, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ Quotient.inductionOn q fun u ↦ ?_
      rw [AutomorphicForm.sphericalCosetTerm_mk, AutomorphicForm.sphericalCosetTerm_mk,
        hinter₂, hI_x₀, ContinuousLinearMap.map_smul]
    rw [h₂, h₁, ContinuousLinearMap.map_smul, hI_x₀, smul_smul, smul_smul, mul_comm _ c,
      ← smul_smul, ← smul_smul] at hI_sum
    exact smul_right_injective H hc hI_sum
  exact sphericalHeckeScalar_units_rigidity_of_coset_eq v hx₀ hcoset_eq

/-- **Dual-Factor Pullback Matching on `splitUnitarySubgroup J`**: suppose a spherical
representation `π_U` of `splitUnitarySubgroup J` ($J \in K_v$, $n \ge 1$) has unramified Satake
parameter $\alpha_U$ (viewed on $\mathrm{GL}_n(F_v)$ via `splitUnitaryEquivGL J`), and local
representations $\rho_1, \rho_2$ of $\mathrm{GL}_n(F_v)$ have unramified Satake parameters
$\alpha_1, \alpha_2$ whose pullbacks to `splitUnitarySubgroup J` along `splitUnitaryEquivGL J`
and `splitUnitarySndEquivGL J` both intertwine with `π_U` on nonzero spherical eigenvectors.
Then $(\alpha_1, \alpha_2)$ matches $(\alpha_U, \alpha_U^{-1})$ on inverse Satake polynomials,
combined split base-change inverse $L$-polynomials, and Satake multisets. -/
theorem splitUnitary_factorPullback_matching_satake
    {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    {v : HeightOneSpectrum (𝓞 F)} {HU H₁ H₂ : Type*}
    [NormedAddCommGroup HU] [InnerProductSpace ℂ HU]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v)
    (π_U : ContRepresentation ℂ (splitUnitarySubgroup J) HU)
    (ρ₁ : ContRepresentation ℂ (GL (Fin n) (v.adicCompletion F)) H₁)
    (ρ₂ : ContRepresentation ℂ (GL (Fin n) (v.adicCompletion F)) H₂)
    {α_U α₁ α₂ : Fin n → ℂˣ}
    {x_U : HU} (hx_U : x_U ≠ 0)
    (hinv_U : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v,
      π_U ((splitUnitaryEquivGL J).symm k) x_U = x_U)
    (heig_U : ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
          AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (AutomorphicForm.sphericalCosetTerm π_U (splitUnitaryEquivGL J).symm.toMonoidHom
            x_U hinv_U ϖ (k.1 + 1)) =
          sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
            (fun j ↦ (α_U j : ℂ)) • x_U)
    {x₁ : H₁} (hinv₁ : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v, ρ₁ k x₁ = x₁)
    (heig₁ : ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
          AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (AutomorphicForm.sphericalCosetTerm ρ₁ (MonoidHom.id _) x₁ hinv₁ ϖ (k.1 + 1)) =
          sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
            (fun j ↦ (α₁ j : ℂ)) • x₁)
    (Φ₁ : H₁ →L[ℂ] HU)
    (hΦ₁_inter : ∀ (u : splitUnitarySubgroup J) (x : H₁),
      Φ₁ (ρ₁ (splitUnitaryEquivGL J u) x) = π_U u (Φ₁ x))
    (hΦ₁_sph : Φ₁ x₁ = x_U)
    {x₂ : H₂} (hinv₂ : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v, ρ₂ k x₂ = x₂)
    (heig₂ : ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F n v ⧸
          AutomorphicForm.sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (AutomorphicForm.sphericalCosetTerm ρ₂ (MonoidHom.id _) x₂ hinv₂ ϖ (k.1 + 1)) =
          sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
            (fun j ↦ (α₂ j : ℂ)) • x₂)
    (Φ₂ : H₂ →L[ℂ] HU)
    (hΦ₂_inter : ∀ (u : splitUnitarySubgroup J) (x : H₂),
      Φ₂ (ρ₂ (splitUnitarySndEquivGL J u) x) = π_U u (Φ₂ x))
    (hΦ₂_sph : Φ₂ x₂ = x_U) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₁ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_U j : ℂ)) ∧
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α_U j)⁻¹ : ℂˣ) : ℂ)) ∧
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₁ j : ℂ)) *
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ ((splitSatakeBaseChange α_U).1 j : ℂ)) *
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ ((splitSatakeBaseChange α_U).2 j : ℂ)) ∧
    splitSatakeMultiset α₁ = splitSatakeMultiset α_U ∧
    splitSatakeMultiset α₂ = splitSatakeMultiset (fun j ↦ (α_U j)⁻¹) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  have hcoset₁ : ∀ k : Fin n,
      sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1) (fun j ↦ (α₁ j : ℂ)) • x_U =
        sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
          (fun j ↦ (α_U j : ℂ)) • x_U := by
    intro k
    obtain ⟨hfin₁, h₁⟩ := heig₁ ϖ hϖ k
    obtain ⟨hfinU, hU⟩ := heig_U ϖ hϖ k
    have hf : @Fintype.ofFinite _ hfin₁ = @Fintype.ofFinite _ hfinU := Subsingleton.elim _ _
    have hmap := congrArg Φ₁ h₁
    rw [map_sum, ContinuousLinearMap.map_smul, hΦ₁_sph, hf] at hmap
    rw [← hmap, ← hU]
    refine Finset.sum_congr rfl fun q _ ↦ Quotient.inductionOn q fun u ↦ ?_
    rw [AutomorphicForm.sphericalCosetTerm_mk,
      AutomorphicForm.sphericalCosetTerm_mk π_U (splitUnitaryEquivGL J).symm.toMonoidHom
        x_U hinv_U ϖ (k.1 + 1) u]
    simp only [MonoidHom.id_apply, MulEquiv.coe_toMonoidHom]
    have h := hΦ₁_inter ((splitUnitaryEquivGL J).symm
      (u.1 * AutomorphicForm.fundamentalCoweightDiag ϖ (k.1 + 1))) x₁
    simpa only [MulEquiv.apply_symm_apply, hΦ₁_sph] using h
  obtain ⟨hpoly₁, hmul₁⟩ := sphericalHeckeScalar_units_rigidity_of_coset_eq v hx_U hcoset₁
  have hinv₂_comp : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F n v,
      splitCompanionContRep J ρ₂ k x₂ = x₂ := fun k hk ↦
    hinv₂ _ ((splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hJ k).mpr hk)
  have hcoset₂_inv : ∀ k : Fin n,
      sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
          (fun j ↦ (((α₂ j)⁻¹ : ℂˣ) : ℂ)) • x_U =
        sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
          (fun j ↦ (α_U j : ℂ)) • x_U := by
    intro k
    obtain ⟨hfin₂, h₂⟩ :=
      splitCompanionContRep_sphericalCosetSum hn hJ ρ₂ hinv₂ heig₂ hinv₂_comp ϖ hϖ k
    obtain ⟨hfinU, hU⟩ := heig_U ϖ hϖ k
    have hf : @Fintype.ofFinite _ hfin₂ = @Fintype.ofFinite _ hfinU := Subsingleton.elim _ _
    have hmap := congrArg Φ₂ h₂
    rw [map_sum, ContinuousLinearMap.map_smul, hΦ₂_sph, hf] at hmap
    rw [← hmap, ← hU]
    refine Finset.sum_congr rfl fun q _ ↦ Quotient.inductionOn q fun u ↦ ?_
    rw [AutomorphicForm.sphericalCosetTerm_mk,
      AutomorphicForm.sphericalCosetTerm_mk π_U (splitUnitaryEquivGL J).symm.toMonoidHom
        x_U hinv_U ϖ (k.1 + 1) u]
    simp only [MonoidHom.id_apply, MulEquiv.coe_toMonoidHom, splitCompanionContRep_apply]
    have h := hΦ₂_inter ((splitUnitaryEquivGL J).symm
      (u.1 * AutomorphicForm.fundamentalCoweightDiag ϖ (k.1 + 1))) x₂
    rw [splitUnitarySndEquivGL_eq_companion_fst, MulEquiv.apply_symm_apply, hΦ₂_sph] at h
    exact h
  obtain ⟨hpoly₂_inv, hmul₂_inv⟩ :=
    sphericalHeckeScalar_units_rigidity_of_coset_eq v hx_U hcoset₂_inv
  have hpoly₂ : AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α_U j)⁻¹ : ℂˣ) : ℂ)) := by
    have h := (unramifiedSatakeInvPoly_inv_eq_of_eq
      (fun j ↦ (α₂ j)⁻¹.ne_zero) (fun j ↦ (α_U j).ne_zero) hpoly₂_inv).2
    have h1 : (fun j : Fin n ↦ ((((α₂ j)⁻¹ : ℂˣ) : ℂ))⁻¹) = fun j ↦ (α₂ j : ℂ) :=
      funext fun j ↦ by simp [Units.val_inv_eq_inv_val]
    have h2 : (fun j : Fin n ↦ (α_U j : ℂ)⁻¹) = fun j ↦ (((α_U j)⁻¹ : ℂˣ) : ℂ) :=
      funext fun j ↦ (Units.val_inv_eq_inv_val (α_U j)).symm
    rwa [h1, h2] at h
  have hmul₂ : splitSatakeMultiset α₂ = splitSatakeMultiset (fun j ↦ (α_U j)⁻¹) := by
    have hmap := congrArg (Multiset.map (Inv.inv : ℂˣ → ℂˣ)) hmul₂_inv
    rw [splitSatakeMultiset_eq_univ_val_map, splitSatakeMultiset_eq_univ_val_map]
    simpa only [splitSatakeMultiset_eq_univ_val_map, Multiset.map_map, Function.comp_def,
      inv_inv] using hmap
  have hprod : AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₁ j : ℂ)) *
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ ((splitSatakeBaseChange α_U).1 j : ℂ)) *
        AutomorphicForm.unramifiedSatakeInvPoly
          (fun j ↦ ((splitSatakeBaseChange α_U).2 j : ℂ)) := by
    rw [hpoly₁, hpoly₂, splitSatakeBaseChange_prod_invPoly,
      AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
      Finset.prod_mul_distrib]
  exact ⟨hpoly₁, hpoly₂, hprod, hmul₁, hmul₂⟩

private lemma cmSplitPlace_adelic_transport_dual_satake
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (hn : 1 ≤ n)
    {w : HeightOneSpectrum (𝓞 E)} (hsplit : conjPrime E w ≠ w)
    {J : GL (Fin n) (w.adicCompletion E)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup E n w)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H)
    {α_w : Fin n → ℂˣ}
    (hα_w : AutomorphicForm.HasUnramifiedSatakeParameter π w α_w)
    (hcsd : Nonempty (π.Equiv (cmConjContragredientContRep E π))) :
    HasSplitLocalSatakeParameter
        (splitCompanionContRep J (ContRepresentation.ofMonoidHom
          (π.toMonoidHom.comp (AutomorphicForm.glOfAdicCompletion E n w))))
        (fun j ↦ (α_w j)⁻¹) ∧
    (∀ (g₁ : GL (Fin n) (w.adicCompletion E))
        (g₂ : GL (Fin n) ((conjPrime E w).adicCompletion E)),
      π (AutomorphicForm.glOfAdicCompletion E n w g₁) *
          π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) g₂) =
        π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) g₂) *
          π (AutomorphicForm.glOfAdicCompletion E n w g₁)) ∧
    AutomorphicForm.HasUnramifiedSatakeParameter π (conjPrime E w) (fun j ↦ (α_w j)⁻¹) := by
  have hcomp_sat : HasSplitLocalSatakeParameter
      (splitCompanionContRep J (ContRepresentation.ofMonoidHom
        (π.toMonoidHom.comp (AutomorphicForm.glOfAdicCompletion E n w))))
      (fun j ↦ (α_w j)⁻¹) :=
    hasSplitLocalSatakeParameter_splitCompanionContRep hn hJ
      ((hasSplitLocalSatakeParameter_of_adelic_iff π α_w).mpr hα_w)
  have hcomm_loc : ∀ (g₁ : GL (Fin n) (w.adicCompletion E))
      (g₂ : GL (Fin n) ((conjPrime E w).adicCompletion E)),
      π (AutomorphicForm.glOfAdicCompletion E n w g₁) *
          π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) g₂) =
        π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) g₂) *
          π (AutomorphicForm.glOfAdicCompletion E n w g₁) := fun g₁ g₂ ↦ by
    rw [← map_mul, ← map_mul, glOfAdicCompletion_comm_of_ne hsplit.symm]
  obtain ⟨φ⟩ := hcsd
  have hdual_cw : AutomorphicForm.HasUnramifiedSatakeParameter
      (cmConjContragredientContRep E π) (conjPrime E w) (fun j ↦ (α_w j)⁻¹) :=
    hasUnramifiedSatakeParameter_cmConjContragredientContRep E hn hα_w
  obtain ⟨y₀, hinv_y, hy₀, heig_y⟩ :=
    (AutomorphicForm.hasUnramifiedSatakeParameter_iff _ _ _).mp hdual_cw
  let e : H ≃L[ℂ] H := φ.toContinuousLinearEquiv
  let x₀ : H := e.symm y₀
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ hy₀ (by
    have h := congrArg e h0
    simpa only [x₀, ContinuousLinearEquiv.apply_symm_apply, map_zero] using h)
  have hφ_symm_eq : ∀ (g : GL (Fin n) (AdeleRing (𝓞 E) E)) (y : H),
      π g (e.symm y) = e.symm (cmConjContragredientContRep E π g y) := fun g y ↦ by
    apply e.injective
    have h := congrArg (fun f : H →L[ℂ] H ↦ f (e.symm y)) (φ.isIntertwining g)
    simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using h
  have hinv_x : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup E n (conjPrime E w),
      π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) k) x₀ = x₀ := fun k hk ↦ by
    dsimp only [x₀]
    rw [hφ_symm_eq, hinv_y k hk]
  have hα_w_inv_cw : AutomorphicForm.HasUnramifiedSatakeParameter π (conjPrime E w)
      (fun j ↦ (α_w j)⁻¹) := by
    refine (AutomorphicForm.hasUnramifiedSatakeParameter_iff _ _ _).mpr ⟨x₀, hinv_x, hx₀, ?_⟩
    intro ϖ hϖ k
    obtain ⟨hfin, hsum⟩ := heig_y ϖ hϖ k
    refine ⟨hfin, ?_⟩
    have hterm : ∀ q,
        AutomorphicForm.sphericalCosetTerm π
            (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w)) x₀ hinv_x ϖ (k.1 + 1) q =
          e.symm (AutomorphicForm.sphericalCosetTerm (cmConjContragredientContRep E π)
            (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w)) y₀ hinv_y ϖ (k.1 + 1) q) :=
      fun q ↦ Quotient.inductionOn q fun u ↦ by
        rw [AutomorphicForm.sphericalCosetTerm_mk, AutomorphicForm.sphericalCosetTerm_mk]
        exact hφ_symm_eq _ y₀
    simp_rw [hterm]
    rw [← map_sum, hsum, map_smul]
  exact ⟨hcomp_sat, hcomm_loc, hα_w_inv_cw⟩

private lemma splitSatakeMultiset_units_eq_of_invPoly_eq {n : ℕ} {α β : Fin n → ℂˣ}
    (hpoly : AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (β j : ℂ))) :
    splitSatakeMultiset α = splitSatakeMultiset β := by
  have hmulC : splitSatakeMultiset (fun j ↦ (α j : ℂ)) =
      splitSatakeMultiset (fun j ↦ (β j : ℂ)) :=
    (splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hpoly
  have hmap : ∀ γ : Fin n → ℂˣ,
      (splitSatakeMultiset γ).map (Units.val : ℂˣ → ℂ) =
        splitSatakeMultiset (fun j ↦ (γ j : ℂ)) := fun γ ↦ by
    rw [splitSatakeMultiset_eq_univ_val_map, splitSatakeMultiset_eq_univ_val_map, Multiset.map_map]
    rfl
  rw [← hmap α, ← hmap β] at hmulC
  exact Multiset.map_injective Units.val_injective hmulC

/-- **CM Split-Place Adelic Conjugate-Contragredient Satake Transfer**: for a CM field $E$,
rank $n \ge 1$, split height-one prime `hsplit : conjPrime E w ≠ w`, unramified $J \in K_w$,
and an adelic representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_E)$ on an arbitrary (possibly
infinite-dimensional) complex inner-product space $H$ with unramified Satake parameter $\alpha_w$
at $w$ and universal spherical Hecke scalar action with parameter $\alpha_{\bar{w}}$ on the
(possibly infinite-dimensional) $K_{\bar{w}}$-fixed subspace $H^{K_{\bar{w}}}$ (matching the
spherical Hecke clause of `AutomorphicForm.IsUnitaryCuspidalAutomorphicRep` and holding for every
irreducible automorphic representation $\pi \simeq \bigotimes'_v \pi_v$ unramified at $\bar{w}$):
1. the local pullback of $\pi$ along `cmSplitPairAdelicHom E n w hsplit` commutes on the two split
   factors and its `splitUnitaryCompanion J`-companion at $w$ has unramified Satake parameter
   $\alpha_w^{-1}$;
2. whenever $\pi$ is continuously intertwined with `cmConjContragredientContRep E π`, the pair
   $(\alpha_w, \alpha_{\bar{w}})$ satisfies contragredient Satake duality:
   $P_{\alpha_{\bar{w}}}(X) = P_{\alpha_w^{-1}}(X)$ and
   $\{\!\{\alpha_{\bar{w}}\}\!\} = \{\!\{\alpha_w^{-1}\}\!\}$. -/
theorem cmSplitPlace_adelic_contragredientSatake_pairing
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (hn : 1 ≤ n)
    {w : HeightOneSpectrum (𝓞 E)} (hsplit : conjPrime E w ≠ w)
    {J : GL (Fin n) (w.adicCompletion E)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup E n w)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H)
    {α_w α_cw : Fin n → ℂˣ}
    (hα_w : AutomorphicForm.HasUnramifiedSatakeParameter π w α_w)
    (hscalar_cw : ∀ (x : H)
      (hinv : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup E n (conjPrime E w),
        π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) k) x = x)
      (ϖ : ((conjPrime E w).adicCompletion E)ˣ),
      TauCeti.IsUniformizer ((conjPrime E w).adicCompletion E) ϖ →
      ∀ k : Fin n,
        ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup E n (conjPrime E w) ⧸
            AutomorphicForm.sphericalDoubleCosetStab E n (conjPrime E w) ϖ (k.1 + 1)),
          (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
            (AutomorphicForm.sphericalCosetTerm π
              (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w)) x hinv ϖ (k.1 + 1)) =
            sphericalHeckeScalar (Ideal.absNorm (conjPrime E w).asIdeal) n (k.1 + 1)
              (fun j ↦ (α_cw j : ℂ)) • x)
    (hcsd : Nonempty (π.Equiv (cmConjContragredientContRep E π))) :
    HasSplitLocalSatakeParameter
        (splitCompanionContRep J (ContRepresentation.ofMonoidHom
          (π.toMonoidHom.comp (AutomorphicForm.glOfAdicCompletion E n w))))
        (fun j ↦ (α_w j)⁻¹) ∧
    (∀ (g₁ : GL (Fin n) (w.adicCompletion E))
        (g₂ : GL (Fin n) ((conjPrime E w).adicCompletion E)),
      π (AutomorphicForm.glOfAdicCompletion E n w g₁) *
          π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) g₂) =
        π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) g₂) *
          π (AutomorphicForm.glOfAdicCompletion E n w g₁)) ∧
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_cw j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α_w j)⁻¹ : ℂˣ) : ℂ)) ∧
    splitSatakeMultiset α_cw = splitSatakeMultiset (fun j ↦ (α_w j)⁻¹) := by
  obtain ⟨hcomp_sat, hcomm_loc, hα_w_inv_cw⟩ :=
    cmSplitPlace_adelic_transport_dual_satake hn hsplit hJ π hα_w hcsd
  have hpoly : AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_cw j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α_w j)⁻¹ : ℂˣ) : ℂ)) :=
    AutomorphicForm.unramifiedSatakeInvPoly_eq_of_forall_hasUnramifiedSatakeParameter π
      (conjPrime E w)
      (fun x hinv ϖ hϖ k ↦ by
        obtain ⟨hfin, hsum⟩ := hscalar_cw x hinv ϖ hϖ k
        refine ⟨hfin, ?_⟩
        rw [hsum, sphericalHeckeScalar_eq_esymm])
      hα_w_inv_cw
  exact ⟨hcomp_sat, hcomm_loc, hpoly, splitSatakeMultiset_units_eq_of_invPoly_eq hpoly⟩

/-- **Irreducible Unitary CM Split-Place Conjugate-Contragredient Satake Pairing**: for a CM
field $E$, rank $n \ge 1$, split height-one prime `hsplit : conjPrime E w ≠ w`, unramified
$J \in K_w$, and any unitary, strongly continuous, topologically irreducible Hilbert-space
representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_E)$ (including every infinite-dimensional
unitary cuspidal automorphic representation) that is continuously intertwined with
`cmConjContragredientContRep E π` and has unramified Satake parameters $\alpha_w$ at $w$ and
$\alpha_{\bar{w}}$ at $\bar{w}$, Gelfand's spherical commutativity trick directly forces
contragredient Satake duality $P_{\alpha_{\bar{w}}}(X) = P_{\alpha_w^{-1}}(X)$ and
$\{\!\{\alpha_{\bar{w}}\}\!\} = \{\!\{\alpha_w^{-1}\}\!\}$ with no finite-dimensionality or
$\dim H^{K_{\bar{w}}} \le 1$ hypothesis. -/
theorem cmSplitPlace_adelic_contragredientSatake_pairing_of_isTopologicallyIrreducible
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (hn : 1 ≤ n)
    {w : HeightOneSpectrum (𝓞 E)} (hsplit : conjPrime E w ≠ w)
    {J : GL (Fin n) (w.adicCompletion E)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup E n w)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hsc : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 E) E) ↦ π g x))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {α_w α_cw : Fin n → ℂˣ}
    (hα_w : AutomorphicForm.HasUnramifiedSatakeParameter π w α_w)
    (hα_cw : AutomorphicForm.HasUnramifiedSatakeParameter π (conjPrime E w) α_cw)
    (hcsd : Nonempty (π.Equiv (cmConjContragredientContRep E π))) :
    HasSplitLocalSatakeParameter
        (splitCompanionContRep J (ContRepresentation.ofMonoidHom
          (π.toMonoidHom.comp (AutomorphicForm.glOfAdicCompletion E n w))))
        (fun j ↦ (α_w j)⁻¹) ∧
    (∀ (g₁ : GL (Fin n) (w.adicCompletion E))
        (g₂ : GL (Fin n) ((conjPrime E w).adicCompletion E)),
      π (AutomorphicForm.glOfAdicCompletion E n w g₁) *
          π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) g₂) =
        π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) g₂) *
          π (AutomorphicForm.glOfAdicCompletion E n w g₁)) ∧
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_cw j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α_w j)⁻¹ : ℂˣ) : ℂ)) ∧
    splitSatakeMultiset α_cw = splitSatakeMultiset (fun j ↦ (α_w j)⁻¹) := by
  obtain ⟨hcomp_sat, hcomm_loc, hα_w_inv_cw⟩ :=
    cmSplitPlace_adelic_transport_dual_satake hn hsplit hJ π hα_w hcsd
  have hpoly : AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_cw j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α_w j)⁻¹ : ℂˣ) : ℂ)) :=
    unramifiedSatakeInvPoly_eq_of_isTopologicallyIrreducible hunit hsc hirr hα_cw hα_w_inv_cw
  exact ⟨hcomp_sat, hcomm_loc, hpoly, splitSatakeMultiset_units_eq_of_invPoly_eq hpoly⟩

end ProductPullbackAndContragredientPairing

/-! ### Section 3: Infinite-Dimensional Realization and Sharpness of Contragredient Pairing -/

section SplitSatakeSharpness

private def trivSatakeTuple {E : Type*} [Field E] [NumberField E] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 E)) : Fin n → ℂˣ := fun j ↦
  Units.mk0 ((((Ideal.absNorm v.asIdeal : ℝ) ^ (((n : ℝ) - 1 - 2 * (j.1 : ℝ)) / 2 : ℝ)) : ℝ) : ℂ)
    (by
      have h2 := two_le_absNorm_heightOneSpectrum v
      have hq : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq _).ne')

private lemma card_sphericalDoubleCoset_eq_sphericalHeckeScalar_triv
    {E : Type*} [Field E] [NumberField E] {n : ℕ} (v : HeightOneSpectrum (𝓞 E))
    {ϖ : (v.adicCompletion E)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion E) ϖ)
    (k : Fin n) (hfin : Finite (AutomorphicForm.localHyperspecialSubgroup E n v ⧸
        AutomorphicForm.sphericalDoubleCosetStab E n v ϖ (k.1 + 1))) :
    (((@Finset.univ (AutomorphicForm.localHyperspecialSubgroup E n v ⧸
          AutomorphicForm.sphericalDoubleCosetStab E n v ϖ (k.1 + 1))
        (@Fintype.ofFinite _ hfin)).card : ℕ) : ℂ) =
      sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
        (fun j ↦ (trivSatakeTuple n v j : ℂ)) := by
  let r := k.1 + 1
  have hr : r ≤ n := Nat.succ_le_of_lt k.2
  have h2 := two_le_absNorm_heightOneSpectrum v
  have hq_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)
  let _ : Finite (𝓞 E ⧸ v.asIdeal) := finite_quotient_asIdeal v
  let _ : Fintype (𝓞 E ⧸ v.asIdeal) := Fintype.ofFinite _
  let _ : Fintype (AutomorphicForm.localHyperspecialSubgroup E n v ⧸
      AutomorphicForm.sphericalDoubleCosetStab E n v ϖ r) := @Fintype.ofFinite _ hfin
  have hres_card : Fintype.card (𝓞 E ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [← Nat.card_eq_fintype_card, natCard_quotient_asIdeal]
  have hcard : Fintype.card (AutomorphicForm.localHyperspecialSubgroup E n v ⧸
        AutomorphicForm.sphericalDoubleCosetStab E n v ϖ r) =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (Ideal.absNorm v.asIdeal) ^ (schubertRootPairs I).card := by
    rw [Fintype.card_congr (schubertCosetEquiv v hϖ hr).symm, Fintype.card_sigma]
    simp_rw [Fintype.card_fun, hres_card, Fintype.card_coe]
    let eSub : {I : Finset (Fin n) // I.card = r} ≃
        {I : Finset (Fin n) // I ∈ (Finset.univ : Finset (Fin n)).powersetCard r} :=
      Equiv.subtypeEquivRight fun I ↦ by simp [Finset.mem_powersetCard]
    exact (Equiv.sum_comp eSub
      (fun I ↦ (Ideal.absNorm v.asIdeal) ^ (schubertRootPairs I.1).card)).trans
      (Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard r)
        (fun I ↦ (Ideal.absNorm v.asIdeal) ^ (schubertRootPairs I).card))
  change ((Fintype.card (AutomorphicForm.localHyperspecialSubgroup E n v ⧸
      AutomorphicForm.sphericalDoubleCosetStab E n v ϖ r) : ℕ) : ℂ) = _
  rw [hcard, Nat.cast_sum, sphericalHeckeScalar_eq_esymm, MvPolynomial.esymm, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI_mem ↦ ?_
  have hI : I.card = r := (Finset.mem_powersetCard.mp hI_mem).2
  have hrho : weylTwoRhoExponent
      (indicatorCoweight I) =
      ∑ j ∈ I, ((n : ℤ) - 1 - 2 * (j.1 : ℤ)) := by
    let ind := indicatorCoweight I
    rw [weylTwoRhoExponent_eq_sum_lt,
      Finset.sum_sub_distrib]
    have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ind p.1) =
        ∑ i : Fin n, (((Finset.Ioi i).card : ℕ) : ℤ) * ind i := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hIoi : Finset.univ.filter (fun j : Fin n ↦ i < j) = Finset.Ioi i :=
        Finset.ext fun _ ↦ by simp
      simp [Finset.sum_ite, hIoi]
    have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ind p.2) =
        ∑ i : Fin n, (((Finset.Iio i).card : ℕ) : ℤ) * ind i := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hIio : Finset.univ.filter (fun k : Fin n ↦ k < i) = Finset.Iio i :=
        Finset.ext fun _ ↦ by simp
      simp [Finset.sum_ite, hIio]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    have hite : ∀ i : Fin n, (((Finset.Ioi i).card : ℕ) : ℤ) * ind i -
          (((Finset.Iio i).card : ℕ) : ℤ) * ind i =
          if i ∈ I then ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) else 0 := fun i ↦ by
      dsimp only [ind]
      rw [indicatorCoweight_apply,
        Fin.card_Ioi, Fin.card_Iio,
        show ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - (i.1 : ℤ) from by
          have := i.isLt; omega]
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  have htwo := two_mul_card_schubertRootPairs hI
  rw [hrho] at htwo
  have htwoR : (2 : ℝ) * ((schubertRootPairs I).card : ℝ) =
      (r : ℝ) * ((n - r : ℕ) : ℝ) + ∑ j ∈ I, ((n : ℝ) - 1 - 2 * (j.1 : ℝ)) := by
    have hcast := congrArg (Int.cast (R := ℝ)) htwo; push_cast at hcast; exact hcast
  have hexp : (((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2) +
      ∑ j ∈ I, (((n : ℝ) - 1 - 2 * (j.1 : ℝ)) / 2) = ((schubertRootPairs I).card : ℝ) := by
    rw [← Finset.sum_div]; linarith
  have h1 : ((Ideal.absNorm v.asIdeal : ℂ) ^
        ((((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2 : ℝ) : ℂ)) =
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hq_pos.le]
  have hprod : MvPolynomial.aeval (fun j ↦ (trivSatakeTuple n v j : ℂ))
      (∏ j ∈ I, (MvPolynomial.X j : MvPolynomial (Fin n) ℂ)) =
      (((Ideal.absNorm v.asIdeal : ℝ) ^
          (∑ j ∈ I, (((n : ℝ) - 1 - 2 * (j.1 : ℝ)) / 2)) : ℝ) : ℂ) := by
    rw [map_prod]
    simp only [MvPolynomial.aeval_X, trivSatakeTuple, Units.val_mk0]
    rw [← Complex.ofReal_prod, ← Real.rpow_sum_of_pos hq_pos]
  rw [hprod]
  change ((Ideal.absNorm v.asIdeal ^ (schubertRootPairs I).card : ℕ) : ℂ) =
    ((Ideal.absNorm v.asIdeal : ℂ) ^ ((((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2 : ℝ) : ℂ)) * _
  rw [h1, ← Complex.ofReal_mul, ← Real.rpow_add hq_pos, hexp, Real.rpow_natCast, Nat.cast_pow,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- **All-Rank Infinite-Dimensional Non-Vacuity Realization**: for every CM number field $E$,
every rank $n \ge 1$, every split height-one prime `hsplit : conjPrime E w ≠ w`, and every
unramified $J \in K_w$, there exists a complete infinite-dimensional complex Hilbert space
$H \simeq \ell^2(\mathbb{N})$ (`¬ FiniteDimensional ℂ H`) carrying a conjugate-self-dual
continuous representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_E)$ whose $K_{\bar{w}}$-fixed
subspace $H^{K_{\bar{w}}}$ contains an infinite orthonormal sequence (in particular strictly
violating $\dim H^{K_{\bar{w}}} \le 1$) and satisfies every hypothesis and conclusion of
`cmSplitPlace_adelic_contragredientSatake_pairing` with explicit Weyl-balanced Satake parameters
$\alpha_w(j) = \alpha_{\bar{w}}(j) = N(w)^{(n - 1 - 2 j)/2}$. -/
theorem exists_infiniteDim_cmSplitPlace_contragredientSatake_realization
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (hn : 1 ≤ n)
    {w : HeightOneSpectrum (𝓞 E)} (hsplit : conjPrime E w ≠ w)
    {J : GL (Fin n) (w.adicCompletion E)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup E n w) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H)
      (α_w α_cw : Fin n → ℂˣ),
      ¬ FiniteDimensional ℂ H ∧
      (∃ e : ℕ → H,
        (∀ m : ℕ, ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup E n (conjPrime E w),
          π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) k) (e m) = e m) ∧
        (∀ i j : ℕ, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0)) ∧
      AutomorphicForm.HasUnramifiedSatakeParameter π w α_w ∧
      AutomorphicForm.HasUnramifiedSatakeParameter π (conjPrime E w) α_cw ∧
      (∀ (x : H)
        (hinv : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup E n (conjPrime E w),
          π (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) k) x = x)
        (ϖ : ((conjPrime E w).adicCompletion E)ˣ),
        TauCeti.IsUniformizer ((conjPrime E w).adicCompletion E) ϖ →
        ∀ k : Fin n,
          ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup E n (conjPrime E w) ⧸
              AutomorphicForm.sphericalDoubleCosetStab E n (conjPrime E w) ϖ (k.1 + 1)),
            (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
              (AutomorphicForm.sphericalCosetTerm π
                (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w)) x hinv ϖ (k.1 + 1)) =
              sphericalHeckeScalar (Ideal.absNorm (conjPrime E w).asIdeal) n (k.1 + 1)
                (fun j ↦ (α_cw j : ℂ)) • x) ∧
      Nonempty (π.Equiv (cmConjContragredientContRep E π)) ∧
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_cw j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α_w j)⁻¹ : ℂˣ) : ℂ)) ∧
      splitSatakeMultiset α_cw = splitSatakeMultiset (fun j ↦ (α_w j)⁻¹) := by
  let H : Type := lp (fun _ : ℕ ↦ ℂ) 2
  let π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H :=
    ContRepresentation.ofMonoidHom (1 : GL (Fin n) (AdeleRing (𝓞 E) E) →* (H →L[ℂ] H))
  let α_w : Fin n → ℂˣ := trivSatakeTuple n w
  let α_cw : Fin n → ℂˣ := trivSatakeTuple n (conjPrime E w)
  let e : ℕ → H := fun m ↦ lp.single 2 m (1 : ℂ)
  have horth : ∀ i j : ℕ, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [e]; rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp [lp.single_apply]
    · simp [lp.single_apply, hij]
  have hinf : ¬ FiniteDimensional ℂ H := by
    intro hfin
    let N := Module.finrank ℂ H + 1
    have hli : LinearIndependent ℂ (fun i : Fin N ↦ e i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum i
      have happ := congrArg (fun f : H ↦ ⟪e i.1, f⟫_ℂ) hsum
      rw [inner_zero_right, inner_sum] at happ
      simp_rw [inner_smul_right, horth] at happ
      have hite : ∀ j : Fin N,
          c j * (if i.1 = j.1 then (1 : ℂ) else 0) = if j = i then c j else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, show i.1 ≠ j.1 from fun hv ↦ hji (Fin.ext hv.symm)]
      simpa [hite] using happ
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle; omega
  have he0_ne : e 0 ≠ 0 := fun h0 ↦ by
    have h := horth 0 0; rw [h0, inner_zero_left] at h; norm_num at h
  have hscalar : ∀ (v : HeightOneSpectrum (𝓞 E)) (x : H)
      (hinv : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup E n v,
        π (AutomorphicForm.glOfAdicCompletion E n v k) x = x)
      (ϖ : (v.adicCompletion E)ˣ), TauCeti.IsUniformizer (v.adicCompletion E) ϖ →
      ∀ k : Fin n,
        ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup E n v ⧸
            AutomorphicForm.sphericalDoubleCosetStab E n v ϖ (k.1 + 1)),
          (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
            (AutomorphicForm.sphericalCosetTerm π (AutomorphicForm.glOfAdicCompletion E n v)
              x hinv ϖ (k.1 + 1)) =
            sphericalHeckeScalar (Ideal.absNorm v.asIdeal) n (k.1 + 1)
              (fun j ↦ (trivSatakeTuple n v j : ℂ)) • x := by
    intro v x hinv ϖ hϖ k
    have hfin := finite_quotient_sphericalDoubleCosetStab (n := n) hϖ (k.1 + 1)
    refine ⟨hfin, ?_⟩
    have hterm : ∀ q, AutomorphicForm.sphericalCosetTerm π
        (AutomorphicForm.glOfAdicCompletion E n v) x hinv ϖ (k.1 + 1) q = x := fun q ↦
      Quotient.inductionOn q fun u ↦ by rw [AutomorphicForm.sphericalCosetTerm_mk]; rfl
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      card_sphericalDoubleCoset_eq_sphericalHeckeScalar_triv v hϖ k hfin]
  have hα_of : ∀ v : HeightOneSpectrum (𝓞 E),
      AutomorphicForm.HasUnramifiedSatakeParameter π v (trivSatakeTuple n v) := fun v ↦
    (AutomorphicForm.hasUnramifiedSatakeParameter_iff π v (trivSatakeTuple n v)).mpr
      ⟨e 0, fun _ _ ↦ rfl, he0_ne, fun ϖ hϖ k ↦ by
        obtain ⟨hfin, hsum⟩ := hscalar v (e 0) (fun _ _ ↦ rfl) ϖ hϖ k
        exact ⟨hfin, by rw [hsum, sphericalHeckeScalar_eq_esymm]⟩⟩
  have hcsd : Nonempty (π.Equiv (cmConjContragredientContRep E π)) :=
    ⟨ContRepresentation.Equiv.mk (ContinuousLinearEquiv.refl ℂ H) fun _ ↦ rfl⟩
  have hpair := cmSplitPlace_adelic_contragredientSatake_pairing hn hsplit hJ π
    (hα_of w) (hscalar (conjPrime E w)) hcsd
  exact ⟨H, inferInstance, inferInstance, inferInstance, π, α_w, α_cw, hinf,
    ⟨e, fun _ _ _ ↦ rfl, horth⟩, hα_of w, hα_of (conjPrime E w), hscalar (conjPrime E w),
    hcsd, hpair.2.2.1, hpair.2.2.2⟩

/-- **Sharpness of $\theta_J$-Intertwining for Contragredient Satake Pairing**: the untwisted
diagonal rank-$2$ Satake pair $((2, 3), (2, 3)) \in ((\mathbb{C}^\times)^2)^2$ fails both
`IsSplitSatakeSelfDualPair` and inverse Satake polynomial duality, demonstrating that
contragredient Satake pairing $(\alpha, \alpha^{-1})$ does not hold without $\theta_J$-intertwining
or dual-factor matching. -/
theorem exists_nonSelfDual_splitSatakePair_rankTwo :
    ∃ α₁ α₂ : Fin 2 → ℂˣ,
      α₁ = α₂ ∧ ¬ IsSplitSatakeSelfDualPair (α₁, α₂) ∧
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) ≠
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α₁ j)⁻¹ : ℂˣ) : ℂ)) := by
  let u2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  let u3 : ℂˣ := Units.mk0 (3 : ℂ) (by norm_num)
  let α : Fin 2 → ℂˣ := ![u2, u3]
  refine ⟨α, α, rfl, ?_, ?_⟩
  · intro hself
    obtain ⟨β, hβ₁, hβ₂⟩ := (exists_splitSatakeBaseChange_invPoly_eq_iff (α, α)).mpr hself
    have hprod :
        (∏ j : Fin 2,
            ((1 - C (β j : ℂ) * X) * (1 - C (((β j)⁻¹ : ℂˣ) : ℂ) * X))) =
          AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) *
            AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) := by
      rw [← splitSatakeBaseChange_prod_invPoly β, hβ₁, hβ₂]
    have hc4 := congrArg (fun p : ℂ[X] ↦ p.coeff 4) hprod
    rw [Fin.prod_univ_two, AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_two] at hc4
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val] at hc4
    have hL : ((1 - C (β 0 : ℂ) * X) * (1 - C ((β 0 : ℂ)⁻¹) * X)) *
        ((1 - C (β 1 : ℂ) * X) * (1 - C ((β 1 : ℂ)⁻¹) * X)) =
        1 - C ((β 0 : ℂ) + (β 0 : ℂ)⁻¹ + (β 1 : ℂ) + (β 1 : ℂ)⁻¹) * X +
        C (((β 0 : ℂ) + (β 0 : ℂ)⁻¹) * ((β 1 : ℂ) + (β 1 : ℂ)⁻¹) + 2) * X ^ 2 -
        C ((β 0 : ℂ) + (β 0 : ℂ)⁻¹ + (β 1 : ℂ) + (β 1 : ℂ)⁻¹) * X ^ 3 + X ^ 4 := by
      have hf : ∀ z : ℂˣ, (1 - C (z : ℂ) * X) * (1 - C ((z : ℂ)⁻¹) * X) =
          1 - C ((z : ℂ) + (z : ℂ)⁻¹) * X + X ^ 2 := fun z ↦ by
        have hm : C (z : ℂ) * C ((z : ℂ)⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ z.ne_zero, map_one]
        calc (1 - C (z : ℂ) * X) * (1 - C ((z : ℂ)⁻¹) * X)
            = 1 - (C (z : ℂ) + C ((z : ℂ)⁻¹)) * X + (C (z : ℂ) * C ((z : ℂ)⁻¹)) * X ^ 2 := by ring
          _ = 1 - C ((z : ℂ) + (z : ℂ)⁻¹) * X + X ^ 2 := by rw [← map_add, hm, one_mul]
      rw [hf (β 0), hf (β 1)]; simp only [map_add, map_mul, map_ofNat]; ring
    have hR : ((1 - C (u2 : ℂ) * X) * (1 - C (u3 : ℂ) * X)) *
        ((1 - C (u2 : ℂ) * X) * (1 - C (u3 : ℂ) * X)) =
        1 - C (10 : ℂ) * X + C (37 : ℂ) * X ^ 2 - C (60 : ℂ) * X ^ 3 + C (36 : ℂ) * X ^ 4 := by
      change ((1 - C (2 : ℂ) * X) * (1 - C (3 : ℂ) * X)) *
          ((1 - C (2 : ℂ) * X) * (1 - C (3 : ℂ) * X)) = _
      simp only [map_ofNat]; ring
    rw [hL, hR] at hc4
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc4
    norm_num at hc4
  · intro hpoly
    have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly
    rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
      Fin.prod_univ_two, Fin.prod_univ_two] at hc1
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val] at hc1
    have hquad : ∀ a b : ℂ, (1 - C a * X) * (1 - C b * X) =
        1 - C (a + b) * X + C (a * b) * X ^ 2 := fun a b ↦ by simp only [map_add, map_mul]; ring
    rw [hquad, hquad] at hc1
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc1
    norm_num [u2, u3] at hc1

end SplitSatakeSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

end
