/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup
public import PaperLib.NumberTheory.GaloisDeformation.ThorneAdequacy
public import PaperLib.NumberTheory.GaloisDeformation.TaylorWilesPrime
public import PaperLib.NumberTheory.GaloisDeformation.UltralimitPatching
public import PaperLib.NumberTheory.GaloisDeformation.CrystallineDeformation
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polarized Adequacy, Kisin Variable Balance, and the Taylor–Wiles–Kisin $R = \mathbb{T}$ Synthesis

Under standard Lean axioms, this capstone module unites the five sub-pillars of the
Taylor–Wiles–Clozel–Harris–Taylor–Kisin–Thorne patching method—`CHTGroup`, Thorne adequacy
`IsAdequateRep` / `AdequateSubgroup`, Taylor–Wiles Selmer-killing sets `IsTaylorWilesKillSet`,
Bloch–Kato crystalline complexes `CrystallineTangentComplex`, and non-principal ultrafilter Diamond
patching `PatchedArtinianTower` / `DiamondPatchingModule`—into minimal and non-minimal
$R = \mathbb{T}$ synthesis theorems:

1. **Polarized adequacy and Selmer-killing (`PolarizedAdequateRep`)**: proves scalar even
   commutant, `(H_4)`, `PolarizedCentralizerTrivial`, split-semisimple eigenprojection separation,
   and Chebotarev–Thorne Taylor–Wiles Selmer annihilation.
2. **Polarized archimedean invariants and Kisin variable balance (`polarizedOddFixedSubmodule`,
   `KisinFramedPatchingBalance`)**: proves `polarizedOddFixedSubmodule k n` is complementary to
   `lowerTriangularMatrixSubmodule k n` of dimension $n(n-1)/2$ and equates $D_{\mathrm{loc}} +
   g_{\mathrm{glob}}$ with $g_\infty = q + |S| \cdot n^2 - 1$.
3. **Minimal and non-minimal Kisin $R = \mathbb{T}$ synthesis (`TaylorWilesKisinModule`)**: proves
   minimal $R_0 \simeq_{\mathcal{O}} \mathbb{T}_0$, $\mathcal{O}$-freeness, Selmer vanishing, and
   non-minimal $R_0 / \sqrt{0}_{R_0} \simeq_{\mathcal{O}} \mathbb{T}_0$ and
   $R_0[1/\varpi] \simeq_{\mathcal{O}} \mathbb{T}_0[1/\varpi]$.
4. **Concrete $0$-axiom synthesis modules and sharpness counterexamples**: $D_8 \times
   (\mathbb{Z}/2\mathbb{Z}) \to \mathcal{G}_2(\mathbb{F}_5)$ minimal/higher-rank modules, dual
   numbers $\mathbb{Z}[\varepsilon]$, $2$-torsion $\mathbb{Z} \ltimes (\mathbb{Z}/2\mathbb{Z})$,
   and sharpness of nilradical quotienting, $\varpi$-inversion, and odd parity.

## Main declarations
* `GaloisDeformation.PolarizedAdequateRep`, `GaloisDeformation.polarizedOddFixedSubmodule`,
  `GaloisDeformation.KisinFramedPatchingBalance`, `GaloisDeformation.TaylorWilesKisinModule`.
* `GaloisDeformation.PolarizedAdequateRep.polarizedCentralizerTrivial`,
  `GaloisDeformation.PolarizedAdequateRep.exists_taylorWilesKillSet_of_chebotarevTrace`,
  `GaloisDeformation.KisinFramedPatchingBalance.patchedRelDim_eq_diamondVars`.
* `GaloisDeformation.TaylorWilesKisinModule.minimalBaseAlgEquiv`,
  `GaloisDeformation.TaylorWilesKisinModule.minimalModuleFree`,
  `GaloisDeformation.TaylorWilesKisinModule.nonMinimalReducedAlgEquiv`,
  `GaloisDeformation.TaylorWilesKisinModule.awayPatchingAlgEquiv`,
  `GaloisDeformation.TaylorWilesKisinModule.awayPatchingAlgEquivOfPowTorsionNilradical`.
* `GaloisDeformation.minimalDihedralModFiveTWKModule`,
  `GaloisDeformation.higherRankDihedralModFiveTWKModule`,
  `GaloisDeformation.nonMinimalDualNumberTWKModule`,
  `GaloisDeformation.not_injective_φ₀_nonMinimalDualNumberTWKModule`,
  `GaloisDeformation.not_injective_fstHom_and_away_iso_twoTorsion`,
  `GaloisDeformation.adequate_evenRep_and_not_polarizedCentralizerTrivial_evenOnly`.

## References

* M. Kisin, *Moduli of finite flat group schemes, and modularity*, Ann. of Math. (2) **170**
  (2009), no. 3, 1085–1180, §2.4 and §3.4.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic mod
  $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181, §2.
* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855–920, §2 and §6.
-/

public section

open TauCeti.Deformation GaloisDeformation Matrix
open scoped TensorProduct Pointwise

namespace PaperLib.GaloisDeformation

/-! ### 1. Polarized Thorne Adequacy, Centralizer Rigidity, and Taylor–Wiles Selmer Killing -/

section PolarizedAdequacy

/-- **Polarized Taylor–Wiles adequacy context** (`\label{def:twp_polarized_context}`): packages a
residual polarized representation `r₀ : Γ →* CHTGroup n k` over `k` with `(2 : k) ≠ 0`,
`Nonempty n`, an `AdequateSubgroup (evenRep r₀)`, and an odd element `oddElem : Γ`. -/
structure PolarizedAdequateRep (Γ n k : Type*) [Group Γ] [DecidableEq n] [Fintype n] [Field k] where
  /-- Residual polarized representation into $\mathcal{G}_n(k)$. -/
  r₀ : Γ →* CHTGroup n k
  /-- Nonemptiness of the rank index type `n`. -/
  nonempty_dim : Nonempty n
  /-- Odd residue characteristic `(2 : k) ≠ 0`. -/
  two_ne_zero : (2 : k) ≠ 0
  /-- Thorne-adequate subgroup of $\Gamma^+ = \ker(\pi_{\mathrm{par}} \circ r_0)$. -/
  adequateEven : AdequateSubgroup (evenRep r₀)
  /-- Complex conjugation / odd element $\gamma_0 \in \Gamma$. -/
  oddElem : Γ
  /-- Odd parity `(r₀ oddElem).parity = true`. -/
  oddElem_parity : (r₀ oddElem).parity = true

namespace PolarizedAdequateRep

variable {Γ n k : Type*} [Group Γ] [DecidableEq n] [Fintype n] [Field k]

/-- Polarized Thorne adequacy forces `evenRep C.r₀` to have scalar centralizer in $M_n(k)$. -/
theorem hasScalarCentralizer_evenRep (C : PolarizedAdequateRep Γ n k) :
    HasScalarCentralizer (evenRep C.r₀) :=
  C.adequateEven.hasScalarCentralizer
/-- Polarized Thorne adequacy implies Schlessinger's `(H_4)` on
`deformationFunctor (evenRep C.r₀)`. -/
theorem satisfiesH4_evenDeformationFunctor {Λ : Type*} [CommRing Λ] [Algebra Λ k]
    (C : PolarizedAdequateRep Γ n k) :
    SatisfiesH4 (deformationFunctor (Λ := Λ) (evenRep C.r₀)) :=
  satisfiesH4_deformationFunctor_of_hasScalarCentralizer C.hasScalarCentralizer_evenRep
/-- **Automatic polarized centralizer rigidity**
(`\label{thm:twp_polarized_rigidity_and_selmer}`). -/
theorem polarizedCentralizerTrivial (C : PolarizedAdequateRep Γ n k) :
    PolarizedCentralizerTrivial C.r₀ := by
  have _ : Nonempty n := C.nonempty_dim
  exact polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep C.two_ne_zero
    C.hasScalarCentralizer_evenRep ⟨C.oddElem, C.oddElem_parity⟩
/-- Submodule formulation $\mathrm{ad}(r_0)^\Gamma = \bot$ of `polarizedCentralizerTrivial`. -/
theorem fixedPoints_polarizedAdjoint_eq_bot (C : PolarizedAdequateRep Γ n k) :
    NumberTheory.fixedPointsSubmodule k Γ (PolarizedAdjointModule C.r₀) = ⊥ :=
  (polarizedCentralizerTrivial_iff_fixedPointsSubmodule_eq_bot C.r₀).mp
    C.polarizedCentralizerTrivial
/-- Any $g \in \mathrm{GL}_n(k)$ centralizing `C.r₀` via `CHTGroup.ofGL` equals $1$ or $-1$. -/
theorem mem_pm_one_of_ofGL_conj (C : PolarizedAdequateRep Γ n k) {g : GeneralLinearGroup n k}
    (hg : ∀ γ : Γ, CHTGroup.ofGL g * C.r₀ γ * (CHTGroup.ofGL g)⁻¹ = C.r₀ γ) :
    g = 1 ∨ g = -1 := by
  have _ : Nonempty n := C.nonempty_dim
  exact mem_pm_one_of_ofGL_conj_eq_self C.hasScalarCentralizer_evenRep
    ⟨C.oddElem, C.oddElem_parity⟩ hg
/-- **Polarized Thorne eigenprojection separation**
(`\label{thm:twp_polarized_rigidity_and_selmer}`): any nonzero $\Psi \in M_n(k)$ is separated by
`basisIdempotent P i` of an even element of `Γ`. -/
theorem exists_even_semisimple_eigenproj_trace_ne_zero (C : PolarizedAdequateRep Γ n k)
    {Ψ : Matrix n n k} (hΨ : Ψ ≠ 0) :
    ∃ (γ : Γ) (P : GeneralLinearGroup n k) (d : n → k) (i : n),
      (C.r₀ γ).parity = false ∧
      IsSplitSemisimpleMatrix (C.r₀ γ).mat.val ∧
      ((C.r₀ γ).mat.val * Ψ).trace ≠ 0 ∧
      (C.r₀ γ).mat.val = P⁻¹.val * Matrix.diagonal d * P.val ∧
      basisIdempotent P i ^ 2 = basisIdempotent P i ∧
      (C.r₀ γ).mat.val * basisIdempotent P i = d i • basisIdempotent P i ∧
      (basisIdempotent P i * Ψ).trace ≠ 0 := by
  obtain ⟨h, P, d, i, hss, htr, hdiag, hsq, _, heig, hproj⟩ :=
    exists_semisimple_trace_ne_zero_of_isAdequateRep C.adequateEven.isAdequate hΨ
  exact ⟨h.1.1, P, d, i, mem_evenSubgroup_iff.mp h.1.2, hss, htr, hdiag, hsq, heig, hproj⟩
/-- **Chebotarev–Thorne Taylor–Wiles Selmer-killing set existence**
(`\label{thm:twp_polarized_rigidity_and_selmer}`). -/
theorem exists_taylorWilesKillSet_of_chebotarevTrace (C : PolarizedAdequateRep Γ n k)
    {V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
    [AddCommGroup D] [Module k D] [AddCommGroup Hglob] [Module k Hglob]
    [AddCommGroup HglobDual] [Module k HglobDual]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] D)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure k Hloc)
    [Module.Finite k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))]
    (hrec : NumberTheory.SatisfiesGlobalReciprocity B loc locDual)
    (hsep : ∀ v : V, (B v).SeparatingRight)
    (hcardV : ∃ U : Finset V, Module.finrank k
        (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) ≤ U.card)
    (Φ : HglobDual → Matrix n n k)
    (hΦ_ne : ∀ ψ ∈ NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F),
      ψ ≠ 0 → Φ ψ ≠ 0)
    (hCheb : ∀ ψ ∈ NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F),
      ∀ (γ : Γ) (P : GeneralLinearGroup n k) (d : n → k) (i : n),
        (C.r₀ γ).parity = false →
        (C.r₀ γ).mat.val = P⁻¹.val * Matrix.diagonal d * P.val →
        (basisIdempotent P i * Φ ψ).trace ≠ 0 →
        ∃ v : V, locDual v ψ ≠ 0) :
    ∃ Q : Finset V,
      Q.card = Module.finrank k
          (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) ∧
        IsTaylorWilesKillSet B loc locDual F Q ∧
        NumberTheory.selmerModule locDual
          (NumberTheory.dualSelmerStructure B (F.relax (Q : Set V))) = ⊥ := by
  refine exists_finset_card_eq_taylorWiles_kill_dual_selmer B loc locDual F hrec hsep ?_ hcardV
  intro ψ hψ hne
  obtain ⟨γ, P, d, i, hpar, _, _, hdiag, _, _, htr⟩ :=
    C.exists_even_semisimple_eigenproj_trace_ne_zero (hΦ_ne ψ hψ hne)
  exact hCheb ψ hψ γ P d i hpar hdiag htr
/-- Balanced Greenberg–Wiles tangent rank specialization on a `IsTaylorWilesKillSet`. -/
theorem balanced_tangent_finrank_of_killSet (_C : PolarizedAdequateRep Γ n k)
    {V Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
    [AddCommGroup Hglob] [Module k Hglob] [AddCommGroup HglobDual] [Module k HglobDual]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
    {B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k}
    {loc : ∀ v : V, Hglob →ₗ[k] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v}
    {F : NumberTheory.LinearSelmerStructure k Hloc} {Q : Finset V}
    [Module.Finite k (NumberTheory.selmerModule loc F)]
    [Module.Finite k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))]
    [∀ v : Q, Module.Finite k (Hloc v.1 ⧸ F.localCond v.1)]
    (hTW : IsTaylorWilesKillSet B loc locDual F Q)
    (hexact : Function.Exact (NumberTheory.relaxObstructionMap loc F (Q : Set V))
      (NumberTheory.poitouTatePairing B locDual F Q))
    (hbal : Module.finrank k (NumberTheory.selmerModule loc F) =
      Module.finrank k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))) :
    Module.finrank k (NumberTheory.selmerModule loc (F.relax (Q : Set V))) =
      ∑ v ∈ Q.attach, Module.finrank k (Hloc v.1 ⧸ F.localCond v.1) :=
  finrank_selmerModule_relax_of_balanced_isTaylorWilesKillSet hTW hexact hbal

end PolarizedAdequateRep
end PolarizedAdequacy

/-! ### 2. Polarized Complex Conjugation Invariants and Framed Kisin Variable Balance -/

section KisinVariableBalance

/-- Skew-symmetric $\mathfrak{j}$-fixed submodule of `Matrix (Fin n) (Fin n) k`
(`\label{lem:twp_polarized_odd_fixed}`). -/
@[expose] def polarizedOddFixedSubmodule (k : Type*) [CommRing k] (n : ℕ) :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {X : Matrix (Fin n) (Fin n) k |
    chtAdjointAction (CHTGroup.jElem (Fin n) k) X = X}
  zero_mem' := smul_zero (CHTGroup.jElem (Fin n) k)
  add_mem' {X Y} hX hY := by
    have hX' : (CHTGroup.jElem (Fin n) k) • X = X := hX
    have hY' : (CHTGroup.jElem (Fin n) k) • Y = Y := hY
    change (CHTGroup.jElem (Fin n) k) • (X + Y) = X + Y
    rw [smul_add, hX', hY']
  smul_mem' c {X} hX := by
    have hX' : (CHTGroup.jElem (Fin n) k) • X = X := hX
    change (CHTGroup.jElem (Fin n) k) • (c • X) = c • X
    rw [smul_comm, hX']
/-- Membership in `polarizedOddFixedSubmodule k n` is equivalent to `-Xᵀ = X`. -/
@[simp] theorem mem_polarizedOddFixedSubmodule_iff {k : Type*} [CommRing k] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) k} :
    X ∈ polarizedOddFixedSubmodule k n ↔ -Xᵀ = X := by
  change chtAdjointAction (CHTGroup.jElem (Fin n) k) X = X ↔ -Xᵀ = X
  rw [chtAdjointAction_of_parity_true CHTGroup.jElem_parity, CHTGroup.jElem_mat, inv_one,
    GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one]
/-- When `(2 : k) ≠ 0`, `polarizedOddFixedSubmodule k n` and `lowerTriangularMatrixSubmodule k n`
are complementary $k$-submodules (`\label{lem:twp_polarized_odd_fixed}`). -/
theorem isCompl_polarizedOddFixed_lowerTriangular {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (n : ℕ) :
    IsCompl (polarizedOddFixedSubmodule k n) (lowerTriangularMatrixSubmodule k n) where
  disjoint := by
    rw [Submodule.disjoint_def]
    intro X hodd hlow
    rw [mem_polarizedOddFixedSubmodule_iff] at hodd
    rw [mem_lowerTriangularMatrixSubmodule_iff] at hlow
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlow i j hij
    · have hii := congrFun (congrFun hodd i) i
      simp only [Matrix.neg_apply, Matrix.transpose_apply] at hii
      have h2x : (2 : k) * X i i = 0 := by linear_combination -hii
      simpa using (mul_eq_zero.mp h2x).resolve_left h2
    · have hji0 : X j i = 0 := hlow j i hji
      have hij_neg := congrFun (congrFun hodd i) j
      simp only [Matrix.neg_apply, Matrix.transpose_apply] at hij_neg
      rw [← hij_neg, hji0, neg_zero, Matrix.zero_apply]
  codisjoint := by
    rw [codisjoint_iff_le_sup]
    intro M _
    let A : Matrix (Fin n) (Fin n) k :=
      Matrix.of fun i j ↦ if i < j then M i j else if j < i then -M j i else 0
    have hA : A ∈ polarizedOddFixedSubmodule k n := by
      rw [mem_polarizedOddFixedSubmodule_iff]
      ext i j
      simp only [A, Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt_of_gt hij]
      · simp
      · simp [hji, not_lt_of_gt hji]
    have hB : M - A ∈ lowerTriangularMatrixSubmodule k n := by
      rw [mem_lowerTriangularMatrixSubmodule_iff]
      intro i j hij
      simp [A, hij]
    rw [← add_sub_cancel A M]
    exact Submodule.add_mem_sup hA hB
/-- **Polarized odd-involution invariant dimension** (`\label{lem:twp_polarized_odd_fixed}`). -/
@[simp] theorem finrank_polarizedOddFixedSubmodule_eq {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (n : ℕ) :
    Module.finrank k (polarizedOddFixedSubmodule k n) = n * (n - 1) / 2 := by
  have heq := (Submodule.prodEquivOfIsCompl _ _
    (isCompl_polarizedOddFixed_lowerTriangular h2 n)).finrank_eq
  rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one,
    ← sq, finrank_lowerTriangularMatrixSubmodule] at heq
  have hlow : n * (n + 1) / 2 = (n + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  rw [hlow] at heq
  have hbinom := Nat.choose_two_add_choose_succ_two n
  have hfin : Module.finrank k (polarizedOddFixedSubmodule k n) = n.choose 2 := by omega
  rw [hfin, Nat.choose_two_right]

/-- **Framed Kisin crystalline patching balance datum** (`\label{def:twp_kisin_balance}`). -/
structure KisinFramedPatchingBalance (k : Type*) [Field k] (n : ℕ) (V : Type*) [DecidableEq V]
    (H0 Dcris HdRMod H1f : V → Type*)
    [∀ v, AddCommGroup (H0 v)] [∀ v, Module k (H0 v)] [∀ v, FiniteDimensional k (H0 v)]
    [∀ v, AddCommGroup (Dcris v)] [∀ v, Module k (Dcris v)] [∀ v, FiniteDimensional k (Dcris v)]
    [∀ v, AddCommGroup (HdRMod v)] [∀ v, Module k (HdRMod v)] [∀ v, FiniteDimensional k (HdRMod v)]
    [∀ v, AddCommGroup (H1f v)] [∀ v, Module k (H1f v)] [∀ v, FiniteDimensional k (H1f v)] where
  /-- Odd residue characteristic `(2 : k) ≠ 0`. -/
  two_ne_zero : (2 : k) ≠ 0
  /-- Positive matrix rank `0 < n`. -/
  rank_pos : 0 < n
  /-- Finite set of ramified places `S`. -/
  S : Finset V
  /-- Nonemptiness of `S`. -/
  nonempty_S : S.Nonempty
  /-- Subset `Sp ⊆ S` of $p$-adic crystalline places. -/
  Sp : Finset V
  /-- Inclusion `Sp ⊆ S`. -/
  Sp_subset_S : Sp ⊆ S
  /-- Local degree $d_v$ at `v : V`. -/
  dLoc : V → ℕ
  /-- Local Bloch–Kato crystalline tangent complex at each `v ∈ Sp`. -/
  crisComplex : ∀ v : Sp,
    CrystallineTangentComplex k n (dLoc v.1) (H0 v.1) (Dcris v.1) (HdRMod v.1) (H1f v.1)
  /-- Dimension bound `finrank k (H0 v) ≤ n ^ 2`. -/
  h0_le_sq : ∀ v : Sp, Module.finrank k (H0 v.1) ≤ n ^ 2
  /-- Taylor–Wiles prime cardinality `q = |Q_N|`. -/
  q : ℕ
  /-- Relative global power-series generator count `gGlob`. -/
  gGlob : ℕ
  /-- Total real archimedean degree `dReal`. -/
  dReal : ℕ
  /-- Degree sum identity `∑ v ∈ Sp, dLoc v = dReal`. -/
  degree_sum_eq : ∑ v ∈ Sp, dLoc v = dReal
  /-- Subtraction-free global Euler–Poincaré generator balance. -/
  generator_balance : gGlob + 1 + dReal * (n * (n - 1) / 2) = q

namespace KisinFramedPatchingBalance

variable {k : Type*} [Field k] {n : ℕ} {V : Type*} [DecidableEq V]
  {H0 Dcris HdRMod H1f : V → Type*}
  [∀ v, AddCommGroup (H0 v)] [∀ v, Module k (H0 v)] [∀ v, FiniteDimensional k (H0 v)]
  [∀ v, AddCommGroup (Dcris v)] [∀ v, Module k (Dcris v)] [∀ v, FiniteDimensional k (Dcris v)]
  [∀ v, AddCommGroup (HdRMod v)] [∀ v, Module k (HdRMod v)] [∀ v, FiniteDimensional k (HdRMod v)]
  [∀ v, AddCommGroup (H1f v)] [∀ v, Module k (H1f v)] [∀ v, FiniteDimensional k (H1f v)]
  (B : KisinFramedPatchingBalance k n V H0 Dcris HdRMod H1f)

/-- Total local framed relative dimension $D_{\mathrm{loc}}$ over `S \ Sp` and `Sp`. -/
@[expose] noncomputable def localFramedRelDim : ℕ :=
  (B.S \ B.Sp).card * n ^ 2 +
    ∑ v ∈ B.Sp.attach, ((n ^ 2 - Module.finrank k (H0 v.1)) + Module.finrank k (H1f v.1))
/-- Formal framing variable count $j = |S| \cdot n^2 - 1$. -/
@[expose] def framingVars : ℕ :=
  B.S.card * n ^ 2 - 1
/-- Total Diamond + framing variable count $g_\infty = q + (|S| \cdot n^2 - 1)$. -/
@[expose] def diamondPatchingVars : ℕ :=
  B.q + B.framingVars
/-- Nonemptiness of `S` and `0 < n` imply `1 ≤ B.S.card * n ^ 2`. -/
theorem one_le_card_mul_sq : 1 ≤ B.S.card * n ^ 2 :=
  Nat.mul_le_mul (Finset.card_pos.mpr B.nonempty_S) (Nat.one_le_pow 2 n B.rank_pos)
/-- **Local framed crystalline sum identity** (`\label{thm:twp_kisin_variable_balance}`). -/
theorem localFramedRelDim_eq :
    B.localFramedRelDim = B.S.card * n ^ 2 + (∑ v ∈ B.Sp, B.dLoc v) * (n * (n - 1) / 2) := by
  unfold localFramedRelDim
  have hsum :
      (∑ v ∈ B.Sp.attach, ((n ^ 2 - Module.finrank k (H0 v.1)) + Module.finrank k (H1f v.1))) =
        ∑ v ∈ B.Sp.attach, (n ^ 2 + B.dLoc v.1 * (n * (n - 1) / 2)) :=
    Finset.sum_congr rfl fun v _ ↦ (B.crisComplex v).framed_crystalline_dim_eq (B.h0_le_sq v)
  have hatt :
      (∑ v ∈ B.Sp.attach, (n ^ 2 + B.dLoc v.1 * (n * (n - 1) / 2))) =
        B.Sp.card * n ^ 2 + (∑ v ∈ B.Sp, B.dLoc v) * (n * (n - 1) / 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, smul_eq_mul,
      Finset.sum_attach B.Sp fun x ↦ B.dLoc x * (n * (n - 1) / 2), ← Finset.sum_mul]
  rw [hsum, hatt, ← add_assoc, ← add_mul, Finset.card_sdiff_add_card_eq_card B.Sp_subset_S]
/-- **Polarized archimedean Hodge cancellation** (`\label{thm:twp_kisin_variable_balance}`). -/
theorem archimedeanOddDim_eq_hodgeDim :
    B.dReal * Module.finrank k (polarizedOddFixedSubmodule k n) =
      (∑ v ∈ B.Sp, B.dLoc v) * (n * (n - 1) / 2) := by
  rw [finrank_polarizedOddFixedSubmodule_eq B.two_ne_zero, B.degree_sum_eq]
/-- Explicit unfolding `diamondPatchingVars = q + S.card * n ^ 2 - 1`. -/
theorem diamondPatchingVars_eq :
    B.diamondPatchingVars = B.q + B.S.card * n ^ 2 - 1 := by
  unfold diamondPatchingVars framingVars
  have h1 := B.one_le_card_mul_sq
  omega
/-- **Kisin's local-global framed patching variable balance**
(`\label{thm:twp_kisin_variable_balance}`). -/
theorem patchedRelDim_eq_diamondVars :
    B.localFramedRelDim + B.gGlob = B.diamondPatchingVars := by
  unfold diamondPatchingVars framingVars
  rw [B.localFramedRelDim_eq, B.degree_sum_eq]
  have h1 := B.one_le_card_mul_sq
  have hbal := B.generator_balance
  omega
/-- Regular local Krull dimension `(B.q + B.S.card * n ^ 2 : ℕ)` over any DVR `O`. -/
theorem isRegularLocalRing_and_ringKrullDim_dvr
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsRegularLocalRing (MvPowerSeries (Fin B.diamondPatchingVars) O) ∧
      IsRegularLocalRing (MvPowerSeries (Fin (B.localFramedRelDim + B.gGlob)) O) ∧
      ringKrullDim (MvPowerSeries (Fin (B.localFramedRelDim + B.gGlob)) O) =
        ringKrullDim (MvPowerSeries (Fin B.diamondPatchingVars) O) ∧
      ringKrullDim (MvPowerSeries (Fin B.diamondPatchingVars) O) =
        (B.q + B.S.card * n ^ 2 : ℕ) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · rw [B.patchedRelDim_eq_diamondVars]
  · rw [MvPowerSeries.ringKrullDim_of_isDiscreteValuationRing, Nat.card_fin]
    have hvars : B.diamondPatchingVars + 1 = B.q + B.S.card * n ^ 2 := by
      unfold diamondPatchingVars framingVars
      have h1 := B.one_le_card_mul_sq
      omega
    exact_mod_cast hvars
/-- Regular local Krull dimension `(B.diamondPatchingVars : ℕ)` over any field `E`. -/
theorem isRegularLocalRing_and_ringKrullDim_field (E : Type*) [Field E] :
    IsRegularLocalRing (MvPowerSeries (Fin B.diamondPatchingVars) E) ∧
      IsRegularLocalRing (MvPowerSeries (Fin (B.localFramedRelDim + B.gGlob)) E) ∧
      ringKrullDim (MvPowerSeries (Fin (B.localFramedRelDim + B.gGlob)) E) =
        (B.diamondPatchingVars : ℕ) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [MvPowerSeries.ringKrullDim_of_field E, Nat.card_fin, B.patchedRelDim_eq_diamondVars]

end KisinFramedPatchingBalance
end KisinVariableBalance

/-! ### 3. End-to-End Minimal and Non-Minimal Taylor–Wiles–Kisin $R = \mathbb{T}$ Synthesis -/

section PatchingSynthesis

private noncomputable def tensorScalarLinearEquiv {O : Type*} [CommRing O] (E : Type*) [Field E]
    [Algebra O E] {T : Type*} [CommRing T] [Algebra O T] (eT : T ≃ₐ[O] O) :
    (E ⊗[O] T) ≃ₗ[E] E where
  toFun := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun t ↦ c * algebraMap O E (eT t)
          map_add' := fun t₁ t₂ ↦ by rw [map_add, map_add, mul_add]
          map_smul' := fun r t ↦ by
            change c * algebraMap O E (eT (r • t)) = r • (c * algebraMap O E (eT t))
            rw [Algebra.smul_def r t, map_mul, eT.commutes r, Algebra.algebraMap_self,
              RingHom.id_apply, map_mul, Algebra.smul_def]
            ring }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ add_mul c₁ c₂ _
      map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ mul_assoc c₁ c₂ _ }
  invFun c := c ⊗ₜ[O] 1
  left_inv z := by
    refine TensorProduct.inductionOn z (fun c t ↦ ?_) (fun x y hx hy ↦ ?_)
    · have ht : t = eT t • (1 : T) := by
        rw [Algebra.smul_def, mul_one]
        exact (eT.symm_apply_apply t).symm.trans (eT.symm.commutes (eT t))
      change (c * algebraMap O E (eT t)) ⊗ₜ[O] (1 : T) = c ⊗ₜ[O] t
      conv_rhs => rw [ht]
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    · rw [map_add]
      dsimp only at hx hy ⊢
      rw [TensorProduct.add_tmul, hx, hy]
  right_inv c := by
    change c * algebraMap O E (eT 1) = c
    rw [map_one, map_one, mul_one]
  map_add' := map_add _
  map_smul' := map_smul _
/-- Unit certificate for `algebraMap O R₀ ϖ` in `Localization.Away (algebraMap O T₀ ϖ)`. -/
theorem isUnit_awayLiftTarget {O R₀ T₀ : Type*} [CommRing O] [CommRing R₀] [Algebra O R₀]
    [CommRing T₀] [Algebra O T₀] (φ₀ : R₀ →ₐ[O] T₀) (ϖ : O) :
    IsUnit (((IsScalarTower.toAlgHom O T₀
      (Localization.Away (algebraMap O T₀ ϖ))).comp φ₀).toRingHom (algebraMap O R₀ ϖ)) := by
  change IsUnit (algebraMap T₀ (Localization.Away (algebraMap O T₀ ϖ)) (φ₀ (algebraMap O R₀ ϖ)))
  rw [φ₀.commutes ϖ]
  exact IsLocalization.Away.algebraMap_isUnit (algebraMap O T₀ ϖ)
/-- Generic-fiber `O`-algebra map `R₀[1/ϖ] →ₐ[O] T₀[1/ϖ]` induced by `φ₀ : R₀ →ₐ[O] T₀`. -/
@[expose]
noncomputable def awayLiftAlgHom {O R₀ T₀ : Type*} [CommRing O] [CommRing R₀] [Algebra O R₀]
    [CommRing T₀] [Algebra O T₀] (φ₀ : R₀ →ₐ[O] T₀) (ϖ : O) :
    Localization.Away (algebraMap O R₀ ϖ) →ₐ[O] Localization.Away (algebraMap O T₀ ϖ) :=
  IsLocalization.Away.liftAlgHom (algebraMap O R₀ ϖ) (isUnit_awayLiftTarget φ₀ ϖ)
/-- `awayLiftAlgHom φ₀ ϖ` intertwines `algebraMap` on `R₀` and `T₀` via `φ₀`. -/
@[simp] theorem awayLiftAlgHom_algebraMap {O R₀ T₀ : Type*} [CommRing O] [CommRing R₀]
    [Algebra O R₀] [CommRing T₀] [Algebra O T₀] (φ₀ : R₀ →ₐ[O] T₀) (ϖ : O) (r : R₀) :
    awayLiftAlgHom φ₀ ϖ (algebraMap R₀ (Localization.Away (algebraMap O R₀ ϖ)) r) =
      algebraMap T₀ (Localization.Away (algebraMap O T₀ ϖ)) (φ₀ r) :=
  IsLocalization.Away.lift_eq (algebraMap O R₀ ϖ) (isUnit_awayLiftTarget φ₀ ϖ) r
/-- Surjectivity of `φ₀` implies surjectivity of `awayLiftAlgHom φ₀ ϖ`. -/
theorem awayLiftAlgHom_surjective {O R₀ T₀ : Type*} [CommRing O] [CommRing R₀] [Algebra O R₀]
    [CommRing T₀] [Algebra O T₀] (φ₀ : R₀ →ₐ[O] T₀) (hsurj : Function.Surjective φ₀) (ϖ : O) :
    Function.Surjective (awayLiftAlgHom φ₀ ϖ) := by
  intro z
  let a : R₀ := algebraMap O R₀ ϖ
  let b : T₀ := algebraMap O T₀ ϖ
  obtain ⟨m, t, ht⟩ := IsLocalization.Away.surj b z
  obtain ⟨r, rfl⟩ := hsurj t
  let uR : (Localization.Away a)ˣ := (IsLocalization.Away.algebraMap_pow_isUnit a m).unit
  let uT : (Localization.Away b)ˣ := (IsLocalization.Away.algebraMap_pow_isUnit b m).unit
  refine ⟨algebraMap R₀ (Localization.Away a) r * ↑uR⁻¹, ?_⟩
  have huT_spec : (uT : Localization.Away b) = algebraMap T₀ (Localization.Away b) b ^ m :=
    IsUnit.unit_spec _
  have huR_spec : (uR : Localization.Away a) = algebraMap R₀ (Localization.Away a) a ^ m :=
    IsUnit.unit_spec _
  have hmap_u : awayLiftAlgHom φ₀ ϖ (uR : Localization.Away a) = (uT : Localization.Away b) := by
    rw [huR_spec, huT_spec, map_pow, awayLiftAlgHom_algebraMap, φ₀.commutes ϖ]
  have hmul : awayLiftAlgHom φ₀ ϖ (algebraMap R₀ (Localization.Away a) r * ↑uR⁻¹) *
      (uT : Localization.Away b) = z * (uT : Localization.Away b) := by
    rw [← hmap_u, ← map_mul, mul_assoc, Units.inv_mul, mul_one, awayLiftAlgHom_algebraMap,
      hmap_u, huT_spec, ht]
  exact Units.mul_left_inj uT |>.mp hmul
/-- When `nilradical R₀` is `ϖ`-power-torsion, `Localization.Away (algebraMap O R₀ ϖ)` is
reduced. -/
theorem isReduced_localizationAway_of_pow_torsion_nilradical {O R₀ : Type*} [CommRing O]
    [CommRing R₀] [Algebra O R₀] (ϖ : O)
    (htors : ∀ r ∈ nilradical R₀, ∃ t : ℕ, (algebraMap O R₀ ϖ) ^ t * r = 0) :
    IsReduced (Localization.Away (algebraMap O R₀ ϖ)) := by
  let a : R₀ := algebraMap O R₀ ϖ
  refine ⟨fun z ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj a z
  have hpow : algebraMap R₀ (Localization.Away a) (r ^ k) =
      algebraMap R₀ (Localization.Away a) 0 := by
    calc algebraMap R₀ (Localization.Away a) (r ^ k)
        = (z * algebraMap R₀ (Localization.Away a) a ^ m) ^ k := by rw [map_pow, ← hr]
      _ = 0 := by rw [mul_pow, hk, zero_mul]
      _ = algebraMap R₀ (Localization.Away a) 0 := (map_zero _).symm
  obtain ⟨s, hs⟩ := IsLocalization.Away.exists_of_eq a hpow
  rw [mul_zero] at hs
  have har_nil : a * r ∈ nilradical R₀ := ⟨s + k, by
    calc (a * r) ^ (s + k) = (a ^ k * r ^ s) * (a ^ s * r ^ k) := by ring
      _ = 0 := by rw [hs, mul_zero]⟩
  obtain ⟨t, ht⟩ := htors (a * r) har_nil
  let u : (Localization.Away a)ˣ :=
    (IsLocalization.Away.algebraMap_pow_isUnit a (m + t + 1)).unit
  have hzu : z * (u : Localization.Away a) = 0 * (u : Localization.Away a) := by
    have huspec : (u : Localization.Away a) =
        algebraMap R₀ (Localization.Away a) a ^ (m + t + 1) := IsUnit.unit_spec _
    have hkill : r * a ^ (t + 1) = 0 := by
      calc r * a ^ (t + 1) = a ^ t * (a * r) := by ring
        _ = 0 := ht
    rw [zero_mul, huspec, show m + t + 1 = m + (t + 1) by omega, pow_add, ← mul_assoc, hr,
      ← map_pow, ← map_mul, hkill, map_zero]
  exact Units.mul_left_inj u |>.mp hzu

private theorem isReduced_away_of_isReduced {A : Type*} [CommRing A] [IsReduced A] (b : A) :
    IsReduced (Localization.Away b) :=
  isReduced_localizationAway_of_pow_torsion_nilradical (O := A) b fun r hr ↦ by
    have hr0 : r = 0 := by rwa [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot] at hr
    exact ⟨0, by rw [hr0, mul_zero]⟩

/-- When `T₀` is reduced and `ker φ₀ ≤ nilradical R₀`, `ker (awayLiftAlgHom φ₀ ϖ) = nilradical`. -/
theorem ker_awayLiftAlgHom_eq_nilradical {O R₀ T₀ : Type*} [CommRing O] [CommRing R₀]
    [Algebra O R₀] [CommRing T₀] [Algebra O T₀] [IsReduced T₀] (φ₀ : R₀ →ₐ[O] T₀)
    (hker : RingHom.ker φ₀.toRingHom ≤ nilradical R₀) (ϖ : O) :
    RingHom.ker (awayLiftAlgHom φ₀ ϖ).toRingHom =
      nilradical (Localization.Away (algebraMap O R₀ ϖ)) := by
  let a : R₀ := algebraMap O R₀ ϖ
  let b : T₀ := algebraMap O T₀ ϖ
  have _ : IsReduced (Localization.Away b) := isReduced_away_of_isReduced b
  refine le_antisymm (fun x hx ↦ ?_) (fun x ⟨k, hk⟩ ↦ ?_)
  · obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj a x
    have hx0 : awayLiftAlgHom φ₀ ϖ x = 0 := hx
    have hφr : algebraMap T₀ (Localization.Away b) (φ₀ r) =
        algebraMap T₀ (Localization.Away b) 0 := by
      calc algebraMap T₀ (Localization.Away b) (φ₀ r)
          = awayLiftAlgHom φ₀ ϖ (x * algebraMap R₀ (Localization.Away a) a ^ m) := by
            rw [← awayLiftAlgHom_algebraMap, ← hr]
        _ = algebraMap T₀ (Localization.Away b) 0 := by rw [map_mul, hx0, zero_mul, map_zero]
    obtain ⟨s, hs⟩ := IsLocalization.Away.exists_of_eq b hφr
    rw [mul_zero] at hs
    have hmem : a ^ s * r ∈ RingHom.ker φ₀.toRingHom := by
      change φ₀ (a ^ s * r) = 0
      rw [map_mul, map_pow, φ₀.commutes ϖ]
      exact hs
    obtain ⟨k, hk⟩ := hker hmem
    refine ⟨k, ?_⟩
    let u : (Localization.Away a)ˣ :=
      (IsLocalization.Away.algebraMap_pow_isUnit a ((m + s) * k)).unit
    have hxu : x ^ k * (u : Localization.Away a) = 0 * (u : Localization.Away a) := by
      have huspec : (u : Localization.Away a) =
          algebraMap R₀ (Localization.Away a) a ^ ((m + s) * k) := IsUnit.unit_spec _
      have hbase : x * algebraMap R₀ (Localization.Away a) a ^ (m + s) =
          algebraMap R₀ (Localization.Away a) (a ^ s * r) := by
        rw [pow_add, ← mul_assoc, hr, ← map_pow, ← map_mul, mul_comm r (a ^ s)]
      rw [zero_mul, huspec, pow_mul, ← mul_pow, hbase, ← map_pow, hk, map_zero]
    exact Units.mul_left_inj u |>.mp hxu
  · change awayLiftAlgHom φ₀ ϖ x = 0
    refine eq_zero_of_pow_eq_zero (n := k) ?_
    rw [← map_pow, hk, map_zero]
/-- Surjective `φ₀ : R₀ →ₐ[O] T₀` with `ϖ`-torsion nilpotent kernel induces
`R₀[1/ϖ] ≃ₐ[O] T₀[1/ϖ]`. -/
@[expose] noncomputable def awayLiftAlgEquivOfPowTorsionNilradical {O R₀ T₀ : Type*} [CommRing O]
    [CommRing R₀] [Algebra O R₀] [CommRing T₀] [Algebra O T₀] [IsReduced T₀]
    (φ₀ : R₀ →ₐ[O] T₀) (hsurj : Function.Surjective φ₀)
    (hker : RingHom.ker φ₀.toRingHom ≤ nilradical R₀) (ϖ : O)
    (htors : ∀ r ∈ nilradical R₀, ∃ t : ℕ, (algebraMap O R₀ ϖ) ^ t * r = 0) :
    Localization.Away (algebraMap O R₀ ϖ) ≃ₐ[O] Localization.Away (algebraMap O T₀ ϖ) := by
  have _ : IsReduced (Localization.Away (algebraMap O R₀ ϖ)) :=
    isReduced_localizationAway_of_pow_torsion_nilradical ϖ htors
  refine AlgEquiv.ofBijective (awayLiftAlgHom φ₀ ϖ)
    ⟨(RingHom.injective_iff_ker_eq_bot (awayLiftAlgHom φ₀ ϖ).toRingHom).mpr ?_,
      awayLiftAlgHom_surjective φ₀ hsurj ϖ⟩
  rw [ker_awayLiftAlgHom_eq_nilradical φ₀ hker ϖ, nilradical_eq_zero, Ideal.zero_eq_bot]

/-- **Integrated Taylor–Wiles–Kisin patching system** (`\label{def:twp_kisin_system}`). -/
structure TaylorWilesKisinModule (O : Type*) [CommRing O] {Γ k : Type*} [Group Γ] [Field k]
    {n diamondVars : ℕ} {V_ram : Type*} [DecidableEq V_ram] {H0 Dcris HdRMod H1f : V_ram → Type*}
    [∀ v, AddCommGroup (H0 v)] [∀ v, Module k (H0 v)] [∀ v, FiniteDimensional k (H0 v)]
    [∀ v, AddCommGroup (Dcris v)] [∀ v, Module k (Dcris v)] [∀ v, FiniteDimensional k (Dcris v)]
    [∀ v, AddCommGroup (HdRMod v)] [∀ v, Module k (HdRMod v)] [∀ v, FiniteDimensional k (HdRMod v)]
    [∀ v, AddCommGroup (H1f v)] [∀ v, Module k (H1f v)] [∀ v, FiniteDimensional k (H1f v)]
    {V_tw D_tw Hglob HglobDual : Type*} {Hloc HlocDual : V_tw → Type*}
    [AddCommGroup D_tw] [Module k D_tw] [AddCommGroup Hglob] [Module k Hglob]
    [AddCommGroup HglobDual] [Module k HglobDual]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
    {A_quot H_quot : ℕ → Type*} [∀ M, CommRing (A_quot M)] [∀ M, Finite (A_quot M)]
    [∀ M, AddCommGroup (H_quot M)] [∀ M, Module (A_quot M) (H_quot M)] [∀ M, Finite (H_quot M)]
    (R_inf R₀ T₀ M_inf M₀ : Type*) [CommRing R_inf] [Algebra O R_inf] [CommRing R₀] [Algebra O R₀]
    [CommRing T₀] [Algebra O T₀] [AddCommGroup M_inf]
    [Module (MvPowerSeries (Fin diamondVars) O) M_inf] [Module R_inf M_inf]
    [AddCommGroup M₀] [Module T₀ M₀]
    (B_tw : ∀ v : V_tw, Hloc v →ₗ[k] HlocDual v →ₗ[k] D_tw)
    (loc_tw : ∀ v : V_tw, Hglob →ₗ[k] Hloc v) (locDual_tw : ∀ v : V_tw, HglobDual →ₗ[k] HlocDual v)
    (F_tw : NumberTheory.LinearSelmerStructure k Hloc) where
  /-- Polarized Thorne-adequate residual Galois context. -/
  polCtx : PolarizedAdequateRep Γ (Fin n) k
  /-- Framed Kisin crystalline local-global variable balance datum. -/
  kisinBalance : KisinFramedPatchingBalance k n V_ram H0 Dcris HdRMod H1f
  /-- Matching of `diamondVars` with `kisinBalance.diamondPatchingVars`. -/
  vars_eq : diamondVars = kisinBalance.diamondPatchingVars
  /-- Sequence of finite Taylor–Wiles auxiliary prime sets `Q_N` (`N : ℕ`). -/
  auxSet : ℕ → Finset V_tw
  /-- Constant auxiliary prime cardinality `(auxSet N).card = kisinBalance.q`. -/
  auxSet_card : ∀ N : ℕ, (auxSet N).card = kisinBalance.q
  /-- Dual-Selmer-killing property at every Taylor–Wiles level `N : ℕ`. -/
  auxSet_kill : ∀ N : ℕ, IsTaylorWilesKillSet B_tw loc_tw locDual_tw F_tw (auxSet N)
  /-- Non-principal ultrafilter on `ℕ`. -/
  ultrafilter : Ultrafilter ℕ
  /-- Proof that `ultrafilter` refines `Filter.atTop`. -/
  isNonprincipal : IsNonprincipalNatUltrafilter ultrafilter
  /-- Patched Artinian inverse tower of finite ring and module quotients over `R_inf`. -/
  artinianTower : PatchedArtinianTower R_inf A_quot H_quot
  /-- Patched Diamond power-series module over `O⟦Fin diamondVars⟧`. -/
  diamondMod : DiamondPatchingModule O diamondVars R_inf R₀ T₀ M_inf M₀

namespace TaylorWilesKisinModule

variable {O : Type*} [CommRing O] {Γ k : Type*} [Group Γ] [Field k]
  {n diamondVars : ℕ} {V_ram : Type*} [DecidableEq V_ram] {H0 Dcris HdRMod H1f : V_ram → Type*}
  [∀ v, AddCommGroup (H0 v)] [∀ v, Module k (H0 v)] [∀ v, FiniteDimensional k (H0 v)]
  [∀ v, AddCommGroup (Dcris v)] [∀ v, Module k (Dcris v)] [∀ v, FiniteDimensional k (Dcris v)]
  [∀ v, AddCommGroup (HdRMod v)] [∀ v, Module k (HdRMod v)] [∀ v, FiniteDimensional k (HdRMod v)]
  [∀ v, AddCommGroup (H1f v)] [∀ v, Module k (H1f v)] [∀ v, FiniteDimensional k (H1f v)]
  {V_tw D_tw Hglob HglobDual : Type*} {Hloc HlocDual : V_tw → Type*}
  [AddCommGroup D_tw] [Module k D_tw] [AddCommGroup Hglob] [Module k Hglob]
  [AddCommGroup HglobDual] [Module k HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
  {A_quot H_quot : ℕ → Type*} [∀ M, CommRing (A_quot M)] [∀ M, Finite (A_quot M)]
  [∀ M, AddCommGroup (H_quot M)] [∀ M, Module (A_quot M) (H_quot M)] [∀ M, Finite (H_quot M)]
  {R_inf R₀ T₀ M_inf M₀ : Type*} [CommRing R_inf] [Algebra O R_inf] [CommRing R₀] [Algebra O R₀]
  [CommRing T₀] [Algebra O T₀] [AddCommGroup M_inf]
  [Module (MvPowerSeries (Fin diamondVars) O) M_inf] [Module R_inf M_inf]
  [AddCommGroup M₀] [Module T₀ M₀]
  {B_tw : ∀ v : V_tw, Hloc v →ₗ[k] HlocDual v →ₗ[k] D_tw}
  {loc_tw : ∀ v : V_tw, Hglob →ₗ[k] Hloc v} {locDual_tw : ∀ v : V_tw, HglobDual →ₗ[k] HlocDual v}
  {F_tw : NumberTheory.LinearSelmerStructure k Hloc}

section Methods

variable (S : TaylorWilesKisinModule O (Γ := Γ) (n := n) (diamondVars := diamondVars)
  (H0 := H0) (Dcris := Dcris) (HdRMod := HdRMod) (H1f := H1f)
  (A_quot := A_quot) (H_quot := H_quot) R_inf R₀ T₀ M_inf M₀ B_tw loc_tw locDual_tw F_tw)

/-- Canonical projective-limit ring map `R_inf →+* projectiveLimitSubring` along `S.ultrafilter`. -/
@[expose] noncomputable def patchedProjectiveLimitHom :
    R_inf →+* projectiveLimitSubring S.artinianTower.ringProj :=
  S.artinianTower.patchedLimitRingHom S.ultrafilter S.isNonprincipal
/-- Multi-step transition compatibility across truncation levels `M ≤ M'` along `S.ultrafilter`. -/
theorem patchedHom_comp_ringProjLe {M M' : ℕ} (h : M ≤ M') :
    (S.artinianTower.ringProjLe h).comp (S.artinianTower.patchedRingHom S.ultrafilter M') =
      S.artinianTower.patchedRingHom S.ultrafilter M :=
  S.artinianTower.patchedRingHom_comp_ringProjLe S.isNonprincipal h
/-- At every Taylor–Wiles level `N : ℕ`, the `auxSet N`-relaxed dual Selmer module vanishes. -/
theorem dualSelmer_relax_eq_bot (N : ℕ) :
    NumberTheory.selmerModule locDual_tw
      (NumberTheory.dualSelmerStructure B_tw (F_tw.relax (S.auxSet N : Set V_tw))) = ⊥ :=
  selmerModule_dual_relax_eq_bot (S.auxSet_kill N)
/-- **Minimal patched power-series isomorphism** (`\label{thm:twp_minimal_r_eq_t}`). -/
@[expose] noncomputable def minimalPatchedPowerSeriesAlgEquiv
    (hsurj : Function.Surjective S.diamondMod.ιS) :
    MvPowerSeries (Fin (S.kisinBalance.localFramedRelDim + S.kisinBalance.gGlob)) O ≃ₐ[O] R_inf :=
  (MvPowerSeries.renameEquiv O
    (finCongr (S.kisinBalance.patchedRelDim_eq_diamondVars.trans S.vars_eq.symm))).trans
    (S.diamondMod.diamondAlgEquiv hsurj)
/-- Regular local Krull dimension `q + |S| * n ^ 2` of `R_inf` over a DVR `O`. -/
theorem ringKrullDim_minimal_R_inf_dvr [IsDomain O] [IsDiscreteValuationRing O]
    (hsurj : Function.Surjective S.diamondMod.ιS) :
    IsRegularLocalRing R_inf ∧
      ringKrullDim R_inf = (S.kisinBalance.q + S.kisinBalance.S.card * n ^ 2 : ℕ) := by
  let e := (S.minimalPatchedPowerSeriesAlgEquiv hsurj).toRingEquiv
  obtain ⟨_, _, h1, h2⟩ := S.kisinBalance.isRegularLocalRing_and_ringKrullDim_dvr O
  exact ⟨IsRegularLocalRing.of_ringEquiv e,
    (ringKrullDim_eq_of_ringEquiv e.symm).trans (h1.trans h2)⟩
/-- **Minimal Taylor–Wiles–CHT base-level $R_0 \simeq_{\mathcal{O}} \mathbb{T}_0$ isomorphism**. -/
@[expose]
noncomputable def minimalBaseAlgEquiv [IsDomain O] [Nontrivial T₀] [Module.IsTorsionFree O T₀]
    (hsurj : Function.Surjective S.diamondMod.ιS) : R₀ ≃ₐ[O] T₀ :=
  S.diamondMod.minimalPatchingAlgEquiv hsurj
/-- Explicit rank-`1` `O`-basis of `R₀` in the minimal unobstructed regime. -/
@[expose] noncomputable def minimalR0Basis (hsurj : Function.Surjective S.diamondMod.ιS) :
    Module.Basis (Fin 1) O R₀ :=
  (Module.Basis.singleton (Fin 1) O).map
    (S.diamondMod.minimalDeformationAlgEquiv hsurj).toLinearEquiv.symm
/-- Explicit rank-`1` `O`-basis of `T₀` in the minimal unobstructed regime. -/
@[expose] noncomputable def minimalT0Basis [IsDomain O] [Nontrivial T₀] [Module.IsTorsionFree O T₀]
    (hsurj : Function.Surjective S.diamondMod.ιS) : Module.Basis (Fin 1) O T₀ :=
  (S.minimalR0Basis hsurj).map (S.minimalBaseAlgEquiv hsurj).toLinearEquiv
/-- Freeness of both `R₀` and `T₀` as `O`-modules under minimal patching. -/
theorem minimalModuleFree [IsDomain O] [Nontrivial T₀] [Module.IsTorsionFree O T₀]
    (hsurj : Function.Surjective S.diamondMod.ιS) : Module.Free O R₀ ∧ Module.Free O T₀ :=
  ⟨Module.Free.of_basis (S.minimalR0Basis hsurj), Module.Free.of_basis (S.minimalT0Basis hsurj)⟩
/-- Complete-intersection structure of `R₀` and `T₀` over `O` under minimal patching. -/
theorem minimalCompleteIntersection [IsDomain O] [Nontrivial T₀] [Module.IsTorsionFree O T₀]
    (hsurj : Function.Surjective S.diamondMod.ιS) :
    Algebra.IsPowerSeriesCompleteIntersection O R₀ ∧
      Algebra.IsPowerSeriesCompleteIntersection O T₀ :=
  ⟨S.diamondMod.isPowerSeriesCompleteIntersection_minimal hsurj,
    S.diamondMod.isPowerSeriesCompleteIntersection_minimal_hecke hsurj⟩
/-- **Minimal generic-fiber adjoint Selmer vanishing** (`\label{thm:twp_minimal_r_eq_t}`). -/
theorem minimalGenericFiberSelmer_eq_bot [IsDomain O] [Nontrivial T₀] [Module.IsTorsionFree O T₀]
    (hsurj : Function.Surjective S.diamondMod.ιS)
    {E V_amb : Type*} [Field E] [Algebra O E] [IsFractionRing O E]
    [AddCommGroup V_amb] [Module E V_amb]
    (x : (E ⊗[O] R₀) →ₐ[E] E) (W_sel : Submodule E V_amb)
    (f : W_sel →ₗ[E] (RingHom.ker x.toRingHom).ReducedTangent E) (hf : Function.Injective f) :
    W_sel = ⊥ := by
  let e₀ : R₀ ≃ₐ[O] O := S.diamondMod.minimalDeformationAlgEquiv hsurj
  let eT : T₀ ≃ₐ[O] O := (S.minimalBaseAlgEquiv hsurj).symm.trans e₀
  have _ : IsReduced R₀ := isReduced_of_injective e₀.toRingHom e₀.injective
  have _ : IsReduced T₀ := isReduced_of_injective eT.toRingHom eT.injective
  have _ : FiniteDimensional E (E ⊗[O] T₀) :=
    Module.Finite.equiv (tensorScalarLinearEquiv E eT).symm
  have hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf := by
    rw [S.diamondMod.annihilator_eq_bot_of_surjective hsurj]
    exact bot_le
  exact S.diamondMod.selmer_eq_bot_of_injective_reducedTangent hann x W_sel f hf
/-- **Non-minimal Kisin kernel identity** (`\label{thm:twp_nonminimal_kisin_r_eq_t}`). -/
theorem ker_galoisToHecke_eq_nilradical [IsReduced T₀]
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) :
    RingHom.ker S.diamondMod.φ₀.toRingHom = nilradical R₀ :=
  S.diamondMod.ker_φ₀_eq_nilradical hann
/-- Inclusion `ker φ₀ ≤ nilradical R₀` (`\label{thm:twp_nonminimal_kisin_r_eq_t}`). -/
theorem ker_galoisToHecke_le_nilradical [IsReduced T₀]
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) :
    RingHom.ker S.diamondMod.φ₀.toRingHom ≤ nilradical R₀ :=
  le_of_eq (S.ker_galoisToHecke_eq_nilradical hann)
/-- **Kisin's non-minimal reduced $R_0 / \sqrt{0}_{R_0} \simeq_{\mathcal{O}} \mathbb{T}_0$**. -/
@[expose] noncomputable def nonMinimalReducedAlgEquiv [IsReduced T₀]
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) :
    (R₀ ⧸ nilradical R₀) ≃ₐ[O] T₀ :=
  S.diamondMod.kisinPatchingReducedAlgEquiv hann
/-- Generic-fiber `O`-algebra map `φ₀[1/ϖ] : R₀[1/ϖ] →ₐ[O] T₀[1/ϖ]`
(`\label{def:twp_kisin_system}`). -/
@[expose] noncomputable def awayPatchingAlgHom (ϖ : O) :
    Localization.Away (algebraMap O R₀ ϖ) →ₐ[O] Localization.Away (algebraMap O T₀ ϖ) :=
  awayLiftAlgHom S.diamondMod.φ₀ ϖ
/-- `S.awayPatchingAlgHom ϖ` intertwines `algebraMap` on `R₀` and `T₀` via `S.diamondMod.φ₀`. -/
@[simp] theorem awayPatchingAlgHom_algebraMap (ϖ : O) (r : R₀) :
    S.awayPatchingAlgHom ϖ (algebraMap R₀ (Localization.Away (algebraMap O R₀ ϖ)) r) =
      algebraMap T₀ (Localization.Away (algebraMap O T₀ ϖ)) (S.diamondMod.φ₀ r) :=
  awayLiftAlgHom_algebraMap S.diamondMod.φ₀ ϖ r
/-- `S.awayPatchingAlgHom ϖ` is unconditionally surjective. -/
theorem awayPatchingAlgHom_surjective (ϖ : O) :
    Function.Surjective (S.awayPatchingAlgHom ϖ) :=
  awayLiftAlgHom_surjective S.diamondMod.φ₀ S.diamondMod.φ₀_surjective ϖ
/-- **Localized kernel identity** `ker (S.awayPatchingAlgHom ϖ) = nilradical R₀[1/ϖ]`. -/
theorem ker_awayPatchingAlgHom_eq_nilradical [IsReduced T₀]
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (ϖ : O) :
    RingHom.ker (S.awayPatchingAlgHom ϖ).toRingHom =
      nilradical (Localization.Away (algebraMap O R₀ ϖ)) :=
  ker_awayLiftAlgHom_eq_nilradical S.diamondMod.φ₀ (S.ker_galoisToHecke_le_nilradical hann) ϖ
/-- Unconditional reduced generic-fiber isomorphism
`(R₀[1/ϖ] ⧸ nilradical R₀[1/ϖ]) ≃ₐ[O] T₀[1/ϖ]`. -/
@[expose] noncomputable def awayReducedAlgEquiv [IsReduced T₀]
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (ϖ : O) :
    (Localization.Away (algebraMap O R₀ ϖ) ⧸
      nilradical (Localization.Away (algebraMap O R₀ ϖ))) ≃ₐ[O]
      Localization.Away (algebraMap O T₀ ϖ) :=
  (Ideal.quotientEquivAlgOfEq O (S.ker_awayPatchingAlgHom_eq_nilradical hann ϖ).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (S.awayPatchingAlgHom_surjective ϖ))
/-- **Generic-fiber $\varpi$-localization isomorphism $R_0[1/\varpi] \simeq_{\mathcal{O}}
\mathbb{T}_0[1/\varpi]$** (`\label{thm:twp_nonminimal_kisin_r_eq_t}`). -/
@[expose] noncomputable def awayPatchingAlgEquiv [IsReduced T₀]
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (ϖ : O)
    [IsReduced (Localization.Away (algebraMap O R₀ ϖ))] :
    Localization.Away (algebraMap O R₀ ϖ) ≃ₐ[O] Localization.Away (algebraMap O T₀ ϖ) := by
  refine AlgEquiv.ofBijective (S.awayPatchingAlgHom ϖ)
    ⟨(RingHom.injective_iff_ker_eq_bot (S.awayPatchingAlgHom ϖ).toRingHom).mpr ?_,
      S.awayPatchingAlgHom_surjective ϖ⟩
  rw [S.ker_awayPatchingAlgHom_eq_nilradical hann ϖ, nilradical_eq_zero, Ideal.zero_eq_bot]
/-- Specialization of `awayPatchingAlgEquiv` when `nilradical R₀` is `ϖ`-power-torsion. -/
@[expose] noncomputable def awayPatchingAlgEquivOfPowTorsionNilradical [IsReduced T₀]
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (ϖ : O)
    (htors : ∀ r ∈ nilradical R₀, ∃ t : ℕ, (algebraMap O R₀ ϖ) ^ t * r = 0) :
    Localization.Away (algebraMap O R₀ ϖ) ≃ₐ[O] Localization.Away (algebraMap O T₀ ϖ) :=
  awayLiftAlgEquivOfPowTorsionNilradical S.diamondMod.φ₀ S.diamondMod.φ₀_surjective
    (S.ker_galoisToHecke_le_nilradical hann) ϖ htors
/-- Specialization of `awayPatchingAlgEquiv` when `R₀` is reduced. -/
@[expose] noncomputable def awayPatchingAlgEquivOfIsReduced [IsReduced R₀] [IsReduced T₀]
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (ϖ : O) :
    Localization.Away (algebraMap O R₀ ϖ) ≃ₐ[O] Localization.Away (algebraMap O T₀ ϖ) :=
  S.awayPatchingAlgEquivOfPowTorsionNilradical hann ϖ fun r hr ↦ by
    have hr0 : r = 0 := by rwa [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot] at hr
    exact ⟨0, by rw [hr0, mul_zero]⟩

end Methods

/-- Generic-fiber Bloch–Kato adjoint Selmer vanishing for reduced Kisin deformation rings. -/
theorem kisinGenericFiberSelmer_eq_bot
    (S : TaylorWilesKisinModule O (Γ := Γ) (n := n) (diamondVars := diamondVars)
      (H0 := H0) (Dcris := Dcris) (HdRMod := HdRMod) (H1f := H1f)
      (A_quot := A_quot) (H_quot := H_quot) R_inf R₀ T₀ M_inf M₀ B_tw loc_tw locDual_tw F_tw)
    [IsReduced R₀] [IsReduced T₀] (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf)
    {E V_amb : Type*} [Field E] [Algebra O E] [IsFractionRing O E]
    [FiniteDimensional E (E ⊗[O] T₀)] [AddCommGroup V_amb] [Module E V_amb]
    (x : (E ⊗[O] R₀) →ₐ[E] E) (W_sel : Submodule E V_amb)
    (f : W_sel →ₗ[E] (RingHom.ker x.toRingHom).ReducedTangent E) (hf : Function.Injective f) :
    W_sel = ⊥ :=
  S.diamondMod.selmer_eq_bot_of_injective_reducedTangent hann x W_sel f hf

end TaylorWilesKisinModule
end PatchingSynthesis

/-! ### 4. Concrete $0$-Axiom Synthesis Systems and Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness
attribute [local instance] factPrimeFive

private theorem fin_one_semisimple_span_top {H k : Type*} [Group H] [Field k]
    (ρ : H →* GeneralLinearGroup (Fin 1) k) :
    Submodule.span k {M : Matrix (Fin 1) (Fin 1) k |
      ∃ h : H, IsSplitSemisimpleMatrix (ρ h).val ∧ M = (ρ h).val} = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have hM : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) k) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hM]
  refine Submodule.smul_mem _ (M 0 0) (Submodule.subset_span ⟨1, ?_, ?_⟩)
  · rw [map_one]
    exact isSplitSemisimpleMatrix_one
  · rw [map_one, Units.val_one]

/-- **Concrete Producer 1 (`PolarizedAdequateRep`)**: rank-`1` odd-involution representation
`zmodTwoJRep (Fin 1) k` over any field `k` with `(2 : k) ≠ 0`. -/
@[expose] def unitRankOnePolarizedAdequateRep (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    PolarizedAdequateRep (Multiplicative (ZMod 2)) (Fin 1) k where
  r₀ := zmodTwoJRep (Fin 1) k
  nonempty_dim := inferInstance
  two_ne_zero := h2
  adequateEven :=
    { subgroup := ⊤
      isAdequate := by
        let Htop := (⊤ : Subgroup (evenSubgroup (zmodTwoJRep (Fin 1) k)))
        let _ : Fintype Htop := Fintype.ofFinite Htop
        have huniq : ∀ x : evenSubgroup (zmodTwoJRep (Fin 1) k), x = 1 := fun x ↦ by
          apply Subtype.ext
          by_cases hx1 : x.1 = 1
          · exact hx1
          · have h0 : Multiplicative.toAdd x.1 ≠ 0 :=
              fun h ↦ hx1 (Multiplicative.toAdd.injective h)
            have hpar : (zmodTwoJRep (Fin 1) k x.1).parity = false := mem_evenSubgroup_iff.mp x.2
            rw [zmodTwoJRep_apply] at hpar
            simp only [h0, ↓reduceIte, CHTGroup.jElem_parity] at hpar
            exact Bool.noConfusion hpar
        have hcard1 : Fintype.card Htop = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨1, trivial⟩, fun ⟨x, _⟩ ↦ Subtype.ext (huniq x)⟩
        have hunit : IsUnit (Fintype.card Htop : k) := by
          rw [hcard1, Nat.cast_one]
          exact isUnit_one
        exact isAdequateRep_of_coprime_card_and_semisimple_span hunit
          (fin_one_semisimple_span_top _) }
  oddElem := Multiplicative.ofAdd 1
  oddElem_parity := by rw [zmodTwoJRep_ofAdd_one, CHTGroup.jElem_parity]
/-- Unconditional rational specialization of `unitRankOnePolarizedAdequateRep`. -/
@[expose] def unitRankOnePolarizedAdequateRepRat :
    PolarizedAdequateRep (Multiplicative (ZMod 2)) (Fin 1) ℚ :=
  unitRankOnePolarizedAdequateRep ℚ two_ne_zero

private theorem glInvTranspose_dihedralSubgroupModFive (g : dihedralSubgroupModFive) :
    glInvTranspose (Fin 2) (ZMod 5) g.1 = g.1 := by
  let FixSub : Subgroup (GeneralLinearGroup (Fin 2) (ZMod 5)) :=
    (glInvTranspose (Fin 2) (ZMod 5)).toMonoidHom.eqLocus (MonoidHom.id _)
  have hle : Subgroup.closure {dihedralGenD, dihedralGenS} ≤ FixSub := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    all_goals exact Units.ext (Matrix.ext fun i j ↦ by
      fin_cases i
      all_goals fin_cases j
      all_goals rfl)
  exact hle g.2
/-- Non-abelian rank-`2` polarized dihedral representation
`D_8 × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) (ZMod 5)`. -/
@[expose] def dihedralModFivePolarizedRep :
    (dihedralSubgroupModFive × Multiplicative (ZMod 2)) →* CHTGroup (Fin 2) (ZMod 5) where
  toFun p := CHTGroup.ofGL p.1.1 * zmodTwoJRep (Fin 2) (ZMod 5) p.2
  map_one' := by simp
  map_mul' p₁ p₂ := by
    have hcomm : zmodTwoJRep (Fin 2) (ZMod 5) p₁.2 * CHTGroup.ofGL p₂.1.1 =
        CHTGroup.ofGL p₂.1.1 * zmodTwoJRep (Fin 2) (ZMod 5) p₁.2 := by
      rw [zmodTwoJRep_apply]
      split_ifs
      · rw [one_mul, mul_one]
      · exact CHTGroup.ext (by simp [glInvTranspose_dihedralSubgroupModFive]) (by simp) rfl
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    calc CHTGroup.ofGL p₁.1.1 * CHTGroup.ofGL p₂.1.1 *
          (zmodTwoJRep (Fin 2) (ZMod 5) p₁.2 * zmodTwoJRep (Fin 2) (ZMod 5) p₂.2)
        = CHTGroup.ofGL p₁.1.1 *
          (CHTGroup.ofGL p₂.1.1 * zmodTwoJRep (Fin 2) (ZMod 5) p₁.2) *
          zmodTwoJRep (Fin 2) (ZMod 5) p₂.2 := by simp only [mul_assoc]
      _ = (CHTGroup.ofGL p₁.1.1 * zmodTwoJRep (Fin 2) (ZMod 5) p₁.2) *
          (CHTGroup.ofGL p₂.1.1 * zmodTwoJRep (Fin 2) (ZMod 5) p₂.2) := by
          rw [← hcomm]
          simp only [mul_assoc]

private theorem isAdequateRep_of_equiv_dihedralModFive {H : Type*} [Group H]
    (e : dihedralSubgroupModFive ≃ H) (ρ : H →* GeneralLinearGroup (Fin 2) (ZMod 5))
    (hρ : ∀ g : dihedralSubgroupModFive, ρ (e g) = dihedralSubgroupModFive.subtype g) :
    IsAdequateRep ρ := by
  let _ : Fintype dihedralSubgroupModFive := Fintype.ofFinite dihedralSubgroupModFive
  let _ : Fintype H := Fintype.ofEquiv dihedralSubgroupModFive e
  have hcard : Fintype.card H = 8 := by
    rw [← Fintype.card_congr e, Fintype.card_eq_nat_card, card_dihedralSubgroupModFive]
  have hunit : IsUnit (Fintype.card H : ZMod 5) := by
    rw [hcard]
    exact isUnit_iff_ne_zero.mpr (fun h ↦ by cases h)
  refine isAdequateRep_of_coprime_card_and_semisimple_span hunit ?_
  have hset : {M : Matrix (Fin 2) (Fin 2) (ZMod 5) |
        ∃ h : H, IsSplitSemisimpleMatrix (ρ h).val ∧ M = (ρ h).val} =
      {M : Matrix (Fin 2) (Fin 2) (ZMod 5) | ∃ g : dihedralSubgroupModFive,
        IsSplitSemisimpleMatrix (dihedralSubgroupModFive.subtype g).val ∧
          M = (dihedralSubgroupModFive.subtype g).val} := by
    ext M
    refine ⟨fun ⟨h, hss, hM⟩ ↦ ?_, fun ⟨g, hss, hM⟩ ↦ ?_⟩
    · have heq : ρ h = dihedralSubgroupModFive.subtype (e.symm h) := by
        rw [← hρ (e.symm h), e.apply_symm_apply]
      rw [heq] at hss hM
      exact ⟨e.symm h, hss, hM⟩
    · rw [← hρ g] at hss hM
      exact ⟨e g, hss, hM⟩
  rw [hset]
  exact isAdequateRep_dihedralSubgroupModFive.semisimple_span_eq_top
/-- **Concrete Producer 2 (`PolarizedAdequateRep`)**: small-image dihedral polarized representation
$D_8 \times (\mathbb{Z}/2\mathbb{Z}) \to \mathcal{G}_2(\mathbb{F}_5)$. -/
@[expose] def dihedralModFivePolarizedAdequateRep :
    PolarizedAdequateRep (dihedralSubgroupModFive × Multiplicative (ZMod 2)) (Fin 2) (ZMod 5) where
  r₀ := dihedralModFivePolarizedRep
  nonempty_dim := inferInstance
  two_ne_zero := fun h ↦ by cases h
  adequateEven :=
    { subgroup := ⊤
      isAdequate := by
        let Htop := (⊤ : Subgroup (evenSubgroup dihedralModFivePolarizedRep))
        let e : dihedralSubgroupModFive ≃ Htop :=
          { toFun := fun g ↦ ⟨⟨(g, 1), by simp [dihedralModFivePolarizedRep]⟩, trivial⟩
            invFun := fun x ↦ x.1.1.1
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨⟨g, z⟩, hz⟩, _⟩ ↦ by
              by_cases hz1 : z = 1
              · subst hz1
                rfl
              · have h0 : Multiplicative.toAdd z ≠ 0 :=
                  fun h ↦ hz1 (Multiplicative.toAdd.injective h)
                have hpar : (dihedralModFivePolarizedRep (g, z)).parity = false :=
                  mem_evenSubgroup_iff.mp hz
                change (CHTGroup.ofGL g.1 * zmodTwoJRep (Fin 2) (ZMod 5) z).parity = false at hpar
                rw [zmodTwoJRep_apply] at hpar
                simp only [h0, ↓reduceIte, CHTGroup.mul_parity, CHTGroup.ofGL_parity,
                  CHTGroup.jElem_parity, Bool.false_bne] at hpar
                exact Bool.noConfusion hpar }
        exact isAdequateRep_of_equiv_dihedralModFive e
          ((evenRep dihedralModFivePolarizedRep).comp Htop.subtype) fun g ↦ by
          change (CHTGroup.ofGL g.1 * zmodTwoJRep (Fin 2) (ZMod 5) 1).mat = g.1
          rw [map_one, mul_one, CHTGroup.ofGL_mat] }
  oddElem := (1, Multiplicative.ofAdd 1)
  oddElem_parity := by
    change (CHTGroup.ofGL 1 * zmodTwoJRep (Fin 2) (ZMod 5) (Multiplicative.ofAdd 1)).parity = true
    rw [map_one, one_mul, zmodTwoJRep_ofAdd_one, CHTGroup.jElem_parity]
/-- Parametric `KisinFramedPatchingBalance` for any field `k` (`(2 : k) ≠ 0`) and rank `n ≥ 1` at
`S = Sp = {true}`, `dLoc = 1`, `gGlob = 0`, `q = 1 + n * (n - 1) / 2`. -/
@[expose] noncomputable def trivialRankKisinBalance (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ)
    (hn : 0 < n) :
    KisinFramedPatchingBalance k n Bool
      (fun _ ↦ LinearMap.ker (trivialInvariantsComparisonMap k n 1))
      (fun _ ↦ Matrix (Fin n) (Fin n) k) (fun _ ↦ StdHodgeQuot k n 1)
      (fun _ ↦ (Matrix (Fin n) (Fin n) k × StdHodgeQuot k n 1) ⧸
        LinearMap.range (trivialInvariantsComparisonMap k n 1)) where
  two_ne_zero := h2
  rank_pos := hn
  S := {true}
  nonempty_S := Finset.singleton_nonempty true
  Sp := {true}
  Sp_subset_S := Finset.Subset.refl _
  dLoc _ := 1
  crisComplex _ := trivialInvariantsCrystallineComplex k n 1
  h0_le_sq _ := by
    rw [finrank_h0_trivialInvariantsCrystallineComplex]
    exact Nat.zero_le _
  q := 1 + n * (n - 1) / 2
  gGlob := 0
  dReal := 1
  degree_sum_eq := by simp
  generator_balance := by simp
/-- **Concrete Producer 1 (`KisinFramedPatchingBalance`)**: rank-`2` over `ZMod 5` (`g_∞ = 5`). -/
@[expose] noncomputable def rankTwoModFiveKisinBalance :=
  trivialRankKisinBalance (ZMod 5) (fun h ↦ by cases h) 2
    Nat.zero_lt_two
/-- **Concrete Producer 2 (`KisinFramedPatchingBalance`)**: rank-`3` over `ℚ` across `S = {0, 1}`,
`Sp = {0}`, `dLoc 0 = 2`, scalar invariants $\dim H^0 = 1$, `q = 8`, `gGlob = 1`, `g_∞ = 25`. -/
@[expose] noncomputable def rankThreeRatKisinBalance :
    KisinFramedPatchingBalance ℚ 3 (Fin 2)
      (fun _ ↦ LinearMap.ker (scalarInvariantsComparisonMap ℚ 2 2))
      (fun _ ↦ Matrix (Fin 3) (Fin 3) ℚ) (fun _ ↦ StdHodgeQuot ℚ 3 2)
      (fun _ ↦ (Matrix (Fin 3) (Fin 3) ℚ × StdHodgeQuot ℚ 3 2) ⧸
        LinearMap.range (scalarInvariantsComparisonMap ℚ 2 2)) where
  two_ne_zero := two_ne_zero
  rank_pos := by omega
  S := {0, 1}
  nonempty_S := ⟨0, by simp⟩
  Sp := {0}
  Sp_subset_S := Finset.singleton_subset_iff.mpr (by simp)
  dLoc _ := 2
  crisComplex _ := scalarInvariantsCrystallineComplex ℚ 2 2
  h0_le_sq _ := by
    rw [finrank_h0_scalarInvariantsCrystallineComplex]
    omega
  q := 8
  gGlob := 1
  dReal := 2
  degree_sum_eq := by simp
  generator_balance := by simp
/-- **Concrete Producer 3 (`KisinFramedPatchingBalance`)**: rank-`1` over `ℚ` (`g_∞ = 1`). -/
@[expose] noncomputable def rankOneRatKisinBalance :=
  trivialRankKisinBalance ℚ two_ne_zero 1 Nat.one_pos
/-- Two-copy signed pairing on `ZMod 5` indexed by `Fin 2 × Bool`. -/
@[expose] def twoCopySignedZModFivePairing (p : Fin 2 × Bool) :
    ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 :=
  if p.2 then LinearMap.mul (ZMod 5) (ZMod 5) else -LinearMap.mul (ZMod 5) (ZMod 5)
/-- Coordinate localization `(Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5`. -/
@[expose] def twoCopyLocModFive (p : Fin 2 × Bool) : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
  LinearMap.proj p.1
/-- `{(0, true), (1, true)}` is a `2`-element `IsTaylorWilesKillSet` over `ZMod 5`. -/
theorem isTaylorWilesKillSet_twoCopyModFive :
    IsTaylorWilesKillSet twoCopySignedZModFivePairing twoCopyLocModFive twoCopyLocModFive
      (NumberTheory.strictSelmerStructure :
        NumberTheory.LinearSelmerStructure (ZMod 5) (fun _ : Fin 2 × Bool ↦ ZMod 5))
      ({(0, true), (1, true)} : Finset (Fin 2 × Bool)) := by
  rw [isTaylorWilesKillSet_iff]
  refine ⟨fun x y ↦ ⟨Set.toFinite _, ?_⟩, fun p _ z hz ↦ ?_, fun ψ _ hvan ↦ ?_⟩
  · rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [twoCopySignedZModFivePairing, twoCopyLocModFive]
  · have h1 := hz 1
    rcases p with ⟨_, b⟩
    cases b
    · simpa [twoCopySignedZModFivePairing] using h1
    · simpa [twoCopySignedZModFivePairing] using h1
  · ext i
    fin_cases i
    · exact hvan (0, true) (by simp)
    · exact hvan (1, true) (by simp)
/-- `5`-adic `PatchedArtinianTower` over `MvPowerSeries (Fin 5) ℤ`. -/
@[expose] noncomputable def padicFiveDimFivePatchedTower :
    PatchedArtinianTower (MvPowerSeries (Fin 5) ℤ)
      (fun M ↦ ZMod (5 ^ (M + 1))) (fun M ↦ ZMod (5 ^ (M + 1))) where
  ringProj M := ZMod.castHom (pow_dvd_pow_succ_nat 5 M) (ZMod (5 ^ (M + 1)))
  modProj M := (ZMod.castHom (pow_dvd_pow_succ_nat 5 M) (ZMod (5 ^ (M + 1)))).toAddMonoidHom
  modProj_smul M a m := map_mul (ZMod.castHom (pow_dvd_pow_succ_nat 5 M) (ZMod (5 ^ (M + 1)))) a m
  approxHom _N M := (Int.castRingHom (ZMod (5 ^ (M + 1)))).comp MvPowerSeries.constantCoeff
  approxHom_compat _N M _hN := RingHom.ext fun _ ↦ by simp
/-- Parametric rank-`d` minimal $D_8 \times (\mathbb{Z}/2\mathbb{Z}) \to
\mathcal{G}_2(\mathbb{F}_5)$ `TaylorWilesKisinModule` over `ℤ` (`0 < d`). -/
@[expose] noncomputable def minimalDihedralModFiveTWKModuleOfRank (d : ℕ) (hd : 0 < d) :
    TaylorWilesKisinModule ℤ
      (Γ := dihedralSubgroupModFive × Multiplicative (ZMod 2)) (k := ZMod 5)
      (n := 2) (diamondVars := 5) (V_ram := Bool)
      (H0 := fun _ ↦ LinearMap.ker (trivialInvariantsComparisonMap (ZMod 5) 2 1))
      (Dcris := fun _ ↦ Matrix (Fin 2) (Fin 2) (ZMod 5))
      (HdRMod := fun _ ↦ StdHodgeQuot (ZMod 5) 2 1)
      (H1f := fun _ ↦ (Matrix (Fin 2) (Fin 2) (ZMod 5) × StdHodgeQuot (ZMod 5) 2 1) ⧸
        LinearMap.range (trivialInvariantsComparisonMap (ZMod 5) 2 1))
      (A_quot := fun M ↦ ZMod (5 ^ (M + 1))) (H_quot := fun M ↦ ZMod (5 ^ (M + 1)))
      (MvPowerSeries (Fin 5) ℤ) ℤ ℤ (Fin d → MvPowerSeries (Fin 5) ℤ) (Fin d → ℤ)
      twoCopySignedZModFivePairing twoCopyLocModFive twoCopyLocModFive
      NumberTheory.strictSelmerStructure where
  polCtx := dihedralModFivePolarizedAdequateRep
  kisinBalance := rankTwoModFiveKisinBalance
  vars_eq := rfl
  auxSet _ := {(0, true), (1, true)}
  auxSet_card _ := Finset.card_pair (by simp)
  auxSet_kill _ := isTaylorWilesKillSet_twoCopyModFive
  ultrafilter := canonicalNonprincipalNatUltrafilter
  isNonprincipal := isNonprincipalNatUltrafilter_canonical
  artinianTower := padicFiveDimFivePatchedTower
  diamondMod := stdPowerSeriesDiamondModule 5 d hd
/-- **Concrete Producer 1 (`TaylorWilesKisinModule`)**: minimal rank-`1` $D_8 \times
(\mathbb{Z}/2\mathbb{Z}) \to \mathcal{G}_2(\mathbb{F}_5)$ system (`g_∞ = 5`). -/
@[expose] noncomputable def minimalDihedralModFiveTWKModule :=
  minimalDihedralModFiveTWKModuleOfRank 1 Nat.one_pos
/-- **Concrete Producer 2 (`TaylorWilesKisinModule`)**: higher-multiplicity rank-`2` $D_8 \times
(\mathbb{Z}/2\mathbb{Z}) \to \mathcal{G}_2(\mathbb{F}_5)$ system (`M_∞ = S_5^2`). -/
@[expose] noncomputable def higherRankDihedralModFiveTWKModule :=
  minimalDihedralModFiveTWKModuleOfRank 2 Nat.zero_lt_two
/-- `2`-adic `PatchedArtinianTower` over `DualNumber (MvPowerSeries (Fin 1) ℤ)`. -/
@[expose] noncomputable def dualNumberTwoAdicPatchedTower :
    PatchedArtinianTower (DualNumber (MvPowerSeries (Fin 1) ℤ))
      (fun M ↦ ZMod (2 ^ (M + 1))) (fun M ↦ ZMod (2 ^ (M + 1))) where
  ringProj M := ZMod.castHom (pow_dvd_pow_succ_nat 2 M) (ZMod (2 ^ (M + 1)))
  modProj M := (ZMod.castHom (pow_dvd_pow_succ_nat 2 M) (ZMod (2 ^ (M + 1)))).toAddMonoidHom
  modProj_smul M a m := map_mul (ZMod.castHom (pow_dvd_pow_succ_nat 2 M) (ZMod (2 ^ (M + 1)))) a m
  approxHom _N M :=
    ((Int.castRingHom (ZMod (2 ^ (M + 1)))).comp MvPowerSeries.constantCoeff).comp
      (TrivSqZeroExt.fstHom (MvPowerSeries (Fin 1) ℤ) (MvPowerSeries (Fin 1) ℤ)
        (MvPowerSeries (Fin 1) ℤ)).toRingHom
  approxHom_compat _N M _hN := RingHom.ext fun _ ↦ by simp
/-- **Concrete Producer 3 (`TaylorWilesKisinModule`)**: non-minimal, non-reduced Kisin patching
system with `R_inf = (ℤ⟦y₀⟧)[ε]`, `R₀ = ℤ[ε]`, and `T₀ = ℤ`. -/
@[expose] noncomputable def nonMinimalDualNumberTWKModule :
    TaylorWilesKisinModule ℤ
      (Γ := Multiplicative (ZMod 2)) (k := ℚ) (n := 1) (diamondVars := 1) (V_ram := Bool)
      (H0 := fun _ ↦ LinearMap.ker (trivialInvariantsComparisonMap ℚ 1 1))
      (Dcris := fun _ ↦ Matrix (Fin 1) (Fin 1) ℚ) (HdRMod := fun _ ↦ StdHodgeQuot ℚ 1 1)
      (H1f := fun _ ↦ (Matrix (Fin 1) (Fin 1) ℚ × StdHodgeQuot ℚ 1 1) ⧸
        LinearMap.range (trivialInvariantsComparisonMap ℚ 1 1))
      (A_quot := fun M ↦ ZMod (2 ^ (M + 1))) (H_quot := fun M ↦ ZMod (2 ^ (M + 1)))
      (DualNumber (MvPowerSeries (Fin 1) ℤ)) (DualNumber ℤ) ℤ nonMinimalEpsIdeal ℤ
      hyperbolicRatPairing (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id)
      firstCoordRatSelmer where
  polCtx := unitRankOnePolarizedAdequateRepRat
  kisinBalance := rankOneRatKisinBalance
  vars_eq := rfl
  auxSet _ := {true}
  auxSet_card _ := rfl
  auxSet_kill _ := isTaylorWilesKillSet_hyperbolicRat
  ultrafilter := canonicalNonprincipalNatUltrafilter
  isNonprincipal := isNonprincipalNatUltrafilter_canonical
  artinianTower := dualNumberTwoAdicPatchedTower
  diamondMod := nonMinimalDualNumberDiamondModule
/-- Joint concrete verification on `minimalDihedralModFiveTWKModule` across all five sub-pillars. -/
theorem minimalDihedralModFiveTWKModule_verified :
    PolarizedCentralizerTrivial minimalDihedralModFiveTWKModule.polCtx.r₀ ∧
      rankTwoModFiveKisinBalance.localFramedRelDim + rankTwoModFiveKisinBalance.gGlob = 5 ∧
      rankTwoModFiveKisinBalance.diamondPatchingVars = 5 ∧
      (∀ N : ℕ, NumberTheory.selmerModule twoCopyLocModFive
        (NumberTheory.dualSelmerStructure twoCopySignedZModFivePairing
          (NumberTheory.strictSelmerStructure.relax
            (minimalDihedralModFiveTWKModule.auxSet N : Set (Fin 2 × Bool)))) = ⊥) ∧
      Module.Free ℤ ℤ ∧
      Nonempty (Localization.Away (algebraMap ℤ ℤ 5) ≃ₐ[ℤ]
        Localization.Away (algebraMap ℤ ℤ 5)) := by
  have hsurj : Function.Surjective minimalDihedralModFiveTWKModule.diamondMod.ιS :=
    Function.surjective_id
  have hann : Module.annihilator (MvPowerSeries (Fin 5) ℤ) (Fin 1 → MvPowerSeries (Fin 5) ℤ) ≤
      nilradical (MvPowerSeries (Fin 5) ℤ) := by
    rw [minimalDihedralModFiveTWKModule.diamondMod.annihilator_eq_bot_of_surjective hsurj]
    exact bot_le
  refine ⟨minimalDihedralModFiveTWKModule.polCtx.polarizedCentralizerTrivial, ?_,
    rfl, minimalDihedralModFiveTWKModule.dualSelmer_relax_eq_bot,
    (minimalDihedralModFiveTWKModule.minimalModuleFree hsurj).1,
    ⟨minimalDihedralModFiveTWKModule.awayPatchingAlgEquivOfIsReduced hann 5⟩⟩
  rw [rankTwoModFiveKisinBalance.patchedRelDim_eq_diamondVars]
  rfl
/-- **Sharpness Counterexample 1a (`\label{prop:twp_sharpness_counterexamples}`)**: in
`nonMinimalDualNumberTWKModule`, reduced quotients are isomorphic to `ℤ` and `ℤ[1/5]`, yet neither
`φ₀` nor `awayPatchingAlgHom 5` is injective (`¬ IsReduced R₀[1/5]`). -/
theorem not_injective_φ₀_nonMinimalDualNumberTWKModule :
    Nonempty ((DualNumber ℤ ⧸ nilradical (DualNumber ℤ)) ≃ₐ[ℤ] ℤ) ∧
      Nonempty ((Localization.Away (algebraMap ℤ (DualNumber ℤ) 5) ⧸
        nilradical (Localization.Away (algebraMap ℤ (DualNumber ℤ) 5))) ≃ₐ[ℤ]
        Localization.Away (algebraMap ℤ ℤ 5)) ∧
      ¬ Function.Injective nonMinimalDualNumberTWKModule.diamondMod.φ₀ ∧
      ¬ IsReduced (Localization.Away (algebraMap ℤ (DualNumber ℤ) 5)) ∧
      ¬ Function.Injective (nonMinimalDualNumberTWKModule.awayPatchingAlgHom 5) := by
  have hann := nonMinimalDualNumberDiamondModule_annihilator_le_nilradical
  have hnot_inj : ¬ Function.Injective nonMinimalDualNumberTWKModule.diamondMod.φ₀ := by
    intro hinj
    have heq : nonMinimalDualNumberTWKModule.diamondMod.φ₀ (TrivSqZeroExt.inr 1) =
        nonMinimalDualNumberTWKModule.diamondMod.φ₀ 0 := by
      rw [map_zero]
      rfl
    exact one_ne_zero (congrArg TrivSqZeroExt.snd (hinj heq))
  let a : DualNumber ℤ := algebraMap ℤ (DualNumber ℤ) 5
  let ε : DualNumber ℤ := TrivSqZeroExt.inr 1
  have hε_sq : ε ^ 2 = 0 := by
    rw [sq]
    exact TrivSqZeroExt.ext (by simp [ε]) (by simp [ε])
  have hε_loc_ne : algebraMap (DualNumber ℤ) (Localization.Away a) ε ≠ 0 := by
    intro h0
    have h0' : algebraMap (DualNumber ℤ) (Localization.Away a) ε =
        algebraMap (DualNumber ℤ) (Localization.Away a) 0 := by rw [h0, map_zero]
    obtain ⟨s, hs⟩ := IsLocalization.Away.exists_of_eq a h0'
    rw [mul_zero] at hs
    have hfst_pow : (a ^ s).fst = (5 : ℤ) ^ s := by
      rw [TrivSqZeroExt.fst_pow]
      rfl
    have hsnd : (a ^ s * ε).snd = (5 : ℤ) ^ s := by simp [ε, hfst_pow]
    have hzero : (5 : ℤ) ^ s = 0 := by
      rw [← hsnd, hs]
      rfl
    exact pow_ne_zero s (by omega) hzero
  have hnot_red : ¬ IsReduced (Localization.Away a) := by
    intro _
    refine hε_loc_ne (eq_zero_of_pow_eq_zero (n := 2) ?_)
    rw [← map_pow, hε_sq, map_zero]
  have hnot_away_inj :
      ¬ Function.Injective (nonMinimalDualNumberTWKModule.awayPatchingAlgHom 5) := by
    intro hinj
    apply hε_loc_ne
    apply hinj
    rw [map_zero, nonMinimalDualNumberTWKModule.awayPatchingAlgHom_algebraMap]
    change algebraMap ℤ (Localization.Away (algebraMap ℤ ℤ 5)) 0 = 0
    exact map_zero _
  exact ⟨⟨nonMinimalDualNumberTWKModule.nonMinimalReducedAlgEquiv hann⟩,
    ⟨nonMinimalDualNumberTWKModule.awayReducedAlgEquiv hann 5⟩,
    hnot_inj, hnot_red, hnot_away_inj⟩
/-- Quotient `ℤ`-algebra `ℤ ⧸ Ideal.span {2}` modeling residual $2$-torsion nilpotents. -/
abbrev ZModTwoQuot : Type :=
  ℤ ⧸ Ideal.span {(2 : ℤ)}

private theorem one_ne_zero_zModTwoQuot : (1 : ZModTwoQuot) ≠ 0 := by
  intro h10
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h10)
  omega

/-- **Sharpness Counterexample 1b (`\label{prop:twp_sharpness_counterexamples}`)**: for the
$2$-torsion nilpotent ring `R₀ = TrivSqZeroExt ℤ ZModTwoQuot`, `R₀` is not reduced and
`fstHom : R₀ →ₐ[ℤ] ℤ` is not injective prior to inverting `ϖ = 2`, whereas inverting `ϖ = 2`
annihilates `nilradical R₀` (`IsReduced R₀[1/2]`) and induces `R₀[1/2] ≃ₐ[ℤ] ℤ[1/2]`. -/
theorem not_injective_fstHom_and_away_iso_twoTorsion :
    ¬ IsReduced (TrivSqZeroExt ℤ ZModTwoQuot) ∧
      ¬ Function.Injective (TrivSqZeroExt.fstHom ℤ ℤ ZModTwoQuot) ∧
      IsReduced (Localization.Away (algebraMap ℤ (TrivSqZeroExt ℤ ZModTwoQuot) 2)) ∧
      Nonempty (Localization.Away (algebraMap ℤ (TrivSqZeroExt ℤ ZModTwoQuot) 2) ≃ₐ[ℤ]
        Localization.Away (algebraMap ℤ ℤ 2)) := by
  let φ₀ : TrivSqZeroExt ℤ ZModTwoQuot →ₐ[ℤ] ℤ := TrivSqZeroExt.fstHom ℤ ℤ ZModTwoQuot
  have hsurj : Function.Surjective φ₀ := fun c ↦ ⟨TrivSqZeroExt.inl c, rfl⟩
  have hker : RingHom.ker φ₀.toRingHom ≤ nilradical (TrivSqZeroExt ℤ ZModTwoQuot) := by
    intro r hr
    have hrfst : r.fst = 0 := hr
    refine ⟨2, ?_⟩
    rw [sq]
    exact TrivSqZeroExt.ext (by simp [hrfst]) (by simp [hrfst])
  have htors : ∀ r ∈ nilradical (TrivSqZeroExt ℤ ZModTwoQuot),
      ∃ t : ℕ, (algebraMap ℤ (TrivSqZeroExt ℤ ZModTwoQuot) 2) ^ t * r = 0 := by
    intro r ⟨k, hk⟩
    have hrfst : r.fst = 0 := eq_zero_of_pow_eq_zero (by simpa using congrArg TrivSqZeroExt.fst hk)
    refine ⟨1, ?_⟩
    rw [pow_one, ← Algebra.smul_def]
    refine TrivSqZeroExt.ext (by simp [hrfst]) ?_
    obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective r.snd
    have h2smul : (2 : ℤ) • r.snd = 0 := by
      rw [← hm]
      have h11 : ((1 : ℤ) + 1) • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) m =
          Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (2 * m) := by
        rw [add_smul, one_smul, ← map_add]
        exact congrArg _ (by ring)
      exact h11.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨m, rfl⟩))
    rw [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_zero]
    exact h2smul
  have hnot_red : ¬ IsReduced (TrivSqZeroExt ℤ ZModTwoQuot) := by
    intro _
    have hsq : (TrivSqZeroExt.inr (1 : ZModTwoQuot) : TrivSqZeroExt ℤ ZModTwoQuot) ^ 2 = 0 := by
      rw [sq]
      exact TrivSqZeroExt.ext rfl (by simp)
    exact one_ne_zero_zModTwoQuot (congrArg TrivSqZeroExt.snd (eq_zero_of_pow_eq_zero hsq))
  have hnot_inj : ¬ Function.Injective φ₀ := by
    intro hinj
    have heq : φ₀ (TrivSqZeroExt.inr 1) = φ₀ 0 := by
      rw [map_zero]
      rfl
    exact one_ne_zero_zModTwoQuot (congrArg TrivSqZeroExt.snd (hinj heq))
  exact ⟨hnot_red, hnot_inj,
    isReduced_localizationAway_of_pow_torsion_nilradical 2 htors,
    ⟨awayLiftAlgEquivOfPowTorsionNilradical φ₀ hsurj hker 2 htors⟩⟩
/-- Purely even polarized dihedral representation omitting any odd-parity involution. -/
@[expose] def evenOnlyDihedralModFivePolarizedRep :
    dihedralSubgroupModFive →* CHTGroup (Fin 2) (ZMod 5) :=
  CHTGroup.ofGL.comp dihedralSubgroupModFive.subtype
/-- **Sharpness Counterexample 2 (`\label{prop:twp_sharpness_counterexamples}`)**: on
`evenOnlyDihedralModFivePolarizedRep`, `(2 : ZMod 5) ≠ 0` and `evenRep` is Thorne-adequate, yet
omitting the odd element (`parity = false` everywhere) breaks `PolarizedCentralizerTrivial`. -/
theorem adequate_evenRep_and_not_polarizedCentralizerTrivial_evenOnly :
    (2 : ZMod 5) ≠ 0 ∧
      IsAdequateRep (evenRep evenOnlyDihedralModFivePolarizedRep) ∧
      (∀ γ : dihedralSubgroupModFive, (evenOnlyDihedralModFivePolarizedRep γ).parity = false) ∧
      ¬ PolarizedCentralizerTrivial evenOnlyDihedralModFivePolarizedRep := by
  let e : dihedralSubgroupModFive ≃ evenSubgroup evenOnlyDihedralModFivePolarizedRep :=
    { toFun := fun g ↦ ⟨g, rfl⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hadq : IsAdequateRep (evenRep evenOnlyDihedralModFivePolarizedRep) :=
    isAdequateRep_of_equiv_dihedralModFive e (evenRep evenOnlyDihedralModFivePolarizedRep)
      fun _ ↦ rfl
  refine ⟨(fun h ↦ by cases h), hadq, fun _ ↦ rfl, fun htriv ↦ ?_⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 0 :=
    htriv 1 fun γ ↦ by
      rw [evenOnlyDihedralModFivePolarizedRep, MonoidHom.comp_apply,
        chtAdjointAction_of_parity_false rfl, CHTGroup.ofGL_mat, Matrix.mul_one, Units.mul_inv]
  exact one_ne_zero (congrFun (congrFun h1 0) 0)

end ConcreteWitnessesAndSharpness
end PaperLib.GaloisDeformation
