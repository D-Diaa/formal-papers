module

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.GroupTheory.Subgroup.BooleanAlgebra
public import PaperLib.RepresentationTheory.Character.GroupFourier
public import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition

import PaperLib.RepresentationTheory.CharacterTable.RationalCharacter
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.RepresentationTheory.CharacterTable.Galois

/-!
# Spectral Theory of Conjugation-Invariant Cayley Matrices and Integral Cayley Sets

This module develops the representation-theoretic spectral decomposition of conjugation-invariant
Cayley color digraph adjacency matrices `TauCeti.rightWalkMatrix α` on finite groups (the
Foster–Kriloff / Schulman / Babai theorem), complex-conjugate closure of irreducible characters,
the bridge to `Digraph.cayley`, algebraic integrality of integer-weighted Cayley eigenvalues,
cyclotomic Galois power-map actions on finite-order elements, and **Godsil–Spiga's theorem**
characterizing integral normal simple Cayley graphs via `Subgroup.booleanClosure`, all proved under
standard Lean axioms.

## Main definitions

- `PaperLib.CayleySpectrum.cayleyColorEigenvalue`: normalized Fourier–character eigenvalue
  $\lambda_i(\alpha) = \frac{1}{\chi_i(1)} \sum_{x \in G} \alpha(x)\,\chi_i(x)$ attached to a
  weight function $\alpha : G \to \mathbb{C}$ and irreducible character index $i$.

## Main results

- `PaperLib.Representation.isIrreducible_dual`,
  `PaperLib.CayleySpectrum.exists_irreducibleCharacter_eq_star`: irreducibility of the
  contragredient dual representation and complex-conjugate closure of complex irreducible
  characters.
- `PaperLib.CayleySpectrum.rightWalkMatrix_monoidAlgebra_mul`,
  `PaperLib.CayleySpectrum.rightWalkMatrix_of_isConjInvariant_eq_sum_idempotent`,
  `PaperLib.CayleySpectrum.orthogonal_idempotents_rightWalkMatrix`,
  `PaperLib.CayleySpectrum.charpoly_rightWalkMatrix_of_isConjInvariant`,
  `PaperLib.CayleySpectrum.roots_charpoly_rightWalkMatrix_of_isConjInvariant`,
  `PaperLib.CayleySpectrum.mem_roots_charpoly_rightWalkMatrix_iff_of_isConjInvariant`,
  `PaperLib.CayleySpectrum.spectrum_rightWalkMatrix_of_isConjInvariant`,
  `PaperLib.Digraph.adjMatrix_cayley_eq_rightWalkMatrix_of_isConjInvariant`: idempotent
  diagonalization and exact characteristic polynomial $\prod_i (X - \lambda_i(\alpha))^{d_i^2}$ of
  conjugation-invariant Cayley color matrices and normal Cayley digraphs.
- `PaperLib.Matrix.isIntegral_of_mem_roots_charpoly_intMatrix`,
  `PaperLib.CayleySpectrum.isIntegral_cayleyColorEigenvalue_of_range_int`,
  `PaperLib.CayleySpectrum.exists_coprime_card_modEq_orderOf`,
  `PaperLib.IsPrimitiveRoot.exists_algEquiv_cyclotomic_char_pow`: algebraic integrality of
  integer-matrix roots and integer-weighted Cayley eigenvalues, plus cyclotomic Galois power-map
  lifting.
- `PaperLib.CayleySpectrum.isIntegral_cayleyColorEigenvalue_iff_mem_booleanClosure`,
  `PaperLib.CayleySpectrum.isIntegral_rightWalkMatrix_indicator_iff_mem_booleanClosure`,
  `PaperLib.Digraph.isIntegral_cayley_iff_mem_booleanClosure`: **Godsil–Spiga's theorem**
  asserting that for any conjugation-invariant subset $S \subseteq G$, all eigenvalues of the
  Cayley matrix are integers if and only if $S \in \mathrm{Subgroup.booleanClosure}\,G$.
- `PaperLib.DihedralGroup.isIntegral_cayley_r_one_three`,
  `PaperLib.Digraph.not_isIntegral_cayley_multiplicative_zmod_five`: positive non-abelian
  example in `DihedralGroup 3` and negative example in `Multiplicative (ZMod 5)`.

## References

- L. Babai, *Spectra of Cayley graphs*, J. Combin. Theory Ser. B **27** (1979), 180–189,
  doi:10.1016/0095-8956(79)90079-0.
- W. G. Bridges and R. A. Mena, *Rational $G$-matrices with rational eigenvalues*,
  J. Combin. Theory Ser. A **32** (1982), 264–280, doi:10.1016/0097-3165(82)90026-7.
- R. C. Alperin and B. L. Peterson, *Integral Sets and Cayley Graphs of Finite Groups*,
  Electron. J. Combin. **19** (2012), no. 1, #P44, doi:10.37236/2053.
- A. Ahmady, J. P. Bell, and B. Mohar, *Integral Cayley Graphs and Groups*,
  SIAM J. Discrete Math. **28** (2014), 685–701, doi:10.1137/130925487, arXiv:1307.6155.
- X. Liu and S. Zhou, *Eigenvalues of Cayley Graphs*,
  Electron. J. Combin. **29** (2022), no. 2, #P2.9, doi:10.37236/8569, arXiv:1809.09829.
- C. Godsil and P. Spiga, *Integral normal Cayley graphs*,
  J. Algebraic Combin. **61** (2025), doi:10.1007/s10801-025-01433-3.
-/

public section

open scoped BigOperators Matrix MonoidAlgebra Polynomial

namespace PaperLib

/-! ### 1. Cayley Color Eigenvalues and Dual Character Conjugates -/

namespace Representation

section DualIrreducible

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- **Dual irreducibility**: if a finite-dimensional representation $\rho$ of a group $G$ over a
field $k$ is irreducible, then its contragredient dual representation $\rho^*$ is also
irreducible. -/
theorem isIrreducible_dual [FiniteDimensional k V]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) :
    ρ.dual.IsIrreducible := by
  have : Nontrivial V := _root_.Representation.IsIrreducible.nontrivial hρ
  have : Nontrivial (Module.Dual k V) :=
    (Module.Free.chooseBasis k V).toDualEquiv.symm.toEquiv.nontrivial
  refine ⟨fun U ↦ ?_⟩
  let W : _root_.Subrepresentation ρ :=
    { toSubmodule := U.toSubmodule.dualCoannihilator
      apply_mem_toSubmodule g v hv := by
        rw [Submodule.mem_dualCoannihilator] at hv ⊢
        intro φ hφ
        have hmem : ρ.dual g⁻¹ φ ∈ U.toSubmodule := U.apply_mem_toSubmodule g⁻¹ hφ
        simpa [_root_.Representation.dual_apply, Module.Dual.transpose_apply] using
          hv (ρ.dual g⁻¹ φ) hmem }
  have hW : W = ⊥ ∨ W = ⊤ := eq_bot_or_eq_top W
  rcases hW with hbot | htop
  · refine Or.inr (_root_.Subrepresentation.toSubmodule_injective ?_)
    have hbot' : U.toSubmodule.dualCoannihilator = ⊥ :=
      (congrArg _root_.Subrepresentation.toSubmodule hbot).trans
        _root_.Subrepresentation.toSubmodule_bot
    have htop' : (U.toSubmodule.dualCoannihilator).dualAnnihilator = ⊤ := by
      rw [hbot', Submodule.dualAnnihilator_bot]
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at htop'
    exact htop'.trans _root_.Subrepresentation.toSubmodule_top.symm
  · refine Or.inl (_root_.Subrepresentation.toSubmodule_injective ?_)
    have htop' : U.toSubmodule.dualCoannihilator = ⊤ :=
      (congrArg _root_.Subrepresentation.toSubmodule htop).trans
        _root_.Subrepresentation.toSubmodule_top
    rw [_root_.Subrepresentation.toSubmodule_bot]
    ext φ
    refine ⟨fun hφ ↦ ?_, fun hφ ↦ hφ.symm ▸ U.toSubmodule.zero_mem⟩
    ext v
    have hv : v ∈ U.toSubmodule.dualCoannihilator := htop' ▸ Submodule.mem_top
    exact (Submodule.mem_dualCoannihilator v).mp hv φ hφ

end DualIrreducible

end Representation

namespace CayleySpectrum

open TauCeti

section ConjugateCharacter

variable {G : Type*} [Group G] [Finite G]

/-- **Conjugate-character closure**: for every irreducible complex character $\chi_j$ of a finite
group $G$, its pointwise complex conjugate $\overline{\chi_j}$ is also an irreducible character
$\chi_k$ of the same degree. -/
theorem exists_irreducibleCharacter_eq_star (j : Fin (Nat.card (ConjClasses G))) :
    ∃ k : Fin (Nat.card (ConjClasses G)),
      irreducibleCharacter ℂ k = (fun x : G ↦ star (irreducibleCharacter ℂ j x)) ∧
        characterDegree ℂ k = characterDegree ℂ j := by
  have : ((irreducibleRepresentation ℂ (G := G) j).dual).IsIrreducible :=
    PaperLib.Representation.isIrreducible_dual (inferInstance :
      (irreducibleRepresentation ℂ (G := G) j).IsIrreducible)
  have hmem :
      ((irreducibleRepresentation ℂ (G := G) j).dual).character ∈ irreducibleCharacters ℂ G :=
    character_mem_irreducibleCharacters _
  obtain ⟨k, hk⟩ := exists_irreducibleCharacter_eq ℂ hmem
  have hk_fun :
      irreducibleCharacter ℂ k = fun x : G ↦ star (irreducibleCharacter ℂ j x) := by
    funext x
    rw [hk, _root_.Representation.char_dual, ← _root_.Representation.conj_char,
      character_irreducibleRepresentation]
    rfl
  have hdeg : characterDegree ℂ k = characterDegree ℂ j := by
    have h1 := congrFun hk_fun 1
    simp only [irreducibleCharacter_one, star_natCast, Nat.cast_inj] at h1
    exact h1
  exact ⟨k, hk_fun, hdeg⟩

end ConjugateCharacter

section CayleyEigenvalue

variable {G : Type*} [Group G] [Fintype G]

/-- The **Cayley color eigenvalue** attached to a weight function $\alpha : G \to \mathbb{C}$ and
irreducible character index $i$, defined by
\[
  \lambda_i(\alpha) = \frac{1}{\chi_i(1)} \sum_{x \in G} \alpha(x)\,\chi_i(x).
\] -/
@[expose] noncomputable def cayleyColorEigenvalue (α : G → ℂ)
    (i : Fin (Nat.card (ConjClasses G))) : ℂ :=
  (∑ x : G, α x * irreducibleCharacter ℂ i x) / (characterDegree ℂ i : ℂ)

/-- Definitional formula for `PaperLib.CayleySpectrum.cayleyColorEigenvalue`. -/
theorem cayleyColorEigenvalue_def (α : G → ℂ) (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue α i =
      (∑ x : G, α x * irreducibleCharacter ℂ i x) / (characterDegree ℂ i : ℂ) :=
  rfl

/-- `PaperLib.CayleySpectrum.cayleyColorEigenvalue` vanishes on the zero weight. -/
@[simp] theorem cayleyColorEigenvalue_zero (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue (0 : G → ℂ) i = 0 := by
  simp [cayleyColorEigenvalue_def]

/-- Additivity of `PaperLib.CayleySpectrum.cayleyColorEigenvalue` in the weight function. -/
@[simp] theorem cayleyColorEigenvalue_add (α β : G → ℂ)
    (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue (α + β) i =
      cayleyColorEigenvalue α i + cayleyColorEigenvalue β i := by
  simp [cayleyColorEigenvalue_def, add_mul, Finset.sum_add_distrib, add_div]

/-- Negation law for `PaperLib.CayleySpectrum.cayleyColorEigenvalue` in the weight function. -/
@[simp] theorem cayleyColorEigenvalue_neg (α : G → ℂ)
    (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue (-α) i = -cayleyColorEigenvalue α i := by
  simp [cayleyColorEigenvalue_def, neg_div]

/-- Subtraction law for `PaperLib.CayleySpectrum.cayleyColorEigenvalue` in the weight
function. -/
@[simp] theorem cayleyColorEigenvalue_sub (α β : G → ℂ)
    (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue (α - β) i =
      cayleyColorEigenvalue α i - cayleyColorEigenvalue β i := by
  simp [cayleyColorEigenvalue_def, sub_mul, Finset.sum_sub_distrib, sub_div]

/-- Complex scalar homogeneity of `PaperLib.CayleySpectrum.cayleyColorEigenvalue`. -/
@[simp] theorem cayleyColorEigenvalue_smul (c : ℂ) (α : G → ℂ)
    (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue (c • α) i = c * cayleyColorEigenvalue α i := by
  simp [cayleyColorEigenvalue_def, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

/-- The point-mass weight at the identity has `cayleyColorEigenvalue` equal to `1`. -/
@[simp] theorem cayleyColorEigenvalue_pi_single_one [DecidableEq G]
    (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue (Pi.single (1 : G) (1 : ℂ)) i = 1 := by
  have hdeg : (characterDegree ℂ i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne'
  simp [cayleyColorEigenvalue_def, Pi.single_apply, irreducibleCharacter_one, hdeg]

/-- Evaluation of `PaperLib.CayleySpectrum.cayleyColorEigenvalue` at a conjugate character index
conjugates the weight and the resulting eigenvalue. -/
theorem cayleyColorEigenvalue_conj_char (α : G → ℂ)
    {j k : Fin (Nat.card (ConjClasses G))}
    (hk : irreducibleCharacter ℂ k = fun x : G ↦ star (irreducibleCharacter ℂ j x)) :
    cayleyColorEigenvalue (fun x ↦ star (α x)) k = star (cayleyColorEigenvalue α j) := by
  have hdeg : characterDegree ℂ k = characterDegree ℂ j := by
    have h1 := congrFun hk 1
    simp only [irreducibleCharacter_one, star_natCast, Nat.cast_inj] at h1
    exact h1
  simp only [cayleyColorEigenvalue_def, hk, hdeg, star_div₀, star_sum, star_mul', star_natCast]

/-- For a finite subset indicator $\mathbf{1}_S$,
`PaperLib.CayleySpectrum.cayleyColorEigenvalue` simplifies to the sum of irreducible character
values over $S$ divided by $\chi_i(1)$. -/
theorem cayleyColorEigenvalue_indicator [DecidableEq G] (S : Finset G)
    (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue (fun g ↦ if g ∈ S then (1 : ℂ) else 0) i =
      (∑ s ∈ S, irreducibleCharacter ℂ i s) / (characterDegree ℂ i : ℂ) := by
  simp [cayleyColorEigenvalue_def, ite_mul]

/-- For a coerced finite subset indicator `(S : Set G).indicator (fun _ ↦ 1)`,
`PaperLib.CayleySpectrum.cayleyColorEigenvalue` simplifies to the sum of irreducible character
values over $S$ divided by $\chi_i(1)$. -/
theorem cayleyColorEigenvalue_coe_indicator (S : Finset G)
    (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue ((S : Set G).indicator fun _ ↦ (1 : ℂ)) i =
      (∑ s ∈ S, irreducibleCharacter ℂ i s) / (characterDegree ℂ i : ℂ) := by
  classical
  simp [cayleyColorEigenvalue_def, Set.indicator_apply, ite_mul]

end CayleyEigenvalue

/-! ### 2. Idempotent Decomposition and Characteristic Polynomial of Normal Cayley Matrices -/

section IdempotentCharpoly

private noncomputable def idempotentPiEquiv {α ι : Type*} [Fintype ι]
    (e : ι → Module.End ℂ (α → ℂ))
    (hidem : ∀ i, e i * e i = e i)
    (hortho : ∀ i j, i ≠ j → e i * e j = 0)
    (hsum : ∑ i, e i = 1) :
    (α → ℂ) ≃ₗ[ℂ] ∀ i : ι, LinearMap.range (e i) where
  toFun v i := ⟨e i v, LinearMap.mem_range_self (e i) v⟩
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  invFun w := ∑ i, (w i : α → ℂ)
  left_inv v := by
    change (∑ i, e i v) = v
    rw [← LinearMap.sum_apply, hsum, Module.End.one_eq_id, LinearMap.id_apply]
  right_inv w := by
    classical
    ext i x
    simp only [map_sum, Finset.sum_apply]
    have hterm : ∀ j : ι,
        e i ((w j : α → ℂ)) x = if j = i then (w i : α → ℂ) x else 0 := by
      intro j
      obtain ⟨u, hu⟩ := (w j).2
      rw [← hu]
      by_cases hji : j = i
      · subst hji
        have hcomp := LinearMap.congr_fun (hidem j) u
        simp only [Module.End.mul_eq_comp, LinearMap.comp_apply] at hcomp
        rw [hcomp, hu, ite_eq_left rfl]
      · have hij := LinearMap.congr_fun (hortho i j (Ne.symm hji)) u
        simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply] at hij
        rw [hij, Pi.zero_apply, ite_eq_right hji]
    simp_rw [hterm]
    simp

private noncomputable def sigmaFunEquiv {ι : Type*} (κ : ι → Type*) :
    (∀ i : ι, κ i → ℂ) ≃ₗ[ℂ] ((p : Σ i : ι, κ i) → ℂ) where
  toFun f p := f p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g i k := g ⟨i, k⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma charpoly_sum_smul_orthogonal_idempotents
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (P : ι → Matrix α α ℂ) (d : ι → ℕ)
    (hPidem : ∀ i, P i * P i = P i)
    (hPortho : ∀ i j, i ≠ j → P i * P j = 0)
    (hPsum : ∑ i, P i = 1)
    (hPtrace : ∀ i, (P i).trace = (d i : ℂ))
    (hdim : ∑ i, d i = Fintype.card α)
    (μ : ι → ℂ) :
    (∑ i, μ i • P i).charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i)) ^ d i := by
  classical
  -- Step 1: Convert `P i` to orthogonal idempotent endomorphisms and compute range dimensions.
  let e : ι → Module.End ℂ (α → ℂ) := fun i ↦ (P i).toLin'
  have heidem : ∀ i, e i * e i = e i := fun i ↦ by
    dsimp only [e]
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hPidem i]
  have heortho : ∀ i j, i ≠ j → e i * e j = 0 := fun i j hij ↦ by
    dsimp only [e]
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hPortho i j hij, map_zero]
  have hesum : ∑ i, e i = 1 := by
    dsimp only [e]
    rw [← map_sum, hPsum, Matrix.toLin'_one, Module.End.one_eq_id]
  have hfinrank : ∀ i, Module.finrank ℂ (LinearMap.range (e i)) = d i := by
    intro i
    have htr_idemp : LinearMap.trace ℂ (α → ℂ) (e i) =
        (Module.finrank ℂ (LinearMap.range (e i)) : ℂ) :=
      (LinearMap.IsIdempotentElem.isProj_range _ (heidem i)).trace
    have htr_mat : LinearMap.trace ℂ (α → ℂ) (e i) = (P i).trace := by
      simp [e]
    rw [htr_mat, hPtrace i] at htr_idemp
    exact Nat.cast_injective htr_idemp.symm
  -- Step 2: Build the adapted direct-sum basis and similarity matrices `Q`, `Qinv`.
  let b : ∀ i, Module.Basis (Fin (d i)) ℂ (LinearMap.range (e i)) :=
    fun i ↦ Module.finBasisOfFinrankEq ℂ (LinearMap.range (e i)) (hfinrank i)
  let equivPi : (α → ℂ) ≃ₗ[ℂ] ∀ i : ι, LinearMap.range (e i) :=
    idempotentPiEquiv e heidem heortho hesum
  let equivCoord :
      (∀ i : ι, LinearMap.range (e i)) ≃ₗ[ℂ] ((Σ i, Fin (d i)) → ℂ) :=
    (LinearEquiv.piCongrRight fun i ↦ (b i).repr.trans
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin (d i)))).trans
      (sigmaFunEquiv fun i ↦ Fin (d i))
  let phi : (α → ℂ) ≃ₗ[ℂ] ((Σ i, Fin (d i)) → ℂ) := equivPi.trans equivCoord
  let Q : Matrix (Σ i, Fin (d i)) α ℂ :=
    LinearMap.toMatrix (Pi.basisFun ℂ α) (Pi.basisFun ℂ _) phi.toLinearMap
  let Qinv : Matrix α (Σ i, Fin (d i)) ℂ :=
    LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ α) phi.symm.toLinearMap
  have hQQinv : Q * Qinv = 1 := by
    rw [← LinearMap.toMatrix_comp (Pi.basisFun ℂ _) (Pi.basisFun ℂ α) (Pi.basisFun ℂ _)]
    simp
  have hQinvQ : Qinv * Q = 1 := by
    rw [← LinearMap.toMatrix_comp (Pi.basisFun ℂ α) (Pi.basisFun ℂ _) (Pi.basisFun ℂ α)]
    simp
  -- Step 3: Conjugate `∑ i, μ i • P i` to the diagonal matrix `D` and compute `charpoly`.
  let A : Matrix α α ℂ := ∑ i, μ i • P i
  let D : Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ := Matrix.diagonal fun p ↦ μ p.1
  have hphi_action : phi.toLinearMap ∘ₗ A.toLin' = D.toLin' ∘ₗ phi.toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    change phi (A.toLin' v) = D.toLin' (phi v)
    have hPi : ∀ i, equivPi (A.toLin' v) i = μ i • equivPi v i := by
      intro i
      apply Subtype.ext
      change e i (A.toLin' v) = μ i • e i v
      simp only [A, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [Finset.sum_eq_single i]
      · have hself := LinearMap.congr_fun (heidem i) v
        simp only [Module.End.mul_eq_comp, LinearMap.comp_apply] at hself
        change μ i • e i (e i v) = _
        rw [hself]
      · intro j _ hji
        have hzero := LinearMap.congr_fun (heortho i j hji.symm) v
        simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply] at hzero
        change μ j • e i (e j v) = 0
        rw [hzero, smul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    funext p
    rcases p with ⟨i, k⟩
    change phi (A.toLin' v) ⟨i, k⟩ = (D *ᵥ phi v) ⟨i, k⟩
    have hphi_apply : ∀ (w : α → ℂ) (i : ι) (k : Fin (d i)),
        phi w ⟨i, k⟩ = (b i).repr (equivPi w i) k := fun _ _ _ ↦ rfl
    rw [hphi_apply, hPi i, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal, hphi_apply]
  have hmat_conj : Q * A = D * Q := by
    have hL := congrArg (LinearMap.toMatrix (Pi.basisFun ℂ α) (Pi.basisFun ℂ _)) hphi_action
    rw [LinearMap.toMatrix_comp (Pi.basisFun ℂ α) (Pi.basisFun ℂ α) (Pi.basisFun ℂ _),
      LinearMap.toMatrix_comp (Pi.basisFun ℂ α) (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)] at hL
    have hmatA : LinearMap.toMatrix (Pi.basisFun ℂ α) (Pi.basisFun ℂ α) A.toLin' = A := by
      rw [← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
    have hmatD : LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) D.toLin' = D := by
      rw [← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
    simpa only [hmatA, hmatD] using hL
  have hA_eq : A = Qinv * (D * Q) := by
    rw [← hmat_conj, ← Matrix.mul_assoc, hQinvQ, Matrix.one_mul]
  have hchar_comm := Matrix.charpoly_mul_comm' Qinv (D * Q)
  rw [← hA_eq, Matrix.mul_assoc D Q Qinv, hQQinv, Matrix.mul_one] at hchar_comm
  have hcard_eq : Fintype.card (Σ i : ι, Fin (d i)) = Fintype.card α := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hdim
  rw [hcard_eq] at hchar_comm
  have hchar_eq : A.charpoly = D.charpoly :=
    (Polynomial.monic_X_pow (Fintype.card α)).isRegular.left hchar_comm
  rw [hchar_eq, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finset.prod_const, Finset.card_fin]

end IdempotentCharpoly

section NormalSpectrum

variable {G : Type*} [Group G] [Fintype G]

/-- Matrix multiplication of right-walk matrices reverses multiplication in the group algebra:
`rightWalkMatrix (a * b).coeff = rightWalkMatrix b.coeff * rightWalkMatrix a.coeff`. -/
theorem rightWalkMatrix_monoidAlgebra_mul (a b : ℂ[G]) :
    rightWalkMatrix (a * b).coeff =
      rightWalkMatrix b.coeff * rightWalkMatrix a.coeff := by
  classical
  ext s t
  simp only [Matrix.mul_apply, rightWalkMatrix_apply, MonoidAlgebra.coeff_mul_apply_left]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight t)) _ _ fun x ↦ ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
  rw [show x⁻¹ * t * s⁻¹ = x⁻¹ * (t * s⁻¹) by group,
    show t * (x⁻¹ * t)⁻¹ = x by group, mul_comm]

private noncomputable def centerElementOfConjInvariant [DecidableEq G] {α : G → ℂ}
    (hα : ∀ g h : G, α (h * g * h⁻¹) = α g) : Subalgebra.center ℂ ℂ[G] :=
  ofConjClassesCenter (ClassFunction.toConjClasses ⟨α, ClassFunction.mem_iff.mpr hα⟩)

private lemma coe_centerElementOfConjInvariant_coeff [DecidableEq G] {α : G → ℂ}
    (hα : ∀ g h : G, α (h * g * h⁻¹) = α g) (g : G) :
    ((centerElementOfConjInvariant hα : ℂ[G]).coeff g) = α g := by
  simp [centerElementOfConjInvariant]

private lemma centerElementOfConjInvariant_eq_sum [DecidableEq G] {α : G → ℂ}
    (hα : ∀ g h : G, α (h * g * h⁻¹) = α g) :
    (centerElementOfConjInvariant hα : ℂ[G]) = ∑ x : G, MonoidAlgebra.single x (α x) := by
  ext g
  rw [coe_centerElementOfConjInvariant_coeff, MonoidAlgebra.coeff_sum]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma centralCharacter_centerElementOfConjInvariant [DecidableEq G] {α : G → ℂ}
    (hα : ∀ g h : G, α (h * g * h⁻¹) = α g) (i : Fin (Nat.card (ConjClasses G))) :
    Representation.centralCharacter (irreducibleRepresentation ℂ (G := G) i)
        (centerElementOfConjInvariant hα) =
      cayleyColorEigenvalue α i := by
  have hdeg : (characterDegree ℂ i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne'
  have htr := Representation.trace_asAlgebraHom_center
    (irreducibleRepresentation ℂ (G := G) i) (centerElementOfConjInvariant hα)
  simp only [Module.finrank_fin_fun] at htr
  rw [centerElementOfConjInvariant_eq_sum hα, map_sum] at htr
  have hsum :
      LinearMap.trace ℂ (Fin (characterDegree ℂ i) → ℂ)
          (∑ x : G, (irreducibleRepresentation ℂ (G := G) i).asAlgebraHom
            (MonoidAlgebra.single x (α x))) =
        ∑ x : G, α x * irreducibleCharacter ℂ i x := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [_root_.Representation.asAlgebraHom_single, map_smul, smul_eq_mul,
      ← character_irreducibleRepresentation ℂ i]
    rfl
  rw [hsum] at htr
  exact eq_div_of_mul_eq hdeg htr.symm

/-- **Spectral idempotent decomposition of conjugation-invariant Cayley matrices**: when
$\alpha : G \to \mathbb{C}$ is conjugation-invariant, `rightWalkMatrix α` expands as the linear
combination $\sum_i \lambda_i(\alpha)\,P_i$ of the right-walk matrices $P_i$ of the primitive
central idempotents. -/
theorem rightWalkMatrix_of_isConjInvariant_eq_sum_idempotent {α : G → ℂ}
    (hα : ∀ g h : G, α (h * g * h⁻¹) = α g) :
    rightWalkMatrix α =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        cayleyColorEigenvalue α i •
          rightWalkMatrix
            (Representation.primitiveCentralIdempotent
              (irreducibleRepresentation ℂ (G := G) i)).coeff := by
  classical
  have hdecomp :=
    Representation.sum_centralCharacter_smul_primitiveCentralIdempotentCenter
      (irreducibleRepresentation ℂ (G := G))
      (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _)
      (centerElementOfConjInvariant hα)
  have hcoe :
      (centerElementOfConjInvariant hα : ℂ[G]) =
        ∑ i : Fin (Nat.card (ConjClasses G)),
          cayleyColorEigenvalue α i •
            Representation.primitiveCentralIdempotent
              (irreducibleRepresentation ℂ (G := G) i) := by
    have h := congrArg Subtype.val hdecomp
    rw [AddSubmonoidClass.coe_finsetSum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SetLike.val_smul, Representation.primitiveCentralIdempotentCenter_coe,
      centralCharacter_centerElementOfConjInvariant hα i]
  ext s t
  simp only [rightWalkMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← coe_centerElementOfConjInvariant_coeff hα (t * s⁻¹), hcoe]
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Complete system of orthogonal idempotents**: the right-walk matrices
$P_i = P_{(e_i)_{\mathrm{coeff}}}$ of the primitive central idempotents form a complete family
of pairwise orthogonal idempotents summing to `1` with trace `d_i ^ 2`. -/
theorem orthogonal_idempotents_rightWalkMatrix [DecidableEq G] :
    let P : Fin (Nat.card (ConjClasses G)) → Matrix G G ℂ := fun i ↦
      rightWalkMatrix
        (Representation.primitiveCentralIdempotent
          (irreducibleRepresentation ℂ (G := G) i)).coeff
    (∀ i, P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      (∑ i, P i = 1) ∧
      (∀ i, Matrix.trace (P i) = (characterDegree ℂ i : ℂ) ^ 2) := by
  intro P
  have horth := Representation.orthogonalIdempotents_primitiveCentralIdempotent
    (irreducibleRepresentation ℂ (G := G))
    (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
  have hsum_id := Representation.sum_primitiveCentralIdempotent
    (irreducibleRepresentation ℂ (G := G))
    (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _)
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [← rightWalkMatrix_monoidAlgebra_mul, horth.idem i]
  · rw [← rightWalkMatrix_monoidAlgebra_mul, horth.ortho hij.symm]
    ext s t; simp
  · ext s t
    simp only [P, Matrix.sum_apply, rightWalkMatrix_apply, Matrix.one_apply]
    have hcoeff := congrArg (fun a : ℂ[G] ↦ a.coeff (t * s⁻¹)) hsum_id
    simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hcoeff
    rw [hcoeff]
    by_cases hts : t = s
    · subst hts; simp
    · have hne1 : (1 : G) ≠ t * s⁻¹ := fun h ↦ hts (mul_inv_eq_one.mp h.symm)
      rw [Finsupp.single_apply, ite_eq_right hne1, ite_eq_right (Ne.symm hts)]
  · simp only [P, Matrix.trace, Matrix.diag, rightWalkMatrix_apply, mul_inv_cancel,
      Representation.primitiveCentralIdempotent_coeff, inv_one,
      character_irreducibleRepresentation, irreducibleCharacter_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp [hGne]

/-- **Characteristic polynomial of a conjugation-invariant Cayley matrix**: for any
conjugation-invariant weight function $\alpha : G \to \mathbb{C}$,
\[
  \det(X I - P_\alpha) = \prod_{i} \bigl(X - \lambda_i(\alpha)\bigr)^{d_i^2}.
\] -/
theorem charpoly_rightWalkMatrix_of_isConjInvariant [DecidableEq G] {α : G → ℂ}
    (hα : ∀ g h : G, α (h * g * h⁻¹) = α g) :
    (rightWalkMatrix α).charpoly =
      ∏ i : Fin (Nat.card (ConjClasses G)),
        (Polynomial.X - Polynomial.C (cayleyColorEigenvalue α i)) ^ (characterDegree ℂ i ^ 2) := by
  classical
  let P : Fin (Nat.card (ConjClasses G)) → Matrix G G ℂ := fun i ↦
    rightWalkMatrix
      (Representation.primitiveCentralIdempotent
        (irreducibleRepresentation ℂ (G := G) i)).coeff
  obtain ⟨hPidem, hPortho, hPsum, hPtrace⟩ := orthogonal_idempotents_rightWalkMatrix (G := G)
  have hPtrace_nat :
      ∀ i : Fin (Nat.card (ConjClasses G)), (P i).trace = ((characterDegree ℂ i ^ 2 : ℕ) : ℂ) :=
    fun i ↦ by simpa only [Nat.cast_pow] using hPtrace i
  have hdim :
      ∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ i ^ 2 = Fintype.card G := by
    rw [Fintype.card_eq_nat_card]
    exact sum_characterDegree_sq_eq_card ℂ
  rw [rightWalkMatrix_of_isConjInvariant_eq_sum_idempotent hα]
  exact charpoly_sum_smul_orthogonal_idempotents P (fun i ↦ characterDegree ℂ i ^ 2)
    hPidem hPortho hPsum hPtrace_nat hdim (cayleyColorEigenvalue α)

/-- **Roots of the characteristic polynomial** of a conjugation-invariant Cayley matrix: the
eigenvalue multiset consists of `cayleyColorEigenvalue α i` with multiplicity `d_i ^ 2`. -/
theorem roots_charpoly_rightWalkMatrix_of_isConjInvariant [DecidableEq G] {α : G → ℂ}
    (hα : ∀ g h : G, α (h * g * h⁻¹) = α g) :
    (rightWalkMatrix α).charpoly.roots =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        Multiset.replicate (characterDegree ℂ i ^ 2) (cayleyColorEigenvalue α i) := by
  rw [charpoly_rightWalkMatrix_of_isConjInvariant hα]
  have hne : ∏ i : Fin (Nat.card (ConjClasses G)),
      (Polynomial.X - Polynomial.C (cayleyColorEigenvalue α i)) ^ (characterDegree ℂ i ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (cayleyColorEigenvalue α i))
  rw [Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Finset.sum_eq_multiset_sum]
  rfl

/-- Characterization of roots of `(rightWalkMatrix α).charpoly` for conjugation-invariant `α`. -/
theorem mem_roots_charpoly_rightWalkMatrix_iff_of_isConjInvariant [DecidableEq G] {α : G → ℂ}
    (hα : ∀ g h : G, α (h * g * h⁻¹) = α g) (μ : ℂ) :
    μ ∈ (rightWalkMatrix α).charpoly.roots ↔ ∃ i, μ = cayleyColorEigenvalue α i := by
  rw [roots_charpoly_rightWalkMatrix_of_isConjInvariant hα, Multiset.mem_sum]
  simp only [Finset.mem_univ, true_and, Multiset.mem_replicate, ne_eq, pow_eq_zero_iff', not_and]
  refine ⟨fun ⟨i, _, hμ⟩ ↦ ⟨i, hμ⟩, fun ⟨i, hμ⟩ ↦ ⟨i, fun h ↦ ?_, hμ⟩⟩
  exact False.elim ((characterDegree_pos ℂ i).ne' h)

/-- **Complex spectrum of a conjugation-invariant Cayley matrix**:
`spectrum ℂ (rightWalkMatrix α) = Set.range (cayleyColorEigenvalue α)`. -/
theorem spectrum_rightWalkMatrix_of_isConjInvariant [DecidableEq G] {α : G → ℂ}
    (hα : ∀ g h : G, α (h * g * h⁻¹) = α g) :
    spectrum ℂ (rightWalkMatrix α) = Set.range (cayleyColorEigenvalue α) := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    mem_roots_charpoly_rightWalkMatrix_iff_of_isConjInvariant hα, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

end NormalSpectrum

end CayleySpectrum

namespace Digraph

variable {G : Type*} [Group G]

/-- For a conjugation-invariant connection set $S \subseteq G$, the $(0, 1)$-adjacency matrix of
`Digraph.cayley G S` over $\mathbb{C}$ equals
`TauCeti.rightWalkMatrix (S.indicator fun _ ↦ (1 : ℂ))`. -/
theorem adjMatrix_cayley_eq_rightWalkMatrix_of_isConjInvariant
    (S : Set G) (hS : ∀ g h : G, g ∈ S → h * g * h⁻¹ ∈ S) :
    (_root_.Digraph.cayley G S).adjMatrix ℂ =
      TauCeti.rightWalkMatrix (S.indicator fun _ ↦ (1 : ℂ)) := by
  classical
  ext x y
  simp only [_root_.Digraph.adjMatrix_apply, _root_.Digraph.cayley_adj,
    TauCeti.rightWalkMatrix_apply, Set.indicator_apply]
  have hiff : x⁻¹ * y ∈ S ↔ y * x⁻¹ ∈ S := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [mul_assoc] using hS (x⁻¹ * y) x h
    · simpa [mul_assoc] using hS (y * x⁻¹) x⁻¹ h
  exact if_congr hiff rfl rfl

end Digraph

/-! ### 3. Algebraic Integrality, Cyclotomic Galois Action, and Godsil–Spiga's Theorem -/

namespace Matrix

/-- Every complex root of the characteristic polynomial of an integer matrix is an algebraic integer
over $\mathbb{Z}$. -/
theorem isIntegral_of_mem_roots_charpoly_intMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) {μ : ℂ}
    (hμ : μ ∈ (M.map (Int.castRingHom ℂ)).charpoly.roots) :
    IsIntegral ℤ μ := by
  rw [show Int.castRingHom ℂ = algebraMap ℤ ℂ from rfl, _root_.Matrix.charpoly_map] at hμ
  exact ⟨M.charpoly, M.charpoly_monic,
    (Polynomial.aeval_def μ M.charpoly).trans
      (by simpa [Polynomial.eval_map] using (Polynomial.isRoot_of_mem_roots hμ).eq_zero)⟩

end Matrix

namespace CayleySpectrum

open TauCeti

section IntegralityAndGalois

/-- Any `PaperLib.CayleySpectrum.cayleyColorEigenvalue` of a conjugation-invariant integer-valued
function is an algebraic integer over $\mathbb{Z}$. -/
theorem isIntegral_cayleyColorEigenvalue_of_range_int {G : Type*} [Group G] [Fintype G]
    {α : G → ℂ} (hα : ∀ g h : G, α (h * g * h⁻¹) = α g)
    (hint : ∀ g : G, α g ∈ Set.range (algebraMap ℤ ℂ))
    (i : Fin (Nat.card (ConjClasses G))) :
    IsIntegral ℤ (cayleyColorEigenvalue α i) := by
  classical
  choose f hf using hint
  let M : Matrix G G ℤ := Matrix.of fun s t ↦ f (t * s⁻¹)
  have hM : M.map (Int.castRingHom ℂ) = rightWalkMatrix α := by
    ext s t
    simpa [M] using hf (t * s⁻¹)
  refine PaperLib.Matrix.isIntegral_of_mem_roots_charpoly_intMatrix M ?_
  rw [hM, mem_roots_charpoly_rightWalkMatrix_iff_of_isConjInvariant hα]
  exact ⟨i, rfl⟩

/-- **Coprime exponent lifting**: given an element $x$ of a finite group $G$ and an integer $k$
coprime to $\mathrm{ord}(x)$, there exists $k' \in \mathbb{N}$ coprime to $|G|$ such that
$x^{k'} = x^k$. -/
theorem exists_coprime_card_modEq_orderOf {G : Type*} [Group G] [Finite G]
    (x : G) {k : ℕ} (hk : Nat.Coprime k (orderOf x)) :
    ∃ k' : ℕ, Nat.Coprime k' (Nat.card G) ∧ x ^ k' = x ^ k := by
  let P₁ : Finset ℕ :=
    ((Nat.card G).primeFactors \ (orderOf x).primeFactors).filter (fun p ↦ ¬ p ∣ k)
  let k' : ℕ := k + orderOf x * ∏ p ∈ P₁, p
  refine ⟨k', Nat.coprime_of_dvd fun p hp hpk' hpG ↦ ?_, ?_⟩
  · have hpmG : p ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpG, Nat.card_pos.ne'⟩
    by_cases hpx : p ∣ orderOf x
    · have hpk : p ∣ k := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpx _)).mp hpk'
      exact hp.not_dvd_one (hk ▸ Nat.dvd_gcd hpk hpx)
    · have hpx_mem : p ∉ (orderOf x).primeFactors := fun h ↦ hpx (Nat.dvd_of_mem_primeFactors h)
      by_cases hpk : p ∣ k
      · have hpnotP₁ : p ∉ P₁ := fun h ↦ (Finset.mem_filter.mp h).2 hpk
        have hp_prod : ¬ p ∣ ∏ q ∈ P₁, q := by
          intro hdvd
          have hmem : ∀ S : Finset ℕ, p ∣ ∏ q ∈ S, q → ∃ q ∈ S, p ∣ q := by
            intro S
            induction S using Finset.induction_on with
            | empty => exact fun h ↦ absurd (by simpa using h) hp.ne_one
            | insert q S hqS ih =>
              intro h
              rw [Finset.prod_insert hqS] at h
              rcases hp.dvd_mul.mp h with hpq | hpS
              · exact ⟨q, Finset.mem_insert_self q S, hpq⟩
              · obtain ⟨r, hrS, hpr⟩ := ih hpS
                exact ⟨r, Finset.mem_insert_of_mem hrS, hpr⟩
          obtain ⟨q, hqP₁, hpq⟩ := hmem P₁ hdvd
          have hqp : q.Prime :=
            Nat.prime_of_mem_primeFactors (Finset.sdiff_subset (Finset.mem_filter.mp hqP₁).1)
          exact hpnotP₁ ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq ▸ hqP₁)
        have hdvd_mul : p ∣ orderOf x * ∏ q ∈ P₁, q := (Nat.dvd_add_right hpk).mp hpk'
        rcases hp.dvd_mul.mp hdvd_mul with h1 | h2
        · exact hpx h1
        · exact hp_prod h2
      · have hpP₁ : p ∈ P₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpmG, hpx_mem⟩, hpk⟩
        have hpdvd : p ∣ orderOf x * ∏ q ∈ P₁, q :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpP₁) _
        exact hpk ((Nat.dvd_add_left hpdvd).mp hpk')
  · rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

end IntegralityAndGalois

end CayleySpectrum

namespace IsPrimitiveRoot

/-- **Cyclotomic Galois power-map realization**: in the $n$-th cyclotomic intermediate field
$L = \mathbb{Q}(\zeta) \subseteq \mathbb{C}$, every $k$ coprime to $n$ is realized by a
$\mathbb{Q}$-algebra automorphism $\sigma \in \mathrm{Aut}(L/\mathbb{Q})$ that sends every
character value $\chi_\rho(g)$ (when $g^n = 1$) to $\chi_\rho(g^k)$. -/
theorem exists_algEquiv_cyclotomic_char_pow {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {k : ℕ} (hk : Nat.Coprime n k) :
    let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
    ∃ σ : L ≃ₐ[ℚ] L,
      σ ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩ =
        (⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩ : L) ^ k ∧
        ∀ {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : Representation ℂ G V) {g : G}, g ^ n = 1 →
          ∀ (hmem : ρ.character g ∈ L) (hmem_pow : ρ.character (g ^ k) ∈ L),
            σ ⟨ρ.character g, hmem⟩ = ⟨ρ.character (g ^ k), hmem_pow⟩ := by
  intro L
  -- Step 1: Obtain the cyclotomic Galois automorphism `σ` sending `ζ ↦ ζ ^ k`.
  have : IsCyclotomicExtension {n} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ ℂ L hζ).2 rfl
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {n} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL n := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  obtain ⟨σ, hσ⟩ := hζL.exists_algEquiv_apply_eq_pow_of_coprime hk
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  refine ⟨σ, hσ, fun {G V} _ _ _ _ ρ g hg hmem _ ↦ ?_⟩
  -- Step 2: Express `ρ.character g` as the sum of eigenvalues of `ρ g` in `L` and apply `σ`.
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hρgn : ρ g ^ n = 1 := by rw [← map_pow, hg, map_one]
  let E := (Module.End.finite_hasEigenvalue (ρ g)).toFinset
  have hμ_pow : ∀ μ ∈ E, μ ^ n = 1 := fun μ hμ ↦
    Module.End.pow_eq_one_of_hasEigenvalue hρgn
      ((Module.End.finite_hasEigenvalue (ρ g)).mem_toFinset.1 hμ)
  have hμL : ∀ μ ∈ E, μ ∈ L := fun μ hμ ↦ hζ.mem_adjoin_of_pow_eq_one (hμ_pow μ hμ)
  have hsumL : (⟨ρ.character g, hmem⟩ : L) =
      ∑ μ ∈ E.attach,
        (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ.1) : L) * ⟨μ.1, hμL μ.1 μ.2⟩ := by
    apply Subtype.ext
    have htr := Module.End.trace_pow_eq_sum_eigenvalue_pow hnC hρgn 1
    simp only [pow_one] at htr
    change ρ.character g = _
    rw [_root_.Representation.character, htr]
    push_cast
    exact (Finset.sum_attach E fun μ ↦
      (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) * μ).symm
  have hσ_eig : ∀ μ : {x // x ∈ E},
      σ ⟨μ.1, hμL μ.1 μ.2⟩ = (⟨μ.1, hμL μ.1 μ.2⟩ : L) ^ k := by
    intro μ
    have hpowL : (⟨μ.1, hμL μ.1 μ.2⟩ : L) ^ n = 1 := by
      apply Subtype.ext
      push_cast
      exact hμ_pow μ.1 μ.2
    exact hζL.map_eq_pow σ hσ hpowL
  apply Subtype.ext
  rw [hsumL, map_sum]
  have htrk := Module.End.trace_pow_eq_sum_eigenvalue_pow hnC hρgn k
  have hterm : ∑ μ ∈ E.attach,
      σ ((Module.finrank ℂ (Module.End.eigenspace (ρ g) μ.1) : L) * ⟨μ.1, hμL μ.1 μ.2⟩) =
      ∑ μ ∈ E.attach,
        (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ.1) : L) *
          (⟨μ.1, hμL μ.1 μ.2⟩ : L) ^ k := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_mul, map_natCast, hσ_eig μ]
  rw [hterm]
  push_cast
  rw [Finset.sum_attach E fun μ ↦
    (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) * μ ^ k, ← htrk, ← map_pow]
  rfl

end IsPrimitiveRoot

namespace CayleySpectrum

open TauCeti

section GodsilSpiga

private lemma isConjInvariant_indicator_of_isConjInvariant {G : Type*} [Group G] {S : Set G}
    (hS : ∀ g h : G, g ∈ S → h * g * h⁻¹ ∈ S) (g h : G) :
    S.indicator (fun _ ↦ (1 : ℂ)) (h * g * h⁻¹) = S.indicator (fun _ ↦ (1 : ℂ)) g := by
  by_cases hg : g ∈ S
  · rw [Set.indicator_of_mem (hS g h hg), Set.indicator_of_mem hg]
  · have hnot : h * g * h⁻¹ ∉ S :=
      fun hmem ↦ hg (by simpa [mul_assoc] using hS (h * g * h⁻¹) h⁻¹ hmem)
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hg]

private lemma sum_characterTable_mul_inv_eq_zero_of_not_isConj
    {G : Type*} [Group G] [Finite G] (s y : G) (hnot : ¬ IsConj s y) :
    ∑ i : Fin (Nat.card (ConjClasses G)),
      irreducibleCharacter ℂ i s * irreducibleCharacter ℂ i y⁻¹ = 0 := by
  have horth := card_conjClass_mul_sum_characterTable_mul_characterTable_inv (k := ℂ) s y
  simp only [characterTable_apply, hnot, ↓reduceIte] at horth
  have hcard_s : (Nat.card (ConjClasses.mk s).carrier : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos _).ne'
  exact (mul_eq_zero.mp horth).resolve_left hcard_s

private lemma sum_indicator_mul_character_sum_eq_card_of_mem
    {G : Type*} [Group G] [Fintype G] {S : Set G}
    (hS : ∀ g h : G, g ∈ S → h * g * h⁻¹ ∈ S) {x : G} (hxS : x ∈ S) :
    ∑ s : G, (S.indicator (fun _ ↦ (1 : ℂ)) s) *
      ∑ i : Fin (Nat.card (ConjClasses G)),
        irreducibleCharacter ℂ i s * irreducibleCharacter ℂ i x⁻¹ = (Nat.card G : ℂ) := by
  classical
  have hcard_x : (Nat.card (ConjClasses.mk x).carrier : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos _).ne'
  apply mul_left_cancel₀ hcard_x
  rw [Finset.mul_sum]
  have hterm : ∀ s : G,
      (Nat.card (ConjClasses.mk x).carrier : ℂ) *
        ((S.indicator (fun _ ↦ (1 : ℂ)) s) *
          ∑ i : Fin (Nat.card (ConjClasses G)),
            irreducibleCharacter ℂ i s * irreducibleCharacter ℂ i x⁻¹) =
        if IsConj x s then (Nat.card G : ℂ) else 0 := by
    intro s
    by_cases hconj : IsConj x s
    · obtain ⟨h, rfl⟩ := isConj_iff.mp hconj
      have hs_mem : h * x * h⁻¹ ∈ S := hS x h hxS
      have hclass : (ConjClasses.mk (h * x * h⁻¹)).carrier = (ConjClasses.mk x).carrier := by
        rw [ConjClasses.mk_eq_mk_iff_isConj.mpr hconj.symm]
      have horth := card_conjClass_mul_sum_characterTable_mul_characterTable_inv
        (k := ℂ) (h * x * h⁻¹) x
      simp only [characterTable_apply, hconj.symm, ↓reduceIte, hclass] at horth
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hconj hc, mul_left_comm, horth,
        Set.indicator_of_mem hs_mem, one_mul]
    · have hzero := sum_characterTable_mul_inv_eq_zero_of_not_isConj s x fun hsx ↦ hconj hsx.symm
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hconj, hzero, mul_zero, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  have hcard_filter : (Finset.univ.filter (fun s : G ↦ IsConj x s)).card =
      Nat.card (ConjClasses.mk x).carrier := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.filter (fun s ↦ IsConj x s)) fun s ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        exact isConj_comm]
  rw [Finset.sum_const, nsmul_eq_mul, hcard_filter, mul_comm]

private lemma mem_booleanClosure_of_isIntegral_cayleyColorEigenvalue
    {G : Type*} [Group G] [Fintype G] {S : Set G}
    (hS : ∀ g h : G, g ∈ S → h * g * h⁻¹ ∈ S)
    (hint : ∀ i : Fin (Nat.card (ConjClasses G)),
      cayleyColorEigenvalue (S.indicator fun _ ↦ (1 : ℂ)) i ∈ Set.range (algebraMap ℤ ℂ)) :
    S ∈ Subgroup.booleanClosure G := by
  classical
  let α : G → ℂ := S.indicator fun _ ↦ (1 : ℂ)
  rw [Subgroup.mem_booleanClosure_iff_forall_coprime_pow_mem]
  intro x hxS k hk
  -- Step 1: Lift the coprime exponent `k` to `k'` coprime to `|G|`.
  obtain ⟨k', hk', hpow⟩ := exists_coprime_card_modEq_orderOf x hk
  rw [← hpow]
  -- Step 2: Set up the cyclotomic field `L = ℚ(ζ_|G|)` and Galois automorphism `σ` for `k'`.
  let n : ℕ := Nat.card G
  have hn_ne : n ≠ 0 := Nat.card_pos.ne'
  have : NeZero n := ⟨hn_ne⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_ne
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have hχL : ∀ i : Fin (Nat.card (ConjClasses G)), ∀ g : G,
      irreducibleCharacter ℂ i g ∈ L := fun i g ↦
    irreducibleCharacter_apply_mem_of_forall_pow_eq_one_mem ℂ (A := L.toSubring)
      (fun _ hμ ↦ hζ.mem_adjoin_of_pow_eq_one hμ) i g
  have ha_rat : ∀ i : Fin (Nat.card (ConjClasses G)),
      ∑ s : G, α s * irreducibleCharacter ℂ i s ∈ Set.range (algebraMap ℤ ℂ) := by
    intro i
    obtain ⟨z, hz⟩ := hint i
    refine ⟨z * (characterDegree ℂ i : ℤ), ?_⟩
    have hdeg : (characterDegree ℂ i : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne'
    rw [cayleyColorEigenvalue_def] at hz
    simpa [α] using (eq_div_iff hdeg).mp hz
  have haL : ∀ i : Fin (Nat.card (ConjClasses G)),
      ∑ s : G, α s * irreducibleCharacter ℂ i s ∈ L := fun i ↦ by
    obtain ⟨z, hz⟩ := ha_rat i
    rw [← hz, show (algebraMap ℤ ℂ) z = (algebraMap ℚ ℂ) (z : ℚ) by simp]
    exact algebraMap_mem L (z : ℚ)
  obtain ⟨σ, _, hσ_char⟩ :=
    PaperLib.IsPrimitiveRoot.exists_algEquiv_cyclotomic_char_pow hζ hk'.symm
  -- Step 3: Evaluate the character pairing sum before and after applying `σ`.
  let sumL : L := ∑ i : Fin (Nat.card (ConjClasses G)),
    ⟨∑ s : G, α s * irreducibleCharacter ℂ i s, haL i⟩ *
      ⟨irreducibleCharacter ℂ i x⁻¹, hχL i x⁻¹⟩
  have hsumL_val : (sumL : ℂ) = (n : ℂ) := by
    have hsum_coe : (sumL : ℂ) =
        ∑ s : G, α s *
          ∑ i : Fin (Nat.card (ConjClasses G)),
            irreducibleCharacter ℂ i s * irreducibleCharacter ℂ i x⁻¹ := by
      simp only [sumL, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    exact hsum_coe.trans (sum_indicator_mul_character_sum_eq_card_of_mem hS hxS)
  have hsumL_eq : sumL = (n : L) := Subtype.ext (by simpa using hsumL_val)
  have hσ_fixed := congrArg σ hsumL_eq
  have hσ_rhs : σ (n : L) = (n : L) := map_natCast σ n
  have hσ_lhs : σ sumL =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        ⟨∑ s : G, α s * irreducibleCharacter ℂ i s, haL i⟩ *
          ⟨irreducibleCharacter ℂ i (x ^ k')⁻¹, hχL i (x ^ k')⁻¹⟩ := by
    simp only [sumL, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨z, hz⟩ := ha_rat i
    have ha_int : (⟨∑ s : G, α s * irreducibleCharacter ℂ i s, haL i⟩ : L) =
        algebraMap ℚ L (z : ℚ) := Subtype.ext (by simpa using hz.symm)
    have hfix_a : σ ⟨∑ s : G, α s * irreducibleCharacter ℂ i s, haL i⟩ =
        ⟨∑ s : G, α s * irreducibleCharacter ℂ i s, haL i⟩ := by
      rw [ha_int, σ.commutes]
    rw [hfix_a]
    congr 1
    have hinvpow : (x⁻¹) ^ k' = (x ^ k')⁻¹ := inv_pow x k'
    have hchar_eq := hσ_char (irreducibleRepresentation ℂ (G := G) i)
      (g := x⁻¹)
      (by
        rw [inv_pow, show n = Fintype.card G from Fintype.card_eq_nat_card.symm,
          pow_card_eq_one, inv_one])
      (by rw [character_irreducibleRepresentation]; exact hχL i x⁻¹)
      (by rw [character_irreducibleRepresentation, hinvpow]; exact hχL i (x ^ k')⁻¹)
    apply Subtype.ext
    have hcoe := congrArg Subtype.val hchar_eq
    simpa [character_irreducibleRepresentation, hinvpow] using hcoe
  rw [hσ_rhs, hσ_lhs] at hσ_fixed
  have hcoe_after : (n : ℂ) =
      ∑ s : G, α s *
        ∑ i : Fin (Nat.card (ConjClasses G)),
          irreducibleCharacter ℂ i s * irreducibleCharacter ℂ i (x ^ k')⁻¹ := by
    have hval := (congrArg Subtype.val hσ_fixed).symm
    push_cast at hval
    rw [hval]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  -- Step 4: Conclude `x ^ k' ∈ S` by column orthogonality.
  by_contra hnot
  have hzero : ∑ s : G, α s *
      ∑ i : Fin (Nat.card (ConjClasses G)),
        irreducibleCharacter ℂ i s * irreducibleCharacter ℂ i (x ^ k')⁻¹ = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hconj : IsConj s (x ^ k')
    · obtain ⟨h, hh⟩ := isConj_iff.mp hconj
      have hs_not : s ∉ S := fun hs ↦ hnot (hh ▸ hS s h hs)
      dsimp only [α]
      rw [Set.indicator_of_notMem hs_not, zero_mul]
    · rw [sum_characterTable_mul_inv_eq_zero_of_not_isConj s (x ^ k') hconj, mul_zero]
  rw [hzero] at hcoe_after
  exact (Nat.cast_ne_zero (R := ℂ)).mpr hn_ne hcoe_after

private lemma isIntegral_cayleyColorEigenvalue_of_mem_booleanClosure
    {G : Type*} [Group G] [Fintype G] {S : Set G}
    (hS : ∀ g h : G, g ∈ S → h * g * h⁻¹ ∈ S)
    (hS_bool : S ∈ Subgroup.booleanClosure G)
    (i : Fin (Nat.card (ConjClasses G))) :
    cayleyColorEigenvalue (S.indicator fun _ ↦ (1 : ℂ)) i ∈ Set.range (algebraMap ℤ ℂ) := by
  classical
  -- Step 1: Package `α = 1_S` as an integer-valued cyclic-subgroup-invariant class function.
  let α : G → ℂ := S.indicator fun _ ↦ (1 : ℂ)
  have hα : ∀ g h : G, α (h * g * h⁻¹) = α g :=
    isConjInvariant_indicator_of_isConjInvariant hS
  let f : ClassFunction ℂ G := ⟨α, ClassFunction.mem_iff.mpr fun g h ↦ hα g h⟩
  have hf_int : ∀ g : G, f.1 g ∈ Set.range (algebraMap ℤ ℂ) := fun g ↦ by
    by_cases hg : g ∈ S
    · exact ⟨1, by simp [f, α, Set.indicator_of_mem hg]⟩
    · exact ⟨0, by simp [f, α, Set.indicator_of_notMem hg]⟩
  have hf_zp : ClassFunction.IsZPowersInvariant f := by
    intro x y hxy
    change α x = α y
    have hcls_xy : y ∈ Subgroup.zpowersClass x := Subgroup.mem_zpowersClass_iff.mpr hxy.symm
    have hcls_yx : x ∈ Subgroup.zpowersClass y := Subgroup.mem_zpowersClass_iff.mpr hxy
    dsimp only [α]
    by_cases hx : x ∈ S
    · have hy : y ∈ S := Subgroup.zpowersClass_subset_of_mem_booleanClosure hS_bool hx hcls_xy
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · have hy : y ∉ S := fun hy ↦
        hx (Subgroup.zpowersClass_subset_of_mem_booleanClosure hS_bool hy hcls_yx)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  -- Step 2: Obtain rationality of `cayleyColorEigenvalue α i` from Artin–Galois integrality.
  obtain ⟨z, hz⟩ := ClassFunction.exists_int_finsum_mul_character_inv_of_isZPowersInvariant
    hf_int hf_zp (irreducibleRepresentation ℂ (G := G) i)
  rw [finsum_eq_sum_of_fintype] at hz
  have hsum_z : ∑ g : G, α g * irreducibleCharacter ℂ i g = (z : ℂ) := by
    have hinv : ∀ g : G, α g⁻¹ = α g := fun g ↦ by
      dsimp only [α]
      by_cases hg : g ∈ S
      · rw [Set.indicator_of_mem ((Subgroup.inv_mem_iff_of_mem_booleanClosure hS_bool g).mpr hg),
          Set.indicator_of_mem hg]
      · rw [Set.indicator_of_notMem
            (mt (Subgroup.inv_mem_iff_of_mem_booleanClosure hS_bool g).mp hg),
          Set.indicator_of_notMem hg]
    have hreidx : ∑ g : G, f.1 g * (irreducibleRepresentation ℂ (G := G) i).character g⁻¹ =
        ∑ g : G, α g * irreducibleCharacter ℂ i g :=
      Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by simp [f, hinv g]
    exact hreidx.symm.trans hz
  have hrat : cayleyColorEigenvalue α i ∈ Set.range (algebraMap ℚ ℂ) := by
    refine ⟨(z : ℚ) / (characterDegree ℂ i : ℚ), ?_⟩
    rw [cayleyColorEigenvalue_def, hsum_z]
    simp
  -- Step 3: Intersect rationality with algebraic integrality to deduce membership in `ℤ`.
  have hint : IsIntegral ℤ (cayleyColorEigenvalue α i) :=
    isIntegral_cayleyColorEigenvalue_of_range_int hα (fun g ↦ hf_int g) i
  obtain ⟨q, hq⟩ := hrat
  rw [← hq] at hint
  have hq_int : IsIntegral ℤ q := hint.tower_bot (algebraMap ℚ ℂ).injective
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨m, ?_⟩
  rw [← hq, ← hm]
  simp

/-- **Godsil–Spiga theorem (character-eigenvalue form)**: for a conjugation-invariant subset
$S \subseteq G$ of a finite group $G$, every `PaperLib.CayleySpectrum.cayleyColorEigenvalue` of
$\mathbf{1}_S$ is an integer if and only if $S \in \mathrm{Subgroup.booleanClosure}\,G$. -/
theorem isIntegral_cayleyColorEigenvalue_iff_mem_booleanClosure
    {G : Type*} [Group G] [Fintype G] {S : Set G}
    (hS : ∀ g h : G, g ∈ S → h * g * h⁻¹ ∈ S) :
    (∀ i : Fin (Nat.card (ConjClasses G)),
      cayleyColorEigenvalue (S.indicator fun _ ↦ (1 : ℂ)) i ∈ Set.range (algebraMap ℤ ℂ)) ↔
      S ∈ Subgroup.booleanClosure G :=
  ⟨mem_booleanClosure_of_isIntegral_cayleyColorEigenvalue hS,
    isIntegral_cayleyColorEigenvalue_of_mem_booleanClosure hS⟩

/-- **Godsil–Spiga theorem (right-walk matrix form)**: for a conjugation-invariant subset
$S \subseteq G$ of a finite group $G$, all roots of the characteristic polynomial of the
right-walk adjacency matrix are integers if and only if $S \in \mathrm{Subgroup.booleanClosure}\,G$.
-/
theorem isIntegral_rightWalkMatrix_indicator_iff_mem_booleanClosure
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Set G}
    (hS : ∀ g h : G, g ∈ S → h * g * h⁻¹ ∈ S) :
    (∀ μ ∈ (rightWalkMatrix (S.indicator fun _ ↦ (1 : ℂ))).charpoly.roots,
      μ ∈ Set.range (algebraMap ℤ ℂ)) ↔
      S ∈ Subgroup.booleanClosure G := by
  have hα : ∀ g h : G, S.indicator (fun _ ↦ (1 : ℂ)) (h * g * h⁻¹) =
      S.indicator (fun _ ↦ (1 : ℂ)) g := isConjInvariant_indicator_of_isConjInvariant hS
  rw [← isIntegral_cayleyColorEigenvalue_iff_mem_booleanClosure hS]
  constructor
  · intro hμ i
    exact hμ _ ((mem_roots_charpoly_rightWalkMatrix_iff_of_isConjInvariant hα _).mpr ⟨i, rfl⟩)
  · intro hi μ hμ
    obtain ⟨i, rfl⟩ := (mem_roots_charpoly_rightWalkMatrix_iff_of_isConjInvariant hα μ).mp hμ
    exact hi i

end GodsilSpiga

end CayleySpectrum

namespace Digraph

/-- **Godsil–Spiga theorem (Cayley digraph form)**: a normal Cayley digraph `Digraph.cayley G S`
on a finite group $G$ has all integer adjacency eigenvalues if and only if
$S \in \mathrm{Subgroup.booleanClosure}\,G$ (which automatically forces $S = S^{-1}$, so the
digraph is symmetric). -/
theorem isIntegral_cayley_iff_mem_booleanClosure
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Set G}
    (hS : ∀ g h : G, g ∈ S → h * g * h⁻¹ ∈ S) :
    (∀ μ ∈ ((_root_.Digraph.cayley G S).adjMatrix ℂ).charpoly.roots,
      μ ∈ Set.range (algebraMap ℤ ℂ)) ↔
      S ∈ Subgroup.booleanClosure G := by
  rw [adjMatrix_cayley_eq_rightWalkMatrix_of_isConjInvariant S hS]
  exact CayleySpectrum.isIntegral_rightWalkMatrix_indicator_iff_mem_booleanClosure hS

end Digraph

section ConcreteWitnesses

/-- Positive non-abelian example in $D_3$: the normal simple Cayley graph
`Digraph.cayley (DihedralGroup 3) {r 1, r 2}` (whose connection set is a conjugacy class of two
elements of order $3$) has exclusively integer eigenvalues. -/
theorem DihedralGroup.isIntegral_cayley_r_one_three :
    let S : Set (_root_.DihedralGroup 3) := {_root_.DihedralGroup.r 1, _root_.DihedralGroup.r 2}
    ¬ IsMulCommutative (_root_.DihedralGroup 3) ∧
      (∀ g h : _root_.DihedralGroup 3, g ∈ S → h * g * h⁻¹ ∈ S) ∧
      (∀ μ ∈ ((_root_.Digraph.cayley (_root_.DihedralGroup 3) S).adjMatrix ℂ).charpoly.roots,
        μ ∈ Set.range (algebraMap ℤ ℂ)) := by
  intro S
  have hS_norm : ∀ g h : _root_.DihedralGroup 3, g ∈ S → h * g * h⁻¹ ∈ S := by
    intro g h hg
    fin_cases g <;> fin_cases h <;>
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢ <;>
      revert hg <;> decide
  refine ⟨?_, hS_norm, ?_⟩
  · intro hcomm
    have hmul : _root_.DihedralGroup.r (1 : ZMod 3) * _root_.DihedralGroup.sr 0 =
        _root_.DihedralGroup.sr 0 * _root_.DihedralGroup.r 1 := hcomm.is_comm.comm _ _
    revert hmul
    decide
  · rw [PaperLib.Digraph.isIntegral_cayley_iff_mem_booleanClosure hS_norm]
    exact _root_.DihedralGroup.zpowersClass_r_one_three_mem_booleanClosure

/-- Negative example in $C_5 = \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$: the normal Cayley
digraph with connection set `{1, ofAdd 1}` has at least one non-integer eigenvalue because its
connection set fails to belong to `Subgroup.booleanClosure (Multiplicative (ZMod 5))`. -/
theorem Digraph.not_isIntegral_cayley_multiplicative_zmod_five :
    ¬ (∀ μ ∈ ((_root_.Digraph.cayley (Multiplicative (ZMod 5))
        {1, Multiplicative.ofAdd (1 : ZMod 5)}).adjMatrix ℂ).charpoly.roots,
      μ ∈ Set.range (algebraMap ℤ ℂ)) := by
  have hS_norm : ∀ g h : Multiplicative (ZMod 5),
      g ∈ ({1, Multiplicative.ofAdd (1 : ZMod 5)} : Set (Multiplicative (ZMod 5))) →
        h * g * h⁻¹ ∈ ({1, Multiplicative.ofAdd (1 : ZMod 5)} : Set (Multiplicative (ZMod 5))) := by
    intro g h hg
    simpa [mul_comm] using hg
  rw [PaperLib.Digraph.isIntegral_cayley_iff_mem_booleanClosure hS_norm]
  exact Subgroup.not_mem_booleanClosure_multiplicative_zmod_five

end ConcreteWitnesses

end PaperLib
