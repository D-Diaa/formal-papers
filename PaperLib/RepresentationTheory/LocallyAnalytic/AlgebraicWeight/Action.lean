module

public import PaperLib.RepresentationTheory.LocallyAnalytic.AlgebraicWeight.Submodule
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MvPolynomial.Derivation
public import TauCeti.RepresentationTheory.Character.Twist

import Mathlib.RingTheory.Derivation.Lie

/-!
# $\mathrm{GL}_2(K)$-Actions, Directional $\mathfrak{gl}_2(E)$-Actions, and Structure Equivalences

For commutative rings `K` and `E` and ring homomorphisms `emb : ι → (K →+* E)`, this module
equips the multi-homogeneous polynomial submodules `Representation.algWeightSubmodule E (↑S) h`
with:

* the transposed $\mathrm{GL}_2(K)$-action `Representation.algWeightRep` and its directional
  $\mathfrak{gl}_2(E)$-Lie algebra actions `Representation.algWeightLieHom`,
* twisted locally algebraic representations `Representation.locallyAlgWeightRep` and algebraic
  torus characters `Representation.lowerAlgTorusChar`, `Representation.upperAlgTorusChar`,
  `Representation.twistedLowerAlgTorusChar`, and `Representation.twistedUpperAlgTorusChar`,
* the zero-weight trivialization `Representation.algWeightZeroEquiv`, the disjoint tensor
  product equivalence `Representation.algWeightDisjointTensorEquiv`, and the determinant
  weight-shift equivalences `Representation.algWeightShiftEquiv` and
  `Representation.algWeightOfHTShiftEquiv`.

## Main declarations

* `Representation.gl2MvPolyAlgHom`, `Representation.algWeightRep`
* `Representation.gl2MvPolyDeriv`, `Representation.algWeightLieHom`,
  `Representation.algWeightLieHom_of_notMem`, `Representation.algWeightLieHom_comm`
* `Representation.locallyAlgWeightRep`, `Representation.locallyAlgWeightCharTwistEquiv`
* `Representation.lowerAlgTorusChar`, `Representation.upperAlgTorusChar`,
  `Representation.twistedLowerAlgTorusChar`, `Representation.twistedUpperAlgTorusChar`,
  `Representation.lowerAlgTorusChar_comp_swap`, `Representation.twistedLowerAlgTorusChar_comp_swap`
* `Representation.algWeightZeroEquiv`, `Representation.algWeightDisjointTensorEquiv`,
  `Representation.algWeightShiftEquiv`, `Representation.algWeightOfHTShiftEquiv`
-/

open scoped TensorProduct

public section

namespace Representation

open MvPolynomial

/-! ### $\mathrm{GL}_2(K)$-action and $\mathfrak{gl}_2(E)$-action on algebraic weight modules -/

section GL2Action

variable {ι K E : Type*} [CommRing K] [CommRing E]

/-- Transposed linear variable substitution endomorphism of `g : GL (Fin 2) K` on
`MvPolynomial (ι × Fin 2) E` along `emb : ι → (K →+* E)`. -/
noncomputable def gl2MvPolyAlgHom (emb : ι → (K →+* E)) (g : GL (Fin 2) K) :
    MvPolynomial (ι × Fin 2) E →ₐ[E] MvPolynomial (ι × Fin 2) E :=
  aeval fun p ↦ ∑ j : Fin 2, emb p.1 (g.val j p.2) • X (p.1, j)

lemma gl2MvPolyAlgHom_def (emb : ι → (K →+* E)) (g : GL (Fin 2) K) :
    gl2MvPolyAlgHom emb g = aeval fun p ↦ ∑ j : Fin 2, emb p.1 (g.val j p.2) • X (p.1, j) := by rfl

@[simp, grind =] lemma gl2MvPolyAlgHom_X (emb : ι → (K →+* E)) (g : GL (Fin 2) K) (σ : ι)
    (i : Fin 2) : gl2MvPolyAlgHom emb g (X (σ, i)) = ∑ j : Fin 2, emb σ (g.val j i) • X (σ, j) := by
  simp [gl2MvPolyAlgHom]

@[simp, grind =] lemma gl2MvPolyAlgHom_one (emb : ι → (K →+* E)) :
    gl2MvPolyAlgHom emb (1 : GL (Fin 2) K) = AlgHom.id E _ := by
  apply MvPolynomial.algHom_ext; rintro ⟨σ, i⟩; fin_cases i <;> simp [Fin.sum_univ_two]

@[simp, grind =] lemma gl2MvPolyAlgHom_mul (emb : ι → (K →+* E)) (g₁ g₂ : GL (Fin 2) K) :
    gl2MvPolyAlgHom emb (g₁ * g₂) = (gl2MvPolyAlgHom emb g₁).comp (gl2MvPolyAlgHom emb g₂) := by
  apply MvPolynomial.algHom_ext; rintro ⟨σ, i⟩
  fin_cases i <;>
  · simp only [gl2MvPolyAlgHom_X, AlgHom.comp_apply, Fin.sum_univ_two, Units.val_mul,
      Matrix.mul_apply, map_add, map_mul, AlgHom.map_smul_of_tower]
    module

lemma gl2MvPolyAlgHom_mem_algWeightSubmodule (emb : ι → (K →+* E)) (g : GL (Fin 2) K)
    {S : Set ι} {h : (ι → ℤ) × (ι → ℤ)} {P : MvPolynomial (ι × Fin 2) E}
    (hP : P ∈ algWeightSubmodule E S h) : gl2MvPolyAlgHom emb g P ∈ algWeightSubmodule E S h :=
  aeval_linear_mem_algWeightSubmodule (fun p j ↦ emb p.1 (g.val j p.2)) hP

/-- The **multi-embedding algebraic weight representation** $\mathrm{alg}(h_S)$ of
$\mathrm{GL}_2(K)$ on `algWeightSubmodule E (↑S) h`. -/
noncomputable def algWeightRep (emb : ι → (K →+* E)) (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) :
    Representation E (GL (Fin 2) K) (algWeightSubmodule E (↑S : Set ι) h) where
  toFun g :=
    { toFun P := ⟨(algDetChar emb S h.2 g : E) • gl2MvPolyAlgHom emb g P.1,
        Submodule.smul_mem _ _ (gl2MvPolyAlgHom_mem_algWeightSubmodule emb g P.2)⟩
      map_add' P Q := Subtype.ext <| by
        change (algDetChar emb S h.2 g : E) • gl2MvPolyAlgHom emb g (P.1 + Q.1) = _ + _
        rw [map_add, smul_add]
      map_smul' c P := Subtype.ext <| by
        change (algDetChar emb S h.2 g : E) • gl2MvPolyAlgHom emb g (c • P.1) = c • _
        rw [AlgHom.map_smul_of_tower, smul_comm] }
  map_one' := LinearMap.ext fun P ↦ Subtype.ext <| by
    change ((algDetChar emb S h.2 1 : E) • gl2MvPolyAlgHom emb 1 P.1) = P.1
    rw [map_one, Units.val_one, one_smul, gl2MvPolyAlgHom_one, AlgHom.id_apply]
  map_mul' g₁ g₂ := LinearMap.ext fun P ↦ Subtype.ext <| by
    change ((algDetChar emb S h.2 (g₁ * g₂) : E) • gl2MvPolyAlgHom emb (g₁ * g₂) P.1) = _
    rw [map_mul, Units.val_mul, gl2MvPolyAlgHom_mul, AlgHom.comp_apply]
    change _ = (algDetChar emb S h.2 g₁ : E) •
      gl2MvPolyAlgHom emb g₁ ((algDetChar emb S h.2 g₂ : E) • gl2MvPolyAlgHom emb g₂ P.1)
    rw [AlgHom.map_smul_of_tower, smul_smul]

@[simp, grind =] lemma algWeightRep_apply_coe (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (g : GL (Fin 2) K) (P : algWeightSubmodule E (↑S : Set ι) h) :
    (algWeightRep emb S h g P).1 =
      (algDetChar emb S h.2 g : E) • gl2MvPolyAlgHom emb g P.1 := by rfl

end GL2Action

section DirectionalLieAction

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Directional polynomial derivation attached to $M \in \mathfrak{gl}_2(E)$ at $\sigma \in \iota$,
acting on `MvPolynomial (ι × Fin 2) E` by
$\sum_{i, j} M_{j, i} X_{\sigma, j} \partial_{X_{\sigma, i}}$. -/
noncomputable def gl2MvPolyDeriv {ι E : Type*} [DecidableEq ι] [CommRing E] (σ : ι)
    (M : Matrix (Fin 2) (Fin 2) E) :
    Derivation E (MvPolynomial (ι × Fin 2) E) (MvPolynomial (ι × Fin 2) E) :=
  mkDerivation E fun p ↦
    if p.1 = σ then ∑ j : Fin 2, M j p.2 • (X (σ, j) : MvPolynomial (ι × Fin 2) E) else 0

lemma gl2MvPolyDeriv_def {ι E : Type*} [DecidableEq ι] [CommRing E] (σ : ι)
    (M : Matrix (Fin 2) (Fin 2) E) : gl2MvPolyDeriv σ M = mkDerivation E fun p ↦
      if p.1 = σ then ∑ j : Fin 2, M j p.2 • (X (σ, j) : MvPolynomial (ι × Fin 2) E) else 0 := by
  rfl

@[simp, grind =] lemma gl2MvPolyDeriv_X {ι E : Type*} [DecidableEq ι] [CommRing E] (σ : ι)
    (M : Matrix (Fin 2) (Fin 2) E) (τ : ι) (i : Fin 2) :
    gl2MvPolyDeriv σ M (X (τ, i)) =
      if τ = σ then ∑ j : Fin 2, M j i • (X (σ, j) : MvPolynomial (ι × Fin 2) E) else 0 := by
  simp [gl2MvPolyDeriv]

private lemma gl2MvPolyDeriv_add {ι E : Type*} [DecidableEq ι] [CommRing E] (σ : ι)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) E) :
    gl2MvPolyDeriv σ (M₁ + M₂) = gl2MvPolyDeriv σ M₁ + gl2MvPolyDeriv σ M₂ := by
  apply MvPolynomial.derivation_ext; rintro ⟨τ, i⟩
  by_cases hτ : τ = σ
  · subst hτ; fin_cases i <;> simp [Fin.sum_univ_two, add_smul, add_add_add_comm]
  · simp [hτ]

private lemma gl2MvPolyDeriv_smul {ι E : Type*} [DecidableEq ι] [CommRing E] (σ : ι) (c : E)
    (M : Matrix (Fin 2) (Fin 2) E) : gl2MvPolyDeriv σ (c • M) = c • gl2MvPolyDeriv σ M := by
  apply MvPolynomial.derivation_ext; rintro ⟨τ, i⟩
  by_cases hτ : τ = σ
  · subst hτ; fin_cases i <;> simp [Fin.sum_univ_two, mul_smul, smul_add]
  · simp [hτ]

private lemma gl2MvPolyDeriv_lie {ι E : Type*} [DecidableEq ι] [CommRing E] (σ : ι)
    (M N : Matrix (Fin 2) (Fin 2) E) :
    gl2MvPolyDeriv σ ⁅M, N⁆ = ⁅gl2MvPolyDeriv σ M, gl2MvPolyDeriv σ N⁆ := by
  apply MvPolynomial.derivation_ext; rintro ⟨τ, i⟩
  by_cases hτ : τ = σ
  · subst hτ; fin_cases i <;>
    · rw [Derivation.commutator_apply]
      simp only [gl2MvPolyDeriv, mkDerivation_X, ite_true, Fin.sum_univ_two,
        LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, map_add,
        Derivation.map_smul]
      module
  · simp [gl2MvPolyDeriv, Derivation.commutator_apply, hτ]

private lemma gl2MvPolyDeriv_commute {ι E : Type*} [DecidableEq ι] [CommRing E] {σ τ : ι}
    (hne : σ ≠ τ) (M N : Matrix (Fin 2) (Fin 2) E) :
    Commute (gl2MvPolyDeriv σ M).toLinearMap (gl2MvPolyDeriv τ N).toLinearMap := by
  rw [commute_iff_eq]
  suffices h : ⁅gl2MvPolyDeriv σ M, gl2MvPolyDeriv τ N⁆ = 0 by
    refine LinearMap.ext fun P ↦ ?_
    have hP := Derivation.congr_fun h P
    rwa [Derivation.commutator_apply, zero_apply, sub_eq_zero] at hP
  apply MvPolynomial.derivation_ext; rintro ⟨ν, i⟩
  rw [Derivation.commutator_apply, zero_apply]
  by_cases hνσ : ν = σ
  · subst hνσ; simp [gl2MvPolyDeriv, hne, Derivation.map_smul]
  · by_cases hντ : ν = τ
    · subst hντ; simp [gl2MvPolyDeriv, Ne.symm hne, Derivation.map_smul]
    · simp [gl2MvPolyDeriv, hνσ, hντ]

lemma gl2MvPolyDeriv_mem_algWeightSubmodule {ι E : Type*} [DecidableEq ι] [CommRing E]
    (σ : ι) (M : Matrix (Fin 2) (Fin 2) E) {S : Set ι} {h : (ι → ℤ) × (ι → ℤ)}
    {P : MvPolynomial (ι × Fin 2) E} (hP : P ∈ algWeightSubmodule E S h) :
    gl2MvPolyDeriv σ M P ∈ algWeightSubmodule E S h := by
  classical
  rw [P.as_sum, map_sum]; refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hd_ne := mem_support_iff.mp hd
  rw [gl2MvPolyDeriv, mkDerivation_monomial]; refine Submodule.smul_mem _ _ ?_
  rw [Finsupp.sum]; refine Submodule.sum_mem _ fun ⟨τ, i⟩ hp ↦ ?_
  have hdp := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  by_cases hpσ : (τ, i).1 = σ
  · dsimp at hpσ; subst hpσ
    simp only [ite_true, smul_eq_mul, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [mul_smul_comm]; refine Submodule.smul_mem _ _ ?_
    let d' : ι × Fin 2 →₀ ℕ := d - Finsupp.single (τ, i) 1 + Finsupp.single (τ, j) 1
    have hmul : monomial (d - Finsupp.single (τ, i) 1) (d (τ, i) : E) *
        (X (τ, j) : MvPolynomial (ι × Fin 2) E) = monomial d' (d (τ, i) : E) := by
      change monomial (d - Finsupp.single (τ, i) 1) (d (τ, i) : E) *
        monomial (Finsupp.single (τ, j) 1) 1 = _
      rw [monomial_mul_monomial, mul_one]
    rw [hmul]
    have hdeg_eq : ∀ ν : ι, d' (ν, 0) + d' (ν, 1) = d (ν, 0) + d (ν, 1) := by
      intro ν
      by_cases hν : ν = τ
      · subst hν
        fin_cases i <;> fin_cases j <;>
          simp only [d', Fin.zero_eta, Fin.mk_one, Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_apply, Prod.mk.injEq, true_and, ↓reduceIte,
            Fin.zero_ne_one, Fin.zero_ne_one.symm] at hdp ⊢ <;>
          omega
      · simp [d', hν]
    refine monomial_mem_algWeightSubmodule (fun ν hν ↦ ?_) (fun ν hν ↦ ?_) _
    · rw [hdeg_eq ν]; exact degree_eq_of_mem_algWeightSubmodule_of_mem hP hd_ne hν
    · rw [hdeg_eq ν]; exact degree_eq_zero_of_mem_algWeightSubmodule_of_notMem hP hd_ne hν
  · simp [hpσ]

private noncomputable def algWeightActiveLieEnd {ι E : Type*} [DecidableEq ι] [CommRing E]
    (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) (σ : ι) (M : Matrix (Fin 2) (Fin 2) E) :
    Module.End E (algWeightSubmodule E (↑S : Set ι) h) where
  toFun P := ⟨gl2MvPolyDeriv σ M P.1 + ((h.2 σ : E) * M.trace) • P.1,
    add_mem (gl2MvPolyDeriv_mem_algWeightSubmodule σ M P.2) (Submodule.smul_mem _ _ P.2)⟩
  map_add' P Q := Subtype.ext <| by
    change gl2MvPolyDeriv σ M (P.1 + Q.1) + ((h.2 σ : E) * M.trace) • (P.1 + Q.1) = _ + _
    rw [map_add, smul_add, add_add_add_comm]
  map_smul' c P := Subtype.ext <| by
    change gl2MvPolyDeriv σ M (c • P.1) + ((h.2 σ : E) * M.trace) • (c • P.1) = c • _
    rw [Derivation.map_smul, smul_add, smul_comm]

/-- Directional $E$-Lie algebra homomorphism
$\alpha_\sigma : \mathfrak{gl}_2(E) \to \mathrm{End}_E(\mathrm{alg}(h_S))$ acting by
$\sum_{i, j} M_{j, i} X_{\sigma, j} \partial_{X_{\sigma, i}} +
h_{2, \sigma} \mathrm{tr}(M)\,\mathrm{id}$ when $\sigma \in S$ and by $0$ when $\sigma \notin S$. -/
noncomputable def algWeightLieHom {ι : Type*} [DecidableEq ι] (E : Type*) [CommRing E]
    (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) (σ : ι) :
    Matrix (Fin 2) (Fin 2) E →ₗ⁅E⁆ Module.End E (algWeightSubmodule E (↑S : Set ι) h) where
  toFun M := if σ ∈ S then algWeightActiveLieEnd S h σ M else 0
  map_add' M₁ M₂ := by
    by_cases hσ : σ ∈ S
    · simp only [hσ, ↓reduceIte]; apply LinearMap.ext; intro P; apply Subtype.ext
      change gl2MvPolyDeriv σ (M₁ + M₂) P.1 + ((h.2 σ : E) * (M₁ + M₂).trace) • P.1 =
        (gl2MvPolyDeriv σ M₁ P.1 + ((h.2 σ : E) * M₁.trace) • P.1) +
          (gl2MvPolyDeriv σ M₂ P.1 + ((h.2 σ : E) * M₂.trace) • P.1)
      rw [gl2MvPolyDeriv_add, add_apply, Matrix.trace_add, mul_add, add_smul]; abel
    · simp [hσ]
  map_smul' c M := by
    by_cases hσ : σ ∈ S
    · simp only [hσ, ↓reduceIte, RingHom.id_apply]; apply LinearMap.ext; intro P; apply Subtype.ext
      change gl2MvPolyDeriv σ (c • M) P.1 + ((h.2 σ : E) * (c • M).trace) • P.1 =
        c • (gl2MvPolyDeriv σ M P.1 + ((h.2 σ : E) * M.trace) • P.1)
      rw [gl2MvPolyDeriv_smul, smul_apply, Matrix.trace_smul, smul_eq_mul, smul_add, smul_smul]
      congr 2; ring
    · simp [hσ]
  map_lie' {M N} := by
    by_cases hσ : σ ∈ S
    · simp only [hσ, ↓reduceIte]; apply LinearMap.ext; intro P; apply Subtype.ext
      have htr : ⁅M, N⁆.trace = 0 := by
        rw [LieRing.of_associative_ring_bracket, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
      have hP := Derivation.congr_fun (gl2MvPolyDeriv_lie σ M N) P.1
      rw [Derivation.commutator_apply] at hP
      change gl2MvPolyDeriv σ ⁅M, N⁆ P.1 + ((h.2 σ : E) * ⁅M, N⁆.trace) • P.1 =
        (gl2MvPolyDeriv σ M (gl2MvPolyDeriv σ N P.1 + ((h.2 σ : E) * N.trace) • P.1) +
          ((h.2 σ : E) * M.trace) • (gl2MvPolyDeriv σ N P.1 + ((h.2 σ : E) * N.trace) • P.1)) -
        (gl2MvPolyDeriv σ N (gl2MvPolyDeriv σ M P.1 + ((h.2 σ : E) * M.trace) • P.1) +
          ((h.2 σ : E) * N.trace) • (gl2MvPolyDeriv σ M P.1 + ((h.2 σ : E) * M.trace) • P.1))
      rw [htr, mul_zero, zero_smul, add_zero, hP]
      simp only [map_add, Derivation.map_smul]; module
    · simp [hσ]

lemma algWeightLieHom_def {ι : Type*} [DecidableEq ι] (E : Type*) [CommRing E]
    (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) (σ : ι) (M : Matrix (Fin 2) (Fin 2) E)
    (P : algWeightSubmodule E (↑S : Set ι) h) :
    (algWeightLieHom E S h σ M P).1 =
      if σ ∈ S then gl2MvPolyDeriv σ M P.1 + ((h.2 σ : E) * M.trace) • P.1 else 0 := by
  by_cases hσ : σ ∈ S <;> simp [algWeightLieHom, algWeightActiveLieEnd, hσ]

@[simp, grind =] lemma algWeightLieHom_apply_coe_of_mem {ι : Type*} [DecidableEq ι] (E : Type*)
    [CommRing E] {S : Finset ι} (h : (ι → ℤ) × (ι → ℤ)) {σ : ι} (hσ : σ ∈ S)
    (M : Matrix (Fin 2) (Fin 2) E) (P : algWeightSubmodule E (↑S : Set ι) h) :
    (algWeightLieHom E S h σ M P).1 = gl2MvPolyDeriv σ M P.1 + ((h.2 σ : E) * M.trace) • P.1 := by
  simp [algWeightLieHom_def, hσ]

/-- Outside the finite support `S`, `algWeightLieHom E S h σ` vanishes identically. -/
@[simp, grind =] theorem algWeightLieHom_of_notMem {ι : Type*} [DecidableEq ι] (E : Type*)
    [CommRing E] {S : Finset ι} (h : (ι → ℤ) × (ι → ℤ)) {σ : ι} (hσ : σ ∉ S) :
    algWeightLieHom E S h σ = 0 := by
  ext M P; simp [algWeightLieHom_def, hσ]

/-- For distinct indices `σ ≠ τ`, the directional $\mathfrak{gl}_2(E)$-actions
`algWeightLieHom E S h σ M` and `algWeightLieHom E S h τ N` commute. -/
theorem algWeightLieHom_comm {ι : Type*} [DecidableEq ι] (E : Type*) [CommRing E]
    (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) {σ τ : ι} (hne : σ ≠ τ)
    (M N : Matrix (Fin 2) (Fin 2) E) :
    Commute (algWeightLieHom E S h σ M) (algWeightLieHom E S h τ N) := by
  by_cases hσ : σ ∈ S
  · by_cases hτ : τ ∈ S
    · rw [commute_iff_eq]; apply LinearMap.ext; intro P; apply Subtype.ext
      have hc := LinearMap.congr_fun (gl2MvPolyDeriv_commute hne M N).eq P.1
      simp only [mul_apply_eq_comp, algWeightLieHom_apply_coe_of_mem E h hσ,
        algWeightLieHom_apply_coe_of_mem E h hτ, map_add, Derivation.map_smul]
      change (gl2MvPolyDeriv σ M) ((gl2MvPolyDeriv τ N) P.1) =
        (gl2MvPolyDeriv τ N) ((gl2MvPolyDeriv σ M) P.1) at hc
      rw [hc]; module
    · simp [algWeightLieHom_of_notMem E h hτ, commute_iff_eq]
  · simp [algWeightLieHom_of_notMem E h hσ, commute_iff_eq]

end DirectionalLieAction

/-! ### Twisted locally algebraic representations and algebraic torus characters -/

section TwistedRepresentationsAndTorusChars

variable {ι K E : Type*} [CommRing K] [CommRing E]

/-- The **$\alpha$-twisted locally algebraic representation**
$F(\alpha, h_S) = (\alpha \circ \det) \otimes_E \mathrm{alg}(h_S)$ of $\mathrm{GL}_2(K)$. -/
noncomputable def locallyAlgWeightRep (emb : ι → (K →+* E)) (S : Finset ι) (α : Kˣ →* Eˣ)
    (h : (ι → ℤ) × (ι → ℤ)) :
    Representation E (GL (Fin 2) K) (E ⊗[E] algWeightSubmodule E (↑S : Set ι) h) :=
  (ofLinearCharacter (α.comp Matrix.GeneralLinearGroup.det)).tprod (algWeightRep emb S h)

lemma locallyAlgWeightRep_def (emb : ι → (K →+* E)) (S : Finset ι) (α : Kˣ →* Eˣ)
    (h : (ι → ℤ) × (ι → ℤ)) : locallyAlgWeightRep emb S α h =
      (ofLinearCharacter (α.comp Matrix.GeneralLinearGroup.det)).tprod (algWeightRep emb S h) := by
  rfl

@[simp, grind =] lemma locallyAlgWeightRep_tmul (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (g : GL (Fin 2) K) (c : E)
    (P : algWeightSubmodule E (↑S : Set ι) h) :
    locallyAlgWeightRep emb S α h g (c ⊗ₜ[E] P) =
      ((α (Matrix.GeneralLinearGroup.det g) : E) * c) ⊗ₜ[E] algWeightRep emb S h g P := by
  simp [locallyAlgWeightRep]

/-- Canonical $\mathrm{GL}_2(K)$-representation equivalence identifying
`locallyAlgWeightRep emb S α h` with `charTwist (α.comp det) (algWeightRep emb S h)`. -/
noncomputable def locallyAlgWeightCharTwistEquiv (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    (locallyAlgWeightRep emb S α h).Equiv
      (charTwist (α.comp Matrix.GeneralLinearGroup.det) (algWeightRep emb S h)) :=
  tprodEquivCharTwist (α.comp Matrix.GeneralLinearGroup.det) (algWeightRep emb S h)

lemma locallyAlgWeightCharTwistEquiv_def (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    (locallyAlgWeightCharTwistEquiv emb S α h).toLinearMap =
      (_root_.TensorProduct.lid E (algWeightSubmodule E (↑S : Set ι) h)).toLinearMap := by
  change (tprodEquivCharTwist (α.comp Matrix.GeneralLinearGroup.det)
    (algWeightRep emb S h)).toLinearMap = _
  exact toLinearMap_tprodEquivCharTwist _ _

@[simp, grind =] lemma locallyAlgWeightCharTwistEquiv_tmul (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (c : E) (P : algWeightSubmodule E (↑S : Set ι) h) :
    locallyAlgWeightCharTwistEquiv emb S α h (c ⊗ₜ[E] P) = c • P := by
  change tprodEquivCharTwist (α.comp Matrix.GeneralLinearGroup.det)
    (algWeightRep emb S h) (c ⊗ₜ[E] P) = c • P
  exact tprodEquivCharTwist_tmul _ _ c P

@[simp, grind =] lemma locallyAlgWeightCharTwistEquiv_symm_apply (emb : ι → (K →+* E))
    (S : Finset ι) (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ))
    (P : algWeightSubmodule E (↑S : Set ι) h) :
    (locallyAlgWeightCharTwistEquiv emb S α h).symm P = (1 : E) ⊗ₜ[E] P := by
  change (tprodEquivCharTwist (α.comp Matrix.GeneralLinearGroup.det)
    (algWeightRep emb S h)).symm P = (1 : E) ⊗ₜ[E] P
  exact tprodEquivCharTwist_symm_apply _ _ P

/-- The **lower algebraic torus character** $\chi^{\overline{B}}_{1, h_S}(t_1, t_2) =
\prod_{\sigma \in S} \sigma(t_1)^{h_{1,\sigma}} \sigma(t_2)^{h_{2,\sigma}}$. -/
def lowerAlgTorusChar (emb : ι → (K →+* E)) (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) :
    Kˣ × Kˣ →* Eˣ where
  toFun t := ∏ σ ∈ S,
    Units.map (emb σ).toMonoidHom t.1 ^ h.1 σ * Units.map (emb σ).toMonoidHom t.2 ^ h.2 σ
  map_one' := by simp
  map_mul' _ _ := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_zpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ac_rfl

@[simp, grind =] lemma lowerAlgTorusChar_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (t : Kˣ × Kˣ) : lowerAlgTorusChar emb S h t = ∏ σ ∈ S,
      (Units.map (emb σ).toMonoidHom t.1 ^ h.1 σ * Units.map (emb σ).toMonoidHom t.2 ^ h.2 σ) := by
  rfl

/-- The **upper algebraic torus character** $\chi^B_{1, h_S}(t_1, t_2) =
\prod_{\sigma \in S} \sigma(t_1)^{h_{2,\sigma}} \sigma(t_2)^{h_{1,\sigma}}$. -/
def upperAlgTorusChar (emb : ι → (K →+* E)) (S : Finset ι) (h : (ι → ℤ) × (ι → ℤ)) :
    Kˣ × Kˣ →* Eˣ where
  toFun t := ∏ σ ∈ S,
    Units.map (emb σ).toMonoidHom t.1 ^ h.2 σ * Units.map (emb σ).toMonoidHom t.2 ^ h.1 σ
  map_one' := by simp
  map_mul' _ _ := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_zpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ac_rfl

@[simp, grind =] lemma upperAlgTorusChar_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (t : Kˣ × Kˣ) : upperAlgTorusChar emb S h t = ∏ σ ∈ S,
      (Units.map (emb σ).toMonoidHom t.1 ^ h.2 σ * Units.map (emb σ).toMonoidHom t.2 ^ h.1 σ) := by
  rfl

/-- Precomposing `lowerAlgTorusChar` with `MulEquiv.prodComm` yields `upperAlgTorusChar`. -/
@[simp, grind =] theorem lowerAlgTorusChar_comp_swap (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) :
    (lowerAlgTorusChar emb S h).comp ↑(MulEquiv.prodComm : Kˣ × Kˣ ≃* Kˣ × Kˣ) =
      upperAlgTorusChar emb S h := by
  ext ⟨t₁, t₂⟩
  change (lowerAlgTorusChar emb S h (t₂, t₁) : E) = (upperAlgTorusChar emb S h (t₁, t₂) : E)
  rw [lowerAlgTorusChar_apply, upperAlgTorusChar_apply]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _

/-- The **$\alpha$-twisted lower algebraic torus character** $\chi^{\overline{B}}_{\alpha, h_S}$. -/
def twistedLowerAlgTorusChar (emb : ι → (K →+* E)) (S : Finset ι) (α : Kˣ →* Eˣ)
    (h : (ι → ℤ) × (ι → ℤ)) : Kˣ × Kˣ →* Eˣ where
  toFun t := α t.1 * α t.2 * lowerAlgTorusChar emb S h t
  map_one' := by simp
  map_mul' _ _ := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl

@[simp, grind =] lemma twistedLowerAlgTorusChar_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (t : Kˣ × Kˣ) :
    twistedLowerAlgTorusChar emb S α h t = α t.1 * α t.2 * lowerAlgTorusChar emb S h t := by rfl

/-- The **$\alpha$-twisted upper algebraic torus character** $\chi^B_{\alpha, h_S}$. -/
def twistedUpperAlgTorusChar (emb : ι → (K →+* E)) (S : Finset ι) (α : Kˣ →* Eˣ)
    (h : (ι → ℤ) × (ι → ℤ)) : Kˣ × Kˣ →* Eˣ where
  toFun t := α t.1 * α t.2 * upperAlgTorusChar emb S h t
  map_one' := by simp
  map_mul' _ _ := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl

@[simp, grind =] lemma twistedUpperAlgTorusChar_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (t : Kˣ × Kˣ) :
    twistedUpperAlgTorusChar emb S α h t = α t.1 * α t.2 * upperAlgTorusChar emb S h t := by rfl

/-- Precomposing `twistedLowerAlgTorusChar` with `MulEquiv.prodComm` yields
`twistedUpperAlgTorusChar`. -/
@[simp, grind =] theorem twistedLowerAlgTorusChar_comp_swap (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    (twistedLowerAlgTorusChar emb S α h).comp ↑(MulEquiv.prodComm : Kˣ × Kˣ ≃* Kˣ × Kˣ) =
      twistedUpperAlgTorusChar emb S α h := by
  ext ⟨t₁, t₂⟩
  change (twistedLowerAlgTorusChar emb S α h (t₂, t₁) : E) =
    (twistedUpperAlgTorusChar emb S α h (t₁, t₂) : E)
  rw [twistedLowerAlgTorusChar_apply, twistedUpperAlgTorusChar_apply, mul_comm (α t₂) (α t₁)]
  congr 2; exact DFunLike.congr_fun (lowerAlgTorusChar_comp_swap emb S h) (t₁, t₂)

@[simp] lemma twistedLowerAlgTorusChar_one (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) : twistedLowerAlgTorusChar emb S 1 h = lowerAlgTorusChar emb S h := by
  ext; simp

@[simp] lemma twistedUpperAlgTorusChar_one (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) : twistedUpperAlgTorusChar emb S 1 h = upperAlgTorusChar emb S h := by
  ext; simp

end TwistedRepresentationsAndTorusChars

/-! ### Zero-weight, disjoint-tensor, and determinant-shift structure equivalences -/

section ZeroWeightEquivalence

variable {ι K E : Type*} [CommRing K] [CommRing E]

private lemma eq_C_coeff_zero_of_mem_algWeightSubmodule_zero {S : Set ι}
    {P : MvPolynomial (ι × Fin 2) E} (hP : P ∈ algWeightSubmodule E S 0) :
    P = C (P.coeff 0) := by
  classical
  ext d; by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ (hd0 h.symm).elim]
    by_contra hne; refine hd0 (Finsupp.ext fun ⟨σ, j⟩ ↦ ?_)
    by_cases hσ : σ ∈ S
    · have hdeg := degree_eq_of_mem_algWeightSubmodule_of_mem hP hne hσ
      simp only [Prod.fst_zero, Pi.zero_apply, Prod.snd_zero, sub_self] at hdeg
      rw [show (0 : ℤ).toNat = 0 from rfl] at hdeg
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Finsupp.coe_zero, Pi.zero_apply] <;>
        omega
    · simpa using apply_eq_zero_of_mem_algWeightSubmodule_of_notMem hP hne hσ j

/-- Canonical $\mathrm{GL}_2(K)$-representation equivalence $\mathrm{alg}(0_S) \xrightarrow{\sim} E$
intertwining `algWeightRep emb S 0` with the trivial representation via `constantCoeff`. -/
noncomputable def algWeightZeroEquiv (emb : ι → (K →+* E)) (S : Finset ι) :
    (algWeightRep emb S 0).Equiv (Representation.trivial E (GL (Fin 2) K) E) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun P := constantCoeff P.1
      map_add' P Q := map_add constantCoeff P.1 Q.1
      map_smul' _ _ := by simp }
    { toFun c := ⟨C c, C_mem_algWeightSubmodule_zero (↑S : Set ι) c⟩
      map_add' c₁ c₂ := Subtype.ext (map_add C c₁ c₂)
      map_smul' _ _ := Subtype.ext (by simp [Algebra.smul_def]) }
    (LinearMap.ext fun _ ↦ by simp)
    (LinearMap.ext fun P ↦ Subtype.ext (eq_C_coeff_zero_of_mem_algWeightSubmodule_zero P.2).symm)
  isIntertwining' g := LinearMap.ext fun P ↦ by
    change constantCoeff ((algDetChar emb S (0 : ι → ℤ) g : E) • gl2MvPolyAlgHom emb g P.1) =
      constantCoeff P.1
    rw [algDetChar_zero, MonoidHom.one_apply, Units.val_one, one_smul,
      eq_C_coeff_zero_of_mem_algWeightSubmodule_zero P.2, gl2MvPolyAlgHom_def, aeval_C,
      algebraMap_eq]

@[simp, grind =] lemma algWeightZeroEquiv_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (P : algWeightSubmodule E (↑S : Set ι) 0) :
    algWeightZeroEquiv emb S P = constantCoeff P.1 := by rfl

@[simp, grind =] lemma algWeightZeroEquiv_symm_apply_coe (emb : ι → (K →+* E)) (S : Finset ι)
    (c : E) : ((algWeightZeroEquiv emb S).symm c).1 = C c := by rfl

end ZeroWeightEquivalence

section DisjointTensorDecomposition

/-- Canonical $\mathrm{GL}_2(K)$-representation equivalence
$\mathrm{alg}(h_{S_1}) \otimes_E \mathrm{alg}(h_{S_2}) \xrightarrow{\sim}
\mathrm{alg}(h_{S_1 \cup S_2})$ for disjoint finite subsets $S_1, S_2 \subseteq \iota$. -/
noncomputable def algWeightDisjointTensorEquiv {ι K E : Type*} [DecidableEq ι] [CommRing K]
    [CommRing E] (emb : ι → (K →+* E)) {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (h : (ι → ℤ) × (ι → ℤ)) :
    ((algWeightRep emb S₁ h).tprod (algWeightRep emb S₂ h)).Equiv
      (algWeightRep emb (S₁ ∪ S₂) h) where
  toLinearEquiv := algWeightSubmoduleDisjointEquiv hdisj h
  isIntertwining' g := LinearMap.ext fun z ↦ by
    change algWeightSubmoduleDisjointEquiv hdisj h
        (((algWeightRep emb S₁ h).tprod (algWeightRep emb S₂ h)) g z) =
      algWeightRep emb (S₁ ∪ S₂) h g (algWeightSubmoduleDisjointEquiv hdisj h z)
    refine _root_.TensorProduct.inductionOn
      (motive := fun w ↦ algWeightSubmoduleDisjointEquiv hdisj h
          (((algWeightRep emb S₁ h).tprod (algWeightRep emb S₂ h)) g w) =
        algWeightRep emb (S₁ ∪ S₂) h g (algWeightSubmoduleDisjointEquiv hdisj h w))
      z (fun P Q ↦ Subtype.ext <| by
        have hdet : algDetChar emb (S₁ ∪ S₂) h.2 g =
            algDetChar emb S₁ h.2 g * algDetChar emb S₂ h.2 g := by
          rw [algDetChar_union hdisj, MonoidHom.mul_apply]
        simp only [tprod_apply, _root_.TensorProduct.map_tmul,
          algWeightSubmoduleDisjointEquiv_tmul_coe, algWeightRep_apply_coe,
          hdet, Units.val_mul, map_mul, smul_mul_smul_comm])
      (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])

@[simp, grind =] lemma algWeightDisjointTensorEquiv_tmul_coe {ι K E : Type*} [DecidableEq ι]
    [CommRing K] [CommRing E] (emb : ι → (K →+* E)) {S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) (h : (ι → ℤ) × (ι → ℤ))
    (P : algWeightSubmodule E (↑S₁ : Set ι) h) (Q : algWeightSubmodule E (↑S₂ : Set ι) h) :
    (algWeightDisjointTensorEquiv emb hdisj h (P ⊗ₜ[E] Q)).1 = P.1 * Q.1 := by
  change (algWeightSubmoduleDisjointEquiv hdisj h (P ⊗ₜ[E] Q)).1 = P.1 * Q.1
  exact algWeightSubmoduleDisjointEquiv_tmul_coe hdisj h P Q

lemma algWeightDisjointTensorEquiv_def {ι K E : Type*} [DecidableEq ι]
    [CommRing K] [CommRing E] (emb : ι → (K →+* E)) {S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) (h : (ι → ℤ) × (ι → ℤ))
    (P : algWeightSubmodule E (↑S₁ : Set ι) h) (Q : algWeightSubmodule E (↑S₂ : Set ι) h) :
    algWeightDisjointTensorEquiv emb hdisj h (P ⊗ₜ[E] Q) =
      ⟨P.1 * Q.1, by
        rw [Finset.coe_union]
        exact mul_mem_algWeightSubmodule_union (Finset.disjoint_coe.mpr hdisj) P.2 Q.2⟩ :=
  Subtype.ext (algWeightDisjointTensorEquiv_tmul_coe emb hdisj h P Q)

@[simp, grind =] lemma algWeightDisjointTensorEquiv_symm_mul {ι K E : Type*} [DecidableEq ι]
    [CommRing K] [CommRing E] (emb : ι → (K →+* E)) {S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) (h : (ι → ℤ) × (ι → ℤ))
    (P : algWeightSubmodule E (↑S₁ : Set ι) h) (Q : algWeightSubmodule E (↑S₂ : Set ι) h)
    (hPQ : P.1 * Q.1 ∈ algWeightSubmodule E (↑(S₁ ∪ S₂) : Set ι) h) :
    (algWeightDisjointTensorEquiv emb hdisj h).symm ⟨P.1 * Q.1, hPQ⟩ = P ⊗ₜ[E] Q := by
  have heq : (⟨P.1 * Q.1, hPQ⟩ : algWeightSubmodule E (↑(S₁ ∪ S₂) : Set ι) h) =
      algWeightDisjointTensorEquiv emb hdisj h (P ⊗ₜ[E] Q) := by ext; simp
  rw [heq, Equiv.symm_apply_apply]

end DisjointTensorDecomposition

section DeterminantWeightShifts

variable {ι K E : Type*} [CommRing K] [CommRing E]

private noncomputable def algWeightTwistRightEquiv (emb : ι → (K →+* E)) (S : Finset ι)
    {h₁ h₂ : (ι → ℤ) × (ι → ℤ)} (χ : GL (Fin 2) K →* Eˣ)
    (hsub : algWeightSubmodule E (↑S : Set ι) h₁ = algWeightSubmodule E (↑S : Set ι) h₂)
    (hdet : ∀ g : GL (Fin 2) K, algDetChar emb S h₁.2 g = algDetChar emb S h₂.2 g * χ g) :
    (algWeightRep emb S h₁).Equiv ((algWeightRep emb S h₂).tprod (ofLinearCharacter χ)) :=
  (Equiv.mk (LinearEquiv.ofEq _ _ hsub) fun g ↦ LinearMap.ext fun P ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofEq_apply,
      charTwist_apply_apply, SetLike.val_smul, algWeightRep_apply_coe, hdet g, Units.val_mul,
      smul_smul, mul_comm]).trans
    (tprodOfLinearCharacterEquivCharTwist χ (algWeightRep emb S h₂)).symm

/-- Canonical $\mathrm{GL}_2(K)$-representation equivalence
$\mathrm{alg}\bigl((h + m)_S\bigr) \xrightarrow{\sim} \mathrm{alg}(h_S) \otimes_E \det^{m_S}$. -/
noncomputable def algWeightShiftEquiv (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (m : ι → ℤ) :
    (algWeightRep emb S (diagWeightShift h m)).Equiv
      ((algWeightRep emb S h).tprod (ofLinearCharacter (algDetChar emb S m))) :=
  algWeightTwistRightEquiv emb S (algDetChar emb S m)
    (algWeightSubmodule_diagWeightShift E (↑S : Set ι) h m) fun g ↦ by
      have h2 : (diagWeightShift h m).2 = h.2 + m := funext fun σ ↦ diagWeightShift_snd h m σ
      rw [h2, algDetChar_add, MonoidHom.mul_apply]

@[simp, grind =] lemma algWeightShiftEquiv_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (m : ι → ℤ)
    (P : algWeightSubmodule E (↑S : Set ι) (diagWeightShift h m)) :
    algWeightShiftEquiv emb S h m P =
      (⟨P.1, (algWeightSubmodule_diagWeightShift E (↑S : Set ι) h m) ▸ P.2⟩ :
        algWeightSubmodule E (↑S : Set ι) h) ⊗ₜ[E] (1 : E) := by
  simp only [algWeightShiftEquiv, algWeightTwistRightEquiv, Equiv.trans_apply, Equiv.mk_apply,
    tprodOfLinearCharacterEquivCharTwist_symm_apply]
  congr 1

@[simp, grind =] lemma algWeightShiftEquiv_symm_tmul_coe (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (m : ι → ℤ) (Q : algWeightSubmodule E (↑S : Set ι) h) (c : E) :
    ((algWeightShiftEquiv emb S h m).symm (Q ⊗ₜ[E] c)).1 = c • Q.1 := by
  have heq : Q ⊗ₜ[E] c = algWeightShiftEquiv emb S h m
      (c • ⟨Q.1, (algWeightSubmodule_diagWeightShift E (↑S : Set ι) h m).symm ▸ Q.2⟩) := by
    rw [algWeightShiftEquiv_apply]
    change Q ⊗ₜ[E] c = (c • Q) ⊗ₜ[E] (1 : E)
    rw [_root_.TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [heq, Equiv.symm_apply_apply]; rfl

/-- Hodge--Tate specialization of `Representation.algWeightShiftEquiv`: shifting a Hodge--Tate
weight profile `k` diagonally by `n` twists $\mathrm{alg}(h(k)_S)$ by $\det^{-n_S}$. -/
noncomputable def algWeightOfHTShiftEquiv (emb : ι → (K →+* E)) (S : Finset ι)
    (k : (ι → ℤ) × (ι → ℤ)) (n : ι → ℤ) :
    (algWeightRep emb S (algWeightOfHT (↑S : Set ι) (diagWeightShift k n))).Equiv
      ((algWeightRep emb S (algWeightOfHT (↑S : Set ι) k)).tprod
        (ofLinearCharacter (algDetChar emb S (-n)))) :=
  algWeightTwistRightEquiv emb S (algDetChar emb S (-n))
    (algWeightSubmodule_algWeightOfHT_diagWeightShift E (↑S : Set ι) k n) fun g ↦ by
      simp only [algDetChar_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun σ hσ ↦ ?_
      have hmem : σ ∈ (↑S : Set ι) := hσ
      rw [algWeightOfHT_snd_of_mem _ hmem, algWeightOfHT_snd_of_mem _ hmem,
        diagWeightShift_snd, Pi.neg_apply, ← zpow_add]
      congr 1; ring

@[simp, grind =] lemma algWeightOfHTShiftEquiv_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (k : (ι → ℤ) × (ι → ℤ)) (n : ι → ℤ)
    (P : algWeightSubmodule E (↑S : Set ι) (algWeightOfHT (↑S : Set ι) (diagWeightShift k n))) :
    algWeightOfHTShiftEquiv emb S k n P =
      (⟨P.1, (algWeightSubmodule_algWeightOfHT_diagWeightShift E (↑S : Set ι) k n) ▸ P.2⟩ :
        algWeightSubmodule E (↑S : Set ι) (algWeightOfHT (↑S : Set ι) k)) ⊗ₜ[E] (1 : E) := by
  simp only [algWeightOfHTShiftEquiv, algWeightTwistRightEquiv, Equiv.trans_apply, Equiv.mk_apply,
    tprodOfLinearCharacterEquivCharTwist_symm_apply]
  congr 1

@[simp, grind =] lemma algWeightOfHTShiftEquiv_symm_tmul_coe (emb : ι → (K →+* E)) (S : Finset ι)
    (k : (ι → ℤ) × (ι → ℤ)) (n : ι → ℤ)
    (Q : algWeightSubmodule E (↑S : Set ι) (algWeightOfHT (↑S : Set ι) k)) (c : E) :
    ((algWeightOfHTShiftEquiv emb S k n).symm (Q ⊗ₜ[E] c)).1 = c • Q.1 := by
  have heq : Q ⊗ₜ[E] c = algWeightOfHTShiftEquiv emb S k n
      (c • ⟨Q.1,
        (algWeightSubmodule_algWeightOfHT_diagWeightShift E (↑S : Set ι) k n).symm ▸ Q.2⟩) := by
    rw [algWeightOfHTShiftEquiv_apply]
    change Q ⊗ₜ[E] c = (c • Q) ⊗ₜ[E] (1 : E)
    rw [_root_.TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [heq, Equiv.symm_apply_apply]; rfl

end DeterminantWeightShifts

end Representation
