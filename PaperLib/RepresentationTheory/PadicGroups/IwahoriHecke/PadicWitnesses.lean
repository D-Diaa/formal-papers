module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete $p$-Adic Witnesses and Hypothesis-Sharpness Counterexamples

This module instantiates the Iwahori–Bruhat subgroup hierarchy, extended affine Weyl group,
Iwahori–Matsumoto length, and Hecke basis axioms concretely over the $p$-adic fields $\mathbb{Q}_p$
(`ℚ_[p]`) for $\mathrm{GL}_2(\mathbb{Q}_p)$ and $\mathrm{GL}_3(\mathbb{Q}_p)$, and establishes
six compiled sharpness counterexamples demonstrating the necessity of the structural hypotheses
in Iwahori–Bruhat and Iwahori–Matsumoto–Bernstein theory:

1. **Concrete $p$-adic local field instantiation (`padic*`)**: explicit uniformizer
   `PadicGroups.padicUniformizer`, uniformizer proof `PadicGroups.isUniformizer_padicUniformizer`,
   residue-field cardinality `PadicGroups.natCard_residueField_padic_eq`, lower bound
   `PadicGroups.padic_two_le_natCard_residueField`, and closed specializations at $p = 2, 3, 5$
   with zero `Fact` binders.
2. **Explicit Iwahori matrix witnesses (`gl2Witness*`, `padicGL3*`)**: upper-unitriangular and
   subdiagonal-uniformizer unipotent matrices in `iwahoriSubgroup ℚ_[p] 2` and
   `iwahoriSubgroup ℚ_[p] 3`, proving non-commutativity of the Iwahori subgroups.
3. **Affine Weyl length and infinite-order calculations (`padicWeyl2*`, `padicWeyl3*`)**: explicit
   length evaluations on `simpleFiniteRefl`, `affineRefl`, `omegaShift`, `s₁ * s₀`, and dominant
   coweights in ranks $2$ and $3$, together with infinite order of `s₁ * s₀` and infinitude of
   `ExtendedAffineWeyl 2` and `ExtendedAffineWeyl 3`.
4. **Compiled hypothesis-sharpness counterexamples (`sharpness_*`, `zeroHecke*`)**:
   * `PadicGroups.sharpness_swap_not_mem_iwahoriSubgroup_padic`: strictness of
     $I_2(\mathbb{Q}_p) < \mathrm{GL}_2(\mathbb{Z}_p)$.
   * `PadicGroups.sharpness_diag_uniformizer_not_mem_integralGLSubgroup_padic`: strictness of
     $\mathrm{GL}_2(\mathbb{Z}_2) < \mathrm{GL}_2(\mathbb{Q}_2)$.
   * `PadicGroups.sharpness_iwahoriLength_not_additive_opposite_coweights`: failure of coweight
     length additivity without joint dominance.
   * `PadicGroups.sharpness_basis_mul_ne_of_length_drop`: failure of $T_{w_1} T_{w_2} = T_{w_1 w_2}$
     when length drops and $q - 1 \ne 0$.
   * `PadicGroups.sharpness_zeroHecke_not_isUnit`: failure of invertibility of $T_s$ at $q = 0$
     on a concrete rank-$2$ $0$-Hecke algebra witness `PadicGroups.zeroHeckeGen`.
   * `PadicGroups.sharpness_hecke_not_mul_comm_rank_two`: non-commutativity of any rank-$2$
     Iwahori–Matsumoto Hecke algebra over $\mathbb{Z}$.

## Main declarations

* `PadicGroups.padicUniformizer`, `PadicGroups.isUniformizer_padicUniformizer`,
  `PadicGroups.padic_residue_natCast_self`, `PadicGroups.natCard_residueField_padic_eq`,
  `PadicGroups.padic_two_le_natCard_residueField`
* `PadicGroups.gl2WitnessIntUpper`, `PadicGroups.gl2WitnessUpper`,
  `PadicGroups.gl2WitnessIntLowerUnif`, `PadicGroups.gl2WitnessLowerUnif`,
  `PadicGroups.gl2Witness_iwahoriSubgroup_noncomm`
* `PadicGroups.padicGL3IntUpper`, `PadicGroups.padicGL3Upper`,
  `PadicGroups.padicGL3IntLowerUnif`, `PadicGroups.padicGL3LowerUnif`,
  `PadicGroups.padicGL3_iwahoriSubgroup_noncomm`
* `PadicGroups.padicWeyl2_simple_mul_affine_pow`, `PadicGroups.padicWeyl2_infinite`,
  `PadicGroups.padicWeyl3_infinite`
* `PadicGroups.sharpness_swap_not_mem_iwahoriSubgroup_padic`,
  `PadicGroups.sharpness_diag_uniformizer_not_mem_integralGLSubgroup_padic`,
  `PadicGroups.sharpness_iwahoriLength_not_additive_opposite_coweights`,
  `PadicGroups.sharpness_basis_mul_ne_of_length_drop`,
  `PadicGroups.zeroHeckeGen`, `PadicGroups.zeroHeckeBasis`,
  `PadicGroups.sharpness_zeroHecke_not_isUnit`,
  `PadicGroups.sharpness_hecke_not_mul_comm_rank_two`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
* D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press,
  Sections 4.6–4.7.
-/

@[expose] public section

namespace PadicGroups

open ValuativeRel IsLocalRing

/-! ### Private Structural Interface Lemmas -/

private lemma integralGLHom_apply_entry {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) (i j : Fin n) :
    (integralGLHom F n g : Matrix (Fin n) (Fin n) F) i j =
      algebraMap 𝒪[F] F ((g : Matrix (Fin n) (Fin n) 𝒪[F]) i j) :=
  rfl

private lemma residueGLHom_apply_entry {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) (i j : Fin n) :
    (residueGLHom F n g : Matrix (Fin n) (Fin n) 𝓀[F]) i j =
      IsLocalRing.residue 𝒪[F] ((g : Matrix (Fin n) (Fin n) 𝒪[F]) i j) :=
  rfl

private lemma integralGLHom_permutationGL {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    integralGLHom F n (TauCeti.permutationGL (k := 𝒪[F]) σ) =
      TauCeti.permutationGL (k := F) σ := by
  change Matrix.GeneralLinearGroup.map (algebraMap 𝒪[F] F)
    (TauCeti.permutationGL (k := 𝒪[F]) σ) = _
  exact TauCeti.map_permutationGL (algebraMap 𝒪[F] F) σ

private lemma residueGLHom_permutationGL {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    residueGLHom F n (TauCeti.permutationGL (k := 𝒪[F]) σ) =
      TauCeti.permutationGL (k := 𝓀[F]) σ := by
  change Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪[F])
    (TauCeti.permutationGL (k := 𝒪[F]) σ) = _
  exact TauCeti.map_permutationGL (IsLocalRing.residue 𝒪[F]) σ

private lemma mem_integralGLSubgroup_iff_exists {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) F} :
    g ∈ integralGLSubgroup F n ↔
      ∃ g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F], integralGLHom F n g₀ = g :=
  Iff.rfl

private lemma monomialGL_coweightElem_eq {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ}
    (μ : CoweightLattice n) :
    monomialGL ϖ (coweightElem μ) = TauCeti.diagGL (fun i ↦ ϖ ^ (μ i)) := by
  have hfactor : coweightElem μ = coweightElem μ * finiteWeylElem 1 := by
    rw [finiteWeylElem_one, mul_one]
  rw [hfactor, monomialGL_coweightElem_mul_finiteWeylElem, map_one, mul_one]

private lemma coweightElem_coweight_eq {n : ℕ} (μ : CoweightLattice n) :
    (coweightElem μ).coweight = μ :=
  rfl

private lemma coweightElem_perm_eq {n : ℕ} (μ : CoweightLattice n) :
    (coweightElem μ).perm = 1 :=
  rfl

private lemma iwahoriLength_eq_sum {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriLength w = ∑ p ∈ upperPairs n, iwahoriPairLength w p.1 p.2 :=
  rfl

private lemma iwahoriPairLength_of_lt {n : ℕ} (w : ExtendedAffineWeyl n) {a b : Fin n}
    (h : w.perm a < w.perm b) :
    iwahoriPairLength w a b = (w.coweight (w.perm a) - w.coweight (w.perm b)).natAbs := by
  change (if w.perm a < w.perm b then
      (w.coweight (w.perm a) - w.coweight (w.perm b)).natAbs
    else
      (w.coweight (w.perm b) - w.coweight (w.perm a) + 1).natAbs) = _
  simp [h]

/-! ### 1. Concrete $p$-Adic Uniformizers and Residue Cardinalities on `ℚ_[p]` -/

/-- The canonical uniformizer `p ∈ ℚ_[p]ˣ` of the $p$-adic field `ℚ_[p]`. -/
noncomputable def padicUniformizer (p : ℕ) [Fact (Nat.Prime p)] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)

/-- Coercing `padicUniformizer p` to `ℚ_[p]` recovers `(p : ℚ_[p])`. -/
@[simp]
theorem padicUniformizer_val (p : ℕ) [Fact (Nat.Prime p)] :
    ((padicUniformizer p : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) :=
  Units.val_mk0 _

/-- The prime element `padicUniformizer p` is a uniformizer of the local field `ℚ_[p]`. -/
theorem isUniformizer_padicUniformizer (p : ℕ) [Fact (Nat.Prime p)] :
    TauCeti.IsUniformizer ℚ_[p] (padicUniformizer p) :=
  TauCeti.Padic.isUniformizer_natCast_self p

/-- The additive normalized valuation of `padicUniformizer p` in `ℚ_[p]` equals `1`. -/
theorem padicUniformizer_normalizedValuation_toAdd (p : ℕ) [Fact (Nat.Prime p)] :
    (TauCeti.normalizedValuation ℚ_[p] (padicUniformizer p)).toAdd = 1 := by
  have hunif : TauCeti.normalizedValuation ℚ_[p] (padicUniformizer p) =
      Multiplicative.ofAdd 1 :=
    (TauCeti.isUniformizer_def (padicUniformizer p)).mp (isUniformizer_padicUniformizer p)
  rw [hunif]
  rfl

/-- In `𝒪[ℚ_[p]]`, the natural-number cast `(p : 𝒪[ℚ_[p]])` lies in the maximal ideal. -/
theorem padic_natCast_mem_maximalIdeal (p : ℕ) [Fact (Nat.Prime p)] :
    (p : 𝒪[ℚ_[p]]) ∈ IsLocalRing.maximalIdeal 𝒪[ℚ_[p]] :=
  (IsLocalRing.mem_maximalIdeal (p : 𝒪[ℚ_[p]])).mpr
    (mem_nonunits_iff.mpr (TauCeti.Padic.irreducible_natCast_self p).not_isUnit)

/-- Reduction modulo the maximal ideal maps `(p : 𝒪[ℚ_[p]])` to `0` in `𝓀[ℚ_[p]]`. -/
theorem padic_residue_natCast_self (p : ℕ) [Fact (Nat.Prime p)] :
    IsLocalRing.residue 𝒪[ℚ_[p]] (p : 𝒪[ℚ_[p]]) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (padic_natCast_mem_maximalIdeal p)

/-- The residue field `𝓀[ℚ_[p]]` has cardinality `p`. -/
theorem natCard_residueField_padic_eq (p : ℕ) [Fact (Nat.Prime p)] :
    Nat.card 𝓀[ℚ_[p]] = p :=
  Padic.natCard_residueField p

/-- Every $p$-adic residue field `𝓀[ℚ_[p]]` has at least two elements. -/
theorem padic_two_le_natCard_residueField (p : ℕ) [Fact (Nat.Prime p)] :
    2 ≤ Nat.card 𝓀[ℚ_[p]] := by
  rw [natCard_residueField_padic_eq p]
  exact (Fact.out : Nat.Prime p).two_le

/-- Over `ℤ`, the Hecke parameter `q - 1` with `q = |𝓀[ℚ_[p]]|` is nonzero for every prime `p`. -/
theorem padic_residueField_intCast_sub_one_ne_zero (p : ℕ) [Fact (Nat.Prime p)] :
    ((Nat.card 𝓀[ℚ_[p]] : ℤ) - 1) ≠ 0 := by
  have h2 : (2 : ℤ) ≤ (Nat.card 𝓀[ℚ_[p]] : ℤ) := by
    exact_mod_cast padic_two_le_natCard_residueField p
  omega

/-- Closed uniformizer witness for `ℚ_[2]` with zero `Fact` binders. -/
theorem padicUniformizer_two_isUniformizer :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    TauCeti.IsUniformizer ℚ_[2] (padicUniformizer 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isUniformizer_padicUniformizer 2

/-- Closed uniformizer witness for `ℚ_[3]` with zero `Fact` binders. -/
theorem padicUniformizer_three_isUniformizer :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    TauCeti.IsUniformizer ℚ_[3] (padicUniformizer 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isUniformizer_padicUniformizer 3

/-- Closed uniformizer witness for `ℚ_[5]` with zero `Fact` binders. -/
theorem padicUniformizer_five_isUniformizer :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    TauCeti.IsUniformizer ℚ_[5] (padicUniformizer 5) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact isUniformizer_padicUniformizer 5

/-- Closed residue-cardinality evaluation `|𝓀[ℚ_[2]]| = 2` with zero `Fact` binders. -/
theorem padic_natCard_residueField_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card 𝓀[ℚ_[2]] = 2 ∧ 2 ≤ Nat.card 𝓀[ℚ_[2]] := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨natCard_residueField_padic_eq 2, padic_two_le_natCard_residueField 2⟩

/-- Closed residue-cardinality evaluation `|𝓀[ℚ_[3]]| = 3` with zero `Fact` binders. -/
theorem padic_natCard_residueField_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Nat.card 𝓀[ℚ_[3]] = 3 ∧ 2 ≤ Nat.card 𝓀[ℚ_[3]] := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨natCard_residueField_padic_eq 3, padic_two_le_natCard_residueField 3⟩

/-- Closed residue-cardinality evaluation `|𝓀[ℚ_[5]]| = 5` with zero `Fact` binders. -/
theorem padic_natCard_residueField_five :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Nat.card 𝓀[ℚ_[5]] = 5 ∧ 2 ≤ Nat.card 𝓀[ℚ_[5]] := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨natCard_residueField_padic_eq 5, padic_two_le_natCard_residueField 5⟩

/-! ### 2. Explicit Iwahori Matrix Witnesses in `GL_2(ℚ_[p])` -/

private lemma fin2_pair_forall {P : Fin 2 → Fin 2 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0) (h11 : P 1 1) : ∀ i j, P i j := by
  intro i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma upper2_mul_inv {R : Type*} [CommRing R] (a : R) :
    Matrix.of ![![1, a], ![0, 1]] * Matrix.of ![![1, -a], ![0, 1]] =
      (1 : Matrix (Fin 2) (Fin 2) R) :=
  Matrix.ext (fin2_pair_forall (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
    (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply]))

private lemma lower2_mul_inv {R : Type*} [CommRing R] (c : R) :
    Matrix.of ![![1, 0], ![c, 1]] * Matrix.of ![![1, 0], ![-c, 1]] =
      (1 : Matrix (Fin 2) (Fin 2) R) :=
  Matrix.ext (fin2_pair_forall (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
    (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply]))

/-- Integral upper-unitriangular witness `[[1, 1], [0, 1]] ∈ GL_2(𝒪[ℚ_[p]])`. -/
noncomputable def gl2WitnessIntUpper (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix.GeneralLinearGroup (Fin 2) 𝒪[ℚ_[p]] where
  val := Matrix.of ![![1, 1], ![0, 1]]
  inv := Matrix.of ![![1, -1], ![0, 1]]
  val_inv := by exact upper2_mul_inv (1 : 𝒪[ℚ_[p]])
  inv_val := by simpa using upper2_mul_inv (-1 : 𝒪[ℚ_[p]])

/-- Embedded upper-unitriangular witness `[[1, 1], [0, 1]] ∈ GL_2(ℚ_[p])`. -/
noncomputable def gl2WitnessUpper (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] :=
  integralGLHom ℚ_[p] 2 (gl2WitnessIntUpper p)

@[simp]
theorem gl2WitnessUpper_coe (p : ℕ) [Fact (Nat.Prime p)] :
    (gl2WitnessUpper p : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      Matrix.of ![![1, 1], ![0, 1]] := by
  let f := algebraMap 𝒪[ℚ_[p]] ℚ_[p]
  exact Matrix.ext (fin2_pair_forall (map_one f) (map_one f) (map_zero f) (map_one f))

/-- Upper-unitriangular matrix `[[1, 1], [0, 1]]` lies in `iwahoriSubgroup ℚ_[p] 2`. -/
theorem gl2WitnessUpper_mem_iwahoriSubgroup (p : ℕ) [Fact (Nat.Prime p)] :
    gl2WitnessUpper p ∈ iwahoriSubgroup ℚ_[p] 2 := by
  rw [gl2WitnessUpper, integralGLHom_mem_iwahoriSubgroup_iff,
    mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
  intro i j hji
  rw [residueGLHom_apply_entry]
  change IsLocalRing.residue 𝒪[ℚ_[p]] ((Matrix.of ![![1, 1], ![0, 1]] :
    Matrix (Fin 2) (Fin 2) 𝒪[ℚ_[p]]) i j) = 0
  fin_cases i
  · exact absurd hji (Nat.not_lt_zero j.val)
  · fin_cases j
    · simp
    · exact absurd hji (lt_irrefl _)

/-- Integral subdiagonal-uniformizer unipotent witness `[[1, 0], [p, 1]] ∈ GL_2(𝒪[ℚ_[p]])`. -/
noncomputable def gl2WitnessIntLowerUnif (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix.GeneralLinearGroup (Fin 2) 𝒪[ℚ_[p]] where
  val := Matrix.of ![![1, 0], ![(p : 𝒪[ℚ_[p]]), 1]]
  inv := Matrix.of ![![1, 0], ![-(p : 𝒪[ℚ_[p]]), 1]]
  val_inv := by exact lower2_mul_inv (p : 𝒪[ℚ_[p]])
  inv_val := by simpa using lower2_mul_inv (-(p : 𝒪[ℚ_[p]]))

/-- Embedded subdiagonal-uniformizer unipotent witness `[[1, 0], [p, 1]] ∈ GL_2(ℚ_[p])`. -/
noncomputable def gl2WitnessLowerUnif (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] :=
  integralGLHom ℚ_[p] 2 (gl2WitnessIntLowerUnif p)

@[simp]
theorem gl2WitnessLowerUnif_coe (p : ℕ) [Fact (Nat.Prime p)] :
    (gl2WitnessLowerUnif p : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      Matrix.of ![![1, 0], ![(p : ℚ_[p]), 1]] := by
  let f := algebraMap 𝒪[ℚ_[p]] ℚ_[p]
  exact Matrix.ext (fin2_pair_forall (map_one f) (map_zero f) (map_natCast f p) (map_one f))

/-- Subdiagonal uniformizer matrix `[[1, 0], [p, 1]]` lies in `iwahoriSubgroup ℚ_[p] 2`. -/
theorem gl2WitnessLowerUnif_mem_iwahoriSubgroup (p : ℕ) [Fact (Nat.Prime p)] :
    gl2WitnessLowerUnif p ∈ iwahoriSubgroup ℚ_[p] 2 := by
  rw [gl2WitnessLowerUnif, integralGLHom_mem_iwahoriSubgroup_iff,
    mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
  intro i j hji
  rw [residueGLHom_apply_entry]
  change IsLocalRing.residue 𝒪[ℚ_[p]] ((Matrix.of ![![1, 0], ![(p : 𝒪[ℚ_[p]]), 1]] :
    Matrix (Fin 2) (Fin 2) 𝒪[ℚ_[p]]) i j) = 0
  fin_cases i
  · exact absurd hji (Nat.not_lt_zero j.val)
  · fin_cases j
    · simpa using padic_residue_natCast_self p
    · exact absurd hji (lt_irrefl _)

/-- In `GL_2(ℚ_[p])`, `[[1, 1], [0, 1]]` and `[[1, 0], [p, 1]]` do not commute. -/
theorem gl2Witness_mul_ne_comm (p : ℕ) [Fact (Nat.Prime p)] :
    gl2WitnessUpper p * gl2WitnessLowerUnif p ≠
      gl2WitnessLowerUnif p * gl2WitnessUpper p := by
  intro hcomm
  have hentry :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] ↦
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0) hcomm
  simp only [Units.val_mul, gl2WitnessUpper_coe, gl2WitnessLowerUnif_coe,
    Matrix.mul_apply, Fin.sum_univ_two] at hentry
  have hp0 : (p : ℚ_[p]) = 0 := by
    simpa using hentry
  exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hp0

/-- The Iwahori subgroup `iwahoriSubgroup ℚ_[p] 2` is non-abelian for every prime `p`. -/
theorem gl2Witness_iwahoriSubgroup_noncomm (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ g₁ ∈ iwahoriSubgroup ℚ_[p] 2, ∃ g₂ ∈ iwahoriSubgroup ℚ_[p] 2,
      g₁ * g₂ ≠ g₂ * g₁ :=
  ⟨gl2WitnessUpper p, gl2WitnessUpper_mem_iwahoriSubgroup p,
    gl2WitnessLowerUnif p, gl2WitnessLowerUnif_mem_iwahoriSubgroup p,
    gl2Witness_mul_ne_comm p⟩

/-- Closed non-commutativity of `iwahoriSubgroup ℚ_[2] 2` with zero `Fact` binders. -/
theorem gl2Witness_iwahoriSubgroup_noncomm_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ g₁ ∈ iwahoriSubgroup ℚ_[2] 2, ∃ g₂ ∈ iwahoriSubgroup ℚ_[2] 2,
      g₁ * g₂ ≠ g₂ * g₁ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact gl2Witness_iwahoriSubgroup_noncomm 2

/-- Closed non-commutativity of `iwahoriSubgroup ℚ_[3] 2` with zero `Fact` binders. -/
theorem gl2Witness_iwahoriSubgroup_noncomm_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ g₁ ∈ iwahoriSubgroup ℚ_[3] 2, ∃ g₂ ∈ iwahoriSubgroup ℚ_[3] 2,
      g₁ * g₂ ≠ g₂ * g₁ := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact gl2Witness_iwahoriSubgroup_noncomm 3

/-- Closed non-commutativity of `iwahoriSubgroup ℚ_[5] 2` with zero `Fact` binders. -/
theorem gl2Witness_iwahoriSubgroup_noncomm_five :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ g₁ ∈ iwahoriSubgroup ℚ_[5] 2, ∃ g₂ ∈ iwahoriSubgroup ℚ_[5] 2,
      g₁ * g₂ ≠ g₂ * g₁ := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact gl2Witness_iwahoriSubgroup_noncomm 5

/-! ### 3. Explicit Iwahori Matrix Witnesses in `GL_3(ℚ_[p])` -/

private lemma fin3_pair_forall {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) : ∀ i j, P i j := by
  intro i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact h10
    · exact h11
    · exact h12
  · fin_cases j
    · exact h20
    · exact h21
    · exact h22

private lemma fin3_strict_lower_forall {P : Fin 3 → Fin 3 → Prop}
    (h10 : P 1 0) (h20 : P 2 0) (h21 : P 2 1) : ∀ ⦃i j : Fin 3⦄, j < i → P i j := by
  intro i j hji
  fin_cases i
  · exact absurd hji (Nat.not_lt_zero j.val)
  · fin_cases j
    · exact h10
    · exact absurd hji (lt_irrefl _)
    · exact absurd hji (by decide)
  · fin_cases j
    · exact h20
    · exact h21
    · exact absurd hji (lt_irrefl _)

private lemma upper3_corner_mul_inv {R : Type*} [CommRing R] (a : R) :
    Matrix.of ![![1, 0, a], ![0, 1, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, -a], ![0, 1, 0], ![0, 0, 1]] =
      (1 : Matrix (Fin 3) (Fin 3) R) :=
  Matrix.ext (fin3_pair_forall
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three]))

private lemma lower3_corner_mul_inv {R : Type*} [CommRing R] (c : R) :
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![c, 0, 1]] *
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-c, 0, 1]] =
      (1 : Matrix (Fin 3) (Fin 3) R) :=
  Matrix.ext (fin3_pair_forall
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three]))

/-- Integral upper-corner unipotent witness `[[1, 0, 1], [0, 1, 0], [0, 0, 1]] ∈ GL_3(𝒪[ℚ_[p]])`. -/
noncomputable def padicGL3IntUpper (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix.GeneralLinearGroup (Fin 3) 𝒪[ℚ_[p]] where
  val := Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![1, 0, -1], ![0, 1, 0], ![0, 0, 1]]
  val_inv := by exact upper3_corner_mul_inv (1 : 𝒪[ℚ_[p]])
  inv_val := by simpa using upper3_corner_mul_inv (-1 : 𝒪[ℚ_[p]])

/-- Embedded upper-corner unipotent witness in `GL_3(ℚ_[p])`. -/
noncomputable def padicGL3Upper (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix.GeneralLinearGroup (Fin 3) ℚ_[p] :=
  integralGLHom ℚ_[p] 3 (padicGL3IntUpper p)

@[simp]
theorem padicGL3Upper_coe (p : ℕ) [Fact (Nat.Prime p)] :
    (padicGL3Upper p : Matrix (Fin 3) (Fin 3) ℚ_[p]) =
      Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]] := by
  let f := algebraMap 𝒪[ℚ_[p]] ℚ_[p]
  exact Matrix.ext (fin3_pair_forall (map_one f) (map_zero f) (map_one f)
    (map_zero f) (map_one f) (map_zero f) (map_zero f) (map_zero f) (map_one f))

/-- `padicGL3Upper p` lies in the rank-3 Iwahori subgroup `iwahoriSubgroup ℚ_[p] 3`. -/
theorem padicGL3Upper_mem_iwahoriSubgroup (p : ℕ) [Fact (Nat.Prime p)] :
    padicGL3Upper p ∈ iwahoriSubgroup ℚ_[p] 3 := by
  rw [padicGL3Upper, integralGLHom_mem_iwahoriSubgroup_iff,
    mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
  let r := IsLocalRing.residue 𝒪[ℚ_[p]]
  exact fin3_strict_lower_forall (map_zero r) (map_zero r) (map_zero r)

/-- Integral lower-corner uniformizer witness
`[[1, 0, 0], [0, 1, 0], [p, 0, 1]] ∈ GL_3(𝒪[ℚ_[p]])`. -/
noncomputable def padicGL3IntLowerUnif (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix.GeneralLinearGroup (Fin 3) 𝒪[ℚ_[p]] where
  val := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![(p : 𝒪[ℚ_[p]]), 0, 1]]
  inv := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-(p : 𝒪[ℚ_[p]]), 0, 1]]
  val_inv := by exact lower3_corner_mul_inv (p : 𝒪[ℚ_[p]])
  inv_val := by simpa using lower3_corner_mul_inv (-(p : 𝒪[ℚ_[p]]))

/-- Embedded lower-corner uniformizer witness in `GL_3(ℚ_[p])`. -/
noncomputable def padicGL3LowerUnif (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix.GeneralLinearGroup (Fin 3) ℚ_[p] :=
  integralGLHom ℚ_[p] 3 (padicGL3IntLowerUnif p)

@[simp]
theorem padicGL3LowerUnif_coe (p : ℕ) [Fact (Nat.Prime p)] :
    (padicGL3LowerUnif p : Matrix (Fin 3) (Fin 3) ℚ_[p]) =
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![(p : ℚ_[p]), 0, 1]] := by
  let f := algebraMap 𝒪[ℚ_[p]] ℚ_[p]
  exact Matrix.ext (fin3_pair_forall (map_one f) (map_zero f) (map_zero f)
    (map_zero f) (map_one f) (map_zero f) (map_natCast f p) (map_zero f) (map_one f))

/-- `padicGL3LowerUnif p` lies in `iwahoriSubgroup ℚ_[p] 3` since `p ∈ 𝓂[ℚ_[p]]`. -/
theorem padicGL3LowerUnif_mem_iwahoriSubgroup (p : ℕ) [Fact (Nat.Prime p)] :
    padicGL3LowerUnif p ∈ iwahoriSubgroup ℚ_[p] 3 := by
  rw [padicGL3LowerUnif, integralGLHom_mem_iwahoriSubgroup_iff,
    mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
  let r := IsLocalRing.residue 𝒪[ℚ_[p]]
  exact fin3_strict_lower_forall (map_zero r) (padic_residue_natCast_self p) (map_zero r)

/-- In `GL_3(ℚ_[p])`, `padicGL3Upper p` and `padicGL3LowerUnif p` do not commute. -/
theorem padicGL3_mul_ne_comm (p : ℕ) [Fact (Nat.Prime p)] :
    padicGL3Upper p * padicGL3LowerUnif p ≠
      padicGL3LowerUnif p * padicGL3Upper p := by
  intro hcomm
  have hentry :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin 3) ℚ_[p] ↦
      (g : Matrix (Fin 3) (Fin 3) ℚ_[p]) 0 0) hcomm
  simp only [Units.val_mul, padicGL3Upper_coe, padicGL3LowerUnif_coe,
    Matrix.mul_apply, Fin.sum_univ_three] at hentry
  have hp0 : (p : ℚ_[p]) = 0 := by
    simpa using hentry
  exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hp0

/-- The rank-3 Iwahori subgroup `iwahoriSubgroup ℚ_[p] 3` is non-abelian for every prime `p`. -/
theorem padicGL3_iwahoriSubgroup_noncomm (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ g₁ ∈ iwahoriSubgroup ℚ_[p] 3, ∃ g₂ ∈ iwahoriSubgroup ℚ_[p] 3,
      g₁ * g₂ ≠ g₂ * g₁ :=
  ⟨padicGL3Upper p, padicGL3Upper_mem_iwahoriSubgroup p,
    padicGL3LowerUnif p, padicGL3LowerUnif_mem_iwahoriSubgroup p,
    padicGL3_mul_ne_comm p⟩

/-- Closed non-commutativity of `iwahoriSubgroup ℚ_[2] 3` with zero `Fact` binders. -/
theorem padicGL3_iwahoriSubgroup_noncomm_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ g₁ ∈ iwahoriSubgroup ℚ_[2] 3, ∃ g₂ ∈ iwahoriSubgroup ℚ_[2] 3,
      g₁ * g₂ ≠ g₂ * g₁ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact padicGL3_iwahoriSubgroup_noncomm 2

/-! ### 4. Length, Translation, and Infinite-Order Calculations in `W̃_2` and `W̃_3` -/

/-- In `ExtendedAffineWeyl 2`, the simple finite reflection `s_1` has length `1`. -/
theorem padicWeyl2_iwahoriLength_simpleFiniteRefl :
    iwahoriLength (simpleFiniteRefl (0 : Fin 2) (by decide)) = 1 := by decide

/-- In `ExtendedAffineWeyl 2`, the affine reflection `s_0` has length `1`. -/
theorem padicWeyl2_iwahoriLength_affineRefl :
    iwahoriLength (affineRefl 2 (by decide)) = 1 := by decide

/-- In `ExtendedAffineWeyl 2`, the alcove stabilizer generator `ω_2` has length `0`. -/
theorem padicWeyl2_iwahoriLength_omegaShift :
    iwahoriLength (omegaShift 2) = 0 :=
  iwahoriLength_omegaShift 2

/-- In `ExtendedAffineWeyl 2`, `s_1 * s_0` has length `2`. -/
theorem padicWeyl2_iwahoriLength_simple_mul_affine :
    iwahoriLength (simpleFiniteRefl (0 : Fin 2) (by decide) * affineRefl 2 (by decide)) = 2 := by
  decide

/-- In `ExtendedAffineWeyl 2`, the dominant coweight `(2, 0)` has length `2`. -/
theorem padicWeyl2_iwahoriLength_coweight_two_zero :
    iwahoriLength (coweightElem (![2, 0] : CoweightLattice 2)) = 2 := by decide

/-- Conjugating `s_1` by `ω_2` in `ExtendedAffineWeyl 2` yields the affine reflection `s_0`. -/
theorem padicWeyl2_omegaShift_conj_simpleFiniteRefl :
    omegaShift 2 * simpleFiniteRefl (0 : Fin 2) (by decide) * (omegaShift 2)⁻¹ =
      affineRefl 2 (by decide) := by
  ext i
  · decide +revert
  · decide +revert

/-- Squaring `ω_2` in `ExtendedAffineWeyl 2` yields the central translation `(1, 1)`. -/
theorem padicWeyl2_omegaShift_sq :
    omegaShift 2 * omegaShift 2 = coweightElem (![1, 1] : CoweightLattice 2) := by
  ext i
  · decide +revert
  · decide +revert

/-- In `ExtendedAffineWeyl 2`, the product `s_1 * s_0` is the coroot translation `(1, -1)`. -/
theorem padicWeyl2_simple_mul_affine_eq :
    simpleFiniteRefl (0 : Fin 2) (by decide) * affineRefl 2 (by decide) =
      coweightElem (![1, -1] : CoweightLattice 2) := by
  ext i
  · decide +revert
  · decide +revert

/-- Powers of `coweightElem μ` add coweights by integer scalar multiplication `m • μ`. -/
theorem padicWeyl_coweightElem_pow {n : ℕ} (μ : CoweightLattice n) (m : ℕ) :
    (coweightElem μ) ^ m = coweightElem (m • μ) := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← coweightElem_add, succ_nsmul]

/-- Closed-form coweight of `(s_1 * s_0) ^ m` in `ExtendedAffineWeyl 2`: `(m, -m)`. -/
theorem padicWeyl2_simple_mul_affine_pow (m : ℕ) :
    (simpleFiniteRefl (0 : Fin 2) (by decide) * affineRefl 2 (by decide)) ^ m =
      coweightElem ![(m : ℤ), -(m : ℤ)] := by
  rw [padicWeyl2_simple_mul_affine_eq, padicWeyl_coweightElem_pow]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp

/-- Even powers `(s_1 * s_0) ^ (2 * m)` in `ExtendedAffineWeyl 2` have coweight `(2m, -2m)`. -/
theorem padicWeyl2_simple_mul_affine_even_pow_coweight (m : ℕ) :
    ((simpleFiniteRefl (0 : Fin 2) (by decide) * affineRefl 2 (by decide)) ^ (2 * m)).coweight =
      ![2 * (m : ℤ), -(2 * (m : ℤ))] := by
  rw [padicWeyl2_simple_mul_affine_pow (2 * m), coweightElem_coweight_eq]
  push_cast
  rfl

private lemma upperPairs_two_eq : upperPairs 2 = {(0, 1)} := by decide

/-- Closed-form length of any pure coweight translation in `ExtendedAffineWeyl 2`. -/
theorem padicWeyl2_iwahoriLength_coweightElem (μ : CoweightLattice 2) :
    iwahoriLength (coweightElem μ) = (μ 0 - μ 1).natAbs := by
  rw [iwahoriLength_eq_sum, upperPairs_two_eq, Finset.sum_singleton]
  have hlt : (coweightElem μ).perm (0 : Fin 2) < (coweightElem μ).perm (1 : Fin 2) := by
    rw [coweightElem_perm_eq]
    decide
  rw [iwahoriPairLength_of_lt (coweightElem μ) hlt, coweightElem_perm_eq,
    coweightElem_coweight_eq]
  rfl

/-- For every `m : ℕ`, `iwahoriLength ((s_1 * s_0) ^ m) = 2 * m` in `ExtendedAffineWeyl 2`. -/
theorem padicWeyl2_iwahoriLength_simple_mul_affine_pow (m : ℕ) :
    iwahoriLength
      ((simpleFiniteRefl (0 : Fin 2) (by decide) * affineRefl 2 (by decide)) ^ m) = 2 * m := by
  rw [padicWeyl2_simple_mul_affine_pow, padicWeyl2_iwahoriLength_coweightElem]
  have hsub : (![(m : ℤ), -(m : ℤ)] : CoweightLattice 2) 0 -
      (![(m : ℤ), -(m : ℤ)] : CoweightLattice 2) 1 = ((2 * m : ℕ) : ℤ) := by
    simp
    omega
  rw [hsub, Int.natAbs_natCast]

/-- The Coxeter element `s_1 * s_0` has infinite order in `ExtendedAffineWeyl 2`. -/
theorem padicWeyl2_not_isOfFinOrder_simple_mul_affine :
    ¬ IsOfFinOrder (simpleFiniteRefl (0 : Fin 2) (by decide) * affineRefl 2 (by decide)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨m, hm_pos, hm_eq⟩
  have hlen := congrArg iwahoriLength hm_eq
  rw [padicWeyl2_iwahoriLength_simple_mul_affine_pow, iwahoriLength_one] at hlen
  omega

/-- The power map `m ↦ (s_1 * s_0) ^ m` from `ℕ` to `ExtendedAffineWeyl 2` is injective. -/
theorem padicWeyl2_simple_mul_affine_pow_injective :
    Function.Injective
      (fun m : ℕ ↦ (simpleFiniteRefl (0 : Fin 2) (by decide) * affineRefl 2 (by decide)) ^ m) := by
  intro m₁ m₂ h
  have hlen := congrArg iwahoriLength h
  rw [padicWeyl2_iwahoriLength_simple_mul_affine_pow,
    padicWeyl2_iwahoriLength_simple_mul_affine_pow] at hlen
  omega

/-- The extended affine Weyl group `ExtendedAffineWeyl 2` is infinite. -/
theorem padicWeyl2_infinite : Infinite (ExtendedAffineWeyl 2) :=
  Infinite.of_injective _ padicWeyl2_simple_mul_affine_pow_injective

/-- In `ExtendedAffineWeyl 3`, the simple reflections `s_1`, `s_2`, and `s_0` each have length `1`,
while `ω_3` has length `0`. -/
theorem padicWeyl3_iwahoriLength_generators :
    iwahoriLength (simpleFiniteRefl (0 : Fin 3) (by decide)) = 1 ∧
      iwahoriLength (simpleFiniteRefl (1 : Fin 3) (by decide)) = 1 ∧
      iwahoriLength (affineRefl 3 (by decide)) = 1 ∧
      iwahoriLength (omegaShift 3) = 0 := by
  refine ⟨by decide, by decide, by decide, iwahoriLength_omegaShift 3⟩

/-- In `ExtendedAffineWeyl 3`, `s_1` and `s_2` satisfy the braid relation
`s_1 s_2 s_1 = s_2 s_1 s_2` with common Iwahori length `3`. -/
theorem padicWeyl3_braid_and_length :
    let s₁ := simpleFiniteRefl (0 : Fin 3) (by decide)
    let s₂ := simpleFiniteRefl (1 : Fin 3) (by decide)
    s₁ * s₂ * s₁ = s₂ * s₁ * s₂ ∧ iwahoriLength (s₁ * s₂ * s₁) = 3 := by
  refine ⟨?_, by decide⟩
  ext i
  · decide +revert
  · decide +revert

/-- In `ExtendedAffineWeyl 3`, the staircase dominant coweight `(2, 1, 0)` has length `4`,
agreeing with `⟨2ρ, (2, 1, 0)⟩ = 4`. -/
theorem padicWeyl3_iwahoriLength_dominantStaircase :
    IsDominantCoweight (![2, 1, 0] : CoweightLattice 3) ∧
      iwahoriLength (coweightElem (![2, 1, 0] : CoweightLattice 3)) = 4 ∧
      twoRhoEval (![2, 1, 0] : CoweightLattice 3) = 4 := by
  refine ⟨?_, by decide, by decide⟩
  intro i j hij
  decide +revert

/-- `ExtendedAffineWeyl 3` is infinite via powers of the dominant translation `(1, 0, 0)`. -/
theorem padicWeyl3_infinite : Infinite (ExtendedAffineWeyl 3) := by
  refine Infinite.of_injective
    (fun m : ℕ ↦ (coweightElem (![1, 0, 0] : CoweightLattice 3)) ^ m) ?_
  intro m₁ m₂ h
  have hc := congrArg (fun w : ExtendedAffineWeyl 3 ↦ w.coweight 0) h
  dsimp only at hc
  rw [padicWeyl_coweightElem_pow, padicWeyl_coweightElem_pow,
    coweightElem_coweight_eq, coweightElem_coweight_eq] at hc
  simpa using hc

/-! ### 5. Subgroup Filtration & Coweight-Dominance Sharpness Counterexamples (Sharpness 1–3) -/

/-- **Sharpness 1** (`sharpness_swap_not_mem_iwahoriSubgroup_padic`): the coordinate-swap
permutation matrix lies in `GL_2(ℤ_p)` (`integralGLSubgroup ℚ_[p] 2`), yet does **not** lie in
the Iwahori subgroup `iwahoriSubgroup ℚ_[p] 2`. -/
theorem sharpness_swap_not_mem_iwahoriSubgroup_padic (p : ℕ) [Fact (Nat.Prime p)] :
    TauCeti.permutationGL (k := ℚ_[p]) (Equiv.swap (0 : Fin 2) 1) ∈
        integralGLSubgroup ℚ_[p] 2 ∧
      TauCeti.permutationGL (k := ℚ_[p]) (Equiv.swap (0 : Fin 2) 1) ∉
        iwahoriSubgroup ℚ_[p] 2 := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  have hmem_int : TauCeti.permutationGL (k := ℚ_[p]) σ ∈ integralGLSubgroup ℚ_[p] 2 :=
    mem_integralGLSubgroup_iff_exists.mpr
      ⟨TauCeti.permutationGL (k := 𝒪[ℚ_[p]]) σ, integralGLHom_permutationGL σ⟩
  refine ⟨hmem_int, ?_⟩
  intro hmem_iw
  rw [← integralGLHom_permutationGL (F := ℚ_[p]) σ,
    integralGLHom_mem_iwahoriSubgroup_iff, mem_iwahoriIntSubgroup_iff,
    residueGLHom_permutationGL, TauCeti.UpperTriangularGroup.mem_iff] at hmem_iw
  have h10 :
      (TauCeti.permutationGL (k := 𝓀[ℚ_[p]]) σ : Matrix (Fin 2) (Fin 2) 𝓀[ℚ_[p]]) 1 0 = 0 :=
    hmem_iw (show (0 : Fin 2) < (1 : Fin 2) by decide)
  have h10_one :
      (TauCeti.permutationGL (k := 𝓀[ℚ_[p]]) σ : Matrix (Fin 2) (Fin 2) 𝓀[ℚ_[p]]) 1 0 = 1 := by
    rw [TauCeti.permutationGL_coe]
    simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  exact one_ne_zero (h10_one.symm.trans h10)

/-- The inclusion `iwahoriSubgroup ℚ_[p] 2 < integralGLSubgroup ℚ_[p] 2` is strict. -/
theorem sharpness_iwahoriSubgroup_lt_integralGLSubgroup_padic (p : ℕ) [Fact (Nat.Prime p)] :
    iwahoriSubgroup ℚ_[p] 2 < integralGLSubgroup ℚ_[p] 2 := by
  refine lt_of_le_not_ge (iwahoriSubgroup_le_integralGLSubgroup ℚ_[p] 2) ?_
  intro hge
  obtain ⟨hmem_int, hnot_iw⟩ := sharpness_swap_not_mem_iwahoriSubgroup_padic p
  exact hnot_iw (hge hmem_int)

/-- Rank-3 strictness: `iwahoriSubgroup ℚ_[p] 3 < integralGLSubgroup ℚ_[p] 3`. -/
theorem sharpness_iwahoriSubgroup_lt_integralGLSubgroup_padic_three (p : ℕ) [Fact (Nat.Prime p)] :
    iwahoriSubgroup ℚ_[p] 3 < integralGLSubgroup ℚ_[p] 3 := by
  refine lt_of_le_not_ge (iwahoriSubgroup_le_integralGLSubgroup ℚ_[p] 3) ?_
  intro hge
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  have hmem_int : TauCeti.permutationGL (k := ℚ_[p]) σ ∈ integralGLSubgroup ℚ_[p] 3 :=
    mem_integralGLSubgroup_iff_exists.mpr
      ⟨TauCeti.permutationGL (k := 𝒪[ℚ_[p]]) σ, integralGLHom_permutationGL σ⟩
  have hmem_iw : TauCeti.permutationGL (k := ℚ_[p]) σ ∈ iwahoriSubgroup ℚ_[p] 3 := hge hmem_int
  rw [← integralGLHom_permutationGL (F := ℚ_[p]) σ,
    integralGLHom_mem_iwahoriSubgroup_iff, mem_iwahoriIntSubgroup_iff,
    residueGLHom_permutationGL, TauCeti.UpperTriangularGroup.mem_iff] at hmem_iw
  have h10 :
      (TauCeti.permutationGL (k := 𝓀[ℚ_[p]]) σ : Matrix (Fin 3) (Fin 3) 𝓀[ℚ_[p]]) 1 0 = 0 :=
    hmem_iw (show (0 : Fin 3) < (1 : Fin 3) by decide)
  have h10_one :
      (TauCeti.permutationGL (k := 𝓀[ℚ_[p]]) σ : Matrix (Fin 3) (Fin 3) 𝓀[ℚ_[p]]) 1 0 = 1 := by
    rw [TauCeti.permutationGL_coe]
    simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  exact one_ne_zero (h10_one.symm.trans h10)

/-- General $p$-adic diagonal-uniformizer non-integrality: `diag(p, 1)` does not lie in
`integralGLSubgroup ℚ_[p] 2` because its inverse entry `p⁻¹` is not in `𝒪[ℚ_[p]]`. -/
theorem padic_diag_uniformizer_not_mem_integralGLSubgroup (p : ℕ) [Fact (Nat.Prime p)] :
    monomialGL (padicUniformizer p) (coweightElem (![1, 0] : CoweightLattice 2)) ∉
      integralGLSubgroup ℚ_[p] 2 := by
  intro hmem
  have hinv_mem :
      (monomialGL (padicUniformizer p) (coweightElem (![1, 0] : CoweightLattice 2)))⁻¹ ∈
        integralGLSubgroup ℚ_[p] 2 :=
    (integralGLSubgroup ℚ_[p] 2).inv_mem hmem
  obtain ⟨h₀, hh₀⟩ := mem_integralGLSubgroup_iff_exists.mp hinv_mem
  have hentry :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] ↦
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0) hh₀
  rw [integralGLHom_apply_entry, monomialGL_coweightElem_eq, ← map_inv,
    TauCeti.diagGL_apply] at hentry
  simp only [↓reduceIte, Pi.inv_apply, Matrix.cons_val_zero, zpow_one, Units.val_inv_eq_inv_val,
    padicUniformizer_val] at hentry
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hmul : (p : 𝒪[ℚ_[p]]) * ((h₀ : Matrix (Fin 2) (Fin 2) 𝒪[ℚ_[p]]) 0 0) = 1 := by
    apply Subtype.ext
    push_cast
    change (p : ℚ_[p]) * algebraMap 𝒪[ℚ_[p]] ℚ_[p]
      ((h₀ : Matrix (Fin 2) (Fin 2) 𝒪[ℚ_[p]]) 0 0) = 1
    rw [hentry]
    exact mul_inv_cancel₀ hp_ne
  have hunit : IsUnit (p : 𝒪[ℚ_[p]]) := by
    let u₀ : 𝒪[ℚ_[p]] := (h₀ : Matrix (Fin 2) (Fin 2) 𝒪[ℚ_[p]]) 0 0
    exact ⟨⟨(p : 𝒪[ℚ_[p]]), u₀, hmul, by simpa [mul_comm] using hmul⟩, rfl⟩
  exact (TauCeti.Padic.irreducible_natCast_self p).not_isUnit hunit

/-- **Sharpness 2** (`sharpness_diag_uniformizer_not_mem_integralGLSubgroup_padic`): over `ℚ_[2]`
with zero `Fact` binders, the monomial uniformizer matrix `diag(2, 1)` does **not** lie in
`integralGLSubgroup ℚ_[2] 2`. -/
theorem sharpness_diag_uniformizer_not_mem_integralGLSubgroup_padic :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    monomialGL (padicUniformizer 2) (coweightElem (![1, 0] : CoweightLattice 2)) ∉
      integralGLSubgroup ℚ_[2] 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact padic_diag_uniformizer_not_mem_integralGLSubgroup 2

/-- Strict two-step subgroup filtration `I_2(ℚ_[p]) < GL_2(ℤ_p) < GL_2(ℚ_[p])` for every prime `p`.
-/
theorem sharpness_subgroup_filtration_strict_padic (p : ℕ) [Fact (Nat.Prime p)] :
    iwahoriSubgroup ℚ_[p] 2 < integralGLSubgroup ℚ_[p] 2 ∧
      integralGLSubgroup ℚ_[p] 2 < ⊤ := by
  refine ⟨sharpness_iwahoriSubgroup_lt_integralGLSubgroup_padic p, ?_⟩
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem :
      monomialGL (padicUniformizer p) (coweightElem (![1, 0] : CoweightLattice 2)) ∈
        integralGLSubgroup ℚ_[p] 2 := by
    rw [htop]
    trivial
  exact padic_diag_uniformizer_not_mem_integralGLSubgroup p hmem

/-- Dominance status of the opposite coweights `λ = (1, 0)` and `μ = (-1, 0)` in `X_*(T_2)`. -/
theorem sharpness_opposite_coweights_dominance :
    IsDominantCoweight (![1, 0] : CoweightLattice 2) ∧
      ¬ IsDominantCoweight (![-1, 0] : CoweightLattice 2) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    decide +revert
  · intro hdom
    exact absurd (hdom 0 1 (by decide)) (by decide)

/-- **Sharpness 3** (`sharpness_iwahoriLength_not_additive_opposite_coweights`): dominance cannot
be dropped in coweight length additivity `ℓ(λ + μ) = ℓ(λ) + ℓ(μ)`. For `λ = (1, 0)` (dominant) and
`μ = (-1, 0)` (anti-dominant), `ℓ(λ + μ) = 0 ≠ 2 = ℓ(λ) + ℓ(μ)`. -/
theorem sharpness_iwahoriLength_not_additive_opposite_coweights :
    let lam : CoweightLattice 2 := ![1, 0]
    let mu : CoweightLattice 2 := ![-1, 0]
    iwahoriLength (coweightElem (lam + mu)) = 0 ∧
      iwahoriLength (coweightElem lam) + iwahoriLength (coweightElem mu) = 2 ∧
      iwahoriLength (coweightElem (lam + mu)) ≠
        iwahoriLength (coweightElem lam) + iwahoriLength (coweightElem mu) := by
  dsimp only
  have hsum : (![1, 0] : CoweightLattice 2) + ![-1, 0] = 0 := by
    funext i
    decide +revert
  have h0 : iwahoriLength (coweightElem ((![1, 0] : CoweightLattice 2) + ![-1, 0])) = 0 := by
    rw [hsum, coweightElem_zero, iwahoriLength_one]
  have h2 :
      iwahoriLength (coweightElem (![1, 0] : CoweightLattice 2)) +
        iwahoriLength (coweightElem (![-1, 0] : CoweightLattice 2)) = 2 := by
    decide
  refine ⟨h0, h2, ?_⟩
  omega

/-! ### 6. Hecke Algebra Sharpness Counterexamples and Zero-Hecke Witness (Sharpness 4–6) -/

private lemma ring_sq_of_quadratic {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (q : R) (T : A) (hquad : (T + 1) * (T - algebraMap R A q) = 0) :
    T * T = (q - 1) • T + q • (1 : A) := by
  have hcomm : T * algebraMap R A q = algebraMap R A q * T :=
    (Algebra.commutes q T).symm
  have hexpand :
      (T + 1) * (T - algebraMap R A q) =
        T * T - ((q - 1) • T + q • (1 : A)) := by
    rw [add_mul, one_mul, mul_sub, hcomm, sub_smul, one_smul,
      Algebra.smul_def, Algebra.smul_def, mul_one]
    abel
  rw [hexpand] at hquad
  exact sub_eq_zero.mp hquad

/-- Quadratic expansion `T_{s_i}^2 = (q - 1) • T_{s_i} + q • T_1` for any finite simple reflection
in an `IwahoriMatsumotoBasis`. -/
theorem padicHecke_basis_simpleFiniteRefl_sq {R : Type*} [CommRing R] {q : R} {n : ℕ}
    {A : Type*} [Ring A] [Algebra R A] (H : IwahoriMatsumotoBasis R q n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    H.basis (simpleFiniteRefl i hi) * H.basis (simpleFiniteRefl i hi) =
      (q - 1) • H.basis (simpleFiniteRefl i hi) + q • H.basis 1 := by
  rw [H.basis_one]
  exact ring_sq_of_quadratic q (H.basis (simpleFiniteRefl i hi)) (H.quadratic_finite i hi)

/-- Quadratic expansion `T_{s_0}^2 = (q - 1) • T_{s_0} + q • T_1` for the affine simple reflection
in an `IwahoriMatsumotoBasis`. -/
theorem padicHecke_basis_affineRefl_sq {R : Type*} [CommRing R] {q : R} {n : ℕ}
    {A : Type*} [Ring A] [Algebra R A] (H : IwahoriMatsumotoBasis R q n A) (hn : 2 ≤ n) :
    H.basis (affineRefl n hn) * H.basis (affineRefl n hn) =
      (q - 1) • H.basis (affineRefl n hn) + q • H.basis 1 := by
  rw [H.basis_one]
  exact ring_sq_of_quadratic q (H.basis (affineRefl n hn)) (H.quadratic_affine hn)

/-- Positive contrast to Sharpness 5: whenever `IsUnit q` in `R`, every simple-reflection Hecke
generator `T_{s_i}` is invertible in `A` (with explicit inverse `q⁻¹ • (T_{s_i} - (q - 1) • 1)`). -/
theorem padicHecke_isUnit_basis_simpleFiniteRefl_of_isUnit {R : Type*} [CommRing R] {q : R}
    {n : ℕ} {A : Type*} [Ring A] [Algebra R A] (H : IwahoriMatsumotoBasis R q n A)
    (hq : IsUnit q) (i : Fin n) (hi : i.val + 1 < n) :
    IsUnit (H.basis (simpleFiniteRefl i hi)) := by
  obtain ⟨u, rfl⟩ := hq
  let T : A := H.basis (simpleFiniteRefl i hi)
  let Tinv : A := (↑u⁻¹ : R) • (T - ((u : R) - 1) • (1 : A))
  have hsq : T * T = ((u : R) - 1) • T + (u : R) • (1 : A) := by
    simpa [T, H.basis_one] using padicHecke_basis_simpleFiniteRefl_sq H i hi
  have hmul_q : T * (T - ((u : R) - 1) • (1 : A)) = (u : R) • (1 : A) := by
    rw [mul_sub, Algebra.mul_smul_comm, mul_one, hsq]
    abel
  have hmul_q_left : (T - ((u : R) - 1) • (1 : A)) * T = (u : R) • (1 : A) := by
    rw [sub_mul, Algebra.smul_mul_assoc, one_mul, hsq]
    abel
  refine ⟨⟨T, Tinv, ?_, ?_⟩, rfl⟩
  · dsimp only [Tinv]
    rw [Algebra.mul_smul_comm, hmul_q, smul_smul, Units.inv_mul, one_smul]
  · dsimp only [Tinv]
    rw [Algebra.smul_mul_assoc, hmul_q_left, smul_smul, Units.inv_mul, one_smul]

/-- **Sharpness 4** (`sharpness_basis_mul_ne_of_length_drop`): length additivity
`ℓ(w₁ w₂) = ℓ(w₁) + ℓ(w₂)` cannot be omitted in `T_{w₁} T_{w₂} = T_{w₁ w₂}` when `q - 1 ≠ 0`.
For `s₁ = simpleFiniteRefl 0 _ ∈ W̃_2`, `ℓ(s₁ * s₁) = 0 < 2 = ℓ(s₁) + ℓ(s₁)` and
`T_{s₁} * T_{s₁} ≠ T_{s₁ * s₁}`. -/
theorem sharpness_basis_mul_ne_of_length_drop {R : Type*} [CommRing R] {q : R}
    {A : Type*} [Ring A] [Algebra R A] (H : IwahoriMatsumotoBasis R q 2 A)
    (hq : q - 1 ≠ 0) :
    let s₁ := simpleFiniteRefl (0 : Fin 2) (by decide)
    H.basis s₁ * H.basis s₁ ≠ H.basis (s₁ * s₁) := by
  let s₁ := simpleFiniteRefl (0 : Fin 2) (by decide)
  change H.basis s₁ * H.basis s₁ ≠ H.basis (s₁ * s₁)
  intro heq
  have hs1_ne_one : s₁ ≠ (1 : ExtendedAffineWeyl 2) := by decide
  have hlhs : H.basis.repr (H.basis s₁ * H.basis s₁) s₁ = q - 1 := by
    rw [padicHecke_basis_simpleFiniteRefl_sq H (0 : Fin 2) (by decide)]
    simp [s₁, hs1_ne_one]
  have hrhs : H.basis.repr (H.basis (s₁ * s₁)) s₁ = 0 := by
    have hsq1 : s₁ * s₁ = 1 := simpleFiniteRefl_mul_self (0 : Fin 2) (by decide)
    rw [hsq1]
    simp [hs1_ne_one]
  exact hq (hlhs.symm.trans ((congrArg (fun x ↦ H.basis.repr x s₁) heq).trans hrhs))

/-- Concrete $p$-adic specialization of Sharpness 4 over `ℤ` at `q = |𝓀[ℚ_[p]]|`: since
`2 ≤ |𝓀[ℚ_[p]]|`, no side hypothesis on `q` is required. -/
theorem sharpness_basis_mul_ne_of_length_drop_padic (p : ℕ) [Fact (Nat.Prime p)]
    {A : Type*} [Ring A] [Algebra ℤ A]
    (H : IwahoriMatsumotoBasis ℤ (Nat.card 𝓀[ℚ_[p]] : ℤ) 2 A) :
    let s₁ := simpleFiniteRefl (0 : Fin 2) (by decide)
    H.basis s₁ * H.basis s₁ ≠ H.basis (s₁ * s₁) :=
  sharpness_basis_mul_ne_of_length_drop H (padic_residueField_intCast_sub_one_ne_zero p)

/-- Concrete $0$-Hecke generator `T = (-1, 0)` in the rank-2 product `R`-algebra `Fin 2 → R`
(isomorphic to `R[T]/(T^2 + T)`). -/
def zeroHeckeGen (R : Type*) [CommRing R] : Fin 2 → R :=
  fun i ↦ if i = 0 then -1 else 0

@[simp]
theorem zeroHeckeGen_apply_zero (R : Type*) [CommRing R] :
    zeroHeckeGen R 0 = -1 :=
  rfl

@[simp]
theorem zeroHeckeGen_apply_one (R : Type*) [CommRing R] :
    zeroHeckeGen R 1 = 0 :=
  rfl

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- `zeroHeckeGen R` satisfies the `q = 0` Iwahori–Matsumoto quadratic relation
`(T + 1) * (T - 0) = 0` in `Fin 2 → R`. -/
theorem zeroHecke_quadratic_eq_zero (R : Type*) [CommRing R] :
    (zeroHeckeGen R + 1) * (zeroHeckeGen R - algebraMap R (Fin 2 → R) 0) = 0 :=
  funext (fin2_forall (by simp) (by simp))

/-- Idempotent-sign identity `T * T = -T` for `zeroHeckeGen R`. -/
@[simp]
theorem zeroHecke_mul_self (R : Type*) [CommRing R] :
    zeroHeckeGen R * zeroHeckeGen R = -zeroHeckeGen R :=
  funext (fin2_forall (by simp) (by simp))

/-- `R`-linear equivalence identifying coordinates `(c_0, c_1) ∈ Fin 2 → R` with
`c_0 • 1 + c_1 • zeroHeckeGen R`. -/
def zeroHeckeLinearEquiv (R : Type*) [CommRing R] : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun c := c 0 • (1 : Fin 2 → R) + c 1 • zeroHeckeGen R
  map_add' c d := by
    funext i
    fin_cases i
    · simp
      ring
    · simp
  map_smul' r c := by
    funext i
    fin_cases i
    · simp
      ring
    · simp
  invFun v := fun j ↦ if j = 0 then v 1 else v 1 - v 0
  left_inv c := by exact funext (fin2_forall (by simp) (by simp))
  right_inv v := by exact funext (fin2_forall (by simp) (by simp))

/-- Explicit rank-2 `R`-basis `{1, zeroHeckeGen R}` of `Fin 2 → R`, realizing it as the rank-2
finite $0$-Hecke algebra of `S_2`. -/
noncomputable def zeroHeckeBasis (R : Type*) [CommRing R] :
    Module.Basis (Fin 2) R (Fin 2 → R) :=
  (Pi.basisFun R (Fin 2)).map (zeroHeckeLinearEquiv R)

@[simp]
theorem zeroHeckeBasis_zero (R : Type*) [CommRing R] :
    zeroHeckeBasis R 0 = (1 : Fin 2 → R) := by
  refine funext (fin2_forall ?_ ?_)
  · change (Pi.basisFun R (Fin 2) 0 0 • (1 : Fin 2 → R) +
      Pi.basisFun R (Fin 2) 0 1 • zeroHeckeGen R) 0 = 1
    simp
  · change (Pi.basisFun R (Fin 2) 0 0 • (1 : Fin 2 → R) +
      Pi.basisFun R (Fin 2) 0 1 • zeroHeckeGen R) 1 = 1
    simp

@[simp]
theorem zeroHeckeBasis_one (R : Type*) [CommRing R] :
    zeroHeckeBasis R 1 = zeroHeckeGen R := by
  refine funext (fin2_forall ?_ ?_)
  · change (Pi.basisFun R (Fin 2) 1 0 • (1 : Fin 2 → R) +
      Pi.basisFun R (Fin 2) 1 1 • zeroHeckeGen R) 0 = zeroHeckeGen R 0
    simp
  · change (Pi.basisFun R (Fin 2) 1 0 • (1 : Fin 2 → R) +
      Pi.basisFun R (Fin 2) 1 1 • zeroHeckeGen R) 1 = zeroHeckeGen R 1
    simp

/-- Over any nontrivial commutative ring `R`, `zeroHeckeGen R` is non-zero, not equal to `-1`, and
**not** a unit in `Fin 2 → R`. -/
theorem zeroHecke_not_isUnit_of_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    zeroHeckeGen R ≠ 0 ∧ zeroHeckeGen R + 1 ≠ 0 ∧ ¬ IsUnit (zeroHeckeGen R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hval := congrFun h0 0
    simp at hval
  · intro h1
    have hval := congrFun h1 1
    simp at hval
  · rintro ⟨u, hu⟩
    have hmul : (u : Fin 2 → R) 1 * (↑u⁻¹ : Fin 2 → R) 1 = 1 :=
      congrFun u.val_inv 1
    rw [hu, zeroHeckeGen_apply_one, zero_mul] at hmul
    exact zero_ne_one hmul

/-- **Sharpness 5** (`sharpness_zeroHecke_not_isUnit`): on the concrete rank-2 `ℤ`-algebra
`Fin 2 → ℤ` with `{1, T}`-basis (`zeroHeckeBasis ℤ`), `T = zeroHeckeGen ℤ` satisfies the `q = 0`
quadratic Hecke relation `(T + 1) * (T - 0) = 0`, yet `¬ IsUnit T` (showing that `q ∈ Rˣ` cannot
be omitted when inverting `T_s` to form Bernstein elements `Θ_λ = T_{λ⁺} T_{λ⁻}⁻¹`). -/
theorem sharpness_zeroHecke_not_isUnit :
    zeroHeckeBasis ℤ 0 = 1 ∧
      zeroHeckeBasis ℤ 1 = zeroHeckeGen ℤ ∧
      (zeroHeckeGen ℤ + 1) * (zeroHeckeGen ℤ - algebraMap ℤ (Fin 2 → ℤ) 0) = 0 ∧
      ¬ IsUnit (zeroHeckeGen ℤ) :=
  ⟨zeroHeckeBasis_zero ℤ, zeroHeckeBasis_one ℤ, zeroHecke_quadratic_eq_zero ℤ,
    (zeroHecke_not_isUnit_of_nontrivial ℤ).2.2⟩

/-- Universal `q = 0` non-invertibility on `IwahoriMatsumotoBasis`: in any rank-2
Iwahori–Matsumoto basis at `q = 0` over a nontrivial commutative ring `R`, `T_{s_1}` is not a
unit. -/
theorem sharpness_zeroHecke_basis_not_isUnit {R : Type*} [CommRing R] [Nontrivial R]
    {A : Type*} [Ring A] [Algebra R A] (H : IwahoriMatsumotoBasis R 0 2 A) :
    ¬ IsUnit (H.basis (simpleFiniteRefl (0 : Fin 2) (by decide))) := by
  let s₁ := simpleFiniteRefl (0 : Fin 2) (by decide)
  rintro ⟨u, hu⟩
  have hquad := H.quadratic_finite (0 : Fin 2) (by decide)
  rw [map_zero, sub_zero, ← hu] at hquad
  have hcancel : (u : A) + 1 = 0 := by
    have hmul := congrArg (fun x : A ↦ x * (↑u⁻¹ : A)) hquad
    simpa [mul_assoc] using hmul
  rw [hu, ← H.basis_one] at hcancel
  have hs1_ne_one : s₁ ≠ (1 : ExtendedAffineWeyl 2) := by
    decide
  have hcoord := congrArg (fun x : A ↦ H.basis.repr x s₁) hcancel
  simp [s₁, hs1_ne_one] at hcoord

/-- Explicit products `s_1 * ω_2 = ((1, 0), 1)` and `ω_2 * s_1 = ((0, 1), 1)` in
`ExtendedAffineWeyl 2`, showing non-commutativity of `ExtendedAffineWeyl 2`. -/
theorem padicWeyl2_simpleFiniteRefl_omegaShift_products :
    let s₁ := simpleFiniteRefl (0 : Fin 2) (by decide)
    s₁ * omegaShift 2 = coweightElem (![1, 0] : CoweightLattice 2) ∧
      omegaShift 2 * s₁ = coweightElem (![0, 1] : CoweightLattice 2) ∧
      s₁ * omegaShift 2 ≠ omegaShift 2 * s₁ := by
  refine ⟨?_, ?_, by decide⟩
  · ext i
    · decide +revert
    · decide +revert
  · ext i
    · decide +revert
    · decide +revert

/-- General ring version of Sharpness 6: for any nontrivial commutative ring `R`, any `q : R`,
and any `H : IwahoriMatsumotoBasis R q 2 A`, `T_{s_1}` and `T_{ω_2}` do not commute. -/
theorem sharpness_hecke_not_mul_comm_rank_two_ring {R : Type*} [CommRing R] [Nontrivial R]
    (q : R) {A : Type*} [Ring A] [Algebra R A] (H : IwahoriMatsumotoBasis R q 2 A) :
    let s₁ := simpleFiniteRefl (0 : Fin 2) (by decide)
    H.basis s₁ * H.basis (omegaShift 2) ≠ H.basis (omegaShift 2) * H.basis s₁ := by
  let s₁ := simpleFiniteRefl (0 : Fin 2) (by decide)
  change H.basis s₁ * H.basis (omegaShift 2) ≠ H.basis (omegaShift 2) * H.basis s₁
  have hlen_left :
      iwahoriLength (s₁ * omegaShift 2) = iwahoriLength s₁ + iwahoriLength (omegaShift 2) := by
    decide
  have hlen_right :
      iwahoriLength (omegaShift 2 * s₁) = iwahoriLength (omegaShift 2) + iwahoriLength s₁ := by
    decide
  have hmul_left : H.basis s₁ * H.basis (omegaShift 2) = H.basis (s₁ * omegaShift 2) :=
    H.mul_of_length_add s₁ (omegaShift 2) hlen_left
  have hmul_right : H.basis (omegaShift 2) * H.basis s₁ = H.basis (omegaShift 2 * s₁) :=
    H.mul_of_length_add (omegaShift 2) s₁ hlen_right
  have hw_ne : omegaShift 2 * s₁ ≠ s₁ * omegaShift 2 := by decide
  intro hcomm
  rw [hmul_left, hmul_right] at hcomm
  have hcoord := congrArg (fun x : A ↦ H.basis.repr x (s₁ * omegaShift 2)) hcomm
  simp [hw_ne] at hcoord

/-- **Sharpness 6** (`sharpness_hecke_not_mul_comm_rank_two`): for `n = 2`, any integral
Iwahori–Matsumoto Hecke algebra `H : IwahoriMatsumotoBasis ℤ q 2 A` is non-commutative:
`T_{s_1} * T_{ω_2} ≠ T_{ω_2} * T_{s_1}`. -/
theorem sharpness_hecke_not_mul_comm_rank_two (q : ℤ) {A : Type*} [Ring A] [Algebra ℤ A]
    (H : IwahoriMatsumotoBasis ℤ q 2 A) :
    let s₁ := simpleFiniteRefl (0 : Fin 2) (by decide)
    H.basis s₁ * H.basis (omegaShift 2) ≠ H.basis (omegaShift 2) * H.basis s₁ :=
  sharpness_hecke_not_mul_comm_rank_two_ring q H

/-- Concrete unconditional non-commutativity witness on `intGroupAlgebraIwahoriBasis 2`. -/
theorem sharpness_intGroupAlgebraIwahoriBasis_not_mul_comm :
    let s₁ := simpleFiniteRefl (0 : Fin 2) (by decide)
    let H := intGroupAlgebraIwahoriBasis 2
    H.basis s₁ * H.basis (omegaShift 2) ≠ H.basis (omegaShift 2) * H.basis s₁ :=
  sharpness_hecke_not_mul_comm_rank_two 1 (intGroupAlgebraIwahoriBasis 2)

end PadicGroups
