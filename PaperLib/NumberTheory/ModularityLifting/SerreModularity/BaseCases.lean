module

public import PaperLib.NumberTheory.ModularityLifting.BigImage
public import Mathlib.FieldTheory.KrullTopology

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Int.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Serre Modularity: Base Cases and Cubic $S_3$-Representations (under standard Lean axioms)

This module constructs (under standard Lean axioms) base-case witnesses for Serre's modularity
conjecture together with
the reusable cubic $S_3$-representation infrastructure over $\mathbb{F}_5$:

1. **Irreducible $2$-dimensional $S_3$-representation over $\mathbb{F}_5$**: we construct the
   faithful representation `Matrix.GeneralLinearGroup.s3RepZModFive` of $S_3$ on the trace-zero
   hyperplane in $\mathbb{F}_5^3$, prove its determinant equals the sign character
   (`det_s3RepZModFive`), injectivity (`s3RepZModFive_injective`), and absolute irreducibility
   after composition with any surjection onto $S_3$
   (`isAbsIrreducibleOnSubgroup_s3RepZModFive_comp`).
2. **Depressed cubics and Galois $S_3$-quotients**: we prove (under standard Lean axioms) helpers
   for
   splitting
   depressed cubics $X^3 + pX + q$ over $\overline{\mathbb{Q}}$ (`natDegree_depressed_cubic`,
   `exists_depressed_cubic_roots`, `irreducible_cubic_of_no_rat_root`) and constructing surjective
   continuous Galois homomorphisms
   $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \twoheadrightarrow S_3$
   (`exists_cubic_s3_hom`).
3. **Base-case (under standard Lean axioms) witnesses**: we construct an explicit nontrivial
   continuous odd
   representation factoring through $\mathbb{Q}(i)$ over $\mathbb{F}_p$ for every odd prime $p$
   (`exists_isOpen_isTotallyOddRep_zmod`), and an explicit continuous, totally odd, absolutely
   irreducible $S_3$-representation over $\mathbb{F}_5$ attached to $X^3 - 2$
   (`exists_serre_modularity_hypotheses_zmod_five`).

## Main declarations

- `Matrix.GeneralLinearGroup.s3RepZModFive`, `Matrix.GeneralLinearGroup.det_s3RepZModFive`,
  `Matrix.GeneralLinearGroup.s3RepZModFive_injective`,
  `Matrix.GeneralLinearGroup.isAbsIrreducibleOnSubgroup_s3RepZModFive_comp`.
- `Matrix.GeneralLinearGroup.natDegree_depressed_cubic`,
  `Matrix.GeneralLinearGroup.exists_depressed_cubic_roots`,
  `Matrix.GeneralLinearGroup.irreducible_cubic_of_no_rat_root`,
  `Matrix.GeneralLinearGroup.exists_cubic_s3_hom`.
- `Matrix.GeneralLinearGroup.exists_isOpen_isTotallyOddRep_zmod`,
  `Matrix.GeneralLinearGroup.exists_serre_modularity_hypotheses_zmod_five`.
-/

public section

open scoped MatrixGroups Polynomial

namespace Matrix.GeneralLinearGroup

/-- Local primality witness for $5$, enabling the canonical `Field (ZMod 5)` instance in the
mod-$5$ base-case theorems. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

section StandardAxiomsFoundations

/-- Explicit enumeration of the six permutations in $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\ 3)$. -/
private theorem perm_fin3_eq_cases (π : Equiv.Perm (Fin 3)) :
    π = 1 ∨
    π = Equiv.swap (0 : Fin 3) 1 ∨
    π = Equiv.swap (0 : Fin 3) 2 ∨
    π = Equiv.swap (1 : Fin 3) 2 ∨
    π = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ∨
    π = Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
  have h01 : π 0 ≠ π 1 := fun h ↦ by cases π.injective h
  have h02 : π 0 ≠ π 2 := fun h ↦ by cases π.injective h
  have h12 : π 1 ≠ π 2 := fun h ↦ by cases π.injective h
  generalize hp0 : π 0 = a at h01 h02
  generalize hp1 : π 1 = b at h01 h12
  generalize hp2 : π 2 = c at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    try (first | exact (h01 rfl).elim | exact (h02 rfl).elim | exact (h12 rfl).elim)
  · exact Or.inl (Equiv.ext fun
      | 0 => by rw [hp0]; decide | 1 => by rw [hp1]; decide | 2 => by rw [hp2]; decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Equiv.ext fun
      | 0 => by rw [hp0]; decide | 1 => by rw [hp1]; decide | 2 => by rw [hp2]; decide))))
  · exact Or.inr (Or.inl (Equiv.ext fun
      | 0 => by rw [hp0]; decide | 1 => by rw [hp1]; decide | 2 => by rw [hp2]; decide))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Equiv.ext fun
      | 0 => by rw [hp0]; decide | 1 => by rw [hp1]; decide | 2 => by rw [hp2]; decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Equiv.ext fun
      | 0 => by rw [hp0]; decide | 1 => by rw [hp1]; decide | 2 => by rw [hp2]; decide)))))
  · exact Or.inr (Or.inr (Or.inl (Equiv.ext fun
      | 0 => by rw [hp0]; decide | 1 => by rw [hp1]; decide | 2 => by rw [hp2]; decide)))

/-- The standard $2$-dimensional irreducible matrix representation
$S_3 \hookrightarrow \mathrm{GL}_2(\mathbb{F}_5)$ acting on the trace-zero hyperplane. -/
private def s3MatrixZModFive (π : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j : Fin 2 ↦
    (if π j.castSucc = i.castSucc then (1 : ZMod 5) else 0) -
      (if π 2 = i.castSucc then 1 else 0)

private theorem s3MatrixZModFive_one : s3MatrixZModFive 1 = 1 := by decide

private theorem s3MatrixZModFive_mul (σ τ : Equiv.Perm (Fin 3)) :
    s3MatrixZModFive (σ * τ) = s3MatrixZModFive σ * s3MatrixZModFive τ := by
  rcases perm_fin3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases perm_fin3_eq_cases τ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem s3MatrixZModFive_det (π : Equiv.Perm (Fin 3)) :
    (s3MatrixZModFive π).det = (Equiv.Perm.sign π : ZMod 5) := by
  rcases perm_fin3_eq_cases π with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem s3MatrixZModFive_injective : Function.Injective s3MatrixZModFive := by
  intro σ τ h
  rcases perm_fin3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases perm_fin3_eq_cases τ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert h; decide)

/-- The faithful $2$-dimensional standard representation
$S_3 \hookrightarrow \mathrm{GL}_2(\mathbb{F}_5)$ acting on the trace-zero hyperplane. -/
def s3RepZModFive : Equiv.Perm (Fin 3) →* GL (Fin 2) (ZMod 5) where
  toFun π :=
    { val := s3MatrixZModFive π
      inv := s3MatrixZModFive π⁻¹
      val_inv := by rw [← s3MatrixZModFive_mul, mul_inv_cancel, s3MatrixZModFive_one]
      inv_val := by rw [← s3MatrixZModFive_mul, inv_mul_cancel, s3MatrixZModFive_one] }
  map_one' := Units.ext s3MatrixZModFive_one
  map_mul' σ τ := Units.ext (s3MatrixZModFive_mul σ τ)

/-- The determinant of `s3RepZModFive π` equals the sign character of `π` in $\mathbb{F}_5$. -/
@[simp] theorem det_s3RepZModFive (π : Equiv.Perm (Fin 3)) :
    ((s3RepZModFive π : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).det =
      (Equiv.Perm.sign π : ZMod 5) :=
  s3MatrixZModFive_det π

/-- The representation `s3RepZModFive : S_3 →* GL_2(𝔽_5)` is injective. -/
theorem s3RepZModFive_injective : Function.Injective s3RepZModFive :=
  fun _ _ h ↦ s3MatrixZModFive_injective (congrArg Units.val h)

private theorem s3RepZModFive_swap01_val :
    ((s3RepZModFive (Equiv.swap (0 : Fin 3) 1) : GL (Fin 2) (ZMod 5)) :
      Matrix (Fin 2) (Fin 2) (ZMod 5)) = Matrix.of ![![0, 1], ![1, 0]] := by decide

private theorem s3RepZModFive_swap02_val :
    ((s3RepZModFive (Equiv.swap (0 : Fin 3) 2) : GL (Fin 2) (ZMod 5)) :
      Matrix (Fin 2) (Fin 2) (ZMod 5)) = Matrix.of ![![-1, -1], ![0, 1]] := by decide

/-- Composing `s3RepZModFive` with any surjective group homomorphism onto $S_3$ yields an
absolutely irreducible $2$-dimensional representation over $\mathbb{F}_5$. -/
theorem isAbsIrreducibleOnSubgroup_s3RepZModFive_comp {G : Type*} [Group G]
    (φ : G →* Equiv.Perm (Fin 3)) (hsurj : Function.Surjective φ) :
    IsAbsIrreducibleOnSubgroup (⊤ : Subgroup G) (s3RepZModFive.comp φ) := by
  intro k' _ _ W hW hinvar
  obtain ⟨v, hv0, hspan⟩ := (finrank_eq_one_iff' (K := k') (V := W)).mp hW
  obtain ⟨g₁, hg₁⟩ := hsurj (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨g₂, hg₂⟩ := hsurj (Equiv.swap (0 : Fin 3) 2)
  obtain ⟨c, hc⟩ := hspan ⟨_, hinvar g₁ (Subgroup.mem_top g₁) v.1 v.2⟩
  obtain ⟨d, hd⟩ := hspan ⟨_, hinvar g₂ (Subgroup.mem_top g₂) v.1 v.2⟩
  have hM₁ : (((s3RepZModFive.comp φ g₁ : GL (Fin 2) (ZMod 5)) :
      Matrix (Fin 2) (Fin 2) (ZMod 5)).map (algebraMap (ZMod 5) k')) =
      Matrix.of ![![0, 1], ![1, 0]] := by
    rw [MonoidHom.comp_apply, hg₁, s3RepZModFive_swap01_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hM₂ : (((s3RepZModFive.comp φ g₂ : GL (Fin 2) (ZMod 5)) :
      Matrix (Fin 2) (Fin 2) (ZMod 5)).map (algebraMap (ZMod 5) k')) =
      Matrix.of ![![-1, -1], ![0, 1]] := by
    rw [MonoidHom.comp_apply, hg₂, s3RepZModFive_swap02_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hc' : c • v.1 = Matrix.of ![![0, 1], ![1, 0]] *ᵥ v.1 := by
    simpa only [hM₁, Submodule.coe_smul] using congr_arg Subtype.val hc
  have hd' : d • v.1 = Matrix.of ![![-1, -1], ![0, 1]] *ᵥ v.1 := by
    simpa only [hM₂, Submodule.coe_smul] using congr_arg Subtype.val hd
  have hc0 : c * v.1 0 = v.1 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc' 0
  have hc1 : c * v.1 1 = v.1 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc' 1
  have hd0 : d * v.1 0 = -v.1 0 - v.1 1 := by
    have h := congr_fun hd' 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul] at h
    linear_combination h
  have hd1 : d * v.1 1 = v.1 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hd' 1
  have hv1ne : v.1 1 ≠ 0 := by
    intro h1
    have h0 : v.1 0 = 0 := by rw [h1, mul_zero] at hc1; exact hc1.symm
    exact hv0 (Subtype.ext (by ext i; fin_cases i <;> assumption))
  have hd_eq : d = 1 := mul_right_cancel₀ hv1ne (hd1.trans (one_mul _).symm)
  have hcsq : c ^ 2 = 1 := mul_right_cancel₀ hv1ne <| by
    calc c ^ 2 * v.1 1 = c * (c * v.1 1) := by ring
      _ = c * v.1 0 := by rw [hc1]
      _ = v.1 1 := hc0
      _ = 1 * v.1 1 := (one_mul _).symm
  rcases sq_eq_one_iff.mp hcsq with rfl | rfl
  · rw [one_mul] at hc0
    have h3 : (3 : k') * v.1 0 = 0 := by
      have : v.1 0 = -v.1 0 - v.1 0 := by rw [hd_eq, one_mul, ← hc0] at hd0; exact hd0
      linear_combination this
    have h3ne : (3 : k') ≠ 0 := fun h30 ↦ by
      have h3z : (3 : ZMod 5) = 0 :=
        (map_eq_zero (algebraMap (ZMod 5) k')).mp (by rw [map_ofNat]; exact h30)
      revert h3z; decide
    exact hv1ne (by rw [← hc0]; exact (mul_eq_zero.mp h3).resolve_left h3ne)
  · rw [neg_one_mul] at hc0
    have hv0_eq : v.1 0 = 0 := by rw [hd_eq, one_mul, ← hc0] at hd0; linear_combination hd0
    exact hv1ne (by rw [← hc0, hv0_eq, neg_zero])

/-- Base-case (under standard Lean axioms) witness: for every odd prime $p$, there exists a
nontrivial continuous
totally odd $2$-dimensional representation of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
over $\mathbb{F}_p$ factoring through $\mathbb{Q}(i)$. -/
theorem exists_isOpen_isTotallyOddRep_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod p),
      ρ ≠ 1 ∧
      IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ := by
  classical
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by decide : 0 < 2)
  have hi_ne_neg : i ≠ -i := by
    intro h
    have hi0 : i = 0 := by
      have h2 : (2 : AlgebraicClosure ℚ) * i = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hi0, zero_pow (by decide : 2 ≠ 0)] at hi
    exact one_ne_zero (neg_eq_zero.mp hi.symm)
  have hact : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ i = i ∨ σ i = -i := by
    intro σ
    have hsq : (σ i) ^ 2 = i ^ 2 := by rw [← map_pow, hi, map_neg, map_one]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have href_sq : oddReflectionGL2 (ZMod p) * oddReflectionGL2 (ZMod p) = 1 := by
    apply Units.ext
    ext a b
    rw [oddReflectionGL2_def]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod p) :=
    { toFun := fun σ ↦ if σ i = i then 1 else oddReflectionGL2 (ZMod p)
      map_one' := by simp
      map_mul' := fun σ τ ↦ by
        rcases hact σ with hσ | hσ <;> rcases hact τ with hτ | hτ
        · simp [AlgEquiv.mul_apply, hσ, hτ]
        · simp [AlgEquiv.mul_apply, hσ, hτ, hi_ne_neg.symm]
        · simp [AlgEquiv.mul_apply, hσ, hτ, hi_ne_neg.symm]
        · have heq : σ (-i) = i := by rw [map_neg, hσ, neg_neg]
          simp [AlgEquiv.mul_apply, hσ, hτ, hi_ne_neg.symm, heq, href_sq] }
  have hodd : IsTotallyOddRep
      (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ := by
    intro ⟨c, hc⟩
    rcases hc with ⟨ι, hι⟩
    have hcne : c i ≠ i := by
      intro hci
      have him : (ι i).im = 0 := Complex.conj_eq_iff_im.mp (by rw [← hι i, hci])
      have hsq : ι i * ι i = -1 := by rw [← sq, ← map_pow, hi, map_neg, map_one]
      have hre : (ι i).re * (ι i).re = -1 := by
        simpa [Complex.mul_re, him] using congr_arg Complex.re hsq
      nlinarith [sq_nonneg (ι i).re]
    change ((if c i = i then (1 : GL (Fin 2) (ZMod p)) else oddReflectionGL2 (ZMod p) :
      GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).det = -1
    simp [hcne, det_oddReflectionGL2]
  refine ⟨ρ, ?_, ?_, hodd⟩
  · intro h1
    obtain ⟨c, hc⟩ := AlgebraicClosure.exists_isArchimedeanConj
    have hdet := hodd ⟨c, hc⟩
    rw [h1, MonoidHom.one_apply, Units.val_one, Matrix.det_one] at hdet
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination hdet
      simpa [one_add_one_eq_two] using this
    have hp2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2dvd)
  · let E : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {i}
    have _ : FiniteDimensional ℚ E :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
    have hsub : (E.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ⊆
        (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
      intro σ hσ
      have hfix : σ i = i :=
        IntermediateField.mem_fixingSubgroup_iff E σ |>.mp hσ i
          (IntermediateField.subset_adjoin ℚ {i} rfl)
      change ρ σ = 1
      simp [ρ, hfix]
    exact Subgroup.isOpen_of_mem_nhds ρ.ker
      (Filter.mem_of_superset (E.fixingSubgroup_isOpen.mem_nhds E.fixingSubgroup.one_mem) hsub)

private theorem depressed_cubic_degree_lt {F : Type*} [Field F] (p q : F) :
    (Polynomial.C p * Polynomial.X).degree < (Polynomial.X ^ 3 : Polynomial F).degree ∧
    (Polynomial.C q).degree < (Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X).degree := by
  have h1 : (Polynomial.C p * Polynomial.X).degree < (Polynomial.X ^ 3 : Polynomial F).degree := by
    calc (Polynomial.C p * Polynomial.X).degree
        ≤ (Polynomial.C p).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
      _ < (Polynomial.X ^ 3 : Polynomial F).degree := by rw [Polynomial.degree_X_pow]; norm_cast
  refine ⟨h1, ?_⟩
  rw [Polynomial.degree_add_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
  exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast)

/-- Any depressed cubic $X^3 + pX + q$ over a field has natural degree $3$. -/
theorem natDegree_depressed_cubic {F : Type*} [Field F] (p q : F) :
    (Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X + Polynomial.C q).natDegree = 3 := by
  obtain ⟨h1, h2⟩ := depressed_cubic_degree_lt p q
  refine Polynomial.natDegree_eq_of_degree_eq_some ?_
  rw [Polynomial.degree_add_eq_left_of_degree_lt h2, Polynomial.degree_add_eq_left_of_degree_lt h1,
    Polynomial.degree_X_pow]

private theorem monic_depressed_cubic {F : Type*} [Field F] (p q : F) :
    (Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X + Polynomial.C q).Monic := by
  obtain ⟨h1, h2⟩ := depressed_cubic_degree_lt p q
  exact ((Polynomial.monic_X_pow 3).add_of_left h1).add_of_left h2

/-- Discriminant identity for a depressed cubic: when `a + b + c = 0`,
`((a - b)(b - c)(c - a))^2 = -4 (ab + bc + ca)^3 - 27 (-abc)^2`. -/
private theorem depressed_cubic_disc_sq {R : Type*} [CommRing R] {a b c : R}
    (hsum : a + b + c = 0) :
    ((a - b) * (b - c) * (c - a)) ^ 2 =
      -4 * (a * b + b * c + c * a) ^ 3 - 27 * (-(a * b * c)) ^ 2 := by
  have hc : c = -(a + b) := eq_neg_of_add_eq_zero_right (by linear_combination hsum)
  rw [hc]; ring

/-- Splitting a monic depressed cubic `X^3 + C p * X + C q` in `AlgebraicClosure ℚ` yields
three roots `r : Fin 3 → AlgebraicClosure ℚ` whose Vandermonde product
`δ = (r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)` satisfies `δ^2 = -4 p^3 - 27 q^2`. -/
theorem exists_depressed_cubic_roots (p q : ℚ) (hΔ : (-4 * p ^ 3 - 27 * q ^ 2 : ℚ) ≠ 0) :
    ∃ r : Fin 3 → AlgebraicClosure ℚ,
      Function.Injective r ∧
      (Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X + Polynomial.C q).map
          (algebraMap ℚ (AlgebraicClosure ℚ)) =
        (Polynomial.X - Polynomial.C (r 0)) * (Polynomial.X - Polynomial.C (r 1)) *
          (Polynomial.X - Polynomial.C (r 2)) ∧
      ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) ^ 2 =
        algebraMap ℚ (AlgebraicClosure ℚ) (-4 * p ^ 3 - 27 * q ^ 2) := by
  let f : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X + Polynomial.C q
  let F : Polynomial (AlgebraicClosure ℚ) := f.map (algebraMap ℚ (AlgebraicClosure ℚ))
  let p' : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) p
  let q' : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) q
  have hF_eq : F = Polynomial.X ^ 3 + Polynomial.C p' * Polynomial.X + Polynomial.C q' := by
    simp [F, f, p', q']
  have hF_monic : F.Monic := hF_eq ▸ monic_depressed_cubic p' q'
  have hF_deg : F.natDegree = 3 := hF_eq ▸ natDegree_depressed_cubic p' q'
  have hsplits : F.Splits := IsAlgClosed.splits F
  have hcard : Multiset.card F.roots = 3 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm, hF_deg]
  have hroots_ex : ∃ a b c : AlgebraicClosure ℚ, F.roots = {a, b, c} := by
    obtain ⟨l, hl⟩ := Quotient.exists_rep F.roots
    have hlen : l.length = 3 := by simpa [← hl] using hcard
    match l, hlen with
    | [a, b, c], _ => exact ⟨a, b, c, hl.symm⟩
  obtain ⟨a, b, c, hroots⟩ := hroots_ex
  have hprod : F = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) := by
    have h := hsplits.eq_prod_roots_of_monic hF_monic
    rw [hroots] at h
    simpa [mul_assoc] using h
  have hexp : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) =
      Polynomial.X ^ 3 + Polynomial.C (-(a + b + c)) * Polynomial.X ^ 2 +
        Polynomial.C (a * b + b * c + c * a) * Polynomial.X + Polynomial.C (-(a * b * c)) := by
    simp only [map_neg, map_add, map_mul]; ring
  have hvieta : Polynomial.X ^ 3 + Polynomial.C p' * Polynomial.X + Polynomial.C q' =
      Polynomial.X ^ 3 + Polynomial.C (-(a + b + c)) * Polynomial.X ^ 2 +
        Polynomial.C (a * b + b * c + c * a) * Polynomial.X + Polynomial.C (-(a * b * c)) :=
    hF_eq.symm.trans (hprod.trans hexp)
  have h2 : a + b + c = 0 := by
    have hc := congr_arg (fun P : Polynomial (AlgebraicClosure ℚ) ↦ P.coeff 2) hvieta
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc
    norm_num at hc; linear_combination hc
  have h1 : a * b + b * c + c * a = p' := by
    have hc := congr_arg (fun P : Polynomial (AlgebraicClosure ℚ) ↦ P.coeff 1) hvieta
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc
    norm_num at hc; exact hc.symm
  have h0 : -(a * b * c) = q' := by
    have hc := congr_arg (fun P : Polynomial (AlgebraicClosure ℚ) ↦ P.coeff 0) hvieta
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc
    norm_num at hc; exact hc.symm
  have hdisc : ((a - b) * (b - c) * (c - a)) ^ 2 =
      algebraMap ℚ (AlgebraicClosure ℚ) (-4 * p ^ 3 - 27 * q ^ 2) := by
    rw [depressed_cubic_disc_sq h2, h1, h0]
    simp [p', q', map_sub, map_mul, map_pow, map_neg]
  have hdisc_ne : (a - b) * (b - c) * (c - a) ≠ 0 := fun hzero ↦ by
    rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hdisc
    exact hΔ ((map_eq_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mp hdisc.symm)
  have hab : a ≠ b := fun h ↦ hdisc_ne (by simp [h])
  have hbc : b ≠ c := fun h ↦ hdisc_ne (by simp [h])
  have hca : c ≠ a := fun h ↦ hdisc_ne (by simp [h])
  refine ⟨![a, b, c], fun i j hij ↦ ?_, hprod, hdisc⟩
  fin_cases i <;> fin_cases j <;> simp_all [ne_comm]

/-- A cubic polynomial over `ℚ` with no rational root is irreducible over `ℚ`. -/
theorem irreducible_cubic_of_no_rat_root {f : Polynomial ℚ} (hdeg : f.natDegree = 3)
    (hno : ∀ x : ℚ, f.eval x ≠ 0) : Irreducible f := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hdeg
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun g h hgh ↦ ?_⟩
  have hg0 : g ≠ 0 := fun hg ↦ hf0 (by simp [hgh, hg])
  have hh0 : h ≠ 0 := fun hh ↦ hf0 (by simp [hgh, hh])
  have hsum : g.natDegree + h.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg]
  by_cases hg : g.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hg0, hg]; rfl))
  · by_cases hh : h.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hh0, hh]; rfl))
    · exfalso
      have h1 : g.natDegree = 1 ∨ h.natDegree = 1 := by omega
      rcases h1 with hg1 | hh1
      · obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hg0, hg1]; rfl)
        exact hno x (by rw [hgh, Polynomial.eval_mul, hx, zero_mul])
      · obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hh0, hh1]; rfl)
        exact hno x (by rw [hgh, Polynomial.eval_mul, hx, mul_zero])

/-- Surjectivity onto $S_3$ of the Galois permutation homomorphism attached to an irreducible split
cubic over $\mathbb{Q}$ with non-square discriminant. -/
private theorem cubic_s3_hom_surjective {f : Polynomial ℚ} (hf_irr : Irreducible f)
    {r : Fin 3 → AlgebraicClosure ℚ} (hr_inj : Function.Injective r)
    (hprod : f.map (algebraMap ℚ (AlgebraicClosure ℚ)) =
      (Polynomial.X - Polynomial.C (r 0)) * (Polynomial.X - Polynomial.C (r 1)) *
        (Polynomial.X - Polynomial.C (r 2)))
    {Δ : ℚ} (hΔ : ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) ^ 2 =
      algebraMap ℚ (AlgebraicClosure ℚ) Δ)
    (hΔ_nsq : ∀ q : ℚ, q ^ 2 ≠ Δ)
    (φ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Equiv.Perm (Fin 3))
    (hroot : ∀ i, Polynomial.aeval (r i) f = 0)
    (hφ_act : ∀ σ i, σ (r i) = r (φ σ i))
    (hδ_act : ∀ σ, σ ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) =
      (Equiv.Perm.sign (φ σ) : AlgebraicClosure ℚ) *
        ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0))) :
    Function.Surjective φ := by
  have hmonic : f.Monic :=
    (Polynomial.monic_map_iff (f := algebraMap ℚ (AlgebraicClosure ℚ))).mp <| by
      rw [hprod]
      exact ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul
        (Polynomial.monic_X_sub_C _)
  have hmin : ∀ i, minpoly ℚ (r i) = f := fun i ↦
    (minpoly.eq_of_irreducible_of_monic hf_irr (hroot i) hmonic).symm
  have htrans : ∀ j : Fin 3, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, φ σ 0 = j := by
    intro j
    let pb0 := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) (r 0))
    let pbj := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) (r j))
    have hmp : minpoly ℚ pb0.gen = minpoly ℚ pbj.gen := by
      change minpoly ℚ (⟨r 0, _⟩ : IntermediateField.adjoin ℚ {r 0}) =
        minpoly ℚ (⟨r j, _⟩ : IntermediateField.adjoin ℚ {r j})
      rw [IntermediateField.minpoly_eq, IntermediateField.minpoly_eq, hmin 0, hmin j]
    let e0j := pb0.equivOfMinpoly pbj hmp
    let emb : IntermediateField.adjoin ℚ {r 0} →ₐ[ℚ] AlgebraicClosure ℚ :=
      (IntermediateField.adjoin ℚ {r j}).val.comp e0j.toAlgHom
    let liftHom : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ :=
      emb.liftNormal (AlgebraicClosure ℚ)
    let σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
      AlgEquiv.ofBijective liftHom
        (IsAlgClosure.isAlgebraic.algHom_bijective₂ liftHom (AlgHom.id ℚ _)).1
    refine ⟨σ, hr_inj ?_⟩
    rw [← hφ_act σ 0]
    have hlift := AlgHom.liftNormal_commutes emb (AlgebraicClosure ℚ)
      ⟨r 0, IntermediateField.subset_adjoin ℚ {r 0} rfl⟩
    have hgen : e0j pb0.gen = pbj.gen := PowerBasis.equivOfMinpoly_gen pb0 pbj hmp
    simpa [σ, liftHom, emb, pb0, pbj] using hlift.trans (congrArg Subtype.val hgen)
  have hodd_ex : ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      Equiv.Perm.sign (φ σ) = -1 := by
    let δ : AlgebraicClosure ℚ := (r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)
    have hδ_not_rat : δ ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
      rintro ⟨q, hq⟩
      have hq' : algebraMap ℚ (AlgebraicClosure ℚ) q = δ := hq
      exact hΔ_nsq q ((algebraMap ℚ (AlgebraicClosure ℚ)).injective <| by
        rw [map_pow, hq']; exact hΔ)
    by_contra hno
    push Not at hno
    have hmem_fix : δ ∈ IntermediateField.fixedField
        (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)).fixingSubgroup := fun ⟨σ, _⟩ ↦ by
      have hsign : Equiv.Perm.sign (φ σ) = 1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign (φ σ))).resolve_right (hno σ)
      simpa [δ, hsign] using hδ_act σ
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem_fix
    exact hδ_not_rat hmem_fix
  have h3dvd : 3 ∣ Nat.card φ.range := by
    have huniv : (MulAction.orbit φ.range (0 : Fin 3) : Set (Fin 3)) = Set.univ := by
      ext j; simp only [Set.mem_univ, iff_true]
      obtain ⟨σ, hσ⟩ := htrans j; exact ⟨⟨φ σ, σ, rfl⟩, hσ⟩
    have hquot : Nat.card (φ.range ⧸ MulAction.stabilizer φ.range (0 : Fin 3)) = 3 := by
      rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer φ.range (0 : Fin 3)),
        huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hmul := Subgroup.card_mul_index (MulAction.stabilizer φ.range (0 : Fin 3))
    rw [Subgroup.index_eq_card, hquot] at hmul
    exact ⟨Nat.card (MulAction.stabilizer φ.range (0 : Fin 3)), by linarith⟩
  have h2dvd : 2 ∣ Nat.card φ.range := by
    obtain ⟨σ, hσ⟩ := hodd_ex
    have hsurj_sign : Function.Surjective (Equiv.Perm.sign.comp φ.range.subtype) := fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨⟨φ σ, σ, rfl⟩, hσ⟩
    have hquot : Nat.card (φ.range ⧸ (Equiv.Perm.sign.comp φ.range.subtype).ker) = 2 := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj_sign).toEquiv,
        Nat.card_eq_fintype_card]
      decide
    have hmul := Subgroup.card_mul_index (Equiv.Perm.sign.comp φ.range.subtype).ker
    rw [Subgroup.index_eq_card, hquot] at hmul
    exact ⟨Nat.card (Equiv.Perm.sign.comp φ.range.subtype).ker, by linarith⟩
  have h6dvd : 6 ∣ Nat.card φ.range :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2dvd h3dvd
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hle6 : Nat.card φ.range ≤ 6 := by
    rw [← hcardS3]
    exact Nat.le_of_dvd (by rw [hcardS3]; decide) (Subgroup.card_subgroup_dvd_card φ.range)
  have hcard6 : Nat.card φ.range = 6 := le_antisymm hle6 (Nat.le_of_dvd Nat.card_pos h6dvd)
  have htop : φ.range = ⊤ := Subgroup.eq_top_of_card_eq φ.range (hcard6.trans hcardS3.symm)
  exact fun π ↦ show π ∈ φ.range by rw [htop]; trivial

/-- Galois permutation action on the three distinct roots of a split cubic in
$\overline{\mathbb{Q}}$, together with its Vandermonde sign law and surjectivity onto $S_3$ when
the cubic is irreducible with non-square discriminant. -/
theorem exists_cubic_s3_hom {f : Polynomial ℚ} (hf_irr : Irreducible f)
    {r : Fin 3 → AlgebraicClosure ℚ} (hr_inj : Function.Injective r)
    (hprod : f.map (algebraMap ℚ (AlgebraicClosure ℚ)) =
      (Polynomial.X - Polynomial.C (r 0)) * (Polynomial.X - Polynomial.C (r 1)) *
        (Polynomial.X - Polynomial.C (r 2)))
    {Δ : ℚ} (hΔ : ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) ^ 2 =
      algebraMap ℚ (AlgebraicClosure ℚ) Δ)
    (hΔ_nsq : ∀ q : ℚ, q ^ 2 ≠ Δ) :
    ∃ φ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Equiv.Perm (Fin 3),
      Function.Surjective φ ∧
      IsOpen ((s3RepZModFive.comp φ).ker :
        Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      (∀ σ i, σ (r i) = r (φ σ i)) ∧
      (∀ σ, σ ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) =
        (Equiv.Perm.sign (φ σ) : AlgebraicClosure ℚ) *
          ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0))) := by
  classical
  have hroot : ∀ i, Polynomial.aeval (r i) f = 0 := fun i ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hprod]; fin_cases i <;> simp
  have hmem_range : ∀ x : AlgebraicClosure ℚ, Polynomial.aeval x f = 0 → ∃ j, r j = x := by
    intro x hx
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hprod] at hx
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hx
    rcases hx with (h0 | h1) | h2
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
  have hex_perm : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ∃ π : Equiv.Perm (Fin 3), ∀ i, σ (r i) = r (π i) := by
    intro σ
    have hfun : ∀ i : Fin 3, ∃ j : Fin 3, σ (r i) = r j := fun i ↦ by
      have h0 : Polynomial.aeval (σ (r i)) f = 0 := by
        rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, hroot i, map_zero]
      obtain ⟨j, hj⟩ := hmem_range (σ (r i)) h0
      exact ⟨j, hj.symm⟩
    choose g hg using hfun
    have hginj : Function.Injective g := fun i j hij ↦
      hr_inj (σ.injective (by rw [hg i, hg j, hij]))
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), hg⟩
  choose φFun hφFun using hex_perm
  let φ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Equiv.Perm (Fin 3) :=
    { toFun := φFun
      map_one' := Equiv.ext fun i ↦ hr_inj (by simpa using (hφFun 1 i).symm)
      map_mul' := fun σ τ ↦ Equiv.ext fun i ↦ hr_inj <| by
        rw [← hφFun (σ * τ) i, AlgEquiv.mul_apply, hφFun τ i, hφFun σ (φFun τ i)]; rfl }
  have hφ_act : ∀ σ i, σ (r i) = r (φ σ i) := hφFun
  have hvand : ∀ π : Equiv.Perm (Fin 3),
      (r (π 0) - r (π 1)) * (r (π 1) - r (π 2)) * (r (π 2) - r (π 0)) =
        (Equiv.Perm.sign π : AlgebraicClosure ℚ) *
          ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) := by
    have h01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    have h02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    have h12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    intro π
    rcases perm_fin3_eq_cases π with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h01_2, h02_1, h12_0] <;> ring
  have hδ_act : ∀ σ, σ ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) =
      (Equiv.Perm.sign (φ σ) : AlgebraicClosure ℚ) *
        ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) := fun σ ↦ by
    rw [map_mul, map_mul, map_sub, map_sub, map_sub, hφ_act, hφ_act, hφ_act, hvand]
  have hopen : IsOpen ((s3RepZModFive.comp φ).ker :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
    let E : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ (Set.range r)
    have _ : FiniteDimensional ℚ E :=
      IntermediateField.finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
    have hsub : (E.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ⊆
        ((s3RepZModFive.comp φ).ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
      intro σ hσ
      have hφ1 : φ σ = 1 := Equiv.ext fun i ↦ hr_inj <| by
        rw [← hφ_act σ i]
        exact IntermediateField.mem_fixingSubgroup_iff E σ |>.mp hσ (r i)
          (IntermediateField.subset_adjoin ℚ (Set.range r) ⟨i, rfl⟩)
      change s3RepZModFive (φ σ) = 1
      rw [hφ1, map_one]
    exact Subgroup.isOpen_of_mem_nhds _
      (Filter.mem_of_superset (E.fixingSubgroup_isOpen.mem_nhds E.fixingSubgroup.one_mem) hsub)
  exact ⟨φ, cubic_s3_hom_surjective hf_irr hr_inj hprod hΔ hΔ_nsq φ hroot hφ_act hδ_act,
    hopen, hφ_act, hδ_act⟩

/-- Base-case (under standard Lean axioms) witness: the mod-$5$ $S_3$-representation attached to
  $X^3
- 2$ satisfies
all hypotheses of Serre's modularity theorem (`IsOpen`, `IsTotallyOddRep`, and
`IsAbsIrreducibleOnSubgroup ⊤`). -/
theorem exists_serre_modularity_hypotheses_zmod_five :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod 5),
      IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      IsAbsIrreducibleOnSubgroup
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ρ := by
  let f : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C (0 : ℚ) * Polynomial.X + Polynomial.C (-2)
  have hf_deg : f.natDegree = 3 := natDegree_depressed_cubic (0 : ℚ) (-2)
  have hf_no : ∀ x : ℚ, f.eval x ≠ 0 := by
    intro x hx
    have hcube : x ^ 3 = 2 := by
      simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, zero_mul, add_zero] at hx
      linarith
    have hmul : (x.num : ℤ) ^ 3 = 2 * (x.den : ℤ) ^ 3 := by
      have hx_eq : ((x.num : ℚ) / (x.den : ℚ)) ^ 3 = 2 := by rwa [Rat.num_div_den]
      have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hq : (x.num : ℚ) ^ 3 = 2 * (x.den : ℚ) ^ 3 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 3 hden0)] at hx_eq
        exact hx_eq
      exact_mod_cast hq
    have h2num : (2 : ℤ) ∣ x.num :=
      Int.prime_two.dvd_of_dvd_pow ⟨(x.den : ℤ) ^ 3, hmul⟩
    rcases h2num with ⟨k, hk⟩
    have h2den : (2 : ℤ) ∣ (x.den : ℤ) :=
      Int.prime_two.dvd_of_dvd_pow (n := 3)
        ⟨2 * k ^ 3, by
          have h8 : 8 * k ^ 3 = 2 * (x.den : ℤ) ^ 3 := by rw [hk] at hmul; linear_combination hmul
          linarith⟩
    have h2cop : (2 : ℤ) ∣ 1 := by
      have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr x.reduced
      rcases hcop with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right ⟨k, hk⟩ u) (dvd_mul_of_dvd_right h2den v)
    norm_num at h2cop
  have hf_irr : Irreducible f := irreducible_cubic_of_no_rat_root hf_deg hf_no
  obtain ⟨r, hr_inj, hprod, hdisc⟩ := exists_depressed_cubic_roots 0 (-2) (by norm_num)
  have hΔ_nsq : ∀ q : ℚ, q ^ 2 ≠ (-4 * (0 : ℚ) ^ 3 - 27 * (-2) ^ 2 : ℚ) := by
    intro q; nlinarith [sq_nonneg q]
  obtain ⟨φ, hsurj, hopen, _, hδ_act⟩ := exists_cubic_s3_hom hf_irr hr_inj hprod hdisc hΔ_nsq
  refine ⟨s3RepZModFive.comp φ, hopen, ?_, isAbsIrreducibleOnSubgroup_s3RepZModFive_comp φ hsurj⟩
  intro ⟨c, hc⟩
  rcases hc with ⟨ι, hι⟩
  let δ : AlgebraicClosure ℚ := (r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)
  have hδsq : (ι δ) ^ 2 = -108 := by
    have h1 := congr_arg ι hdisc
    have h2 : (-4 * (0 : ℚ) ^ 3 - 27 * (-2) ^ 2 : ℚ) = (-108 : ℚ) := by norm_num
    rw [h2, map_pow] at h1
    simpa [δ, map_neg, map_ofNat] using h1
  have hδ_re : (ι δ).re = 0 := by
    have him : 2 * (ι δ).re * (ι δ).im = 0 := by
      have h := congr_arg Complex.im hδsq
      simp [sq, Complex.mul_im] at h
      linarith
    have hre : (ι δ).re ^ 2 - (ι δ).im ^ 2 = -108 := by
      have h := congr_arg Complex.re hδsq
      simp [sq, Complex.mul_re] at h
      linarith
    rcases mul_eq_zero.mp him with h2re | him0
    · exact (mul_eq_zero.mp h2re).resolve_left two_ne_zero
    · exfalso; rw [him0] at hre; nlinarith [sq_nonneg (ι δ).re]
  have hconj_δ : c δ = -δ := by
    apply ι.injective
    rw [hι δ, map_neg]
    apply Complex.ext
    · simp [hδ_re]
    · simp
  have hδne : δ ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by decide : 2 ≠ 0)] at hδsq
    norm_num at hδsq
  have hsign : Equiv.Perm.sign (φ c) = -1 := by
    have h1 : (Equiv.Perm.sign (φ c) : AlgebraicClosure ℚ) * δ = (-1 : AlgebraicClosure ℚ) * δ := by
      rw [← hδ_act c, hconj_δ, neg_one_mul]
    have h2 : (Equiv.Perm.sign (φ c) : AlgebraicClosure ℚ) = (-1 : AlgebraicClosure ℚ) :=
      mul_right_cancel₀ hδne h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign (φ c)) with hpos | hneg
    · exfalso; rw [hpos] at h2; norm_num at h2
    · exact hneg
  change ((s3RepZModFive (φ c) : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = -1
  rw [det_s3RepZModFive, hsign]; decide

end StandardAxiomsFoundations

end Matrix.GeneralLinearGroup
