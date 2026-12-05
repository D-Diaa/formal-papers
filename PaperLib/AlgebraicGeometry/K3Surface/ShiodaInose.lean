module

public import PaperLib.AlgebraicGeometry.K3Surface.TorsionGlue
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Graph

import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular
import TauCeti.NumberTheory.IntegralLattice.Binary.Determinant3

/-!
# Singular K3 Transcendental Lattices, Shioda--Inose Scaling, and Extremal Fibrations

This module formalizes the Shioda--Inose transcendental lattice calculus on singular K3 surfaces,
Nikulin K3 graph gluing to signature $(3, 0, 19)$, extremal elliptic K3 fibrations and their sharp
singular-fibre cardinality bounds $3 \le |\mathcal{F}| \le 6$, and the sharp Cox--Parry / Shioda
Mordell--Weil rank bounds $r_{\mathrm{MW}} \le 18$ (complex/Hodge-admissible, with non-unimodular
Mordell--Weil lattice of discriminant $\ge 3$ at $r_{\mathrm{MW}} = 18$) versus
$r_{\mathrm{MW}} \le 20$ (supersingular-admissible).

## Main definitions

* `PaperLib.IntegralLattice.evenBinaryMatrix`, `PaperLib.IntegralLattice.evenBinaryLattice`,
  `PaperLib.IntegralLattice.IsSingularK3TranscendentalTriple`,
  `PaperLib.IntegralLattice.kummerDouble`: even binary Gram lattices $T(a, b, c)$, singular K3
  transcendental triples ($a > 0$, $4 a c - b^2 > 0$), and the Shioda--Inose Kummer double
  $T(2) := 2 \cdot T$.
* `PaperLib.ReductionSymbol.IsHodgeAdmissibleK3`,
  `PaperLib.ReductionSymbol.IsSupersingularAdmissibleK3`,
  `PaperLib.ReductionSymbol.IsExtremalK3Config`,
  `PaperLib.ReductionSymbol.extremalTranscendentalDet`: Hodge-admissible, supersingular-admissible,
  and extremal elliptic K3 configurations, together with the guarded extremal transcendental
  determinant $D_{\mathrm{ext}}(\mathcal{F}, \tau) = D_{\mathrm{fib}}(\mathcal{F}) / \tau^2$.
* `PaperLib.ReductionSymbol.extremalWitnessDisc3IIStarIV`, `extremalWitnessDisc3IVStar3`,
  `extremalWitnessDisc4IIStarI2`, `extremalWitnessMult6I4`, `maxRankWitness24I1`,
  `maxRankWitness12II`: explicit extremal and maximal-rank K3 fibre configurations.

## Main results

* `PaperLib.IntegralLattice.IsSingularK3TranscendentalTriple.three_le_det`,
  `PaperLib.IntegralLattice.three_le_discriminant_evenBinaryLattice`,
  `PaperLib.IntegralLattice.nonempty_isometry_eisenstein_typeARootLattice_two`,
  `PaperLib.IntegralLattice.gaussianIsometryA1OrthogonalSum`: sharp minimum discriminant $3$,
  Eisenstein ($A_2$, $\mathrm{disc} = 3$) and Gaussian ($A_1^{\oplus 2}$, $\mathrm{disc} = 4$)
  minimal realizations, and $T(2)$ scaling of $\det$, $\mathrm{disc}$, and $|A_T|$ by $4$.
* `PaperLib.IntegralLattice.nikulin_k3_glueAlongDiscriminant`: Nikulin graph gluing of any even
  nondegenerate rank-$20$ lattice $S$ of signature $(1, 0, 19)$ with $T(a, b, c)$ into an even
  unimodular rank-$22$ lattice of K3 signature $(3, 0, 19)$, forcing
  $\mathrm{disc}(S) = 4 a c - b^2$ and $\det(S) = -(4 a c - b^2)$.
* `PaperLib.ReductionSymbol.three_le_card_and_card_le_six_of_isExtremalK3Config`,
  `PaperLib.ReductionSymbol.card_eq_three_iff_forall_isAdditive_of_isExtremalK3Config`,
  `PaperLib.ReductionSymbol.card_eq_six_iff_forall_isMultiplicative_of_isExtremalK3Config`: sharp
  singular-fibre count $3 \le |\mathcal{F}| \le 6$ and characterization of the two boundary cases.
* `PaperLib.ReductionSymbol.mwRank_le_eighteen_of_isHodgeAdmissibleK3`,
  `PaperLib.ReductionSymbol.mwRank_eq_eighteen_iff_of_isHodgeAdmissibleK3`,
  `PaperLib.ReductionSymbol.mwRank_le_twenty_of_isSupersingularAdmissibleK3`,
  `PaperLib.ReductionSymbol.mwRank_eq_twenty_iff_of_isSupersingularAdmissibleK3`,
  `PaperLib.IntegralLattice.not_isUnimodular_of_isEven_isPosDef_finrank_eighteen`: sharp complex
  ($\le 18$) and supersingular ($\le 20$) Mordell--Weil rank bounds and Cox--Parry
  non-unimodularity of rank-$18$ even positive-definite Mordell--Weil lattices.

## References

* T. Shioda and H. Inose, *On singular K3 surfaces*, in *Complex Analysis and Algebraic Geometry*,
  Iwanami Shoten / Cambridge Univ. Press, 1977, pp. 119--136,
  DOI: 10.1017/cbo9780511569197.010.
* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*,
  Math. USSR-Izv. **14** (1980), 103--167, DOI: 10.1070/im1980v014n01abeh001060.
* T. Shioda, *On the Mordell-Weil lattices*, Comment. Math. Univ. St. Paul. **39** (1990),
  211--240.
* I. Shimada, *On elliptic K3 surfaces*, Michigan Math. J. **47** (2000), 423--446,
  DOI: 10.1307/mmj/1030132587.
* D. A. Cox, *Mordell-Weil groups of elliptic curves over $\mathbb{C}(t)$ with $p_g = 0$ or $1$*,
  Duke Math. J. **49** (1982), 677--689, DOI: 10.1215/S0012-7094-82-04935-3.
* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge Univ. Press, 2016,
  DOI: 10.1017/cbo9781316594193.
* W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, *Compact Complex Surfaces*,
  Springer-Verlag, Berlin, 2004, DOI: 10.1007/978-3-642-57739-0.

## Tags

K3 surface, singular K3 surface, Shioda-Inose, extremal elliptic fibration, Mordell-Weil rank
-/

public section

namespace PaperLib
open TauCeti

namespace IntegralLattice
open TauCeti.IntegralLattice Module

section EvenBinaryAndKummerDouble
/-- Symmetric $2 \times 2$ integer Gram matrix
$\begin{psmallmatrix} 2 a & b \\ b & 2 c \end{psmallmatrix}$ of an even binary lattice. -/
@[expose] def evenBinaryMatrix (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 * a else if i = 1 ∧ j = 1 then 2 * c else b

/-- Unfolding identity for `evenBinaryMatrix`. -/
theorem evenBinaryMatrix_def (a b c : ℤ) :
    evenBinaryMatrix a b c =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 * a else if i = 1 ∧ j = 1 then 2 * c else b :=
  rfl

/-- `evenBinaryMatrix a b c` is symmetric. -/
theorem evenBinaryMatrix_isSymm (a b c : ℤ) : (evenBinaryMatrix a b c).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [evenBinaryMatrix]

/-- Even binary Gram lattice $T(a, b, c)$ on $\mathbb{Q}^2$ (`Fin 2 → ℚ`) with Gram matrix
$\begin{psmallmatrix} 2 a & b \\ b & 2 c \end{psmallmatrix}$ in the standard basis. -/
@[expose] noncomputable def evenBinaryLattice (a b c : ℤ) : IntegralLattice (Fin 2 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 2)) (evenBinaryMatrix a b c) (evenBinaryMatrix_isSymm a b c)

/-- Unfolding identity for `evenBinaryLattice`. -/
theorem evenBinaryLattice_def (a b c : ℤ) :
    evenBinaryLattice a b c =
      ofGramMatrix (Pi.basisFun ℚ (Fin 2)) (evenBinaryMatrix a b c)
        (evenBinaryMatrix_isSymm a b c) := rfl

/-- A rational pair `x : Fin 2 → ℚ` lies in `(evenBinaryLattice a b c).carrier` iff each
coordinate is integral. -/
@[grind =] theorem mem_evenBinaryLattice_carrier_iff (a b c : ℤ) (x : Fin 2 → ℚ) :
    x ∈ (evenBinaryLattice a b c).carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i :=
  mem_ofGramMatrix_basisFun_carrier_iff _ _ x

/-- Explicit coordinate evaluation of the bilinear form on `evenBinaryLattice a b c`. -/
@[simp, grind =] theorem evenBinaryLattice_form_apply (a b c : ℤ) (x y : Fin 2 → ℚ) :
    (evenBinaryLattice a b c).form x y =
      2 * (a : ℚ) * x 0 * y 0 + (b : ℚ) * (x 0 * y 1 + x 1 * y 0) +
        2 * (c : ℚ) * x 1 * y 1 := by
  let _ : DecidableEq (Fin 2) := Classical.decEq _
  rw [evenBinaryLattice, ofGramMatrix_form, Matrix.toBilin_apply]
  simp only [Fin.sum_univ_two, Pi.basisFun_repr, Matrix.map_apply, algebraMap_int_eq,
    Int.coe_castRingHom]
  have h00 : evenBinaryMatrix a b c 0 0 = 2 * a := rfl
  have h01 : evenBinaryMatrix a b c 0 1 = b := rfl
  have h10 : evenBinaryMatrix a b c 1 0 = b := rfl
  have h11 : evenBinaryMatrix a b c 1 1 = 2 * c := rfl
  rw [h00, h01, h10, h11]; push_cast; ring

/-- For every integer triple $(a, b, c)$, `evenBinaryLattice a b c` is an even integral lattice. -/
theorem isEven_evenBinaryLattice (a b c : ℤ) : (evenBinaryLattice a b c).IsEven := by
  rw [evenBinaryLattice, isEven_ofGramMatrix_iff]
  intro i; fin_cases i
  · exact ⟨a, by simp [evenBinaryMatrix]; ring⟩
  · exact ⟨c, by simp [evenBinaryMatrix]; ring⟩

/-- `evenBinaryLattice a b c` has rank $2$. -/
@[simp] theorem finrank_evenBinaryLattice (a b c : ℤ) :
    Module.finrank ℤ (evenBinaryLattice a b c) = 2 := by
  rw [finrank_carrier, Module.finrank_fin_fun]

/-- The signed determinant of `evenBinaryLattice a b c` equals $4 a c - b^2$. -/
@[simp, grind =] theorem determinant_evenBinaryLattice (a b c : ℤ) :
    (evenBinaryLattice a b c).determinant = 4 * a * c - b ^ 2 := by
  rw [evenBinaryLattice, determinant_ofGramMatrix, Matrix.det_fin_two]
  have h00 : evenBinaryMatrix a b c 0 0 = 2 * a := rfl
  have h01 : evenBinaryMatrix a b c 0 1 = b := rfl
  have h10 : evenBinaryMatrix a b c 1 0 = b := rfl
  have h11 : evenBinaryMatrix a b c 1 1 = 2 * c := rfl
  rw [h00, h01, h10, h11]; ring

/-- An integer triple $(a, b, c) \in \mathbb{Z}^3$ is a **singular K3 transcendental triple** when
$a > 0$ and $4 a c - b^2 > 0$. -/
@[expose] def IsSingularK3TranscendentalTriple (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < 4 * a * c - b ^ 2

/-- Definitional equivalence for `IsSingularK3TranscendentalTriple a b c`. -/
@[grind =] theorem isSingularK3TranscendentalTriple_iff (a b c : ℤ) :
    IsSingularK3TranscendentalTriple a b c ↔ 0 < a ∧ 0 < 4 * a * c - b ^ 2 := Iff.rfl

/-- Positive `[Nontrivial]` witness for `IsSingularK3TranscendentalTriple`: $(1, 1, 1)$ satisfies
$a = 1 > 0$ and $4 \cdot 1 \cdot 1 - 1^2 = 3 > 0$. -/
theorem isSingularK3TranscendentalTriple_one_one_one :
    IsSingularK3TranscendentalTriple 1 1 1 := ⟨by omega, by omega⟩

/-- Positive `[Nontrivial]` witness for `IsSingularK3TranscendentalTriple`: $(1, 0, 1)$ satisfies
$a = 1 > 0$ and $4 \cdot 1 \cdot 1 - 0^2 = 4 > 0$. -/
theorem isSingularK3TranscendentalTriple_one_zero_one :
    IsSingularK3TranscendentalTriple 1 0 1 := ⟨by omega, by omega⟩

/-- Negative `[Nontrivial]` witness for `IsSingularK3TranscendentalTriple` on `ℤ × ℤ × ℤ`. -/
theorem exists_not_isSingularK3TranscendentalTriple :
    ∃ t : ℤ × ℤ × ℤ, ¬ IsSingularK3TranscendentalTriple t.1 t.2.1 t.2.2 :=
  ⟨(1, 2, 1), by simp [isSingularK3TranscendentalTriple_iff]⟩

/-- In any singular K3 transcendental triple $(a, b, c)$, $c$ is strictly positive. -/
theorem IsSingularK3TranscendentalTriple.c_pos {a b c : ℤ}
    (h : IsSingularK3TranscendentalTriple a b c) : 0 < c := by
  rcases h with ⟨ha, hdet⟩
  nlinarith [sq_nonneg b]

/-- **Sharp minimum determinant $3$**: every singular K3 transcendental triple satisfies
$3 \le 4 a c - b^2$ (since $b^2 \equiv 0 \text{ or } 1 \pmod 4$). -/
theorem IsSingularK3TranscendentalTriple.three_le_det {a b c : ℤ}
    (h : IsSingularK3TranscendentalTriple a b c) : 3 ≤ 4 * a * c - b ^ 2 := by
  rcases h with ⟨_, hdet⟩
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h4 : 4 * a * c - (k + k) ^ 2 = 4 * (a * c - k ^ 2) := by ring
    omega
  · have h4 : 4 * a * c - (2 * k + 1) ^ 2 = 4 * (a * c - k ^ 2 - k) - 1 := by ring
    omega

/-- When `IsSingularK3TranscendentalTriple a b c` holds, `evenBinaryLattice a b c` is positive
definite. -/
theorem isPosDef_evenBinaryLattice_of_isSingularK3TranscendentalTriple {a b c : ℤ}
    (h : IsSingularK3TranscendentalTriple a b c) : (evenBinaryLattice a b c).IsPosDef := by
  rcases h with ⟨ha, hdet⟩
  rw [(evenBinaryLattice a b c).isPosDef_iff]
  intro x hx
  rw [evenBinaryLattice_form_apply]
  have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hdetQ : (0 : ℚ) < 4 * (a : ℚ) * (c : ℚ) - (b : ℚ) ^ 2 := by exact_mod_cast hdet
  have hid : 2 * (a : ℚ) * (2 * (a : ℚ) * x 0 * x 0 + (b : ℚ) * (x 0 * x 1 + x 1 * x 0) +
      2 * (c : ℚ) * x 1 * x 1) =
      (2 * (a : ℚ) * x 0 + (b : ℚ) * x 1) ^ 2 +
        (4 * (a : ℚ) * (c : ℚ) - (b : ℚ) ^ 2) * x 1 ^ 2 := by ring
  have hpos2a : 0 < 2 * (a : ℚ) := by linarith
  suffices hmul : 0 < 2 * (a : ℚ) *
      (2 * (a : ℚ) * x 0 * x 0 + (b : ℚ) * (x 0 * x 1 + x 1 * x 0) + 2 * (c : ℚ) * x 1 * x 1) by
    nlinarith
  rw [hid]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [hx1]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact sq_pos_of_ne_zero (mul_ne_zero hpos2a.ne' hx0)
  · have h2 : 0 < (4 * (a : ℚ) * (c : ℚ) - (b : ℚ) ^ 2) * x 1 ^ 2 :=
      mul_pos hdetQ (sq_pos_of_ne_zero hx1)
    nlinarith [sq_nonneg (2 * (a : ℚ) * x 0 + (b : ℚ) * x 1)]

/-- Nondegeneracy of `evenBinaryLattice a b c` for a singular K3 transcendental triple. -/
theorem isNondegenerate_evenBinaryLattice_of_isSingularK3TranscendentalTriple {a b c : ℤ}
    (h : IsSingularK3TranscendentalTriple a b c) : (evenBinaryLattice a b c).IsNondegenerate :=
  ⟨((evenBinaryLattice a b c).isPosDef_iff_isPosSemidef_and_nondegenerate.mp
    (isPosDef_evenBinaryLattice_of_isSingularK3TranscendentalTriple h)).2⟩

/-- Signature $(2, 0, 0)$ of `evenBinaryLattice a b c` for a singular K3 transcendental triple. -/
theorem signature_evenBinaryLattice_of_isSingularK3TranscendentalTriple {a b c : ℤ}
    (h : IsSingularK3TranscendentalTriple a b c) :
    (evenBinaryLattice a b c).signature = (2, 0, 0) := by
  rw [(isPosDef_evenBinaryLattice_of_isSingularK3TranscendentalTriple h).signature_eq,
    finrank_evenBinaryLattice]

/-- Guarded `toNat` formula for the discriminant of `evenBinaryLattice a b c` under
`IsSingularK3TranscendentalTriple a b c` (where $0 < 4 a c - b^2$). -/
theorem discriminant_evenBinaryLattice_eq_toNat {a b c : ℤ}
    (h : IsSingularK3TranscendentalTriple a b c) :
    (evenBinaryLattice a b c).discriminant = (4 * a * c - b ^ 2).toNat := by
  rw [discriminant_def, determinant_evenBinaryLattice]
  have hcast : ((4 * a * c - b ^ 2).natAbs : ℤ) = ((4 * a * c - b ^ 2).toNat : ℤ) :=
    (Int.natAbs_of_nonneg h.2.le).trans (Int.toNat_of_nonneg h.2.le).symm
  exact Int.ofNat.inj hcast

/-- Cast to `ℤ`, the discriminant of `evenBinaryLattice a b c` equals $4 a c - b^2$ when
$4 a c - b^2 > 0$. -/
theorem intCast_discriminant_evenBinaryLattice {a b c : ℤ}
    (h : IsSingularK3TranscendentalTriple a b c) :
    ((evenBinaryLattice a b c).discriminant : ℤ) = 4 * a * c - b ^ 2 := by
  rw [discriminant_evenBinaryLattice_eq_toNat h, Int.toNat_of_nonneg h.2.le]

/-- **Sharp minimum discriminant $3$**: every singular K3 transcendental binary lattice has
discriminant at least $3$. -/
theorem three_le_discriminant_evenBinaryLattice {a b c : ℤ}
    (h : IsSingularK3TranscendentalTriple a b c) :
    3 ≤ (evenBinaryLattice a b c).discriminant := by
  have h3 := h.three_le_det
  rw [← intCast_discriminant_evenBinaryLattice h] at h3
  exact_mod_cast h3

/-- The Eisenstein binary lattice $T(1, 1, 1)$ has signed determinant $3$. -/
@[grind =] theorem determinant_eisensteinBinaryLattice :
    (evenBinaryLattice 1 1 1).determinant = 3 := by simp

/-- The Eisenstein binary lattice $T(1, 1, 1)$ has discriminant $3$. -/
@[simp, grind =] theorem discriminant_eisensteinBinaryLattice :
    (evenBinaryLattice 1 1 1).discriminant = 3 := by
  rw [discriminant_evenBinaryLattice_eq_toNat isSingularK3TranscendentalTriple_one_one_one]
  decide

/-- The Eisenstein binary lattice $T(1, 1, 1)$ is isometric to `typeARootLattice 2` ($A_2$). -/
theorem nonempty_isometry_eisenstein_typeARootLattice_two :
    Nonempty (Isometry (evenBinaryLattice 1 1 1) (typeARootLattice 2)) :=
  (isPosDef_evenBinaryLattice_of_isSingularK3TranscendentalTriple
    isSingularK3TranscendentalTriple_one_one_one).nonempty_isometry_typeARootLattice_two
    (isEven_evenBinaryLattice 1 1 1) (finrank_evenBinaryLattice 1 1 1)
    determinant_eisensteinBinaryLattice

/-- The Gaussian binary lattice $T(1, 0, 1)$ has signed determinant $4$. -/
@[grind =] theorem determinant_gaussianBinaryLattice :
    (evenBinaryLattice 1 0 1).determinant = 4 := by simp

/-- The Gaussian binary lattice $T(1, 0, 1)$ has discriminant $4$. -/
@[simp, grind =] theorem discriminant_gaussianBinaryLattice :
    (evenBinaryLattice 1 0 1).discriminant = 4 := by
  rw [discriminant_evenBinaryLattice_eq_toNat isSingularK3TranscendentalTriple_one_zero_one]
  decide

/-- Explicit integral-lattice isometry from the Gaussian binary lattice $T(1, 0, 1)$ onto
`a1.orthogonalSum a1` ($A_1^{\oplus 2}$). -/
noncomputable def gaussianIsometryA1OrthogonalSum :
    Isometry (evenBinaryLattice 1 0 1) (a1.orthogonalSum a1) where
  toIsometryEquiv :=
    { toLinearEquiv :=
        { toFun := fun x ↦ (x 0, x 1)
          invFun := fun p ↦ ![p.1, p.2]
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun _ ↦ rfl }
      map_app' := fun x y ↦ by
        simp only [orthogonalSum_form, LinearMap.BilinForm.prod_apply, a1_form_apply,
          evenBinaryLattice_form_apply]
        ring }
  map_carrier := by
    ext ⟨u, v⟩
    simp only [Submodule.mem_map, mem_evenBinaryLattice_carrier_iff, orthogonalSum_carrier,
      Submodule.mem_prod, mem_a1_carrier_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, hp⟩
      injection hp with hu hv
      exact ⟨hu ▸ hx 0, hv ▸ hx 1⟩
    · rintro ⟨⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩⟩
      refine ⟨![u, v], fun i ↦ ?_, rfl⟩
      fin_cases i
      · exact ⟨z₀, hz₀⟩
      · exact ⟨z₁, hz₁⟩

/-- Applying `gaussianIsometryA1OrthogonalSum` to `x : Fin 2 → ℚ` yields `(x 0, x 1)`. -/
@[simp, grind =] theorem gaussianIsometryA1OrthogonalSum_apply (x : Fin 2 → ℚ) :
    gaussianIsometryA1OrthogonalSum x = (x 0, x 1) := by rfl

/-- Applying `gaussianIsometryA1OrthogonalSum.symm` to `p : ℚ × ℚ` yields `![p.1, p.2]`. -/
@[simp, grind =] theorem gaussianIsometryA1OrthogonalSum_symm_apply (p : ℚ × ℚ) :
    gaussianIsometryA1OrthogonalSum.symm p = ![p.1, p.2] := by
  apply EquivLike.injective gaussianIsometryA1OrthogonalSum
  rw [gaussianIsometryA1OrthogonalSum.apply_symm_apply]
  rfl

/-- **Shioda--Inose Kummer double** $T(2) := 2 \cdot T$ scaling the symmetric bilinear form of an
integral lattice $T$ by $2$ while preserving its underlying carrier. -/
@[expose] noncomputable def kummerDouble {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : IntegralLattice V) : IntegralLattice V :=
  (2 : ℤ) • T

/-- Unfolding identity for `kummerDouble`. -/
theorem kummerDouble_def {V : Type*} [AddCommGroup V] [Module ℚ V] (T : IntegralLattice V) :
    kummerDouble T = (2 : ℤ) • T := rfl

/-- The underlying $\mathbb{Z}$-lattice carrier of `kummerDouble T` equals `T.carrier`. -/
@[simp, grind =] theorem kummerDouble_carrier {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : IntegralLattice V) : (kummerDouble T).carrier = T.carrier := rfl

/-- The bilinear form of `kummerDouble T` scales `T.form` by $2$. -/
@[simp, grind =] theorem kummerDouble_form {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : IntegralLattice V) : (kummerDouble T).form = (2 : ℚ) • T.form := rfl

/-- `kummerDouble T` has the same $\mathbb{Z}$-rank as `T`. -/
@[simp] theorem finrank_kummerDouble {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : IntegralLattice V) : Module.finrank ℤ (kummerDouble T) = Module.finrank ℤ T := by
  rw [kummerDouble_def, finrank_smul]

/-- The Shioda--Inose Kummer double $T(2)$ of any integral lattice $T$ is even. -/
theorem isEven_kummerDouble {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : IntegralLattice V) : (kummerDouble T).IsEven := by
  rw [(kummerDouble T).isEven_iff_forall_norm]
  intro x
  refine ⟨T.integralNorm ⟨x.1, x.2⟩, ?_⟩
  rw [norm_apply, kummerDouble_form, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    ← norm_apply, ← T.integralNorm_cast ⟨x.1, x.2⟩]

/-- Scaling by $2$ preserves positive definiteness. -/
theorem isPosDef_kummerDouble {V : Type*} [AddCommGroup V] [Module ℚ V]
    {T : IntegralLattice V} (hT : T.IsPosDef) : (kummerDouble T).IsPosDef := by
  rw [(kummerDouble T).isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero]
  have h0 := T.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp hT
  rwa [kummerDouble_def, sigNull_smul (by norm_num), sigNeg_smul_of_pos (by norm_num)]

/-- Scaling by $2$ preserves the signature $(n_+, n_0, n_-)$. -/
@[simp, grind =] theorem signature_kummerDouble {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : IntegralLattice V) : (kummerDouble T).signature = T.signature := by
  rw [kummerDouble_def, signature_smul_of_pos (by norm_num)]

/-- For any positive-definite rank-$2$ lattice $T$, `kummerDouble T` has signature $(2, 0, 0)$. -/
theorem signature_kummerDouble_of_finrank_two {V : Type*} [AddCommGroup V] [Module ℚ V]
    {T : IntegralLattice V} (hT : T.IsPosDef) (hrank : Module.finrank ℤ T = 2) :
    (kummerDouble T).signature = (2, 0, 0) := by
  rw [signature_kummerDouble, hT.signature_eq, hrank]

/-- **Shioda--Inose determinant scaling**: on a rank-$2$ integral lattice $T$,
$\det(T(2)) = 4\,\det(T)$. -/
theorem determinant_kummerDouble_of_finrank_two {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : IntegralLattice V) (hrank : Module.finrank ℤ T = 2) :
    (kummerDouble T).determinant = 4 * T.determinant := by
  rw [kummerDouble_def, determinant_smul, hrank]; ring

/-- **Shioda--Inose discriminant scaling**: on a rank-$2$ integral lattice $T$,
$\mathrm{disc}(T(2)) = 4\,\mathrm{disc}(T)$. -/
theorem discriminant_kummerDouble_of_finrank_two {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : IntegralLattice V) (hrank : Module.finrank ℤ T = 2) :
    (kummerDouble T).discriminant = 4 * T.discriminant := by
  rw [kummerDouble_def, discriminant_smul, hrank]; rfl

/-- **Shioda--Inose discriminant-group order scaling**: on a rank-$2$ integral lattice $T$,
$|A_{T(2)}| = 4\,|A_T|$. -/
theorem natCard_discriminantGroup_kummerDouble_of_finrank_two {V : Type*} [AddCommGroup V]
    [Module ℚ V] (T : IntegralLattice V) (hrank : Module.finrank ℤ T = 2) :
    Nat.card (kummerDouble T).DiscriminantGroup = 4 * Nat.card T.DiscriminantGroup := by
  rw [natCard_discriminantGroup, natCard_discriminantGroup,
    discriminant_kummerDouble_of_finrank_two T hrank]
end EvenBinaryAndKummerDouble

section NikulinK3GraphGluing
/-- The rank of `glueAlongDiscriminant` equals the sum of the two summand ranks. -/
@[simp] theorem finrank_glueAlongDiscriminant {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (S : IntegralLattice V) (T : IntegralLattice W)
    [S.IsNondegenerate] [T.IsNondegenerate] (hS : S.IsEven) (hT : T.IsEven)
    (e : FiniteQuadraticModule.Isometry (S.discriminantQuadraticModule hS)
      (T.discriminantQuadraticModule hT).neg) :
    Module.finrank ℤ (S.glueAlongDiscriminant T hS hT e) =
      Module.finrank ℤ S + Module.finrank ℤ T := by
  rw [finrank_carrier, ← (S.orthogonalSum T).finrank_carrier, finrank_orthogonalSum]

/-- An anti-isometry $q_S \xrightarrow{\sim} -q_T$ of discriminant quadratic forms forces equal
discriminants $\mathrm{disc}(S) = \mathrm{disc}(T)$. -/
theorem discriminant_eq_of_discriminantQuadraticModule_antiIsometry {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (S : IntegralLattice V) (T : IntegralLattice W)
    [S.IsNondegenerate] [T.IsNondegenerate] (hS : S.IsEven) (hT : T.IsEven)
    (e : FiniteQuadraticModule.Isometry (S.discriminantQuadraticModule hS)
      (T.discriminantQuadraticModule hT).neg) :
    S.discriminant = T.discriminant := by
  rw [← S.natCard_discriminantGroup, ← T.natCard_discriminantGroup]
  exact Nat.card_congr e.toAddEquiv.toEquiv

/-- **Nikulin K3 Graph Gluing**: gluing any even nondegenerate rank-$20$ lattice $S$ of hyperbolic
signature $(1, 0, 19)$ with a singular K3 transcendental lattice `evenBinaryLattice a b c` along
an anti-isometry $e \colon q_S \xrightarrow{\sim} -q_{T(a, b, c)}$ produces an **even**,
**unimodular** lattice of **rank $22$** and **K3 signature $(3, 0, 19)$**, and forces
$(\mathrm{disc}(S) : \mathbb{Z}) = 4 a c - b^2$ and $\det(S) = -(4 a c - b^2)$. -/
theorem nikulin_k3_glueAlongDiscriminant {W : Type*} [AddCommGroup W] [Module ℚ W]
    (S : IntegralLattice W) [S.IsNondegenerate] (hS : S.IsEven)
    (hrankS : Module.finrank ℤ S = 20) (hsigS : S.signature = (1, 0, 19))
    {a b c : ℤ} (htrip : IsSingularK3TranscendentalTriple a b c)
    (e : FiniteQuadraticModule.Isometry (S.discriminantQuadraticModule hS)
      (@discriminantQuadraticModule _ _ _ (evenBinaryLattice a b c)
        (isNondegenerate_evenBinaryLattice_of_isSingularK3TranscendentalTriple htrip)
        (isEven_evenBinaryLattice a b c)).neg) :
    let _ : (evenBinaryLattice a b c).IsNondegenerate :=
      isNondegenerate_evenBinaryLattice_of_isSingularK3TranscendentalTriple htrip
    let Λ := S.glueAlongDiscriminant (evenBinaryLattice a b c) hS
      (isEven_evenBinaryLattice a b c) e
    Λ.IsEven ∧ Λ.IsUnimodular ∧ Module.finrank ℤ Λ = 22 ∧ Λ.signature = (3, 0, 19) ∧
      (S.discriminant : ℤ) = 4 * a * c - b ^ 2 ∧ S.determinant = -(4 * a * c - b ^ 2) := by
  let _ : (evenBinaryLattice a b c).IsNondegenerate :=
    isNondegenerate_evenBinaryLattice_of_isSingularK3TranscendentalTriple htrip
  have hsigT := signature_evenBinaryLattice_of_isSingularK3TranscendentalTriple htrip
  have hsPos : S.sigPos = 1 := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.1) hsigS
  have hsNull : S.sigNull = 0 := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.1) hsigS
  have hsNeg : S.sigNeg = 19 := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) hsigS
  have htPos : (evenBinaryLattice a b c).sigPos = 2 := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.1) hsigT
  have htNull : (evenBinaryLattice a b c).sigNull = 0 :=
    congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.1) hsigT
  have htNeg : (evenBinaryLattice a b c).sigNeg = 0 :=
    congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) hsigT
  have hdiscEq : S.discriminant = (evenBinaryLattice a b c).discriminant :=
    discriminant_eq_of_discriminantQuadraticModule_antiIsometry S (evenBinaryLattice a b c) hS
      (isEven_evenBinaryLattice a b c) e
  have hdiscZ : (S.discriminant : ℤ) = 4 * a * c - b ^ 2 := by
    rw [hdiscEq, intCast_discriminant_evenBinaryLattice htrip]
  refine ⟨S.isEven_glueAlongDiscriminant _ hS _ e,
    S.isUnimodular_glueAlongDiscriminant _ hS _ e, ?_, ?_, hdiscZ, ?_⟩
  · rw [finrank_glueAlongDiscriminant, hrankS, finrank_evenBinaryLattice]
  · rw [S.signature_glueAlongDiscriminant _ hS _ e, hsPos, hsNull, hsNeg, htPos, htNull, htNeg]
  · rw [S.determinant_eq_neg_one_pow_sigNeg_mul_discriminant, hsNeg, hdiscZ]; ring

/-- **Milgram rank-$18$ obstruction**: no even positive-definite integral lattice of rank $18$ is
unimodular (since $8 \nmid 18$). -/
theorem not_isUnimodular_of_isEven_isPosDef_finrank_eighteen {V : Type*} [AddCommGroup V]
    [Module ℚ V] {L : IntegralLattice V} (hE : L.IsEven) (hP : L.IsPosDef)
    (hrank : Module.finrank ℤ L = 18) : ¬ L.IsUnimodular := by
  intro hU
  have hdvd := L.eight_dvd_finrank_of_isEven_isUnimodular_isPosDef hE hU hP
  rw [← L.finrank_carrier, hrank] at hdvd
  omega

/-- **Cox--Parry discriminant lower bound and non-unimodularity**: if a Mordell--Weil lattice $L$
has discriminant equal to that of a singular K3 transcendental lattice `evenBinaryLattice a b c`,
then $3 \le \mathrm{disc}(L)$ and $L$ is not unimodular. -/
theorem three_le_discriminant_and_not_isUnimodular_of_eq_evenBinaryLattice {V : Type*}
    [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V} {a b c : ℤ}
    (htrip : IsSingularK3TranscendentalTriple a b c)
    (hdisc : L.discriminant = (evenBinaryLattice a b c).discriminant) :
    3 ≤ L.discriminant ∧ ¬ L.IsUnimodular := by
  have h3 : 3 ≤ L.discriminant := hdisc ▸ three_le_discriminant_evenBinaryLattice htrip
  refine ⟨h3, fun hU ↦ ?_⟩
  have h1 := L.isUnimodular_iff_discriminant_eq_one.mp hU
  omega
end NikulinK3GraphGluing
end IntegralLattice

namespace ReductionSymbol
open TauCeti.ReductionSymbol

section ExtremalK3Definitions
/-- A pair `(fibres, mwRank)` is **Hodge-admissible for K3** when `fibres` is an elliptic K3
configuration ($e(\mathcal{F}) = 24$, $r(\mathcal{F}) \le 18$) and its Shioda--Tate Picard number
satisfies $\rho(\mathcal{F}, r_{\mathrm{MW}}) = 2 + r_{\mathrm{MW}} + r(\mathcal{F}) \le 20$. -/
@[expose] def IsHodgeAdmissibleK3 (fibres : Multiset ReductionSymbol) (mwRank : ℕ) : Prop :=
  IsK3SurfaceConfig fibres ∧ shiodaTatePicardNumber fibres mwRank ≤ 20

/-- Definitional characterization of `IsHodgeAdmissibleK3 fibres mwRank`. -/
@[grind =] theorem isHodgeAdmissibleK3_iff (fibres : Multiset ReductionSymbol) (mwRank : ℕ) :
    IsHodgeAdmissibleK3 fibres mwRank ↔
      IsK3SurfaceConfig fibres ∧ shiodaTatePicardNumber fibres mwRank ≤ 20 := Iff.rfl

/-- A pair `(fibres, mwRank)` is **supersingular-admissible for K3** when
$e(\mathcal{F}) = 24$ and $\rho(\mathcal{F}, r_{\mathrm{MW}}) \le 22$. -/
@[expose] def IsSupersingularAdmissibleK3 (fibres : Multiset ReductionSymbol) (mwRank : ℕ) : Prop :=
  totalEulerNumber fibres = 24 ∧ shiodaTatePicardNumber fibres mwRank ≤ 22

/-- Definitional characterization of `IsSupersingularAdmissibleK3 fibres mwRank`. -/
@[grind =] theorem isSupersingularAdmissibleK3_iff (fibres : Multiset ReductionSymbol)
    (mwRank : ℕ) :
    IsSupersingularAdmissibleK3 fibres mwRank ↔
      totalEulerNumber fibres = 24 ∧ shiodaTatePicardNumber fibres mwRank ≤ 22 := Iff.rfl

/-- Every Hodge-admissible K3 pair is supersingular-admissible. -/
theorem IsHodgeAdmissibleK3.isSupersingularAdmissibleK3 {fibres : Multiset ReductionSymbol}
    {mwRank : ℕ} (h : IsHodgeAdmissibleK3 fibres mwRank) :
    IsSupersingularAdmissibleK3 fibres mwRank := by
  rw [isHodgeAdmissibleK3_iff, isK3SurfaceConfig_iff] at h
  exact ⟨h.1.1, h.2.trans (by omega)⟩

/-- A Kodaira fibre multiset $\mathcal{F}$ is an **extremal elliptic K3 configuration** when
$e(\mathcal{F}) = 24$ and $r(\mathcal{F}) = 18$. -/
@[expose] def IsExtremalK3Config (fibres : Multiset ReductionSymbol) : Prop :=
  totalEulerNumber fibres = 24 ∧ totalRootLatticeRank fibres = 18

/-- Definitional characterization of `IsExtremalK3Config fibres`. -/
@[grind =] theorem isExtremalK3Config_iff (fibres : Multiset ReductionSymbol) :
    IsExtremalK3Config fibres ↔
      totalEulerNumber fibres = 24 ∧ totalRootLatticeRank fibres = 18 := Iff.rfl

/-- Every extremal elliptic K3 configuration is a K3 surface configuration. -/
theorem IsExtremalK3Config.isK3SurfaceConfig {fibres : Multiset ReductionSymbol}
    (h : IsExtremalK3Config fibres) : IsK3SurfaceConfig fibres :=
  (isK3SurfaceConfig_iff fibres).mpr ⟨h.1, h.2.le⟩

/-- **Extremal transcendental determinant** $D_{\mathrm{ext}}(\mathcal{F}, \tau) :=
D_{\mathrm{fib}}(\mathcal{F}) / \tau^2 \in \mathbb{N}$, guarded to return $0$ when $\tau = 0$. -/
@[expose] def extremalTranscendentalDet (fibres : Multiset ReductionSymbol) (τ : ℕ) : ℕ :=
  if τ = 0 then 0 else totalRootDeterminant fibres / τ ^ 2

/-- Unfolding identity for `extremalTranscendentalDet`. -/
theorem extremalTranscendentalDet_def (fibres : Multiset ReductionSymbol) (τ : ℕ) :
    extremalTranscendentalDet fibres τ =
      if τ = 0 then 0 else totalRootDeterminant fibres / τ ^ 2 := rfl

/-- At the guarded torsion order $\tau = 0$, `extremalTranscendentalDet fibres 0` returns $0$. -/
@[simp, grind =] theorem extremalTranscendentalDet_zero (fibres : Multiset ReductionSymbol) :
    extremalTranscendentalDet fibres 0 = 0 := rfl

/-- For trivial torsion order $\tau = 1$, `extremalTranscendentalDet fibres 1` equals
`totalRootDeterminant fibres`. -/
@[simp, grind =] theorem extremalTranscendentalDet_one (fibres : Multiset ReductionSymbol) :
    extremalTranscendentalDet fibres 1 = totalRootDeterminant fibres := by
  simp [extremalTranscendentalDet_def]

/-- Exact division identity $D_{\mathrm{ext}}(\mathcal{F}, \tau) \cdot \tau^2 =
D_{\mathrm{fib}}(\mathcal{F})$ when $\tau \ne 0$ and $\tau^2 \mid D_{\mathrm{fib}}(\mathcal{F})$. -/
theorem extremalTranscendentalDet_mul_sq_eq {fibres : Multiset ReductionSymbol} {τ : ℕ}
    (hτ : τ ≠ 0) (hdvd : τ ^ 2 ∣ totalRootDeterminant fibres) :
    extremalTranscendentalDet fibres τ * τ ^ 2 = totalRootDeterminant fibres := by
  rw [extremalTranscendentalDet_def, ite_eq_right_iff.mpr fun h ↦ absurd h hτ]
  exact Nat.div_mul_cancel hdvd

/-- Whenever $\tau \ne 0$ and $\tau^2 \mid D_{\mathrm{fib}}(\mathcal{F})$,
$1 \le D_{\mathrm{ext}}(\mathcal{F}, \tau)$. -/
theorem one_le_extremalTranscendentalDet {fibres : Multiset ReductionSymbol} {τ : ℕ}
    (hτ : τ ≠ 0) (hdvd : τ ^ 2 ∣ totalRootDeterminant fibres) :
    1 ≤ extremalTranscendentalDet fibres τ := by
  have heq := extremalTranscendentalDet_mul_sq_eq hτ hdvd
  have hpos := one_le_totalRootDeterminant fibres
  by_contra h0
  have hz : extremalTranscendentalDet fibres τ = 0 := by omega
  rw [hz, zero_mul] at heq
  omega
end ExtremalK3Definitions

section ExtremalRigidityAndFibreCount
/-- Among K3 surface configurations, extremality ($r(\mathcal{F}) = 18$) is equivalent to
$\mathrm{rk}\,\mathrm{Triv}(\mathcal{F}) = 20$. -/
theorem isExtremalK3Config_iff_trivialLatticeRank_eq_twenty {fibres : Multiset ReductionSymbol}
    (hK3 : IsK3SurfaceConfig fibres) :
    IsExtremalK3Config fibres ↔ trivialLatticeRank fibres = 20 := by
  rw [isK3SurfaceConfig_iff] at hK3
  rw [isExtremalK3Config_iff, trivialLatticeRank_eq]
  omega

/-- **Extremal Mordell--Weil rigidity**: if `fibres` is extremal and `(fibres, mwRank)` is
Hodge-admissible, then $r_{\mathrm{MW}} = 0$ and $\rho(\mathcal{F}, r_{\mathrm{MW}}) = 20$. -/
theorem mwRank_eq_zero_and_picard_eq_twenty_of_isExtremalK3Config
    {fibres : Multiset ReductionSymbol} {mwRank : ℕ}
    (hext : IsExtremalK3Config fibres) (hadm : IsHodgeAdmissibleK3 fibres mwRank) :
    mwRank = 0 ∧ shiodaTatePicardNumber fibres mwRank = 20 := by
  rcases hext with ⟨_, hr⟩
  have hpic := hadm.2
  rw [shiodaTatePicardNumber_eq, hr] at hpic ⊢
  omega

private lemma totalEulerNumber_eq_totalRootLatticeRank_add_sum_tame
    (fibres : Multiset ReductionSymbol) :
    totalEulerNumber fibres =
      totalRootLatticeRank fibres + (fibres.map tameConductorExponent).sum := by
  induction fibres using Multiset.induction_on with
  | empty => simp
  | cons s fs ih =>
    rw [totalEulerNumber_cons, totalRootLatticeRank_cons, Multiset.map_cons, Multiset.sum_cons,
      eulerNumber_eq_rootLatticeRank_add_tameConductorExponent s, ih]
    omega

private lemma one_le_tameConductorExponent_of_isSingular {s : ReductionSymbol}
    (hs : IsSingular s) : 1 ≤ tameConductorExponent s := by
  cases s with
  | I n => cases n <;> simp at hs ⊢
  | _ => simp

private lemma tameConductorExponent_le_two (s : ReductionSymbol) :
    tameConductorExponent s ≤ 2 := by
  cases s with
  | I n => cases n <;> simp
  | _ => simp

private lemma tameConductorExponent_eq_two_iff_isAdditive (s : ReductionSymbol) :
    tameConductorExponent s = 2 ↔ IsAdditive s := by
  cases s with
  | I n => cases n <;> simp
  | _ => simp

private lemma tameConductorExponent_eq_one_iff_isMultiplicative (s : ReductionSymbol) :
    tameConductorExponent s = 1 ↔ IsMultiplicative s := by
  cases s with
  | I n => cases n <;> simp
  | _ => simp

private lemma multiset_sum_eq_card_iff_of_one_le {m : Multiset ℕ} (h : ∀ x ∈ m, 1 ≤ x) :
    m.sum = Multiset.card m ↔ ∀ x ∈ m, x = 1 := by
  refine ⟨fun heq x hx ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hne
    have hlt := Multiset.sum_lt_sum (s := m) (f := fun _ ↦ 1) (g := fun x ↦ x) h
      ⟨x, hx, by have := h x hx; omega⟩
    simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one,
      Multiset.map_id'] at hlt
    omega
  · have hmap : m.map (fun x ↦ x) = m.map (fun _ ↦ 1) :=
      Multiset.map_congr rfl fun x hx ↦ hall x hx
    simpa using congrArg Multiset.sum hmap

private lemma multiset_sum_eq_two_mul_card_iff_of_le_two {m : Multiset ℕ} (h : ∀ x ∈ m, x ≤ 2) :
    m.sum = 2 * Multiset.card m ↔ ∀ x ∈ m, x = 2 := by
  refine ⟨fun heq x hx ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hne
    have hlt := Multiset.sum_lt_sum (s := m) (f := fun x ↦ x) (g := fun _ ↦ 2) h
      ⟨x, hx, by have := h x hx; omega⟩
    simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Multiset.map_id'] at hlt
    omega
  · have hmap : m.map (fun x ↦ x) = m.map (fun _ ↦ 2) :=
      Multiset.map_congr rfl fun x hx ↦ hall x hx
    have hsum := congrArg Multiset.sum hmap
    simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, smul_eq_mul] at hsum
    omega

/-- **Sharp singular-fibre count bound on extremal elliptic K3 surfaces**: any extremal K3
configuration consisting of singular fibres ($s \ne \mathrm{I}_0$) satisfies
$3 \le |\mathcal{F}| \le 6$. -/
theorem three_le_card_and_card_le_six_of_isExtremalK3Config {fibres : Multiset ReductionSymbol}
    (hext : IsExtremalK3Config fibres) (hsing : ∀ s ∈ fibres, IsSingular s) :
    3 ≤ Multiset.card fibres ∧ Multiset.card fibres ≤ 6 := by
  have hsum : (fibres.map tameConductorExponent).sum = 6 := by
    have h := totalEulerNumber_eq_totalRootLatticeRank_add_sum_tame fibres
    rw [hext.1, hext.2] at h; omega
  have h1 : Multiset.card (fibres.map tameConductorExponent) ≤ 6 := by
    rw [← hsum]
    simpa using Multiset.card_nsmul_le_sum (s := fibres.map tameConductorExponent) (a := 1) <| by
      simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun s hs ↦ one_le_tameConductorExponent_of_isSingular (hsing s hs)
  have h2 : 6 ≤ Multiset.card (fibres.map tameConductorExponent) * 2 := by
    rw [← hsum]
    simpa using Multiset.sum_le_card_nsmul (fibres.map tameConductorExponent) 2 <| by
      simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun s _ ↦ tameConductorExponent_le_two s
  rw [Multiset.card_map] at h1 h2
  omega

/-- An extremal elliptic K3 configuration has $|\mathcal{F}| = 3$ if and only if every fibre in
$\mathcal{F}$ is additive. -/
theorem card_eq_three_iff_forall_isAdditive_of_isExtremalK3Config
    {fibres : Multiset ReductionSymbol} (hext : IsExtremalK3Config fibres) :
    Multiset.card fibres = 3 ↔ ∀ s ∈ fibres, IsAdditive s := by
  have hsum : (fibres.map tameConductorExponent).sum = 6 := by
    have h := totalEulerNumber_eq_totalRootLatticeRank_add_sum_tame fibres
    rw [hext.1, hext.2] at h; omega
  have hle2 : ∀ x ∈ fibres.map tameConductorExponent, x ≤ 2 := by
    simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun s _ ↦ tameConductorExponent_le_two s
  have hiff := multiset_sum_eq_two_mul_card_iff_of_le_two hle2
  rw [hsum, Multiset.card_map] at hiff
  refine ⟨fun hcard s hs ↦ ?_, fun hadd ↦ ?_⟩
  · exact (tameConductorExponent_eq_two_iff_isAdditive s).mp
      (hiff.mp (by omega) _ (Multiset.mem_map_of_mem _ hs))
  · have hall : ∀ x ∈ fibres.map tameConductorExponent, x = 2 := by
      simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun s hs ↦ (tameConductorExponent_eq_two_iff_isAdditive s).mpr (hadd s hs)
    have h6 := hiff.mpr hall
    omega

/-- An extremal elliptic K3 configuration of singular fibres has $|\mathcal{F}| = 6$ if and only
if every fibre in $\mathcal{F}$ is multiplicative. -/
theorem card_eq_six_iff_forall_isMultiplicative_of_isExtremalK3Config
    {fibres : Multiset ReductionSymbol} (hext : IsExtremalK3Config fibres)
    (hsing : ∀ s ∈ fibres, IsSingular s) :
    Multiset.card fibres = 6 ↔ ∀ s ∈ fibres, IsMultiplicative s := by
  have hsum : (fibres.map tameConductorExponent).sum = 6 := by
    have h := totalEulerNumber_eq_totalRootLatticeRank_add_sum_tame fibres
    rw [hext.1, hext.2] at h; omega
  have hge1 : ∀ x ∈ fibres.map tameConductorExponent, 1 ≤ x := by
    simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun s hs ↦ one_le_tameConductorExponent_of_isSingular (hsing s hs)
  have hiff := multiset_sum_eq_card_iff_of_one_le hge1
  rw [hsum, Multiset.card_map] at hiff
  refine ⟨fun hcard s hs ↦ ?_, fun hmult ↦ ?_⟩
  · exact (tameConductorExponent_eq_one_iff_isMultiplicative s).mp
      (hiff.mp hcard.symm _ (Multiset.mem_map_of_mem _ hs))
  · have hall : ∀ x ∈ fibres.map tameConductorExponent, x = 1 := by
      simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun s hs ↦ (tameConductorExponent_eq_one_iff_isMultiplicative s).mpr (hmult s hs)
    exact (hiff.mpr hall).symm
end ExtremalRigidityAndFibreCount

section ExtremalWitnesses
/-- Extremal K3 witness $2\,\mathrm{II}^* + \mathrm{IV}$ ($|\mathcal{F}| = 3$, all additive,
$D_{\mathrm{fib}} = 3$, $D_{\mathrm{ext}}(\cdot, 1) = 3$). -/
@[expose] def extremalWitnessDisc3IIStarIV : Multiset ReductionSymbol :=
  Multiset.replicate 2 .IIStar + {.IV}

/-- Unfolding identity for `extremalWitnessDisc3IIStarIV`. -/
theorem extremalWitnessDisc3IIStarIV_def :
    extremalWitnessDisc3IIStarIV = Multiset.replicate 2 .IIStar + {.IV} := rfl

/-- The extremal K3 witness $2\,\mathrm{II}^* + \mathrm{IV}$ has $3$ singular fibres. -/
@[simp, grind =] theorem card_extremalWitnessDisc3IIStarIV :
    Multiset.card extremalWitnessDisc3IIStarIV = 3 := by simp [extremalWitnessDisc3IIStarIV]

/-- `extremalWitnessDisc3IIStarIV` is an extremal K3 configuration ($e = 24, r = 18$). -/
theorem isExtremalK3Config_extremalWitnessDisc3IIStarIV :
    IsExtremalK3Config extremalWitnessDisc3IIStarIV := by
  simp [isExtremalK3Config_iff, extremalWitnessDisc3IIStarIV]

/-- Every fibre in `extremalWitnessDisc3IIStarIV` is additive. -/
theorem forall_isAdditive_extremalWitnessDisc3IIStarIV :
    ∀ s ∈ extremalWitnessDisc3IIStarIV, IsAdditive s := by
  simp [extremalWitnessDisc3IIStarIV]

/-- The total root determinant of $2\,\mathrm{II}^* + \mathrm{IV}$ is $3$. -/
@[simp, grind =] theorem totalRootDeterminant_extremalWitnessDisc3IIStarIV :
    totalRootDeterminant extremalWitnessDisc3IIStarIV = 3 := by
  simp [extremalWitnessDisc3IIStarIV]

/-- `extremalWitnessDisc3IIStarIV` has extremal transcendental determinant `3` at `τ = 1`. -/
@[grind =] theorem extremalTranscendentalDet_extremalWitnessDisc3IIStarIV :
    extremalTranscendentalDet extremalWitnessDisc3IIStarIV 1 = 3 := by simp

/-- Extremal K3 witness $3\,\mathrm{IV}^*$ ($|\mathcal{F}| = 3$, all additive,
$D_{\mathrm{fib}} = 27$, $\tau = 3 \implies D_{\mathrm{ext}} = 3$). -/
@[expose] def extremalWitnessDisc3IVStar3 : Multiset ReductionSymbol :=
  Multiset.replicate 3 .IVStar

/-- Unfolding identity for `extremalWitnessDisc3IVStar3`. -/
theorem extremalWitnessDisc3IVStar3_def :
    extremalWitnessDisc3IVStar3 = Multiset.replicate 3 .IVStar := rfl

/-- The extremal K3 witness $3\,\mathrm{IV}^*$ has $3$ singular fibres. -/
@[simp, grind =] theorem card_extremalWitnessDisc3IVStar3 :
    Multiset.card extremalWitnessDisc3IVStar3 = 3 := by simp [extremalWitnessDisc3IVStar3]

/-- `extremalWitnessDisc3IVStar3` is an extremal K3 configuration ($e = 24, r = 18$). -/
theorem isExtremalK3Config_extremalWitnessDisc3IVStar3 :
    IsExtremalK3Config extremalWitnessDisc3IVStar3 := by
  simp [isExtremalK3Config_iff, extremalWitnessDisc3IVStar3]

/-- Every fibre in `extremalWitnessDisc3IVStar3` is additive. -/
theorem forall_isAdditive_extremalWitnessDisc3IVStar3 :
    ∀ s ∈ extremalWitnessDisc3IVStar3, IsAdditive s := by simp [extremalWitnessDisc3IVStar3]

/-- The total root determinant of $3\,\mathrm{IV}^*$ is $27 = 3^3$. -/
@[simp, grind =] theorem totalRootDeterminant_extremalWitnessDisc3IVStar3 :
    totalRootDeterminant extremalWitnessDisc3IVStar3 = 27 := by
  simp [extremalWitnessDisc3IVStar3]

/-- `extremalWitnessDisc3IVStar3` has extremal transcendental determinant $3 = 27 / 3^2$ at
$\tau = 3$. -/
@[simp, grind =] theorem extremalTranscendentalDet_extremalWitnessDisc3IVStar3 :
    extremalTranscendentalDet extremalWitnessDisc3IVStar3 3 = 3 := by
  simp [extremalTranscendentalDet]

/-- Extremal K3 witness $2\,\mathrm{II}^* + 2\,\mathrm{I}_2$ ($|\mathcal{F}| = 4$,
$D_{\mathrm{fib}} = 4$, $\tau = 1 \implies D_{\mathrm{ext}} = 4$). -/
@[expose] def extremalWitnessDisc4IIStarI2 : Multiset ReductionSymbol :=
  Multiset.replicate 2 .IIStar + Multiset.replicate 2 (.I 2)

/-- Unfolding identity for `extremalWitnessDisc4IIStarI2`. -/
theorem extremalWitnessDisc4IIStarI2_def :
    extremalWitnessDisc4IIStarI2 =
      Multiset.replicate 2 .IIStar + Multiset.replicate 2 (.I 2) := rfl

/-- The extremal K3 witness $2\,\mathrm{II}^* + 2\,\mathrm{I}_2$ has $4$ singular fibres. -/
@[simp, grind =] theorem card_extremalWitnessDisc4IIStarI2 :
    Multiset.card extremalWitnessDisc4IIStarI2 = 4 := by simp [extremalWitnessDisc4IIStarI2]

/-- `extremalWitnessDisc4IIStarI2` is an extremal K3 configuration ($e = 24, r = 18$). -/
theorem isExtremalK3Config_extremalWitnessDisc4IIStarI2 :
    IsExtremalK3Config extremalWitnessDisc4IIStarI2 := by
  simp [isExtremalK3Config_iff, extremalWitnessDisc4IIStarI2]

/-- The total root determinant of $2\,\mathrm{II}^* + 2\,\mathrm{I}_2$ is $4$. -/
@[simp, grind =] theorem totalRootDeterminant_extremalWitnessDisc4IIStarI2 :
    totalRootDeterminant extremalWitnessDisc4IIStarI2 = 4 := by
  simp [extremalWitnessDisc4IIStarI2]

/-- `extremalWitnessDisc4IIStarI2` has extremal transcendental determinant `4` at `τ = 1`. -/
@[grind =] theorem extremalTranscendentalDet_extremalWitnessDisc4IIStarI2 :
    extremalTranscendentalDet extremalWitnessDisc4IIStarI2 1 = 4 := by simp

/-- Extremal K3 witness $6\,\mathrm{I}_4$ ($|\mathcal{F}| = 6$, all multiplicative,
$D_{\mathrm{fib}} = 4096$, $\tau = 4 \implies D_{\mathrm{ext}} = 256$). -/
@[expose] def extremalWitnessMult6I4 : Multiset ReductionSymbol :=
  Multiset.replicate 6 (.I 4)

/-- Unfolding identity for `extremalWitnessMult6I4`. -/
theorem extremalWitnessMult6I4_def :
    extremalWitnessMult6I4 = Multiset.replicate 6 (.I 4) := rfl

/-- The extremal K3 witness $6\,\mathrm{I}_4$ has $6$ singular fibres. -/
@[simp, grind =] theorem card_extremalWitnessMult6I4 :
    Multiset.card extremalWitnessMult6I4 = 6 := by simp [extremalWitnessMult6I4]

/-- `extremalWitnessMult6I4` is an extremal K3 configuration ($e = 24, r = 18$). -/
theorem isExtremalK3Config_extremalWitnessMult6I4 :
    IsExtremalK3Config extremalWitnessMult6I4 := by
  simp [isExtremalK3Config_iff, extremalWitnessMult6I4]

/-- Every fibre in `extremalWitnessMult6I4` is multiplicative. -/
theorem forall_isMultiplicative_extremalWitnessMult6I4 :
    ∀ s ∈ extremalWitnessMult6I4, IsMultiplicative s := by simp [extremalWitnessMult6I4]

/-- The total root determinant of $6\,\mathrm{I}_4$ is $4096 = 4^6$. -/
@[simp, grind =] theorem totalRootDeterminant_extremalWitnessMult6I4 :
    totalRootDeterminant extremalWitnessMult6I4 = 4096 := by simp [extremalWitnessMult6I4]

/-- `extremalWitnessMult6I4` has extremal transcendental determinant $256 = 4096 / 4^2$ at
$\tau = 4$. -/
@[simp, grind =] theorem extremalTranscendentalDet_extremalWitnessMult6I4 :
    extremalTranscendentalDet extremalWitnessMult6I4 4 = 256 := by
  simp [extremalTranscendentalDet]

/-- Negative `[Nontrivial]` witness for `IsExtremalK3Config`: `k3PrimeTorsion2Fibres`
($8\,\mathrm{I}_2 + 8\,\mathrm{I}_1$) is a K3 configuration ($e = 24, r = 8$) that is not
extremal. -/
theorem not_isExtremalK3Config_k3PrimeTorsion2Fibres :
    ¬ IsExtremalK3Config k3PrimeTorsion2Fibres := by simp [isExtremalK3Config_iff]
end ExtremalWitnesses

section SharpMordellWeilRankBounds
/-- `totalRootLatticeRank fibres = 0` holds if and only if every symbol in `fibres` is
$\mathrm{I}_0$, $\mathrm{I}_1$, or $\mathrm{II}$. -/
theorem totalRootLatticeRank_eq_zero_iff (fibres : Multiset ReductionSymbol) :
    totalRootLatticeRank fibres = 0 ↔
      ∀ s ∈ fibres, s = .I 0 ∨ s = .I 1 ∨ s = .II := by
  induction fibres using Multiset.induction_on with
  | empty => simp
  | cons s fs ih =>
    rw [totalRootLatticeRank_cons, Nat.add_eq_zero_iff, rootLatticeRank_eq_zero_iff s, ih,
      Multiset.forall_mem_cons]

/-- For any Hodge-admissible K3 pair `(fibres, mwRank)`,
$r_{\mathrm{MW}} \le 18 - r(\mathcal{F})$. -/
theorem mwRank_le_eighteen_sub_totalRootLatticeRank_of_isHodgeAdmissibleK3
    {fibres : Multiset ReductionSymbol} {mwRank : ℕ}
    (hadm : IsHodgeAdmissibleK3 fibres mwRank) :
    mwRank ≤ 18 - totalRootLatticeRank fibres := by
  have hpic := hadm.2
  rw [shiodaTatePicardNumber_eq] at hpic
  omega

/-- **Sharp complex K3 Mordell--Weil rank bound**: for any Hodge-admissible K3 pair
`(fibres, mwRank)`, $r_{\mathrm{MW}} \le 18$. -/
theorem mwRank_le_eighteen_of_isHodgeAdmissibleK3 {fibres : Multiset ReductionSymbol}
    {mwRank : ℕ} (hadm : IsHodgeAdmissibleK3 fibres mwRank) : mwRank ≤ 18 :=
  (mwRank_le_eighteen_sub_totalRootLatticeRank_of_isHodgeAdmissibleK3 hadm).trans (Nat.sub_le _ _)

/-- **Maximal complex K3 rank $18$ criterion**: for a Hodge-admissible K3 pair,
$r_{\mathrm{MW}} = 18 \iff \rho(\mathcal{F}, r_{\mathrm{MW}}) = 20 \wedge r(\mathcal{F}) = 0$. -/
theorem mwRank_eq_eighteen_iff_of_isHodgeAdmissibleK3 {fibres : Multiset ReductionSymbol}
    {mwRank : ℕ} (hadm : IsHodgeAdmissibleK3 fibres mwRank) :
    mwRank = 18 ↔ shiodaTatePicardNumber fibres mwRank = 20 ∧ totalRootLatticeRank fibres = 0 := by
  have hpic := hadm.2
  rw [shiodaTatePicardNumber_eq] at hpic ⊢
  omega

/-- For any supersingular-admissible K3 pair `(fibres, mwRank)`,
$r_{\mathrm{MW}} \le 20 - r(\mathcal{F})$. -/
theorem mwRank_le_twenty_sub_totalRootLatticeRank_of_isSupersingularAdmissibleK3
    {fibres : Multiset ReductionSymbol} {mwRank : ℕ}
    (hadm : IsSupersingularAdmissibleK3 fibres mwRank) :
    mwRank ≤ 20 - totalRootLatticeRank fibres := by
  have hpic := hadm.2
  rw [shiodaTatePicardNumber_eq] at hpic
  omega

/-- **Sharp supersingular K3 Mordell--Weil rank bound**: for any supersingular-admissible K3 pair
`(fibres, mwRank)`, $r_{\mathrm{MW}} \le 20$. -/
theorem mwRank_le_twenty_of_isSupersingularAdmissibleK3 {fibres : Multiset ReductionSymbol}
    {mwRank : ℕ} (hadm : IsSupersingularAdmissibleK3 fibres mwRank) : mwRank ≤ 20 :=
  (mwRank_le_twenty_sub_totalRootLatticeRank_of_isSupersingularAdmissibleK3 hadm).trans
    (Nat.sub_le _ _)

/-- **Maximal supersingular K3 rank $20$ criterion**: for a supersingular-admissible K3 pair,
$r_{\mathrm{MW}} = 20 \iff \rho(\mathcal{F}, r_{\mathrm{MW}}) = 22 \wedge r(\mathcal{F}) = 0$. -/
theorem mwRank_eq_twenty_iff_of_isSupersingularAdmissibleK3 {fibres : Multiset ReductionSymbol}
    {mwRank : ℕ} (hadm : IsSupersingularAdmissibleK3 fibres mwRank) :
    mwRank = 20 ↔ shiodaTatePicardNumber fibres mwRank = 22 ∧ totalRootLatticeRank fibres = 0 := by
  have hpic := hadm.2
  rw [shiodaTatePicardNumber_eq] at hpic ⊢
  omega

/-- Irreducible semistable K3 fibre configuration $24\,\mathrm{I}_1$ ($e = 24, r = 0$). -/
@[expose] def maxRankWitness24I1 : Multiset ReductionSymbol :=
  Multiset.replicate 24 (.I 1)

/-- Unfolding identity for `maxRankWitness24I1`. -/
theorem maxRankWitness24I1_def : maxRankWitness24I1 = Multiset.replicate 24 (.I 1) := rfl

/-- The total Euler number of $24\,\mathrm{I}_1$ is $24$. -/
@[simp, grind =] theorem totalEulerNumber_maxRankWitness24I1 :
    totalEulerNumber maxRankWitness24I1 = 24 := by simp [maxRankWitness24I1]

/-- The total root-lattice rank of $24\,\mathrm{I}_1$ is $0$. -/
@[simp, grind =] theorem totalRootLatticeRank_maxRankWitness24I1 :
    totalRootLatticeRank maxRankWitness24I1 = 0 := by simp [maxRankWitness24I1]

/-- `(maxRankWitness24I1, 18)` achieves maximal Hodge-admissible Mordell--Weil rank $18$. -/
theorem isHodgeAdmissibleK3_maxRankWitness24I1_eighteen :
    IsHodgeAdmissibleK3 maxRankWitness24I1 18 := by simp [isHodgeAdmissibleK3_iff]

/-- Irreducible cuspidal K3 fibre configuration $12\,\mathrm{II}$ ($e = 24, r = 0$). -/
@[expose] def maxRankWitness12II : Multiset ReductionSymbol :=
  Multiset.replicate 12 .II

/-- Unfolding identity for `maxRankWitness12II`. -/
theorem maxRankWitness12II_def : maxRankWitness12II = Multiset.replicate 12 .II := rfl

/-- The total Euler number of $12\,\mathrm{II}$ is $24$. -/
@[simp, grind =] theorem totalEulerNumber_maxRankWitness12II :
    totalEulerNumber maxRankWitness12II = 24 := by simp [maxRankWitness12II]

/-- The total root-lattice rank of $12\,\mathrm{II}$ is $0$. -/
@[simp, grind =] theorem totalRootLatticeRank_maxRankWitness12II :
    totalRootLatticeRank maxRankWitness12II = 0 := by simp [maxRankWitness12II]

/-- `(maxRankWitness12II, 18)` achieves maximal Hodge-admissible Mordell--Weil rank $18$. -/
theorem isHodgeAdmissibleK3_maxRankWitness12II_eighteen :
    IsHodgeAdmissibleK3 maxRankWitness12II 18 := by simp [isHodgeAdmissibleK3_iff]

/-- **Separating witness between `IsSupersingularAdmissibleK3` and `IsHodgeAdmissibleK3`**:
`(maxRankWitness24I1, 20)` is supersingular-admissible ($\rho = 22$) and fails
`IsHodgeAdmissibleK3`. -/
theorem isSupersingularAdmissibleK3_and_not_isHodgeAdmissibleK3_twenty :
    IsSupersingularAdmissibleK3 maxRankWitness24I1 20 ∧
      ¬ IsHodgeAdmissibleK3 maxRankWitness24I1 20 := by
  simp [isSupersingularAdmissibleK3_iff, isHodgeAdmissibleK3_iff]

/-- Negative `[Nontrivial]` witness for `IsSupersingularAdmissibleK3`: `(maxRankWitness24I1, 21)`
has $\rho = 23 > 22$. -/
theorem not_isSupersingularAdmissibleK3_twenty_one :
    ¬ IsSupersingularAdmissibleK3 maxRankWitness24I1 21 := by
  simp [isSupersingularAdmissibleK3_iff]
end SharpMordellWeilRankBounds
end ReductionSymbol
end PaperLib
