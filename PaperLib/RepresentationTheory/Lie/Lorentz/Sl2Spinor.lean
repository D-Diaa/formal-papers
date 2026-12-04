module

public import PaperLib.RepresentationTheory.Lie.Lorentz.RootSpace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Spinor Homomorphism $\mathrm{SL}_2(R) \to \mathrm{SO}(d+2, 1; R)$ and One-Parameter Flows

Building on the restricted root-space decomposition and distinguished $\mathfrak{sl}_2$-triple
in `PaperLib.RepresentationTheory.Lie.Lorentz.RootSpace`, this module constructs:

1. **Spinor homomorphism $\iota : \mathrm{SL}_2(R) \to \mathrm{SO}(d+2, 1; R)$**: explicit algebraic
   homomorphism induced by the adjoint representation of $\mathrm{SL}_2(R)$ on $\mathfrak{sl}_2(R)$
   (identified with the last three coordinates of $R^{d+2} \oplus R$), mapping:
   - $\mathrm{diag}(e^{t/2}, e^{-t/2}) \mapsto a^t = \exp(t Y_{d+1})$,
   - $\begin{pmatrix} 1 & 0 \\ s & 1 \end{pmatrix} \mapsto u^s = \exp(s U)$,
   - $\begin{pmatrix} 1 & p \\ 0 & 1 \end{pmatrix} \mapsto \tilde{u}^p = \exp(p \tilde{U})$,
   with closed quadratic formulas $\exp(s U) = I + s U + \frac{s^2}{2} U^2$ and
   $\exp(p \tilde{U}) = I + p \tilde{U} + \frac{p^2}{2} \tilde{U}^2$.
2. **Real one-parameter subgroups and geodesic root scaling**: $a^t \exp(X) a^{-t} =
   \exp(e^{k t} X)$ for $X \in \mathfrak{g}_k$ ($k \in \{-1, 0, 1\}$), together with the
   commutation relations $a^t u^s a^{-t} = u^{e^{-t} s}$ and
   $a^t \tilde{u}^p a^{-t} = \tilde{u}^{e^t p}$.

## Main definitions

- `PaperLib.LieAlgebra.sl2ToLorentzMatrix`, `PaperLib.LieAlgebra.sl2ToLorentzGroupHom`: the
  spinor group homomorphism $\iota : \mathrm{SL}_2(R) \to \mathrm{SO}(d+2, 1; R)$.
- `PaperLib.LieAlgebra.lorentzExp`: matrix exponential map $\mathfrak{so}(n, 1; \mathbb{R}) \to
  \mathrm{SO}(n, 1; \mathbb{R})$.
- `PaperLib.LieAlgebra.lorentzGeodesicFlow`, `PaperLib.LieAlgebra.lorentzHorocycleFlow`,
  `PaperLib.LieAlgebra.lorentzOppHorocycleFlow`: one-parameter flows $a^t = \exp(t Y_{d+1})$,
  $u^s = \exp(s U)$, and $\tilde{u}^p = \exp(p \tilde{U})$.
- `PaperLib.LieAlgebra.sl2DiagHalf`, `PaperLib.LieAlgebra.sl2LowerUnipotent`,
  `PaperLib.LieAlgebra.sl2UpperUnipotent`: standard diagonal and unipotent elements in
  $\mathrm{SL}_2(\mathbb{R})$.

## Main results

- `PaperLib.LieAlgebra.sl2ToLorentzMatrix_mul`,
  `PaperLib.LieAlgebra.sl2ToLorentzMatrix_transpose_lorentzForm`,
  `PaperLib.LieAlgebra.det_sl2ToLorentzMatrix`: multiplicativity, Lorentz orthogonality, and
  unit determinant of the spinor representation.
- `PaperLib.LieAlgebra.exp_smul_lorentzNilpotentU`,
  `PaperLib.LieAlgebra.exp_smul_lorentzNilpotentUTilde`: closed quadratic truncation formulas
  for $\exp(s U)$ and $\exp(p \tilde{U})$.
- `PaperLib.LieAlgebra.sl2ToLorentzGroupHom_horocycle`,
  `PaperLib.LieAlgebra.sl2ToLorentzGroupHom_oppHorocycle`,
  `PaperLib.LieAlgebra.sl2ToLorentzGroupHom_geodesic`: evaluation of $\iota$ on unipotent and
  diagonal one-parameter subgroups.
- `PaperLib.LieAlgebra.lorentzGeodesic_conj_exp_of_eigenvector`,
  `PaperLib.LieAlgebra.lorentzGeodesic_conj_horocycle`,
  `PaperLib.LieAlgebra.lorentzGeodesic_conj_oppHorocycle`: geodesic root-space scaling and
  horocycle conjugation identities.

## References

- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, vol. 140,
  Birkhäuser, Boston, 2002. ISBN: 9780817642594.
- B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 222, Springer, Cham, 2015. DOI: 10.1007/978-3-319-13467-3.
- V. Bargmann, "Irreducible unitary representations of the Lorentz group", *Annals of Mathematics*
  48 (1947), 568–640. DOI: 10.2307/1969129.
-/

public section

open Matrix NormedSpace

namespace PaperLib.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Spinor homomorphism $\iota : \mathrm{SL}_2(R) \to \mathrm{SO}(d + 2, 1; R)$ and
one-parameter subgroups -/

section SpinorAndFlows

variable (d : ℕ) (R : Type*) [CommRing R]

private lemma castSucc_castSucc_ne_last_pair (c : Fin d) :
    c.castSucc.castSucc ≠ Fin.last (d + 1) ∧ c.castSucc.castSucc ≠ (Fin.last d).castSucc :=
  ⟨Fin.castSucc_ne_last _, fun h ↦ Fin.castSucc_ne_last c (Fin.castSucc_injective _ h)⟩

/-- The $3 \times 3$ adjoint spinor matrix in $\mathrm{SO}(2, 1; R)$ associated to
$h = \begin{pmatrix} a & b \\ c & e \end{pmatrix} \in \mathrm{SL}_2(R)$ (with `2` invertible),
acting on the $(e_{d}, e_{d+1}, \star)$ coordinates so that
$\mathrm{diag}(r, r^{-1}) \mapsto \begin{pmatrix} 1 & 0 & 0 \\ 0 & \frac{r^2+r^{-2}}{2} &
\frac{r^2-r^{-2}}{2} \\ 0 & \frac{r^2-r^{-2}}{2} & \frac{r^2+r^{-2}}{2} \end{pmatrix}$,
$\begin{pmatrix} 1 & 0 \\ s & 1 \end{pmatrix} \mapsto \exp(s U)$, and
$\begin{pmatrix} 1 & p \\ 0 & 1 \end{pmatrix} \mapsto \exp(p \tilde{U})$. -/
def sl2ToLorentzMatrix [Invertible (2 : R)]
    (h : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) R :=
  let a := h.1 0 0
  let b := h.1 0 1
  let c := h.1 1 0
  let e := h.1 1 1
  let h2 := ⅟(2 : R)
  Matrix.of fun x y ↦
    match x, y with
    | Sum.inl i, Sum.inl j =>
      if i = Fin.last (d + 1) then
        if j = Fin.last (d + 1) then h2 * (a ^ 2 + e ^ 2 - b ^ 2 - c ^ 2)
        else if j = (Fin.last d).castSucc then a * b - c * e
        else 0
      else if i = (Fin.last d).castSucc then
        if j = Fin.last (d + 1) then a * c - b * e
        else if j = (Fin.last d).castSucc then a * e + b * c
        else 0
      else if i = j then 1 else 0
    | Sum.inl i, Sum.inr _ =>
      if i = Fin.last (d + 1) then h2 * (a ^ 2 - e ^ 2 + b ^ 2 - c ^ 2)
      else if i = (Fin.last d).castSucc then a * c + b * e
      else 0
    | Sum.inr _, Sum.inl j =>
      if j = Fin.last (d + 1) then h2 * (a ^ 2 - e ^ 2 - b ^ 2 + c ^ 2)
      else if j = (Fin.last d).castSucc then a * b + c * e
      else 0
    | Sum.inr _, Sum.inr _ => h2 * (a ^ 2 + e ^ 2 + b ^ 2 + c ^ 2)

/-- Definitional unfolding of `PaperLib.LieAlgebra.sl2ToLorentzMatrix`. -/
theorem sl2ToLorentzMatrix_def [Invertible (2 : R)]
    (h : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToLorentzMatrix d R h =
      Matrix.of fun x y ↦
        match x, y with
        | Sum.inl i, Sum.inl j =>
          if i = Fin.last (d + 1) then
            if j = Fin.last (d + 1) then
              ⅟(2 : R) * (h.1 0 0 ^ 2 + h.1 1 1 ^ 2 - h.1 0 1 ^ 2 - h.1 1 0 ^ 2)
            else if j = (Fin.last d).castSucc then h.1 0 0 * h.1 0 1 - h.1 1 0 * h.1 1 1
            else 0
          else if i = (Fin.last d).castSucc then
            if j = Fin.last (d + 1) then h.1 0 0 * h.1 1 0 - h.1 0 1 * h.1 1 1
            else if j = (Fin.last d).castSucc then h.1 0 0 * h.1 1 1 + h.1 0 1 * h.1 1 0
            else 0
          else if i = j then 1 else 0
        | Sum.inl i, Sum.inr _ =>
          if i = Fin.last (d + 1) then
            ⅟(2 : R) * (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 + h.1 0 1 ^ 2 - h.1 1 0 ^ 2)
          else if i = (Fin.last d).castSucc then h.1 0 0 * h.1 1 0 + h.1 0 1 * h.1 1 1
          else 0
        | Sum.inr _, Sum.inl j =>
          if j = Fin.last (d + 1) then
            ⅟(2 : R) * (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 - h.1 0 1 ^ 2 + h.1 1 0 ^ 2)
          else if j = (Fin.last d).castSucc then h.1 0 0 * h.1 0 1 + h.1 1 0 * h.1 1 1
          else 0
        | Sum.inr _, Sum.inr _ =>
          ⅟(2 : R) * (h.1 0 0 ^ 2 + h.1 1 1 ^ 2 + h.1 0 1 ^ 2 + h.1 1 0 ^ 2) := by
  rw [sl2ToLorentzMatrix]; rfl

private lemma cancel_four [Invertible (2 : R)] {x y : R} (h : (4 : R) * x = (4 : R) * y) :
    x = y := by
  have h1 := congrArg (fun r ↦ ⅟(2 : R) * (⅟(2 : R) * r)) h
  have h4 : ∀ z : R, ⅟(2 : R) * (⅟(2 : R) * ((4 : R) * z)) = z := fun z ↦ by
    calc ⅟(2 : R) * (⅟(2 : R) * ((4 : R) * z))
        = (⅟(2 : R) * 2) * ((⅟(2 : R) * 2) * z) := by ring
      _ = z := by rw [invOf_mul_self, one_mul, one_mul]
  simpa only [h4] using h1

private lemma sl2ToLorentzMatrix_one [Invertible (2 : R)] :
    sl2ToLorentzMatrix d R 1 = 1 := by
  ext x y
  have hne : (Fin.last d).castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
  have hcast := castSucc_castSucc_ne_last_pair d
  have hlast_ne : ∀ u : Fin d, Fin.last d ≠ u.castSucc := fun u ↦ (Fin.castSucc_ne_last u).symm
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [sl2ToLorentzMatrix, ← two_mul]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · simp [sl2ToLorentzMatrix, hne.symm]
      · simp [sl2ToLorentzMatrix, (hcast c).1.symm]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a
      · simp [sl2ToLorentzMatrix, hne]
      · simp [sl2ToLorentzMatrix, (hcast c).1, (hcast c).2]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a <;> refine Fin.lastCases ?_ (fun e ↦ ?_) b
      · simp [sl2ToLorentzMatrix, hne]
      · simp [sl2ToLorentzMatrix, hne, hlast_ne e]
      · simp [sl2ToLorentzMatrix, (hcast c).1, (hcast c).2]
      · simp [sl2ToLorentzMatrix, Matrix.one_apply, (hcast c).1, (hcast c).2]
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp [sl2ToLorentzMatrix]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a
      · simp [sl2ToLorentzMatrix]
      · simp [sl2ToLorentzMatrix]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [sl2ToLorentzMatrix]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · simp [sl2ToLorentzMatrix]
      · simp [sl2ToLorentzMatrix]
  · simp [sl2ToLorentzMatrix, ← two_mul]

/-- The spinor map is multiplicative: $\iota(g h) = \iota(g) \iota(h)$ for all
$g, h \in \mathrm{SL}_2(R)$. -/
theorem sl2ToLorentzMatrix_mul [Invertible (2 : R)]
    (g h : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToLorentzMatrix d R (g * h) =
      sl2ToLorentzMatrix d R g * sl2ToLorentzMatrix d R h := by
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  have h2sq : ⅟(2 : R) * ⅟(2 : R) * 4 = 1 := by
    calc ⅟(2 : R) * ⅟(2 : R) * 4 = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
      _ = 1 := by rw [invOf_mul_self, one_mul]
  have hne : (Fin.last d).castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
  have hmul : ∀ u v : Fin 2, (g * h).1 u v = g.1 u 0 * h.1 0 v + g.1 u 1 * h.1 1 v := fun u v ↦ by
    change (g.1 * h.1) u v = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  have hcast := castSucc_castSucc_ne_last_pair d
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp only [sl2ToLorentzMatrix, Matrix.of_apply, ↓reduceIte, hne, hmul,
        fun c : Fin d ↦ (hcast c).1, fun c : Fin d ↦ (hcast c).2,
        zero_mul, Finset.sum_const_zero, zero_add]
      apply cancel_four
      linear_combination
        (2 * ((g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0) ^ 2 +
              (g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1) ^ 2 -
              (g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1) ^ 2 -
              (g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0) ^ 2)) * h2 -
        ((g.1 0 0 ^ 2 + g.1 1 1 ^ 2 - g.1 0 1 ^ 2 - g.1 1 0 ^ 2) *
          (h.1 0 0 ^ 2 + h.1 1 1 ^ 2 - h.1 0 1 ^ 2 - h.1 1 0 ^ 2) +
         (g.1 0 0 ^ 2 - g.1 1 1 ^ 2 + g.1 0 1 ^ 2 - g.1 1 0 ^ 2) *
          (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 - h.1 0 1 ^ 2 + h.1 1 0 ^ 2)) * h2sq
    · refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · simp only [sl2ToLorentzMatrix, Matrix.of_apply, ↓reduceIte, hne, hmul,
          fun k : Fin d ↦ (hcast k).1, fun k : Fin d ↦ (hcast k).2,
          zero_mul, Finset.sum_const_zero, zero_add]
        linear_combination
          -(g.1 0 0 ^ 2 * h.1 0 0 * h.1 0 1 - h.1 0 0 * h.1 0 1 * g.1 1 0 ^ 2 +
            g.1 0 1 ^ 2 * h.1 1 0 * h.1 1 1 - h.1 1 0 * h.1 1 1 * g.1 1 1 ^ 2) * h2
      · simp [sl2ToLorentzMatrix, hcast c, hne, fun k : Fin d ↦ (hcast k).1,
          fun k : Fin d ↦ (hcast k).2]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a
      · simp only [sl2ToLorentzMatrix, Matrix.of_apply, ↓reduceIte, hne, hmul,
          fun k : Fin d ↦ (hcast k).1, fun k : Fin d ↦ (hcast k).2,
          zero_mul, Finset.sum_const_zero, zero_add]
        linear_combination
          -(g.1 0 0 * h.1 0 0 ^ 2 * g.1 1 0 - g.1 0 0 * g.1 1 0 * h.1 0 1 ^ 2 +
            g.1 0 1 * h.1 1 0 ^ 2 * g.1 1 1 - g.1 0 1 * g.1 1 1 * h.1 1 1 ^ 2) * h2
      · simp [sl2ToLorentzMatrix, hcast c, hne, fun k : Fin d ↦ (hcast k).1,
          fun k : Fin d ↦ (hcast k).2]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a <;> refine Fin.lastCases ?_ (fun e ↦ ?_) b
      · simp only [sl2ToLorentzMatrix, Matrix.of_apply, ↓reduceIte, hne, hmul,
          fun k : Fin d ↦ (hcast k).1, fun k : Fin d ↦ (hcast k).2,
          zero_mul, Finset.sum_const_zero, zero_add]
        ring
      · simp [sl2ToLorentzMatrix, hcast e, hne, fun k : Fin d ↦ (hcast k).1,
          fun k : Fin d ↦ (hcast k).2]
      · simp [sl2ToLorentzMatrix, hcast c, hne, fun k : Fin d ↦ (hcast k).1,
          fun k : Fin d ↦ (hcast k).2]
      · simp [sl2ToLorentzMatrix, hcast c, hcast e, hne, fun k : Fin d ↦ (hcast k).1,
          fun k : Fin d ↦ (hcast k).2, Finset.sum_ite_eq']
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp only [sl2ToLorentzMatrix, Matrix.of_apply, ↓reduceIte, hne, hmul,
        fun k : Fin d ↦ (hcast k).1, fun k : Fin d ↦ (hcast k).2,
        zero_mul, Finset.sum_const_zero, zero_add]
      apply cancel_four
      linear_combination
        (2 * ((g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0) ^ 2 -
              (g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1) ^ 2 +
              (g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1) ^ 2 -
              (g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0) ^ 2)) * h2 -
        ((g.1 0 0 ^ 2 + g.1 1 1 ^ 2 - g.1 0 1 ^ 2 - g.1 1 0 ^ 2) *
          (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 + h.1 0 1 ^ 2 - h.1 1 0 ^ 2) +
         (g.1 0 0 ^ 2 - g.1 1 1 ^ 2 + g.1 0 1 ^ 2 - g.1 1 0 ^ 2) *
          (h.1 0 0 ^ 2 + h.1 1 1 ^ 2 + h.1 0 1 ^ 2 + h.1 1 0 ^ 2)) * h2sq
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a
      · simp only [sl2ToLorentzMatrix, Matrix.of_apply, ↓reduceIte, hne, hmul,
          fun k : Fin d ↦ (hcast k).1, fun k : Fin d ↦ (hcast k).2,
          zero_mul, Finset.sum_const_zero, zero_add]
        linear_combination
          -(g.1 0 0 * h.1 0 0 ^ 2 * g.1 1 0 + g.1 0 0 * g.1 1 0 * h.1 0 1 ^ 2 +
            g.1 0 1 * h.1 1 0 ^ 2 * g.1 1 1 + g.1 0 1 * g.1 1 1 * h.1 1 1 ^ 2) * h2
      · simp [sl2ToLorentzMatrix, hcast c, hne, fun k : Fin d ↦ (hcast k).1,
          fun k : Fin d ↦ (hcast k).2]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp only [sl2ToLorentzMatrix, Matrix.of_apply, ↓reduceIte, hne, hmul,
        fun k : Fin d ↦ (hcast k).1, fun k : Fin d ↦ (hcast k).2,
        zero_mul, Finset.sum_const_zero, zero_add]
      apply cancel_four
      linear_combination
        (2 * ((g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0) ^ 2 -
              (g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1) ^ 2 -
              (g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1) ^ 2 +
              (g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0) ^ 2)) * h2 -
        ((g.1 0 0 ^ 2 - g.1 1 1 ^ 2 - g.1 0 1 ^ 2 + g.1 1 0 ^ 2) *
          (h.1 0 0 ^ 2 + h.1 1 1 ^ 2 - h.1 0 1 ^ 2 - h.1 1 0 ^ 2) +
         (g.1 0 0 ^ 2 + g.1 1 1 ^ 2 + g.1 0 1 ^ 2 + g.1 1 0 ^ 2) *
          (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 - h.1 0 1 ^ 2 + h.1 1 0 ^ 2)) * h2sq
    · refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · simp only [sl2ToLorentzMatrix, Matrix.of_apply, ↓reduceIte, hne, hmul,
          fun k : Fin d ↦ (hcast k).1, fun k : Fin d ↦ (hcast k).2,
          zero_mul, Finset.sum_const_zero, zero_add]
        linear_combination
          -(g.1 0 0 ^ 2 * h.1 0 0 * h.1 0 1 + h.1 0 0 * h.1 0 1 * g.1 1 0 ^ 2 +
            g.1 0 1 ^ 2 * h.1 1 0 * h.1 1 1 + h.1 1 0 * h.1 1 1 * g.1 1 1 ^ 2) * h2
      · simp [sl2ToLorentzMatrix, hcast c, hne, fun k : Fin d ↦ (hcast k).1,
          fun k : Fin d ↦ (hcast k).2]
  · simp only [sl2ToLorentzMatrix, Matrix.of_apply, ↓reduceIte, hne, hmul,
      fun k : Fin d ↦ (hcast k).1, fun k : Fin d ↦ (hcast k).2,
      zero_mul, Finset.sum_const_zero, zero_add]
    apply cancel_four
    linear_combination
      (2 * ((g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0) ^ 2 +
            (g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1) ^ 2 +
            (g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1) ^ 2 +
            (g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0) ^ 2)) * h2 -
      ((g.1 0 0 ^ 2 - g.1 1 1 ^ 2 - g.1 0 1 ^ 2 + g.1 1 0 ^ 2) *
        (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 + h.1 0 1 ^ 2 - h.1 1 0 ^ 2) +
       (g.1 0 0 ^ 2 + g.1 1 1 ^ 2 + g.1 0 1 ^ 2 + g.1 1 0 ^ 2) *
        (h.1 0 0 ^ 2 + h.1 1 1 ^ 2 + h.1 0 1 ^ 2 + h.1 1 0 ^ 2)) * h2sq

/-- Lorentz orthogonality of `sl2ToLorentzMatrix d R h`:
`Mᵀ * lorentzForm (d + 2) R * M = lorentzForm (d + 2) R`. -/
theorem sl2ToLorentzMatrix_transpose_lorentzForm [Invertible (2 : R)]
    (h : Matrix.SpecialLinearGroup (Fin 2) R) :
    (sl2ToLorentzMatrix d R h)ᵀ * lorentzForm (d + 2) R * sl2ToLorentzMatrix d R h =
      lorentzForm (d + 2) R := by
  have hinv_eq : (sl2ToLorentzMatrix d R h)ᵀ * lorentzForm (d + 2) R =
      lorentzForm (d + 2) R * sl2ToLorentzMatrix d R h⁻¹ := by
    have hinv_mat : (h⁻¹).1 = Matrix.adjugate h.1 := Matrix.SpecialLinearGroup.coe_inv h
    have hinv00 : (h⁻¹).1 0 0 = h.1 1 1 := by rw [hinv_mat, Matrix.adjugate_fin_two]; rfl
    have hinv01 : (h⁻¹).1 0 1 = -h.1 0 1 := by rw [hinv_mat, Matrix.adjugate_fin_two]; rfl
    have hinv10 : (h⁻¹).1 1 0 = -h.1 1 0 := by rw [hinv_mat, Matrix.adjugate_fin_two]; rfl
    have hinv11 : (h⁻¹).1 1 1 = h.1 0 0 := by rw [hinv_mat, Matrix.adjugate_fin_two]; rfl
    ext x y
    have hJ_mul : ∀ (A : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) R) u v,
        (lorentzForm (d + 2) R * A) u v =
          match u with
          | Sum.inl _ => A u v
          | Sum.inr _ => -A u v := fun A u v ↦ by
      rcases u with i | ⟨⟩ <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
    have hmul_J : ∀ (A : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) R) u v,
        (A * lorentzForm (d + 2) R) u v =
          match v with
          | Sum.inl _ => A u v
          | Sum.inr _ => -A u v := fun A u v ↦ by
      rcases v with j | ⟨⟩ <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hmul_J, hJ_mul]
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · rcases eq_or_ne i j with rfl | hij
      · simp only [Matrix.transpose_apply, sl2ToLorentzMatrix, Matrix.of_apply,
          hinv00, hinv01, hinv10, hinv11, ite_true]
        split_ifs <;> ring
      · simp only [Matrix.transpose_apply, sl2ToLorentzMatrix, Matrix.of_apply,
          hinv00, hinv01, hinv10, hinv11, hij, hij.symm, ite_false]
        split_ifs <;> ring
    · simp only [Matrix.transpose_apply, sl2ToLorentzMatrix, Matrix.of_apply,
        hinv00, hinv01, hinv10, hinv11]
      split_ifs <;> ring
    · simp only [Matrix.transpose_apply, sl2ToLorentzMatrix, Matrix.of_apply,
        hinv00, hinv01, hinv10, hinv11]
      split_ifs <;> ring
    · simp only [Matrix.transpose_apply, sl2ToLorentzMatrix, Matrix.of_apply,
        hinv00, hinv01, hinv10, hinv11]
      ring
  rw [hinv_eq, Matrix.mul_assoc, ← sl2ToLorentzMatrix_mul, inv_mul_cancel,
    sl2ToLorentzMatrix_one, Matrix.mul_one]

/-- The determinant of `sl2ToLorentzMatrix d R h` is $1$. -/
theorem det_sl2ToLorentzMatrix [Invertible (2 : R)]
    (h : Matrix.SpecialLinearGroup (Fin 2) R) :
    (sl2ToLorentzMatrix d R h).det = 1 := by
  have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
    have := h.2
    rwa [Matrix.det_fin_two] at this
  let e : (Fin (d + 2) ⊕ Unit) ≃ (Fin d ⊕ Fin 3) :=
    { toFun := fun x ↦ match x with
        | Sum.inl i =>
          if h1 : i.1 < d then Sum.inl ⟨i.1, h1⟩
          else if i.1 = d then Sum.inr 0
          else Sum.inr 1
        | Sum.inr _ => Sum.inr 2
      invFun := fun y ↦ match y with
        | Sum.inl c => Sum.inl c.castSucc.castSucc
        | Sum.inr 0 => Sum.inl (Fin.last d).castSucc
        | Sum.inr 1 => Sum.inl (Fin.last (d + 1))
        | Sum.inr 2 => Sum.inr ()
      left_inv := fun x ↦ by
        rcases x with i | ⟨⟩
        · refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp
          · refine Fin.lastCases ?_ (fun c ↦ ?_) a <;> simp
        · rfl
      right_inv := fun y ↦ by
        rcases y with c | k
        · simp
        · fin_cases k <;> simp }
  rw [← Matrix.det_reindex_self e (sl2ToLorentzMatrix d R h)]
  let B : Matrix (Fin 3) (Fin 3) R :=
    Matrix.reindex e e (sl2ToLorentzMatrix d R h) |>.toBlocks₂₂
  have hblk : Matrix.reindex e e (sl2ToLorentzMatrix d R h) =
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) R) 0 0 B := by
    ext x y
    rcases x with c | k <;> rcases y with c' | k'
    · have h1 : c.castSucc.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
      have h2 : c.castSucc.castSucc ≠ (Fin.last d).castSucc :=
        fun h ↦ Fin.castSucc_ne_last c (Fin.castSucc_injective _ h)
      simp [e, sl2ToLorentzMatrix, Matrix.fromBlocks, Matrix.one_apply, h1, h2]
    · have h1 : c.castSucc.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
      have h2 : c.castSucc.castSucc ≠ (Fin.last d).castSucc :=
        fun h ↦ Fin.castSucc_ne_last c (Fin.castSucc_injective _ h)
      fin_cases k' <;> simp [e, sl2ToLorentzMatrix, Matrix.fromBlocks, h1, h2]
    · have h1 : c'.castSucc.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
      have h2 : c'.castSucc.castSucc ≠ (Fin.last d).castSucc :=
        fun h ↦ Fin.castSucc_ne_last c' (Fin.castSucc_injective _ h)
      fin_cases k <;> simp [e, sl2ToLorentzMatrix, Matrix.fromBlocks, h1, h2,
        Fin.castSucc_ne_last]
    · rfl
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [Matrix.det_fin_three]
  have hne : (Fin.last d).castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
  have h2sq : ⅟(2 : R) * ⅟(2 : R) * 4 = 1 := by
    calc ⅟(2 : R) * ⅟(2 : R) * 4 = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
      _ = 1 := by rw [invOf_mul_self, one_mul]
  simp only [B, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
    e, Equiv.coe_fn_symm_mk, sl2ToLorentzMatrix, Matrix.of_apply, hne, ↓reduceIte]
  have hdet3 : (h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0) ^ 3 = 1 := by rw [hdet, one_pow]
  apply cancel_four
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  linear_combination
    4 * hdet3 +
    ((h.1 0 0 * h.1 1 1 + h.1 0 1 * h.1 1 0) *
      ((h.1 0 0 ^ 2 + h.1 1 1 ^ 2 - h.1 0 1 ^ 2 - h.1 1 0 ^ 2) *
        (h.1 0 0 ^ 2 + h.1 1 1 ^ 2 + h.1 0 1 ^ 2 + h.1 1 0 ^ 2) -
       (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 + h.1 0 1 ^ 2 - h.1 1 0 ^ 2) *
        (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 - h.1 0 1 ^ 2 + h.1 1 0 ^ 2))) * h2sq +
    (2 * (-(h.1 0 0 * h.1 1 0 - h.1 0 1 * h.1 1 1) *
        ((h.1 0 0 * h.1 0 1 - h.1 1 0 * h.1 1 1) *
          (h.1 0 0 ^ 2 + h.1 1 1 ^ 2 + h.1 0 1 ^ 2 + h.1 1 0 ^ 2) -
         (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 + h.1 0 1 ^ 2 - h.1 1 0 ^ 2) *
          (h.1 0 0 * h.1 0 1 + h.1 1 0 * h.1 1 1)) +
      (h.1 0 0 * h.1 1 0 + h.1 0 1 * h.1 1 1) *
        ((h.1 0 0 * h.1 0 1 - h.1 1 0 * h.1 1 1) *
          (h.1 0 0 ^ 2 - h.1 1 1 ^ 2 - h.1 0 1 ^ 2 + h.1 1 0 ^ 2) -
         (h.1 0 0 ^ 2 + h.1 1 1 ^ 2 - h.1 0 1 ^ 2 - h.1 1 0 ^ 2) *
          (h.1 0 0 * h.1 0 1 + h.1 1 0 * h.1 1 1)))) * h2

/-- The spinor group homomorphism $\iota : \mathrm{SL}_2(R) \to \mathrm{SO}(d + 2, 1; R)$ (when `2`
is invertible). -/
@[expose]
def sl2ToLorentzGroupHom [Invertible (2 : R)] :
    Matrix.SpecialLinearGroup (Fin 2) R →* lorentzGroup (d + 2) R where
  toFun h :=
    ⟨⟨sl2ToLorentzMatrix d R h, det_sl2ToLorentzMatrix d R h⟩,
      sl2ToLorentzMatrix_transpose_lorentzForm d R h⟩
  map_one' := by
    ext x y
    exact congrFun (congrFun (sl2ToLorentzMatrix_one d R) x) y
  map_mul' g h := by
    ext x y
    exact congrFun (congrFun (sl2ToLorentzMatrix_mul d R g h) x) y

/-- Definitional unfolding of `PaperLib.LieAlgebra.sl2ToLorentzGroupHom`. -/
theorem sl2ToLorentzGroupHom_def [Invertible (2 : R)]
    (h : Matrix.SpecialLinearGroup (Fin 2) R) :
    ((sl2ToLorentzGroupHom d R h : Matrix.SpecialLinearGroup (Fin (d + 2) ⊕ Unit) R) :
        Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) R) =
      sl2ToLorentzMatrix d R h :=
  rfl

/-- The kernel of $\iota : \mathrm{SL}_2(R) \to \mathrm{SO}(d + 2, 1; R)$ contains $-I$. -/
theorem sl2ToLorentzGroupHom_neg_one [Invertible (2 : R)] :
    sl2ToLorentzGroupHom d R (-1 : Matrix.SpecialLinearGroup (Fin 2) R) = 1 := by
  ext x y
  change sl2ToLorentzMatrix d R (-1) x y = (1 : Matrix _ _ R) x y
  rw [← sl2ToLorentzMatrix_one d R]
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
      simp [sl2ToLorentzMatrix]
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> simp [sl2ToLorentzMatrix]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j <;> simp [sl2ToLorentzMatrix]
  · simp [sl2ToLorentzMatrix]

end SpinorAndFlows

/-! ### 2. Real exponential flows $a^t$, $u^s$, $\tilde{u}^p$ and root scaling -/

section RealFlows

open scoped Matrix.Norms.Operator

variable (d : ℕ)

/-- Exponential of a matrix in $\mathfrak{so}(n, 1; \mathbb{R})$ lies in $\mathrm{SO}(n, 1;
\mathbb{R})$. -/
theorem exp_mem_lorentzGroup {n : ℕ} {X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    (hX : X ∈ lorentzLieAlgebra n ℝ) :
    (⟨NormedSpace.exp X, by
      rw [Matrix.det_exp, trace_eq_zero_of_mem_lorentzLieAlgebra n ℝ hX,
        NormedSpace.exp_zero]⟩ : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) ℝ) ∈
      lorentzGroup n ℝ := by
  let g : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) ℝ :=
    ⟨NormedSpace.exp X, by
      rw [Matrix.det_exp, trace_eq_zero_of_mem_lorentzLieAlgebra n ℝ hX,
        NormedSpace.exp_zero]⟩
  change g ∈ lorentzGroup n ℝ
  rw [mem_lorentzGroup_iff]
  change (NormedSpace.exp X)ᵀ * lorentzForm n ℝ * NormedSpace.exp X = lorentzForm n ℝ
  have hJ : lorentzForm n ℝ * Xᵀ * lorentzForm n ℝ = -X :=
    (mem_lorentzLieAlgebra_iff_conj n ℝ X).mp hX
  have hconj : NormedSpace.exp (lorentzForm n ℝ * Xᵀ * lorentzForm n ℝ) =
      lorentzForm n ℝ * NormedSpace.exp Xᵀ * lorentzForm n ℝ := by
    have hunit : IsUnit (lorentzForm n ℝ) :=
      isUnit_iff_exists_inv.mpr ⟨lorentzForm n ℝ, lorentzForm_mul_self n ℝ⟩
    have hinv : (lorentzForm n ℝ)⁻¹ = lorentzForm n ℝ :=
      Matrix.inv_eq_right_inv (lorentzForm_mul_self n ℝ)
    simpa [hinv] using Matrix.exp_conj (lorentzForm n ℝ) Xᵀ hunit
  have hexpT : lorentzForm n ℝ * (NormedSpace.exp X)ᵀ * lorentzForm n ℝ =
      NormedSpace.exp (-X) := by
    rw [← Matrix.exp_transpose, ← hconj, hJ]
  calc (NormedSpace.exp X)ᵀ * lorentzForm n ℝ * NormedSpace.exp X
      = (lorentzForm n ℝ * lorentzForm n ℝ) *
          ((NormedSpace.exp X)ᵀ * lorentzForm n ℝ * NormedSpace.exp X) := by
        rw [lorentzForm_mul_self, Matrix.one_mul]
    _ = lorentzForm n ℝ *
          ((lorentzForm n ℝ * (NormedSpace.exp X)ᵀ * lorentzForm n ℝ) * NormedSpace.exp X) := by
        simp only [Matrix.mul_assoc]
    _ = lorentzForm n ℝ * (NormedSpace.exp (-X) * NormedSpace.exp X) := by rw [hexpT]
    _ = lorentzForm n ℝ * 1 := by rw [Matrix.exp_neg_mul_exp]
    _ = lorentzForm n ℝ := Matrix.mul_one _

/-- Exponential map $\exp : \mathfrak{so}(n, 1; \mathbb{R}) \to \mathrm{SO}(n, 1; \mathbb{R})$. -/
@[expose]
noncomputable def lorentzExp {n : ℕ} (X : lorentzLieAlgebra n ℝ) : lorentzGroup n ℝ :=
  ⟨⟨NormedSpace.exp X.1, by
      rw [Matrix.det_exp, trace_eq_zero_of_mem_lorentzLieAlgebra n ℝ X.2,
        NormedSpace.exp_zero]⟩,
    exp_mem_lorentzGroup X.2⟩

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzExp`. -/
theorem lorentzExp_def {n : ℕ} (X : lorentzLieAlgebra n ℝ) :
    (lorentzExp X).1.1 = NormedSpace.exp X.1 :=
  rfl

@[simp, grind =]
theorem lorentzExp_zero (n : ℕ) : lorentzExp (0 : lorentzLieAlgebra n ℝ) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  ext x y
  simp [lorentzExp_def]

/-- The geodesic flow element $a^t = \exp(t Y_{d+1}) \in \mathrm{SO}(d + 2, 1; \mathbb{R})$. -/
@[expose]
noncomputable def lorentzGeodesicFlow (t : ℝ) : lorentzGroup (d + 2) ℝ :=
  lorentzExp (t • lorentzCartanGen (d + 1) ℝ)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzGeodesicFlow`. -/
theorem lorentzGeodesicFlow_def (t : ℝ) :
    lorentzGeodesicFlow d t = lorentzExp (t • lorentzCartanGen (d + 1) ℝ) :=
  rfl

/-- The horocycle unipotent flow element $u^s = \exp(s U) \in \mathrm{SO}(d + 2, 1; \mathbb{R})$. -/
@[expose]
noncomputable def lorentzHorocycleFlow (s : ℝ) : lorentzGroup (d + 2) ℝ :=
  lorentzExp (s • lorentzNilpotentU d ℝ)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzHorocycleFlow`. -/
theorem lorentzHorocycleFlow_def (s : ℝ) :
    lorentzHorocycleFlow d s = lorentzExp (s • lorentzNilpotentU d ℝ) :=
  rfl

/-- The opposite horocycle flow element $\tilde{u}^p = \exp(p \tilde{U}) \in
\mathrm{SO}(d + 2, 1; \mathbb{R})$. -/
@[expose]
noncomputable def lorentzOppHorocycleFlow (p : ℝ) : lorentzGroup (d + 2) ℝ :=
  lorentzExp (p • lorentzNilpotentUTilde d ℝ)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzOppHorocycleFlow`. -/
theorem lorentzOppHorocycleFlow_def (p : ℝ) :
    lorentzOppHorocycleFlow d p = lorentzExp (p • lorentzNilpotentUTilde d ℝ) :=
  rfl

/-- Explicit quadratic truncation $\exp(s U) = I + s U + \frac{s^2}{2} U^2$ for the nilpotent
horocycle generator $U$. -/
theorem exp_smul_lorentzNilpotentU (s : ℝ) :
    NormedSpace.exp (s • (lorentzNilpotentU d ℝ).1) =
      1 + s • (lorentzNilpotentU d ℝ).1 +
        (s ^ 2 / 2) • ((lorentzNilpotentU d ℝ).1 ^ 2) := by
  let U : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ := (lorentzNilpotentU d ℝ).1
  have hU3 : (s • U) ^ 3 = 0 := by
    rw [smul_pow, lorentzNilpotentU_pow_three d ℝ, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 3) fun k hk ↦ by
    have hk3 : 3 ≤ k := by simpa [Finset.mem_range] using hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk3
    rw [pow_add, hU3, zero_mul, smul_zero]]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, smul_pow, smul_smul, one_mul, one_smul, div_eq_inv_mul]

/-- Explicit quadratic truncation $\exp(p \tilde{U}) = I + p \tilde{U} + \frac{p^2}{2}
\tilde{U}^2$ for the opposite horocycle generator $\tilde{U}$. -/
theorem exp_smul_lorentzNilpotentUTilde (p : ℝ) :
    NormedSpace.exp (p • (lorentzNilpotentUTilde d ℝ).1) =
      1 + p • (lorentzNilpotentUTilde d ℝ).1 +
        (p ^ 2 / 2) • ((lorentzNilpotentUTilde d ℝ).1 ^ 2) := by
  let U : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ := (lorentzNilpotentUTilde d ℝ).1
  have hU3 : (p • U) ^ 3 = 0 := by
    rw [smul_pow, lorentzNilpotentUTilde_pow_three d ℝ, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 3) fun k hk ↦ by
    have hk3 : 3 ≤ k := by simpa [Finset.mem_range] using hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk3
    rw [pow_add, hU3, zero_mul, smul_zero]]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, smul_pow, smul_smul, one_mul, one_smul, div_eq_inv_mul]

/-- The diagonal matrix $\mathrm{diag}(e^{t/2}, e^{-t/2}) \in \mathrm{SL}_2(\mathbb{R})$. -/
@[expose]
noncomputable def sl2DiagHalf (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Real.exp (t / 2)
    else if i = 1 ∧ j = 1 then Real.exp (-(t / 2))
    else 0, by
    rw [Matrix.det_fin_two]
    simp [← Real.exp_add]⟩

/-- The lower unipotent matrix $\begin{pmatrix} 1 & 0 \\ s & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$. -/
@[expose]
def sl2LowerUnipotent (s : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j ↦
    if i = j then 1 else if i = 1 ∧ j = 0 then s else 0, by
    rw [Matrix.det_fin_two]
    simp⟩

/-- The upper unipotent matrix $\begin{pmatrix} 1 & p \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$. -/
@[expose]
def sl2UpperUnipotent (p : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then p else 0, by
    rw [Matrix.det_fin_two]
    simp⟩

/-- Spinor evaluation on the lower unipotent subgroup:
$\iota\begin{pmatrix} 1 & 0 \\ s & 1 \end{pmatrix} = u^s = \exp(s U)$. -/
theorem sl2ToLorentzGroupHom_horocycle (s : ℝ) :
    sl2ToLorentzGroupHom d ℝ (sl2LowerUnipotent s) = lorentzHorocycleFlow d s := by
  let U : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ := (lorentzNilpotentU d ℝ).1
  have hU2 : ∀ x y, (U * U) x y =
      if (x = Sum.inl (Fin.last (d + 1)) ∨ x = Sum.inr ()) ∧
         (y = Sum.inl (Fin.last (d + 1)) ∨ y = Sum.inr ()) then
        (if x = Sum.inl (Fin.last (d + 1)) then -1 else 1)
      else 0 := fun x y ↦ by
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
        simp [U, lorentzNilpotentU_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
        simp [U, lorentzNilpotentU_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
        simp [U, lorentzNilpotentU_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · simp [U, lorentzNilpotentU_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_castSucc, Pi.single_apply]
  apply Subtype.ext
  apply Subtype.ext
  ext x y
  change sl2ToLorentzMatrix d ℝ (sl2LowerUnipotent s) x y = NormedSpace.exp (s • U) x y
  rw [show NormedSpace.exp (s • U) = 1 + s • U + (s ^ 2 / 2) • (U ^ 2) from
    exp_smul_lorentzNilpotentU d s]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_two, hU2]
  have hne : (Fin.last d).castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
  have hcast := castSucc_castSucc_ne_last_pair d
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, invOf_eq_inv]
      ring
    · refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, hne, hne.symm]
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def,
          (hcast c).1, ((hcast c).1).symm, (hcast c).2]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, hne]
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def,
          (hcast c).1, (hcast c).2]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a <;> refine Fin.lastCases ?_ (fun e ↦ ?_) b
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, hne]
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, hne,
          (hcast e).1, (hcast e).2, ((hcast e).2).symm]
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, hne,
          (hcast c).1, (hcast c).2]
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def,
          Matrix.one_apply, (hcast c).1, (hcast c).2]
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, invOf_eq_inv]
      ring
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, hne]
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def,
          (hcast c).1, (hcast c).2]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, invOf_eq_inv]
      ring
    · refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, hne]
      · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def,
          (hcast c).1, (hcast c).2]
  · simp [sl2ToLorentzMatrix, sl2LowerUnipotent, U, lorentzNilpotentU_def, invOf_eq_inv]
    ring

/-- Spinor evaluation on the upper unipotent subgroup:
$\iota\begin{pmatrix} 1 & p \\ 0 & 1 \end{pmatrix} = \tilde{u}^p = \exp(p \tilde{U})$. -/
theorem sl2ToLorentzGroupHom_oppHorocycle (p : ℝ) :
    sl2ToLorentzGroupHom d ℝ (sl2UpperUnipotent p) = lorentzOppHorocycleFlow d p := by
  let U : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ := (lorentzNilpotentUTilde d ℝ).1
  have hU2 : ∀ x y, (U * U) x y =
      if (x = Sum.inl (Fin.last (d + 1)) ∨ x = Sum.inr ()) ∧
         (y = Sum.inl (Fin.last (d + 1)) ∨ y = Sum.inr ()) then
        (if y = Sum.inl (Fin.last (d + 1)) then -1 else 1)
      else 0 := fun x y ↦ by
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply]
      · simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
      · simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
      · simp only [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, lorentzPosRootMap_apply_castSucc_castSucc, mul_zero,
          Finset.sum_const_zero, zero_add, lorentzPosRootMap_apply_castSucc_last,
          lorentzPosRootMap_apply_last_castSucc, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.sum_singleton, lorentzPosRootMap_apply_castSucc_inr,
          lorentzPosRootMap_apply_inr_castSucc, Sum.inl.injEq, Fin.castSucc_ne_last,
          reduceCtorEq, or_self, and_self, ↓reduceIte]
        ring
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
        simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
        simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_castSucc, Pi.single_apply]
  apply Subtype.ext
  apply Subtype.ext
  ext x y
  change sl2ToLorentzMatrix d ℝ (sl2UpperUnipotent p) x y = NormedSpace.exp (p • U) x y
  rw [show NormedSpace.exp (p • U) = 1 + p • U + (p ^ 2 / 2) • (U ^ 2) from
    exp_smul_lorentzNilpotentUTilde d p]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_two, hU2]
  have hne : (Fin.last d).castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
  have hcast := castSucc_castSucc_ne_last_pair d
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, invOf_eq_inv]
      ring
    · refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, hne, hne.symm]
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def,
          (hcast c).1, ((hcast c).1).symm, (hcast c).2]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, hne]
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def,
          (hcast c).1, (hcast c).2]
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a <;> refine Fin.lastCases ?_ (fun e ↦ ?_) b
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, hne]
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, hne,
          (hcast e).1, (hcast e).2, ((hcast e).2).symm]
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, hne,
          (hcast c).1, (hcast c).2]
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def,
          Matrix.one_apply, (hcast c).1, (hcast c).2]
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, invOf_eq_inv]
      ring
    · refine Fin.lastCases ?_ (fun c ↦ ?_) a
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, hne]
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def,
          (hcast c).1, (hcast c).2]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, invOf_eq_inv]
      ring
    · refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, hne]
      · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def,
          (hcast c).1, (hcast c).2]
  · simp [sl2ToLorentzMatrix, sl2UpperUnipotent, U, lorentzNilpotentUTilde_def, invOf_eq_inv]
    ring

/-- Spinor evaluation on the diagonal geodesic subgroup:
$\iota(\mathrm{diag}(e^{t/2}, e^{-t/2})) = a^t = \exp(t Y_{d+1})$. -/
theorem sl2ToLorentzGroupHom_geodesic (t : ℝ) :
    sl2ToLorentzGroupHom d ℝ (sl2DiagHalf t) = lorentzGeodesicFlow d t := by
  -- Prove by ODE uniqueness: both `t ↦ sl2ToLorentzMatrix d ℝ (sl2DiagHalf t)` and
  -- `t ↦ exp (t • Y_{d+1})` equal `I` at `t = 0` and satisfy `f'(t) = Y_{d+1} * f(t)`.
  let Y : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ := (lorentzCartanGen (d + 1) ℝ).1
  let f : ℝ → Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ :=
    fun s ↦ sl2ToLorentzMatrix d ℝ (sl2DiagHalf s)
  have hf_val : ∀ s x y, f s x y =
      match x, y with
      | Sum.inl i, Sum.inl j =>
        if i = Fin.last (d + 1) ∧ j = Fin.last (d + 1) then (Real.exp s + Real.exp (-s)) / 2
        else if i = j then 1 else 0
      | Sum.inl i, Sum.inr _ =>
        if i = Fin.last (d + 1) then (Real.exp s - Real.exp (-s)) / 2 else 0
      | Sum.inr _, Sum.inl j =>
        if j = Fin.last (d + 1) then (Real.exp s - Real.exp (-s)) / 2 else 0
      | Sum.inr _, Sum.inr _ => (Real.exp s + Real.exp (-s)) / 2 := fun s x y ↦ by
    have hsq1 : Real.exp (s / 2) ^ 2 = Real.exp s := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hsq2 : Real.exp (-(s / 2)) ^ 2 = Real.exp (-s) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hmul1 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hne : (Fin.last d).castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
    have hcast := castSucc_castSucc_ne_last_pair d
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hsq1, hsq2]; ring
      · refine Fin.lastCases ?_ (fun c ↦ ?_) b
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hne, hne.symm]
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, (hcast c).1, ((hcast c).1).symm]
      · refine Fin.lastCases ?_ (fun c ↦ ?_) a
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hne]
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, (hcast c).1, (hcast c).2]
      · refine Fin.lastCases ?_ (fun c ↦ ?_) a <;> refine Fin.lastCases ?_ (fun e ↦ ?_) b
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hne, hmul1]
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hne, (hcast e).1, (hcast e).2,
            ((hcast e).2).symm]
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hne, (hcast c).1, (hcast c).2]
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, (hcast c).1, (hcast c).2,
            (hcast e).1]
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i
      · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hsq1, hsq2]; ring
      · refine Fin.lastCases ?_ (fun c ↦ ?_) a
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hne]
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, (hcast c).1]
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hsq1, hsq2]; ring
      · refine Fin.lastCases ?_ (fun c ↦ ?_) b
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hne]
        · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, (hcast c).1]
    · simp [f, sl2ToLorentzMatrix, sl2DiagHalf, hsq1, hsq2]; ring
  -- Differentiate `s ↦ exp (-s • Y) * f s` entrywise to show it is constant = 1.
  have hderiv : ∀ s : ℝ, HasDerivAt f (Y * f s) s := fun s ↦ by
    have hpi : ∀ x y, HasDerivAt (fun r ↦ f r x y) ((Y * f s) x y) s := fun x y ↦ by
      have hfun : (fun r ↦ f r x y) = fun r ↦
          match x, y with
          | Sum.inl i, Sum.inl j =>
            if i = Fin.last (d + 1) ∧ j = Fin.last (d + 1) then (Real.exp r + Real.exp (-r)) / 2
            else if i = j then 1 else 0
          | Sum.inl i, Sum.inr _ =>
            if i = Fin.last (d + 1) then (Real.exp r - Real.exp (-r)) / 2 else 0
          | Sum.inr _, Sum.inl j =>
            if j = Fin.last (d + 1) then (Real.exp r - Real.exp (-r)) / 2 else 0
          | Sum.inr _, Sum.inr _ => (Real.exp r + Real.exp (-r)) / 2 :=
        funext fun r ↦ hf_val r x y
      rw [hfun]
      have hcosh : HasDerivAt (fun r : ℝ ↦ (Real.exp r + Real.exp (-r)) / 2)
          ((Real.exp s - Real.exp (-s)) / 2) s := by
        have h1 := Real.hasDerivAt_exp s
        have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
          have hc : HasDerivAt (Real.exp ∘ fun r : ℝ ↦ -r) (Real.exp (-s) * -1) s :=
            (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
          exact hc.congr_deriv (by ring)
        exact ((h1.add h2).div_const 2).congr_deriv (by ring)
      have hsinh : HasDerivAt (fun r : ℝ ↦ (Real.exp r - Real.exp (-r)) / 2)
          ((Real.exp s + Real.exp (-s)) / 2) s := by
        have h1 := Real.hasDerivAt_exp s
        have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
          have hc : HasDerivAt (Real.exp ∘ fun r : ℝ ↦ -r) (Real.exp (-s) * -1) s :=
            (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
          exact hc.congr_deriv (by ring)
        exact ((h1.sub h2).div_const 2).congr_deriv (by ring)
      rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
      · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
        · simpa [Y, lorentzCartanGen_def, Matrix.mul_apply, Fintype.sum_sum_type, hf_val]
            using hcosh
        · simpa [Y, lorentzCartanGen_def, Matrix.mul_apply, Fintype.sum_sum_type, hf_val,
            Fin.castSucc_ne_last, (Fin.castSucc_ne_last b).symm] using hasDerivAt_const s (0 : ℝ)
        · simpa [Y, lorentzCartanGen_def, Matrix.mul_apply, Fintype.sum_sum_type, hf_val,
            Fin.castSucc_ne_last, (Fin.castSucc_ne_last a).symm] using hasDerivAt_const s (0 : ℝ)
        · simpa [Y, lorentzCartanGen_def, Matrix.mul_apply, Fintype.sum_sum_type, hf_val,
            Fin.castSucc_ne_last] using hasDerivAt_const s (if a = b then (1 : ℝ) else 0)
      · refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · simpa [Y, lorentzCartanGen_def, Matrix.mul_apply, Fintype.sum_sum_type, hf_val]
            using hsinh
        · simpa [Y, lorentzCartanGen_def, Matrix.mul_apply, Fintype.sum_sum_type, hf_val,
            Fin.castSucc_ne_last] using hasDerivAt_const s (0 : ℝ)
      · refine Fin.lastCases ?_ (fun b ↦ ?_) j
        · have hmul_val : (Y * f s) (Sum.inr ()) (Sum.inl (Fin.last (d + 1))) =
              (Real.exp s + Real.exp (-s)) / 2 := by
            simp [Y, lorentzCartanGen_def, Matrix.mul_apply, Fintype.sum_sum_type,
              Fin.sum_univ_castSucc, hf_val, Fin.castSucc_ne_last]
          simpa [hmul_val] using hsinh
        · simpa [Y, lorentzCartanGen_def, Matrix.mul_apply, Fintype.sum_sum_type, hf_val,
            Fin.castSucc_ne_last] using hasDerivAt_const s (0 : ℝ)
      · simpa [Y, lorentzCartanGen_def, Matrix.mul_apply, Fintype.sum_sum_type, hf_val]
          using hcosh
    exact hasDerivAt_pi.mpr fun x ↦ hasDerivAt_pi.mpr fun y ↦ hpi x y
  have hprod : ∀ s : ℝ,
      HasDerivAt (fun r ↦ NormedSpace.exp ((-r) • Y) * f r) 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ NormedSpace.exp (r • (-Y)))
        (NormedSpace.exp (s • (-Y)) * (-Y)) s :=
      hasDerivAt_exp_smul_const (-Y) s
    have hexp' : HasDerivAt (fun r ↦ NormedSpace.exp ((-r) • Y))
        (NormedSpace.exp ((-s) • Y) * (-Y)) s := by
      simpa only [neg_smul, smul_neg] using hexp
    have hmul := hexp'.mul (hderiv s)
    exact hmul.congr_deriv (by rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel])
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hprod s).differentiableAt)
    (fun s ↦ (hprod s).deriv) t 0
  have hf0 : f 0 = 1 := by
    have h0 : sl2DiagHalf 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2DiagHalf]
    rw [show f 0 = sl2ToLorentzMatrix d ℝ (sl2DiagHalf 0) from rfl, h0, sl2ToLorentzMatrix_one]
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, hf0, Matrix.one_mul] at hconst
  have hfinal : f t = NormedSpace.exp (t • Y) := by
    calc f t = (NormedSpace.exp (t • Y) * NormedSpace.exp ((-t) • Y)) * f t := by
          rw [neg_smul, Matrix.exp_mul_exp_neg, Matrix.one_mul]
      _ = NormedSpace.exp (t • Y) * (NormedSpace.exp ((-t) • Y) * f t) := Matrix.mul_assoc _ _ _
      _ = NormedSpace.exp (t • Y) := by rw [hconst, Matrix.mul_one]
  apply Subtype.ext
  apply Subtype.ext
  exact hfinal

/-- Adjoint root-space scaling: if $[Y_{d+1}, X] = k X$ for $k \in \mathbb{R}$, then
$a^t X a^{-t} = e^{k t} X$. -/
theorem lorentzGeodesic_conj_of_eigenvector {X : lorentzLieAlgebra (d + 2) ℝ} {k : ℝ}
    (hX : ⁅lorentzCartanGen (d + 1) ℝ, X⁆ = k • X) (t : ℝ) :
    (lorentzGeodesicFlow d t).1.1 * X.1 * ((lorentzGeodesicFlow d t)⁻¹).1.1 =
      Real.exp (k * t) • X.1 := by
  let Y : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ := (lorentzCartanGen (d + 1) ℝ).1
  let M : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ := X.1
  have hcomm : Y * M - M * Y = k • M := congrArg Subtype.val hX
  have hinv : ((lorentzGeodesicFlow d t)⁻¹).1.1 = NormedSpace.exp ((-t) • Y) := by
    have hmul' : (lorentzGeodesicFlow d t).1.1 * ((lorentzGeodesicFlow d t)⁻¹).1.1 = 1 :=
      congrArg Subtype.val (congrArg Subtype.val (mul_inv_cancel (lorentzGeodesicFlow d t)))
    have hval : (lorentzGeodesicFlow d t).1.1 = NormedSpace.exp (t • Y) := rfl
    rw [hval] at hmul'
    calc ((lorentzGeodesicFlow d t)⁻¹).1.1
        = (NormedSpace.exp ((-t) • Y) * NormedSpace.exp (t • Y)) *
            ((lorentzGeodesicFlow d t)⁻¹).1.1 := by
          rw [neg_smul, Matrix.exp_neg_mul_exp, Matrix.one_mul]
      _ = NormedSpace.exp ((-t) • Y) *
            (NormedSpace.exp (t • Y) * ((lorentzGeodesicFlow d t)⁻¹).1.1) :=
          Matrix.mul_assoc _ _ _
      _ = NormedSpace.exp ((-t) • Y) := by rw [hmul', Matrix.mul_one]
  rw [hinv]
  change NormedSpace.exp (t • Y) * M * NormedSpace.exp ((-t) • Y) = Real.exp (k * t) • M
  -- Differentiate `s ↦ Real.exp (-k * s) • (exp (s • Y) * M * exp ((-s) • Y))` to show it is `M`.
  let g : ℝ → Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ :=
    fun s ↦ Real.exp (-(k * s)) • (NormedSpace.exp (s • Y) * M * NormedSpace.exp ((-s) • Y))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 := hasDerivAt_exp_smul_const Y s
    have h2' := hasDerivAt_exp_smul_const (-Y) s
    have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • Y))
        (NormedSpace.exp ((-s) • Y) * (-Y)) s := by
      have hf : (fun r : ℝ ↦ NormedSpace.exp (r • (-Y))) =
          (fun r : ℝ ↦ NormedSpace.exp ((-r) • Y)) := by
        ext r; rw [smul_neg, neg_smul]
      have hd : NormedSpace.exp (s • (-Y)) * (-Y) = NormedSpace.exp ((-s) • Y) * (-Y) := by
        rw [smul_neg, neg_smul]
      rw [← hf, ← hd]
      exact h2'
    have hconj : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • Y) * M * NormedSpace.exp ((-r) • Y))
        (k • (NormedSpace.exp (s • Y) * M * NormedSpace.exp ((-s) • Y))) s := by
      have hm := (h1.mul_const M).mul h2
      refine hm.congr_deriv ?_
      have hcomm_exp : Commute (NormedSpace.exp ((-s) • Y)) Y := by
        have hc : Commute ((-s) • Y) Y := (Commute.refl Y).smul_left (-s)
        exact hc.exp_left
      symm
      calc k • (NormedSpace.exp (s • Y) * M * NormedSpace.exp ((-s) • Y))
          = NormedSpace.exp (s • Y) * (k • M) * NormedSpace.exp ((-s) • Y) := by
            rw [mul_smul_comm, smul_mul_assoc]
        _ = NormedSpace.exp (s • Y) * (Y * M - M * Y) * NormedSpace.exp ((-s) • Y) := by
            rw [hcomm]
        _ = NormedSpace.exp (s • Y) * Y * M * NormedSpace.exp ((-s) • Y) -
              NormedSpace.exp (s • Y) * M * (Y * NormedSpace.exp ((-s) • Y)) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = NormedSpace.exp (s • Y) * Y * M * NormedSpace.exp ((-s) • Y) +
              NormedSpace.exp (s • Y) * M * (NormedSpace.exp ((-s) • Y) * (-Y)) := by
            rw [← hcomm_exp.eq, mul_neg, mul_neg, sub_eq_add_neg]
    have hsc : HasDerivAt (fun r : ℝ ↦ Real.exp (-(k * r))) (-k * Real.exp (-(k * s))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(k * r)) (-k) s :=
        (((hasDerivAt_id s).const_mul k).neg).congr_deriv (by ring)
      have hcomp := (Real.hasDerivAt_exp (-(k * s))).comp s hlin
      exact hcomp.congr_deriv (by ring)
    exact (hsc.smul hconj).congr_deriv (by rw [smul_smul, ← add_smul]; simp [mul_comm])
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) t 0
  simp only [g, mul_zero, neg_zero, Real.exp_zero, zero_smul, NormedSpace.exp_zero,
    Matrix.one_mul, Matrix.mul_one, one_smul] at hconst
  calc NormedSpace.exp (t • Y) * M * NormedSpace.exp ((-t) • Y)
      = Real.exp (k * t) • (Real.exp (-(k * t)) •
          (NormedSpace.exp (t • Y) * M * NormedSpace.exp ((-t) • Y))) := by
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (k * t) • M := by rw [hconst]

/-- Group-level root scaling $a^t \exp(X) a^{-t} = \exp(e^{k t} X)$ whenever $[Y_n, X] = k X$. -/
theorem lorentzGeodesic_conj_exp_of_eigenvector {X : lorentzLieAlgebra (d + 2) ℝ} {k : ℝ}
    (hX : ⁅lorentzCartanGen (d + 1) ℝ, X⁆ = k • X) (t : ℝ) :
    lorentzGeodesicFlow d t * lorentzExp X * (lorentzGeodesicFlow d t)⁻¹ =
      lorentzExp (Real.exp (k * t) • X) := by
  apply Subtype.ext
  apply Subtype.ext
  let P : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ := (lorentzGeodesicFlow d t).1.1
  change P * NormedSpace.exp X.1 * ((lorentzGeodesicFlow d t)⁻¹).1.1 =
    NormedSpace.exp (Real.exp (k * t) • X.1)
  have hunit : IsUnit P :=
    (Matrix.SpecialLinearGroup.toGL (lorentzGeodesicFlow d t).1).isUnit
  have hinv_eq : P⁻¹ = ((lorentzGeodesicFlow d t)⁻¹).1.1 :=
    Matrix.inv_eq_right_inv
      (congrArg Subtype.val (congrArg Subtype.val (mul_inv_cancel (lorentzGeodesicFlow d t))))
  rw [← hinv_eq, ← Matrix.exp_conj P X.1 hunit, hinv_eq,
    lorentzGeodesic_conj_of_eigenvector d hX t]

/-- Root scaling on $\mathfrak{g}_{-1}$: $a^t \exp(X_-(u)) a^{-t} = \exp(e^{-t} X_-(u))$. -/
theorem lorentzGeodesic_conj_exp_negRoot (u : Fin (d + 1) → ℝ) (t : ℝ) :
    lorentzGeodesicFlow d t * lorentzExp (lorentzNegRootMap (d + 1) ℝ u) *
        (lorentzGeodesicFlow d t)⁻¹ =
      lorentzExp (Real.exp (-t) • lorentzNegRootMap (d + 1) ℝ u) := by
  simpa using lorentzGeodesic_conj_exp_of_eigenvector d (k := -1)
    (by simpa using lie_lorentzCartanGen_negRoot (d + 1) ℝ u) t

/-- Root scaling on $\mathfrak{g}_1$: $a^t \exp(X_+(u)) a^{-t} = \exp(e^t X_+(u))$. -/
theorem lorentzGeodesic_conj_exp_posRoot (u : Fin (d + 1) → ℝ) (t : ℝ) :
    lorentzGeodesicFlow d t * lorentzExp (lorentzPosRootMap (d + 1) ℝ u) *
        (lorentzGeodesicFlow d t)⁻¹ =
      lorentzExp (Real.exp t • lorentzPosRootMap (d + 1) ℝ u) := by
  simpa using lorentzGeodesic_conj_exp_of_eigenvector d (k := 1)
    (by simpa using lie_lorentzCartanGen_posRoot (d + 1) ℝ u) t

/-- Horocycle conjugation by the geodesic flow: $a^t u^s a^{-t} = u^{e^{-t} s}$. -/
theorem lorentzGeodesic_conj_horocycle (t s : ℝ) :
    lorentzGeodesicFlow d t * lorentzHorocycleFlow d s * (lorentzGeodesicFlow d t)⁻¹ =
      lorentzHorocycleFlow d (Real.exp (-t) * s) := by
  have h := lorentzGeodesic_conj_exp_of_eigenvector d (k := -1)
    (X := s • lorentzNilpotentU d ℝ)
    (by rw [lie_smul, lie_lorentzCartanGen_lorentzNilpotentU]; simp) t
  simpa [lorentzHorocycleFlow_def, smul_smul] using h

/-- Opposite horocycle conjugation by the geodesic flow: $a^t \tilde{u}^p a^{-t} =
\tilde{u}^{e^t p}$. -/
theorem lorentzGeodesic_conj_oppHorocycle (t p : ℝ) :
    lorentzGeodesicFlow d t * lorentzOppHorocycleFlow d p * (lorentzGeodesicFlow d t)⁻¹ =
      lorentzOppHorocycleFlow d (Real.exp t * p) := by
  have h := lorentzGeodesic_conj_exp_of_eigenvector d (k := 1)
    (X := p • lorentzNilpotentUTilde d ℝ)
    (by rw [lie_smul, lie_lorentzCartanGen_lorentzNilpotentUTilde]; simp) t
  simpa [lorentzOppHorocycleFlow_def, smul_smul] using h

end RealFlows

end PaperLib.LieAlgebra
