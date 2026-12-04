module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Eisenstein Ideals, Non-Eisenstein Maximal Ideals, and Localization Vanishing

This module develops the commutative-algebraic and Hecke-module theory of Eisenstein difference
elements, Eisenstein ideals, reducible Frobenius trace-determinant congruences, locally
Eisenstein-nilpotent modules, non-Eisenstein localization vanishing, exactness-to-injectivity
transfer, flatness-free $\mathfrak{m}$-torsion injectivity, double-degeneracy multiplicity lower
bounds, and Mazur's prime-level $N = 11$ congruence Hecke algebra (`EisensteinCuspRing 5`),
following K. A. Ribet (1990, *Invent. Math.* 100, 431--476, \S 4--\S 5), F. Diamond and R. Taylor
(1994, *Invent. Math.* 115, 435--462, \S 2), and B. Mazur (1977, *Invent. Math.* 44).

## Main declarations

* `HeckeOperatorAlgebra`, `eisensteinEigenvalue`, `eisensteinElt`,
  `ofTrivialDiamond`, `mapRingHom`, `eisensteinIdeal`, `IsEisensteinIdeal`,
  `IsNonEisensteinMaximal`, `isNonEisensteinMaximal_iff`
* `GaloisTraceAlgebra`, `toGaloisTrace`, `frobCharPoly`,
  `eval_one_frobCharPoly`, `frobCharPoly_map_quotient_eq_mul_linear_iff`
* `IsEisensteinAnnihilated`, `IsLocallyEisensteinNilpotent`,
  `isLocallyEisensteinNilpotent_of_exact`, `subsingleton_localizedModule_of_nonEisenstein`
* `localizedModule_map_injective_of_ker_eisenstein`, `maximalTorsion`,
  `injective_on_maximalTorsion_of_nonEisenstein`,
  `two_mul_finrank_maximalTorsion_le_of_nonEisenstein`
* `EisensteinCuspRing`, `level11HeckeSystem`, `eisensteinIdeal_level11HeckeSystem_eq_ker_eisCoord`,
  `isNonEisensteinMaximal_level11CuspMaximal3`, `isEisensteinIdeal_level11EisensteinMaximal5`,
  `not_injective_maximalTorsion_level11SharpnessMap`, `PolyEisensteinJordan2`

## Source correspondence

* Companion TeX (`\label{subsec:rll-eisenstein-localization}`):
  `\label{def:rll-hecke-eisenstein-ideal}`, `\label{prop:rll-non-eisenstein-witness}`,
  `\label{def:rll-galois-trace-charpoly}`, `\label{thm:rll-galois-trace-reducible-congruence}`,
  `\label{def:rll-eisenstein-supported-modules}`, `\label{lem:rll-eisenstein-nilpotent-closure}`,
  `\label{thm:rll-localization-vanishing}`, `\label{thm:rll-exactness-to-injectivity-localized}`,
  `\label{thm:rll-maximal-torsion-injectivity}`, `\label{cor:rll-ihara-multiplicity-lower-bound}`,
  `\label{def:rll-concrete-hecke-producers}`,
  `\label{thm:rll-level11-mazur-witnesses-and-sharpness}`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.EisensteinLocalization

universe v

/-! ### 1. Abstract Hecke Operator Algebras, Eisenstein Generators, and Eisenstein Ideals -/

/-- An abstract Hecke operator algebra over a commutative ring `𝕋` indexed by good unramified
places `ι`, recording the good-prime Hecke operators $T_i \in \mathbb{T}$, the diamond operators
$\langle i \rangle \in \mathbb{T}$, and the prime norm degrees $q_i \in \mathbb{N}$. -/
structure HeckeOperatorAlgebra (𝕋 : Type*) [CommRing 𝕋] (ι : Type*) where
  /-- Good-place Hecke operator $T_i \in \mathbb{T}$. -/
  heckeT : ι → 𝕋
  /-- Good-place diamond operator $\langle i \rangle \in \mathbb{T}$. -/
  diamond : ι → 𝕋
  /-- Good-place norm degree $q_i \in \mathbb{N}$. -/
  normDeg : ι → ℕ

section HeckeIdeals

variable {𝕋 : Type*} [CommRing 𝕋] {ι : Type*}

/-- The Eisenstein eigenvalue $1 + q_i \langle i \rangle \in \mathbb{T}$ at good place `i`. -/
def eisensteinEigenvalue (H : HeckeOperatorAlgebra 𝕋 ι) (i : ι) : 𝕋 :=
  1 + (H.normDeg i : 𝕋) * H.diamond i

/-- The Eisenstein difference element $\eta_i(H) = T_i - (1 + q_i \langle i \rangle) \in
\mathbb{T}$ measuring the deviation of $T_i$ from its Eisenstein eigenvalue. -/
def eisensteinElt (H : HeckeOperatorAlgebra 𝕋 ι) (i : ι) : 𝕋 :=
  H.heckeT i - (1 + (H.normDeg i : 𝕋) * H.diamond i)

/-- Projection-friendly alias allowing dot-notation `H.eisensteinElt i` on any
`HeckeOperatorAlgebra`. -/
abbrev HeckeOperatorAlgebra.eisensteinElt (H : HeckeOperatorAlgebra 𝕋 ι) (i : ι) : 𝕋 :=
  EisensteinLocalization.eisensteinElt H i

/-- Constructor for a trivial-nebentypus (`⟨i⟩ = 1`) Hecke system on $\Gamma_0(N)$. -/
def ofTrivialDiamond (heckeT : ι → 𝕋) (normDeg : ι → ℕ) : HeckeOperatorAlgebra 𝕋 ι where
  heckeT := heckeT
  diamond := fun _ ↦ 1
  normDeg := normDeg

/-- Hecke operator projection of `ofTrivialDiamond`. -/
@[simp]
theorem ofTrivialDiamond_heckeT (heckeT : ι → 𝕋) (normDeg : ι → ℕ) (i : ι) :
    (ofTrivialDiamond heckeT normDeg).heckeT i = heckeT i := rfl

/-- Diamond operator projection of `ofTrivialDiamond`. -/
@[simp]
theorem ofTrivialDiamond_diamond (heckeT : ι → 𝕋) (normDeg : ι → ℕ) (i : ι) :
    (ofTrivialDiamond heckeT normDeg).diamond i = 1 := rfl

/-- Norm degree projection of `ofTrivialDiamond`. -/
@[simp]
theorem ofTrivialDiamond_normDeg (heckeT : ι → 𝕋) (normDeg : ι → ℕ) (i : ι) :
    (ofTrivialDiamond heckeT normDeg).normDeg i = normDeg i := rfl

/-- For trivial diamond operators $\langle i \rangle = 1$, the Eisenstein difference element
equals $T_i - (q_i + 1)$. -/
@[simp]
theorem eisensteinElt_ofTrivialDiamond (heckeT : ι → 𝕋) (normDeg : ι → ℕ) (i : ι) :
    eisensteinElt (ofTrivialDiamond heckeT normDeg) i =
      heckeT i - ((normDeg i + 1 : ℕ) : 𝕋) := by
  simp only [eisensteinElt, ofTrivialDiamond_heckeT, ofTrivialDiamond_normDeg,
    ofTrivialDiamond_diamond, mul_one, Nat.cast_add, Nat.cast_one]
  ring

/-- Pushforward of a `HeckeOperatorAlgebra` along a ring homomorphism `f : 𝕋 →+* 𝕋'`. -/
def mapRingHom {𝕋' : Type*} [CommRing 𝕋']
    (f : 𝕋 →+* 𝕋') (H : HeckeOperatorAlgebra 𝕋 ι) : HeckeOperatorAlgebra 𝕋' ι where
  heckeT i := f (H.heckeT i)
  diamond i := f (H.diamond i)
  normDeg := H.normDeg

/-- Pushing a Hecke system along `f : 𝕋 →+* 𝕋'` maps each Eisenstein difference element by `f`. -/
@[simp]
theorem eisensteinElt_mapRingHom {𝕋' : Type*} [CommRing 𝕋']
    (f : 𝕋 →+* 𝕋') (H : HeckeOperatorAlgebra 𝕋 ι) (i : ι) :
    eisensteinElt (mapRingHom f H) i = f (H.eisensteinElt i) := by
  simp [eisensteinElt, mapRingHom]

/-- The Eisenstein ideal $\mathcal{I}_{\mathrm{Eis}}(H) \subseteq \mathbb{T}$ generated by all
good-place Eisenstein difference elements $\eta_i(H) = T_i - (1 + q_i \langle i \rangle)$. -/
def eisensteinIdeal (H : HeckeOperatorAlgebra 𝕋 ι) : Ideal 𝕋 :=
  Ideal.span (Set.range H.eisensteinElt)

/-- Every Eisenstein difference element belongs to the Eisenstein ideal. -/
theorem eisensteinElt_mem_eisensteinIdeal (H : HeckeOperatorAlgebra 𝕋 ι) (i : ι) :
    H.eisensteinElt i ∈ eisensteinIdeal H :=
  Ideal.subset_span ⟨i, rfl⟩

/-- An ideal `I` contains `eisensteinIdeal H` if and only if it contains every generator
`H.eisensteinElt i`. -/
theorem eisensteinIdeal_le_iff (H : HeckeOperatorAlgebra 𝕋 ι) (I : Ideal 𝕋) :
    eisensteinIdeal H ≤ I ↔ ∀ i : ι, H.eisensteinElt i ∈ I := by
  rw [eisensteinIdeal, Ideal.span_le, Set.range_subset_iff]
  rfl

/-- Base-change identity $\mathcal{I}_{\mathrm{Eis}}(f_* H) = \mathrm{map}_f
\mathcal{I}_{\mathrm{Eis}}(H)$ along any ring homomorphism $f : \mathbb{T} \to \mathbb{T}'$. -/
theorem eisensteinIdeal_mapRingHom {𝕋' : Type*} [CommRing 𝕋']
    (f : 𝕋 →+* 𝕋') (H : HeckeOperatorAlgebra 𝕋 ι) :
    eisensteinIdeal (mapRingHom f H) = Ideal.map f (eisensteinIdeal H) := by
  rw [eisensteinIdeal, eisensteinIdeal, Ideal.map_span, ← Set.range_comp]
  congr 1
  ext y
  simp only [Set.mem_range, Function.comp_apply, HeckeOperatorAlgebra.eisensteinElt,
    eisensteinElt_mapRingHom]

/-- An ideal `𝔪` of `𝕋` is an Eisenstein maximal ideal if `𝔪` is maximal and contains the entire
Eisenstein ideal `eisensteinIdeal H`. -/
def IsEisensteinIdeal (H : HeckeOperatorAlgebra 𝕋 ι) (𝔪 : Ideal 𝕋) : Prop :=
  𝔪.IsMaximal ∧ eisensteinIdeal H ≤ 𝔪

/-- An ideal `𝔪` of `𝕋` is a non-Eisenstein maximal ideal if `𝔪` is maximal and does not contain
`eisensteinIdeal H`. -/
def IsNonEisensteinMaximal (H : HeckeOperatorAlgebra 𝕋 ι) (𝔪 : Ideal 𝕋) : Prop :=
  𝔪.IsMaximal ∧ ¬ eisensteinIdeal H ≤ 𝔪

/-! ### 2. Maximal Ideal Dichotomy and Non-Eisenstein Witness Characterizations -/

/-- No ideal of `𝕋` can be simultaneously Eisenstein and non-Eisenstein. -/
theorem not_isEisensteinIdeal_and_isNonEisensteinMaximal
    (H : HeckeOperatorAlgebra 𝕋 ι) (𝔪 : Ideal 𝕋) :
    ¬ (IsEisensteinIdeal H 𝔪 ∧ IsNonEisensteinMaximal H 𝔪) :=
  fun ⟨⟨_, hle⟩, ⟨_, hnle⟩⟩ ↦ hnle hle

/-- Every maximal ideal of `𝕋` is either Eisenstein or non-Eisenstein. -/
theorem isEisensteinIdeal_or_isNonEisensteinMaximal
    (H : HeckeOperatorAlgebra 𝕋 ι) {𝔪 : Ideal 𝕋} (h𝔪 : 𝔪.IsMaximal) :
    IsEisensteinIdeal H 𝔪 ∨ IsNonEisensteinMaximal H 𝔪 :=
  (Classical.em (eisensteinIdeal H ≤ 𝔪)).imp (fun hle ↦ ⟨h𝔪, hle⟩) (fun hle ↦ ⟨h𝔪, hle⟩)

/-- Modulo any ideal containing `eisensteinIdeal H`, every Hecke operator $T_i$ reduces to the
Eisenstein eigenvalue $1 + q_i \overline{\langle i \rangle}$. -/
theorem quotient_mk_heckeT_eq_of_eisensteinIdeal_le
    (H : HeckeOperatorAlgebra 𝕋 ι) {I : Ideal 𝕋} (hI : eisensteinIdeal H ≤ I) (i : ι) :
    Ideal.Quotient.mk I (H.heckeT i) =
      1 + (H.normDeg i : 𝕋 ⧸ I) * Ideal.Quotient.mk I (H.diamond i) := by
  have hzero : Ideal.Quotient.mk I (H.eisensteinElt i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI (eisensteinElt_mem_eisensteinIdeal H i))
  simp only [HeckeOperatorAlgebra.eisensteinElt, eisensteinElt, map_sub, map_add, map_one,
    map_mul, map_natCast] at hzero
  exact sub_eq_zero.mp hzero

/-- **Non-Eisenstein Witness Characterization**: a maximal ideal `𝔪` is non-Eisenstein if and
only if at least one good-place Eisenstein generator `H.eisensteinElt i` lies outside `𝔪`. -/
theorem isNonEisensteinMaximal_iff (H : HeckeOperatorAlgebra 𝕋 ι) {𝔪 : Ideal 𝕋} (h𝔪 : 𝔪.IsMaximal) :
    IsNonEisensteinMaximal H 𝔪 ↔ ∃ i : ι, H.eisensteinElt i ∉ 𝔪 := by
  simp only [IsNonEisensteinMaximal, eisensteinIdeal_le_iff, not_forall]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h𝔪, h⟩⟩

/-- Prime-complement form of `isNonEisensteinMaximal_iff`. -/
theorem isNonEisensteinMaximal_iff_exists_mem_primeCompl
    (H : HeckeOperatorAlgebra 𝕋 ι) (𝔪 : Ideal 𝕋) [h𝔪 : 𝔪.IsMaximal] :
    IsNonEisensteinMaximal H 𝔪 ↔ ∃ i : ι, H.eisensteinElt i ∈ 𝔪.primeCompl :=
  isNonEisensteinMaximal_iff H h𝔪

/-- Residue-class nonzero form of `isNonEisensteinMaximal_iff`. -/
theorem isNonEisensteinMaximal_iff_exists_quotient_ne_zero
    (H : HeckeOperatorAlgebra 𝕋 ι) {𝔪 : Ideal 𝕋} (h𝔪 : 𝔪.IsMaximal) :
    IsNonEisensteinMaximal H 𝔪 ↔ ∃ i : ι, Ideal.Quotient.mk 𝔪 (H.eisensteinElt i) ≠ 0 := by
  rw [isNonEisensteinMaximal_iff H h𝔪]
  exact exists_congr fun _ ↦ Ideal.Quotient.eq_zero_iff_mem.not.symm

/-- Residue-unit form of `isNonEisensteinMaximal_iff`: for maximal `𝔪`, `IsNonEisensteinMaximal`
holds if and only if some `H.eisensteinElt i` maps to a unit in the residue field `𝕋 ⧸ 𝔪`. -/
theorem isNonEisensteinMaximal_iff_exists_isUnit_quotient
    (H : HeckeOperatorAlgebra 𝕋 ι) {𝔪 : Ideal 𝕋} (h𝔪 : 𝔪.IsMaximal) :
    IsNonEisensteinMaximal H 𝔪 ↔ ∃ i : ι, IsUnit (Ideal.Quotient.mk 𝔪 (H.eisensteinElt i)) := by
  rw [isNonEisensteinMaximal_iff H h𝔪]
  refine exists_congr fun i ↦ ⟨fun hnot ↦ ?_, fun hunit hmem ↦ ?_⟩
  · have htop : 𝔪 ⊔ Ideal.span {H.eisensteinElt i} = ⊤ := by
      by_contra hne
      have heq : 𝔪 = 𝔪 ⊔ Ideal.span {H.eisensteinElt i} := h𝔪.eq_of_le hne le_sup_left
      apply hnot
      rw [heq]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hone : (1 : 𝕋) ∈ 𝔪 ⊔ Ideal.span {H.eisensteinElt i} := by
      rw [htop]
      trivial
    rcases Submodule.mem_sup.mp hone with ⟨m, hm, z, hz, hmz⟩
    rcases Ideal.mem_span_singleton.mp hz with ⟨b, rfl⟩
    have hq : Ideal.Quotient.mk 𝔪 (H.eisensteinElt i) * Ideal.Quotient.mk 𝔪 b = 1 := by
      calc
        Ideal.Quotient.mk 𝔪 (H.eisensteinElt i) * Ideal.Quotient.mk 𝔪 b
            = Ideal.Quotient.mk 𝔪 m +
                Ideal.Quotient.mk 𝔪 (H.eisensteinElt i * b) := by
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, zero_add, map_mul]
        _ = Ideal.Quotient.mk 𝔪 (m + H.eisensteinElt i * b) := (map_add _ _ _).symm
        _ = 1 := by rw [hmz, map_one]
    exact IsUnit.of_mul_eq_one (Ideal.Quotient.mk 𝔪 b) hq
  · have hzero : Ideal.Quotient.mk 𝔪 (H.eisensteinElt i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hzero] at hunit
    rcases isUnit_zero_iff.mp hunit with h10
    have hone_mem : (1 : 𝕋) ∈ 𝔪 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
      exact h10.symm
    exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 hone_mem isUnit_one)

end HeckeIdeals

/-! ### 3. Eichler--Shimura Galois Trace Data and Reducible Characteristic Polynomials -/

/-- Abstract Galois trace-determinant data over `𝕋` indexed by unramified places `ι`, packaging
Frobenius traces $\mathrm{tr}(\mathrm{Frob}_i)$ and determinants $\det(\mathrm{Frob}_i)$. -/
structure GaloisTraceAlgebra (𝕋 : Type*) [CommRing 𝕋] (ι : Type*) where
  /-- Unramified Frobenius trace $\mathrm{tr}_i \in \mathbb{T}$. -/
  traceFrob : ι → 𝕋
  /-- Unramified Frobenius determinant $\det_i \in \mathbb{T}$. -/
  detFrob : ι → 𝕋

section GaloisTraces

variable {𝕋 : Type*} [CommRing 𝕋] {ι : Type*}

/-- Eichler--Shimura assignment sending a `HeckeOperatorAlgebra` to the Galois trace-determinant
data $\mathrm{tr}_i = T_i$ and $\det_i = q_i \langle i \rangle$. -/
def toGaloisTrace (H : HeckeOperatorAlgebra 𝕋 ι) : GaloisTraceAlgebra 𝕋 ι where
  traceFrob := H.heckeT
  detFrob i := (H.normDeg i : 𝕋) * H.diamond i

/-- Trace projection of `toGaloisTrace`. -/
@[simp]
theorem toGaloisTrace_traceFrob (H : HeckeOperatorAlgebra 𝕋 ι) (i : ι) :
    (toGaloisTrace H).traceFrob i = H.heckeT i := rfl

/-- Determinant projection of `toGaloisTrace`. -/
@[simp]
theorem toGaloisTrace_detFrob (H : HeckeOperatorAlgebra 𝕋 ι) (i : ι) :
    (toGaloisTrace H).detFrob i = (H.normDeg i : 𝕋) * H.diamond i := rfl

/-- Quadratic Frobenius characteristic polynomial $X^2 - \mathrm{tr}_i X + \det_i \in
\mathbb{T}[X]$ at place `i`. -/
noncomputable def frobCharPoly (G : GaloisTraceAlgebra 𝕋 ι) (i : ι) : Polynomial 𝕋 :=
  Polynomial.X ^ 2 - Polynomial.C (G.traceFrob i) * Polynomial.X + Polynomial.C (G.detFrob i)

/-- Evaluating the Eichler--Shimura characteristic polynomial at $X = 1$ yields the negative of
the Eisenstein difference element: $P_i(1) = -\eta_i(H)$. -/
theorem eval_one_frobCharPoly (H : HeckeOperatorAlgebra 𝕋 ι) (i : ι) :
    (frobCharPoly (toGaloisTrace H) i).eval 1 = -H.eisensteinElt i := by
  simp only [frobCharPoly, toGaloisTrace_traceFrob, toGaloisTrace_detFrob,
    HeckeOperatorAlgebra.eisensteinElt, eisensteinElt, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Modulo an ideal `𝔪`, the reducible trace identity $1 + \overline{\det_i} =
\overline{\mathrm{tr}_i}$ holds if and only if `H.eisensteinElt i ∈ 𝔪`. -/
theorem quotient_one_add_detFrob_eq_traceFrob_iff
    (H : HeckeOperatorAlgebra 𝕋 ι) (𝔪 : Ideal 𝕋) (i : ι) :
    (1 : 𝕋 ⧸ 𝔪) + Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).detFrob i) =
      Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).traceFrob i) ↔ H.eisensteinElt i ∈ 𝔪 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [toGaloisTrace_detFrob, toGaloisTrace_traceFrob, HeckeOperatorAlgebra.eisensteinElt,
    eisensteinElt, map_sub, map_add, map_one, map_mul, map_natCast]
  exact ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩

/-- Quadratic evaluation form modulo `𝔪`: `(1 : 𝕋 ⧸ 𝔪) ^ 2 - tr * 1 + det = 0` holds if and only
if `H.eisensteinElt i ∈ 𝔪`. -/
theorem frobCharPoly_map_quotient_eval_one_eq_zero_iff
    (H : HeckeOperatorAlgebra 𝕋 ι) (𝔪 : Ideal 𝕋) (i : ι) :
    (1 : 𝕋 ⧸ 𝔪) ^ 2 - Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).traceFrob i) * 1 +
        Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).detFrob i) = 0 ↔
      H.eisensteinElt i ∈ 𝔪 := by
  rw [← quotient_one_add_detFrob_eq_traceFrob_iff H 𝔪 i]
  have hring :
      (1 : 𝕋 ⧸ 𝔪) ^ 2 - Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).traceFrob i) * 1 +
          Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).detFrob i) =
        ((1 : 𝕋 ⧸ 𝔪) + Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).detFrob i)) -
          Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).traceFrob i) := by
    ring
  rw [hring, sub_eq_zero]

/-- `1` is a root of the reduced Frobenius characteristic polynomial in `(𝕋 ⧸ 𝔪)[X]` if and only
if `H.eisensteinElt i ∈ 𝔪`. -/
theorem frobCharPoly_map_quotient_isRoot_one_iff
    (H : HeckeOperatorAlgebra 𝕋 ι) (𝔪 : Ideal 𝕋) (i : ι) :
    ((frobCharPoly (toGaloisTrace H) i).map (Ideal.Quotient.mk 𝔪)).IsRoot 1 ↔
      H.eisensteinElt i ∈ 𝔪 := by
  simp only [Polynomial.IsRoot.def, frobCharPoly, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  exact frobCharPoly_map_quotient_eval_one_eq_zero_iff H 𝔪 i

/-- Exact linear factorization of the reduced Frobenius characteristic polynomial:
$\overline{P_i}(X) = (X - 1)(X - \overline{\det_i})$ in $(\mathbb{T} / \mathfrak{m})[X]$ if and
only if $\eta_i(H) \in \mathfrak{m}$. -/
theorem frobCharPoly_map_quotient_eq_mul_linear_iff
    (H : HeckeOperatorAlgebra 𝕋 ι) (𝔪 : Ideal 𝕋) (i : ι) :
    (frobCharPoly (toGaloisTrace H) i).map (Ideal.Quotient.mk 𝔪) =
        (Polynomial.X - 1) *
          (Polynomial.X - Polynomial.C (Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).detFrob i))) ↔
      H.eisensteinElt i ∈ 𝔪 := by
  rw [← quotient_one_add_detFrob_eq_traceFrob_iff H 𝔪 i]
  constructor
  · intro hpoly
    have hval := congr_arg (fun p : Polynomial (𝕋 ⧸ 𝔪) ↦ p.eval 1) hpoly
    simp only [frobCharPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, sub_self, zero_mul] at hval
    have hring :
        (1 : 𝕋 ⧸ 𝔪) ^ 2 - Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).traceFrob i) * 1 +
            Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).detFrob i) =
          ((1 : 𝕋 ⧸ 𝔪) + Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).detFrob i)) -
            Ideal.Quotient.mk 𝔪 ((toGaloisTrace H).traceFrob i) := by
      ring
    rw [hring] at hval
    exact sub_eq_zero.mp hval
  · intro htr
    simp only [frobCharPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
    rw [← htr, Polynomial.C_add, Polynomial.C_1]
    ring

/-- A maximal ideal `𝔪` is Eisenstein if and only if `1` is a root of the reduced Frobenius
characteristic polynomial at every good place `i : ι`. -/
theorem isEisensteinIdeal_iff_forall_frobCharPoly_isRoot_one
    (H : HeckeOperatorAlgebra 𝕋 ι) {𝔪 : Ideal 𝕋} (h𝔪 : 𝔪.IsMaximal) :
    IsEisensteinIdeal H 𝔪 ↔
      ∀ i : ι, ((frobCharPoly (toGaloisTrace H) i).map (Ideal.Quotient.mk 𝔪)).IsRoot 1 := by
  simp only [IsEisensteinIdeal, eisensteinIdeal_le_iff, frobCharPoly_map_quotient_isRoot_one_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h𝔪, h⟩⟩

/-- A maximal ideal `𝔪` is non-Eisenstein if and only if at some good place `i : ι`, `1` fails to
be a root of the reduced Frobenius characteristic polynomial. -/
theorem isNonEisensteinMaximal_iff_exists_not_frobCharPoly_isRoot_one
    (H : HeckeOperatorAlgebra 𝕋 ι) {𝔪 : Ideal 𝕋} (h𝔪 : 𝔪.IsMaximal) :
    IsNonEisensteinMaximal H 𝔪 ↔
      ∃ i : ι, ¬ ((frobCharPoly (toGaloisTrace H) i).map (Ideal.Quotient.mk 𝔪)).IsRoot 1 := by
  rw [isNonEisensteinMaximal_iff H h𝔪]
  refine exists_congr fun i ↦ ?_
  rw [frobCharPoly_map_quotient_isRoot_one_iff]

end GaloisTraces

/-! ### 4. Eisenstein-Supported Modules, Permanence, and $\mathfrak{m}$-Torsion Structure -/

section EisensteinModules

variable {𝕋 : Type*} [CommRing 𝕋] {ι : Type*}

/-- A `𝕋`-module `E` is Eisenstein-annihilated by `H` if every good-place Eisenstein generator
`H.eisensteinElt i` acts as zero on `E`. -/
def IsEisensteinAnnihilated
    (H : HeckeOperatorAlgebra 𝕋 ι) (E : Type*) [AddCommGroup E] [Module 𝕋 E] : Prop :=
  ∀ (i : ι) (x : E), H.eisensteinElt i • x = 0

/-- A `𝕋`-module `E` is locally Eisenstein-nilpotent under `H` if for every place `i : ι` and
element `x : E`, some power `(H.eisensteinElt i ^ k)` annihilates `x`. -/
def IsLocallyEisensteinNilpotent
    (H : HeckeOperatorAlgebra 𝕋 ι) (E : Type*) [AddCommGroup E] [Module 𝕋 E] : Prop :=
  ∀ (i : ι) (x : E), ∃ k : ℕ, (H.eisensteinElt i ^ k) • x = 0

/-- The $\mathfrak{m}$-torsion submodule (or $\mathfrak{m}$-eigenspace)
$M[\mathfrak{m}] = \{x \in M \mid \forall t \in \mathfrak{m}, t \cdot x = 0\}$. -/
def maximalTorsion (𝔪 : Ideal 𝕋) (M : Type*) [AddCommGroup M] [Module 𝕋 M] : Submodule 𝕋 M where
  carrier := { x : M | ∀ t ∈ 𝔪, t • x = 0 }
  add_mem' hx hy t ht := by rw [smul_add, hx t ht, hy t ht, add_zero]
  zero_mem' t _ := smul_zero t
  smul_mem' r x hx t ht := by rw [smul_comm, hx t ht, smul_zero]

/-- Membership criterion for `maximalTorsion 𝔪 M`. -/
theorem mem_maximalTorsion_iff (𝔪 : Ideal 𝕋) {M : Type*} [AddCommGroup M] [Module 𝕋 M] {x : M} :
    x ∈ maximalTorsion 𝔪 M ↔ ∀ t ∈ 𝔪, t • x = 0 := Iff.rfl

/-- Canonical descended `(𝕋 ⧸ 𝔪)` scalar action on `maximalTorsion 𝔪 M`. -/
scoped instance instSMulQuotientMaximalTorsion (𝔪 : Ideal 𝕋)
    (M : Type*) [AddCommGroup M] [Module 𝕋 M] :
    SMul (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M) where
  smul q x :=
    Quotient.liftOn' q (fun r ↦ r • x) fun a b hab ↦ by
      apply Subtype.ext
      change a • x.1 = b • x.1
      have hmem : a - b ∈ 𝔪 := Ideal.Quotient.eq.mp (Quotient.sound' hab)
      have hsub : (a - b) • x.1 = 0 := x.2 (a - b) hmem
      rwa [sub_smul, sub_eq_zero] at hsub

/-- Canonical descended `(𝕋 ⧸ 𝔪)`-module structure on `maximalTorsion 𝔪 M`. -/
scoped instance instModuleQuotientMaximalTorsion (𝔪 : Ideal 𝕋)
    (M : Type*) [AddCommGroup M] [Module 𝕋 M] : Module (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M) where
  one_smul x := one_smul 𝕋 x
  mul_smul q₁ q₂ x := Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ ↦ mul_smul r₁ r₂ x
  smul_zero q := Quotient.inductionOn' q fun r ↦ smul_zero r
  smul_add q x y := Quotient.inductionOn' q fun r ↦ smul_add r x y
  add_smul q₁ q₂ x := Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ ↦ add_smul r₁ r₂ x
  zero_smul x := zero_smul 𝕋 x

/-- Scalar-tower compatibility between `𝕋` and `𝕋 ⧸ 𝔪` on `maximalTorsion 𝔪 M`. -/
scoped instance instIsScalarTowerQuotientMaximalTorsion (𝔪 : Ideal 𝕋)
    (M : Type*) [AddCommGroup M] [Module 𝕋 M] : IsScalarTower 𝕋 (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Restriction of a `𝕋`-linear map `δ : M₁ →ₗ[𝕋] M₂` to `maximalTorsion 𝔪`. -/
def maximalTorsionMap (𝔪 : Ideal 𝕋)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : M₁ →ₗ[𝕋] M₂) : maximalTorsion 𝔪 M₁ →ₗ[𝕋] maximalTorsion 𝔪 M₂ where
  toFun x := ⟨δ x.1, fun t ht ↦ by rw [← map_smul, x.2 t ht, map_zero]⟩
  map_add' x y := Subtype.ext (map_add δ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul δ r x.1)

/-- Residue-ring `(𝕋 ⧸ 𝔪)`-linear restriction of `δ : M₁ →ₗ[𝕋] M₂` to `maximalTorsion 𝔪`. -/
def maximalTorsionLinearMap (𝔪 : Ideal 𝕋)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : M₁ →ₗ[𝕋] M₂) : maximalTorsion 𝔪 M₁ →ₗ[𝕋 ⧸ 𝔪] maximalTorsion 𝔪 M₂ where
  toFun x := maximalTorsionMap 𝔪 δ x
  map_add' x y := map_add (maximalTorsionMap 𝔪 δ) x y
  map_smul' q x := Quotient.inductionOn' q fun r ↦ map_smul (maximalTorsionMap 𝔪 δ) r x

/-- Canonical `(𝕋 ⧸ 𝔪)`-linear equivalence `(M₁ × M₂)[𝔪] ≃ₗ[𝕋 ⧸ 𝔪] M₁[𝔪] × M₂[𝔪]`. -/
def maximalTorsionProdEquiv (𝔪 : Ideal 𝕋)
    (M₁ M₂ : Type*) [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂] :
    maximalTorsion 𝔪 (M₁ × M₂) ≃ₗ[𝕋 ⧸ 𝔪] maximalTorsion 𝔪 M₁ × maximalTorsion 𝔪 M₂ where
  toFun z := (⟨z.1.1, fun t ht ↦ congr_arg Prod.fst (z.2 t ht)⟩,
    ⟨z.1.2, fun t ht ↦ congr_arg Prod.snd (z.2 t ht)⟩)
  invFun p := ⟨(p.1.1, p.2.1), fun t ht ↦ Prod.ext (p.1.2 t ht) (p.2.2 t ht)⟩
  left_inv z := Subtype.ext (Prod.eta z.1)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_smul' q _ := Quotient.inductionOn' q fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Every Eisenstein-annihilated module is locally Eisenstein-nilpotent (with exponent `k = 1`). -/
theorem IsEisensteinAnnihilated.isLocallyEisensteinNilpotent
    {H : HeckeOperatorAlgebra 𝕋 ι} {E : Type*} [AddCommGroup E] [Module 𝕋 E]
    (hE : IsEisensteinAnnihilated H E) : IsLocallyEisensteinNilpotent H E :=
  fun i x ↦ ⟨1, (pow_one (H.eisensteinElt i)).symm ▸ hE i x⟩

/-- `IsEisensteinAnnihilated H E` holds if and only if `eisensteinIdeal H` is contained in the
module annihilator `Module.annihilator 𝕋 E`. -/
theorem isEisensteinAnnihilated_iff_eisensteinIdeal_le_annihilator
    (H : HeckeOperatorAlgebra 𝕋 ι) (E : Type*) [AddCommGroup E] [Module 𝕋 E] :
    IsEisensteinAnnihilated H E ↔ eisensteinIdeal H ≤ Module.annihilator 𝕋 E := by
  rw [eisensteinIdeal_le_iff]
  simp only [IsEisensteinAnnihilated, Module.mem_annihilator]

/-- Every subsingleton `𝕋`-module is Eisenstein-annihilated. -/
theorem isEisensteinAnnihilated_of_subsingleton
    (H : HeckeOperatorAlgebra 𝕋 ι) (E : Type*) [AddCommGroup E] [Module 𝕋 E] [Subsingleton E] :
    IsEisensteinAnnihilated H E := fun _ _ ↦ Subsingleton.elim _ _

/-- Every subsingleton `𝕋`-module is locally Eisenstein-nilpotent. -/
theorem isLocallyEisensteinNilpotent_of_subsingleton
    (H : HeckeOperatorAlgebra 𝕋 ι) (E : Type*) [AddCommGroup E] [Module 𝕋 E] [Subsingleton E] :
    IsLocallyEisensteinNilpotent H E :=
  (isEisensteinAnnihilated_of_subsingleton H E).isLocallyEisensteinNilpotent

/-- Submodules of Eisenstein-annihilated modules are Eisenstein-annihilated. -/
theorem IsEisensteinAnnihilated.submodule {H : HeckeOperatorAlgebra 𝕋 ι}
    {E : Type*} [AddCommGroup E] [Module 𝕋 E]
    (hE : IsEisensteinAnnihilated H E) (N : Submodule 𝕋 E) :
    IsEisensteinAnnihilated H N := fun i x ↦ Subtype.ext (hE i x.1)

/-- Submodules of locally Eisenstein-nilpotent modules are locally Eisenstein-nilpotent. -/
theorem IsLocallyEisensteinNilpotent.submodule {H : HeckeOperatorAlgebra 𝕋 ι}
    {E : Type*} [AddCommGroup E] [Module 𝕋 E]
    (hE : IsLocallyEisensteinNilpotent H E) (N : Submodule 𝕋 E) :
    IsLocallyEisensteinNilpotent H N :=
  fun i x ↦ let ⟨k, hk⟩ := hE i x.1
    ⟨k, Subtype.ext hk⟩

/-- Quotient modules of Eisenstein-annihilated modules are Eisenstein-annihilated. -/
theorem IsEisensteinAnnihilated.quotient {H : HeckeOperatorAlgebra 𝕋 ι}
    {E : Type*} [AddCommGroup E] [Module 𝕋 E]
    (hE : IsEisensteinAnnihilated H E) (N : Submodule 𝕋 E) :
    IsEisensteinAnnihilated H (E ⧸ N) := fun i q ↦
  Submodule.Quotient.induction_on N q fun x ↦ by
    rw [← Submodule.Quotient.mk_smul, hE i x, Submodule.Quotient.mk_zero]

/-- Quotient modules of locally Eisenstein-nilpotent modules are locally Eisenstein-nilpotent. -/
theorem IsLocallyEisensteinNilpotent.quotient {H : HeckeOperatorAlgebra 𝕋 ι}
    {E : Type*} [AddCommGroup E] [Module 𝕋 E]
    (hE : IsLocallyEisensteinNilpotent H E) (N : Submodule 𝕋 E) :
    IsLocallyEisensteinNilpotent H (E ⧸ N) := fun i q ↦
  Submodule.Quotient.induction_on N q fun x ↦ by
    rcases hE i x with ⟨k, hk⟩
    exact ⟨k, by rw [← Submodule.Quotient.mk_smul, hk, Submodule.Quotient.mk_zero]⟩

/-- Binary products of Eisenstein-annihilated modules are Eisenstein-annihilated. -/
theorem IsEisensteinAnnihilated.prod {H : HeckeOperatorAlgebra 𝕋 ι}
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module 𝕋 E₁] [AddCommGroup E₂] [Module 𝕋 E₂]
    (h₁ : IsEisensteinAnnihilated H E₁) (h₂ : IsEisensteinAnnihilated H E₂) :
    IsEisensteinAnnihilated H (E₁ × E₂) :=
  fun i p ↦ Prod.ext (h₁ i p.1) (h₂ i p.2)

/-- Binary products of locally Eisenstein-nilpotent modules are locally Eisenstein-nilpotent. -/
theorem IsLocallyEisensteinNilpotent.prod {H : HeckeOperatorAlgebra 𝕋 ι}
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module 𝕋 E₁] [AddCommGroup E₂] [Module 𝕋 E₂]
    (h₁ : IsLocallyEisensteinNilpotent H E₁) (h₂ : IsLocallyEisensteinNilpotent H E₂) :
    IsLocallyEisensteinNilpotent H (E₁ × E₂) := by
  intro i p
  rcases h₁ i p.1 with ⟨k₁, hk₁⟩
  rcases h₂ i p.2 with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂, Prod.ext ?_ ?_⟩
  · change (H.eisensteinElt i ^ (k₁ + k₂)) • p.1 = 0
    rw [pow_add, mul_comm, mul_smul, hk₁, smul_zero]
  · change (H.eisensteinElt i ^ (k₁ + k₂)) • p.2 = 0
    rw [pow_add, mul_smul, hk₂, smul_zero]

/-- Indexed products of Eisenstein-annihilated modules are Eisenstein-annihilated. -/
theorem IsEisensteinAnnihilated.pi {J : Type*} {H : HeckeOperatorAlgebra 𝕋 ι} {E : J → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module 𝕋 (E j)]
    (hE : ∀ j, IsEisensteinAnnihilated H (E j)) :
    IsEisensteinAnnihilated H (∀ j, E j) :=
  fun i f ↦ funext fun j ↦ hE j i (f j)

/-- Finite indexed products of locally Eisenstein-nilpotent modules are locally
Eisenstein-nilpotent. -/
theorem IsLocallyEisensteinNilpotent.pi {J : Type*} [Finite J]
    {H : HeckeOperatorAlgebra 𝕋 ι} {E : J → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module 𝕋 (E j)]
    (hE : ∀ j, IsLocallyEisensteinNilpotent H (E j)) :
    IsLocallyEisensteinNilpotent H (∀ j, E j) := by
  classical
  cases nonempty_fintype J
  intro i f
  choose k hk using fun j ↦ hE j i (f j)
  refine ⟨Finset.univ.sup k, funext fun j ↦ ?_⟩
  have hle : k j ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ j)
  have hsplit : Finset.univ.sup k = (Finset.univ.sup k - k j) + k j :=
    (Nat.sub_add_cancel hle).symm
  change (H.eisensteinElt i ^ Finset.univ.sup k) • f j = 0
  rw [hsplit, pow_add, mul_smul, hk j, smul_zero]

/-- Linear images of Eisenstein-annihilated modules are Eisenstein-annihilated. -/
theorem IsEisensteinAnnihilated.range {H : HeckeOperatorAlgebra 𝕋 ι}
    {E M : Type*} [AddCommGroup E] [Module 𝕋 E] [AddCommGroup M] [Module 𝕋 M]
    (hE : IsEisensteinAnnihilated H E) (f : E →ₗ[𝕋] M) :
    IsEisensteinAnnihilated H (LinearMap.range f) := by
  rintro i ⟨_, ⟨x, rfl⟩⟩
  refine Subtype.ext ?_
  change H.eisensteinElt i • f x = 0
  rw [← map_smul, hE i x, map_zero]

/-- Linear images of locally Eisenstein-nilpotent modules are locally Eisenstein-nilpotent. -/
theorem IsLocallyEisensteinNilpotent.range {H : HeckeOperatorAlgebra 𝕋 ι}
    {E M : Type*} [AddCommGroup E] [Module 𝕋 E] [AddCommGroup M] [Module 𝕋 M]
    (hE : IsLocallyEisensteinNilpotent H E) (f : E →ₗ[𝕋] M) :
    IsLocallyEisensteinNilpotent H (LinearMap.range f) := by
  rintro i ⟨_, ⟨x, rfl⟩⟩
  rcases hE i x with ⟨k, hk⟩
  refine ⟨k, Subtype.ext ?_⟩
  change (H.eisensteinElt i ^ k) • f x = 0
  rw [← map_smul, hk, map_zero]

/-- Surjective `𝕋`-linear images preserve `IsLocallyEisensteinNilpotent`. -/
theorem IsLocallyEisensteinNilpotent.of_surjective {H : HeckeOperatorAlgebra 𝕋 ι}
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module 𝕋 E₁] [AddCommGroup E₂] [Module 𝕋 E₂]
    (h₁ : IsLocallyEisensteinNilpotent H E₁) (f : E₁ →ₗ[𝕋] E₂) (hf : Function.Surjective f) :
    IsLocallyEisensteinNilpotent H E₂ := by
  intro i y
  rcases hf y with ⟨x, rfl⟩
  rcases h₁ i x with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← map_smul, hk, map_zero]

/-- Invariance of `IsLocallyEisensteinNilpotent` under `𝕋`-linear equivalences. -/
theorem IsLocallyEisensteinNilpotent.of_linearEquiv {H : HeckeOperatorAlgebra 𝕋 ι}
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module 𝕋 E₁] [AddCommGroup E₂] [Module 𝕋 E₂]
    (h₁ : IsLocallyEisensteinNilpotent H E₁) (e : E₁ ≃ₗ[𝕋] E₂) :
    IsLocallyEisensteinNilpotent H E₂ :=
  h₁.of_surjective e.toLinearMap e.surjective

/-- Extension permanence (dévissage): if `LinearMap.ker g ≤ LinearMap.range f` with both `E₁` and
`E₃` locally Eisenstein-nilpotent, then the middle module `E₂` is locally Eisenstein-nilpotent. -/
theorem isLocallyEisensteinNilpotent_of_exact {H : HeckeOperatorAlgebra 𝕋 ι}
    {E₁ E₂ E₃ : Type*} [AddCommGroup E₁] [Module 𝕋 E₁] [AddCommGroup E₂] [Module 𝕋 E₂]
    [AddCommGroup E₃] [Module 𝕋 E₃]
    (f : E₁ →ₗ[𝕋] E₂) (g : E₂ →ₗ[𝕋] E₃) (hex : LinearMap.ker g ≤ LinearMap.range f)
    (h₁ : IsLocallyEisensteinNilpotent H E₁) (h₃ : IsLocallyEisensteinNilpotent H E₃) :
    IsLocallyEisensteinNilpotent H E₂ := by
  intro i x
  rcases h₃ i (g x) with ⟨k₃, hk₃⟩
  have hmem : (H.eisensteinElt i ^ k₃) • x ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, map_smul, hk₃]
  rcases hex hmem with ⟨y, hy⟩
  rcases h₁ i y with ⟨k₁, hk₁⟩
  refine ⟨k₁ + k₃, ?_⟩
  rw [pow_add, mul_smul, ← hy, ← map_smul, hk₁, map_zero]

/-! ### 5. Main Localization Vanishing and Exactness-to-Injectivity Transfer -/

/-- Prime-ideal localization vanishing: if `E` is locally Eisenstein-nilpotent and a prime ideal
`𝔭` does not contain `eisensteinIdeal H`, then `LocalizedModule 𝔭.primeCompl E` is trivial. -/
theorem subsingleton_localizedModule_of_not_eisensteinIdeal_le
    (H : HeckeOperatorAlgebra 𝕋 ι) (E : Type*) [AddCommGroup E] [Module 𝕋 E]
    (hE : IsLocallyEisensteinNilpotent H E)
    (𝔭 : Ideal 𝕋) [𝔭.IsPrime] (h𝔭 : ¬ eisensteinIdeal H ≤ 𝔭) :
    Subsingleton (LocalizedModule 𝔭.primeCompl E) := by
  rw [eisensteinIdeal_le_iff, not_forall] at h𝔭
  rcases h𝔭 with ⟨i, hi⟩
  rw [LocalizedModule.subsingleton_iff]
  intro x
  rcases hE i x with ⟨k, hk⟩
  exact ⟨H.eisensteinElt i ^ k, Submonoid.pow_mem 𝔭.primeCompl hi k, hk⟩

/-- **Main Non-Eisenstein Localization Vanishing Theorem**: for any locally Eisenstein-nilpotent
`𝕋`-module `E` and any non-Eisenstein maximal ideal `𝔪`, the localized module
`LocalizedModule 𝔪.primeCompl E` is a `Subsingleton` (the zero module). -/
theorem subsingleton_localizedModule_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι) (E : Type*) [AddCommGroup E] [Module 𝕋 E]
    (hE : IsLocallyEisensteinNilpotent H E)
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Subsingleton (LocalizedModule 𝔪.primeCompl E) :=
  subsingleton_localizedModule_of_not_eisensteinIdeal_le H E hE 𝔪 h𝔪.2

/-- Elementwise formulation of `subsingleton_localizedModule_of_nonEisenstein`: every fraction in
`LocalizedModule 𝔪.primeCompl E` equals `0`. -/
theorem localizedModule_eq_zero_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι) {E : Type*} [AddCommGroup E] [Module 𝕋 E]
    (hE : IsLocallyEisensteinNilpotent H E)
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal H 𝔪)
    (z : LocalizedModule 𝔪.primeCompl E) : z = 0 :=
  let _ : Subsingleton (LocalizedModule 𝔪.primeCompl E) :=
    subsingleton_localizedModule_of_nonEisenstein H E hE 𝔪 h𝔪
  Subsingleton.elim z 0

/-- Specialization of `subsingleton_localizedModule_of_nonEisenstein` to Eisenstein-annihilated
modules. -/
theorem subsingleton_localizedModule_of_isEisensteinAnnihilated
    (H : HeckeOperatorAlgebra 𝕋 ι) (E : Type*) [AddCommGroup E] [Module 𝕋 E]
    (hE : IsEisensteinAnnihilated H E)
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Subsingleton (LocalizedModule 𝔪.primeCompl E) :=
  subsingleton_localizedModule_of_nonEisenstein H E hE.isLocallyEisensteinNilpotent 𝔪 h𝔪

/-- **Exactness-to-Injectivity Transfer on Non-Eisenstein Localizations**: if the kernel of a
`𝕋`-linear map `δ : M₁ →ₗ[𝕋] M₂` is locally Eisenstein-nilpotent, then `LocalizedModule.map
𝔪.primeCompl δ` is injective at every non-Eisenstein maximal ideal `𝔪`. -/
theorem localizedModule_map_injective_of_ker_eisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : M₁ →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Injective (LocalizedModule.map 𝔪.primeCompl δ) := by
  rcases (isNonEisensteinMaximal_iff H h𝔪.1).mp h𝔪 with ⟨i, hi⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  induction z using LocalizedModule.induction_on with
  | h x s =>
    rw [LinearMap.mem_ker, LocalizedModule.map_mk, ← LocalizedModule.zero_mk 1,
      LocalizedModule.mk_eq] at hz
    rcases hz with ⟨u, hu⟩
    have hudx : δ ((u : 𝕋) • x) = 0 := by
      rw [map_smul]
      simpa only [one_smul, smul_zero, Submonoid.smul_def] using hu
    rcases hker i ⟨(u : 𝕋) • x, LinearMap.mem_ker.mpr hudx⟩ with ⟨k, hk⟩
    have hkill : ((H.eisensteinElt i ^ k) * (u : 𝕋)) • x = 0 := by
      rw [mul_smul]
      exact congr_arg Subtype.val hk
    have hmem : (H.eisensteinElt i ^ k) * (u : 𝕋) ∈ 𝔪.primeCompl :=
      𝔪.primeCompl.mul_mem (Submonoid.pow_mem 𝔪.primeCompl hi k) u.2
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    refine ⟨⟨(H.eisensteinElt i ^ k) * (u : 𝕋), hmem⟩, ?_⟩
    simp only [one_smul, smul_zero, Submonoid.mk_smul, hkill]

/-- Three-term exactness version of `localizedModule_map_injective_of_ker_eisenstein`: if
`E →ₗ[𝕋] M₁ →ₗ[𝕋] M₂` satisfies `LinearMap.ker δ ≤ LinearMap.range f` with `E` locally
Eisenstein-nilpotent, then `LocalizedModule.map 𝔪.primeCompl δ` is injective at every
non-Eisenstein maximal ideal `𝔪`. -/
theorem localizedModule_map_injective_of_exact_eisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {E M₁ M₂ : Type*} [AddCommGroup E] [Module 𝕋 E]
    [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (f : E →ₗ[𝕋] M₁) (δ : M₁ →ₗ[𝕋] M₂) (hex : LinearMap.ker δ ≤ LinearMap.range f)
    (hE : IsLocallyEisensteinNilpotent H E)
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Injective (LocalizedModule.map 𝔪.primeCompl δ) := by
  have hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ) := by
    intro i x
    rcases hex x.2 with ⟨e, he⟩
    rcases hE i e with ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    change (H.eisensteinElt i ^ k) • x.1 = 0
    rw [← he, ← map_smul, hk, map_zero]
  exact localizedModule_map_injective_of_ker_eisenstein H δ hker 𝔪 h𝔪

/-- Dual cokernel surjectivity transfer: if `M₂ ⧸ LinearMap.range δ` is locally
Eisenstein-nilpotent, then `LocalizedModule.map 𝔪.primeCompl δ` is surjective at every
non-Eisenstein maximal ideal `𝔪`. -/
theorem localizedModule_map_surjective_of_coker_eisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : M₁ →ₗ[𝕋] M₂) (hcoker : IsLocallyEisensteinNilpotent H (M₂ ⧸ LinearMap.range δ))
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Surjective (LocalizedModule.map 𝔪.primeCompl δ) := by
  rw [LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker]
  exact subsingleton_localizedModule_of_nonEisenstein H (M₂ ⧸ LinearMap.range δ) hcoker 𝔪 h𝔪

/-- Full localization isomorphism criterion: if both `LinearMap.ker δ` and `M₂ ⧸ LinearMap.range δ`
are locally Eisenstein-nilpotent, then `LocalizedModule.map 𝔪.primeCompl δ` is bijective at every
non-Eisenstein maximal ideal `𝔪`. -/
theorem localizedModule_map_bijective_of_ker_coker_eisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : M₁ →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    (hcoker : IsLocallyEisensteinNilpotent H (M₂ ⧸ LinearMap.range δ))
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Bijective (LocalizedModule.map 𝔪.primeCompl δ) :=
  ⟨localizedModule_map_injective_of_ker_eisenstein H δ hker 𝔪 h𝔪,
    localizedModule_map_surjective_of_coker_eisenstein H δ hcoker 𝔪 h𝔪⟩

/-! ### 6. Bezout Coprimality, $\mathfrak{m}$-Torsion Injectivity, and Multiplicity Lower Bounds -/

/-- Prime-power Bezout coprimality for maximal ideals: if `𝔪` is maximal and `η ∉ 𝔪`, then for
every exponent `k : ℕ` there exist `b : 𝕋` and `m ∈ 𝔪` satisfying `b * η ^ k + m = 1`. -/
theorem exists_mul_pow_add_mem_eq_one_of_notMem_maximal
    {𝔪 : Ideal 𝕋} (h𝔪 : 𝔪.IsMaximal) {η : 𝕋} (hη : η ∉ 𝔪) (k : ℕ) :
    ∃ b : 𝕋, ∃ m ∈ 𝔪, b * η ^ k + m = 1 := by
  have hpow_notMem : η ^ k ∉ 𝔪 := fun hmem ↦ hη (h𝔪.isPrime.mem_of_pow_mem k hmem)
  have htop : Ideal.span {η ^ k} ⊔ 𝔪 = ⊤ := by
    by_contra hne
    have heq : 𝔪 = Ideal.span {η ^ k} ⊔ 𝔪 := h𝔪.eq_of_le hne le_sup_right
    apply hpow_notMem
    rw [heq]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hone : (1 : 𝕋) ∈ Ideal.span {η ^ k} ⊔ 𝔪 := by
    rw [htop]
    trivial
  rcases Submodule.mem_sup.mp hone with ⟨y, hy, m, hm, hym⟩
  rcases Ideal.mem_span_singleton.mp hy with ⟨b, rfl⟩
  refine ⟨b, m, hm, ?_⟩
  rw [mul_comm, hym]

/-- At any non-Eisenstein maximal ideal `𝔪`, the $\mathfrak{m}$-torsion submodule of any locally
Eisenstein-nilpotent `𝕋`-module `E` vanishes identically. -/
theorem maximalTorsion_eq_bot_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι) (E : Type*) [AddCommGroup E] [Module 𝕋 E]
    (hE : IsLocallyEisensteinNilpotent H E) {𝔪 : Ideal 𝕋} (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    maximalTorsion 𝔪 E = ⊥ := by
  rcases (isNonEisensteinMaximal_iff H h𝔪.1).mp h𝔪 with ⟨i, hi⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  rcases hE i x with ⟨k, hk⟩
  rcases exists_mul_pow_add_mem_eq_one_of_notMem_maximal h𝔪.1 hi k with ⟨b, m, hm, hbm⟩
  calc
    x = (1 : 𝕋) • x := (one_smul 𝕋 x).symm
    _ = (b * H.eisensteinElt i ^ k + m) • x := by rw [hbm]
    _ = b • ((H.eisensteinElt i ^ k) • x) + m • x := by rw [add_smul, mul_smul]
    _ = 0 := by rw [hk, smul_zero, hx m hm, add_zero]

/-- Elementwise flatness-free $\mathfrak{m}$-torsion injectivity: if `LinearMap.ker δ` is locally
Eisenstein-nilpotent and `𝔪` is non-Eisenstein maximal, then every `x ∈ maximalTorsion 𝔪 M₁` in
`ker δ` equals `0`. -/
theorem eq_zero_on_maximalTorsion_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : M₁ →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    {𝔪 : Ideal 𝕋} (h𝔪 : IsNonEisensteinMaximal H 𝔪)
    {x : M₁} (hx : x ∈ maximalTorsion 𝔪 M₁) (hδx : δ x = 0) : x = 0 := by
  have hxker : (⟨x, LinearMap.mem_ker.mpr hδx⟩ : LinearMap.ker δ) ∈
      maximalTorsion 𝔪 (LinearMap.ker δ) :=
    fun t ht ↦ Subtype.ext (hx t ht)
  rw [maximalTorsion_eq_bot_of_nonEisenstein H (LinearMap.ker δ) hker h𝔪,
    Submodule.mem_bot] at hxker
  exact congr_arg Subtype.val hxker

/-- **Flatness-Free $\mathfrak{m}$-Torsion Injectivity Theorem**: for any `𝕋`-linear map `δ` with
locally Eisenstein-nilpotent kernel and any non-Eisenstein maximal ideal `𝔪`, the restricted map
`maximalTorsionMap 𝔪 δ : M₁[𝔪] →ₗ[𝕋] M₂[𝔪]` is injective. -/
theorem injective_on_maximalTorsion_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : M₁ →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    {𝔪 : Ideal 𝕋} (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Injective (maximalTorsionMap 𝔪 δ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x, hx⟩ hzero
  have hδx : δ x = 0 := congr_arg Subtype.val (LinearMap.mem_ker.mp hzero)
  exact Subtype.ext (eq_zero_on_maximalTorsion_of_nonEisenstein H δ hker h𝔪 hx hδx)

/-- Residue-field `(𝕋 ⧸ 𝔪)`-linear form of `injective_on_maximalTorsion_of_nonEisenstein`. -/
theorem injective_maximalTorsionLinearMap_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : M₁ →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    {𝔪 : Ideal 𝕋} (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Injective (maximalTorsionLinearMap 𝔪 δ) :=
  injective_on_maximalTorsion_of_nonEisenstein H δ hker h𝔪

/-- Three-term exact sequence form of `injective_on_maximalTorsion_of_nonEisenstein`. -/
theorem injective_on_maximalTorsion_of_exact_eisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {E M₁ M₂ : Type*} [AddCommGroup E] [Module 𝕋 E]
    [AddCommGroup M₁] [Module 𝕋 M₁] [AddCommGroup M₂] [Module 𝕋 M₂]
    (f : E →ₗ[𝕋] M₁) (δ : M₁ →ₗ[𝕋] M₂) (hex : LinearMap.ker δ ≤ LinearMap.range f)
    (hE : IsLocallyEisensteinNilpotent H E) {𝔪 : Ideal 𝕋} (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Injective (maximalTorsionMap 𝔪 δ) := by
  have hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ) := by
    intro i x
    rcases hex x.2 with ⟨e, he⟩
    rcases hE i e with ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    change (H.eisensteinElt i ^ k) • x.1 = 0
    rw [← he, ← map_smul, hk, map_zero]
  exact injective_on_maximalTorsion_of_nonEisenstein H δ hker h𝔪

/-- Injectivity of the composite `(𝕋 ⧸ 𝔪)`-linear double-degeneracy embedding
`M[𝔪] × M[𝔪] →ₗ[𝕋 ⧸ 𝔪] M₂[𝔪]` at any non-Eisenstein maximal ideal `𝔪`. -/
theorem injective_prod_maximalTorsion_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M M₂ : Type*} [AddCommGroup M] [Module 𝕋 M] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : (M × M) →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    {𝔪 : Ideal 𝕋} (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Injective
      ((maximalTorsionLinearMap 𝔪 δ).comp (maximalTorsionProdEquiv 𝔪 M M).symm.toLinearMap) :=
  (injective_maximalTorsionLinearMap_of_nonEisenstein H δ hker h𝔪).comp
    (maximalTorsionProdEquiv 𝔪 M M).symm.injective

/-- **Cardinal Multiplicity Lower Bound**: for any double-degeneracy map `δ : M × M →ₗ[𝕋] M₂`
with locally Eisenstein-nilpotent kernel and any non-Eisenstein maximal ideal `𝔪`, the
`(𝕋 ⧸ 𝔪)`-vector-space ranks satisfy `2 * rank (M[𝔪]) ≤ rank (M₂[𝔪])`. -/
theorem two_mul_rank_maximalTorsion_le_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M M₂ : Type v} [AddCommGroup M] [Module 𝕋 M] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : (M × M) →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    (𝔪 : Ideal 𝕋) [𝔪.IsMaximal] (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    (2 : Cardinal.{v}) * Module.rank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M) ≤
      Module.rank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M₂) := by
  let _ : Field (𝕋 ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let Φ : (maximalTorsion 𝔪 M × maximalTorsion 𝔪 M) →ₗ[𝕋 ⧸ 𝔪] maximalTorsion 𝔪 M₂ :=
    (maximalTorsionLinearMap 𝔪 δ).comp (maximalTorsionProdEquiv 𝔪 M M).symm.toLinearMap
  have hinj : Function.Injective Φ :=
    injective_prod_maximalTorsion_of_nonEisenstein H δ hker h𝔪
  have hle := LinearMap.rank_le_of_injective Φ hinj
  rw [rank_prod'] at hle
  rw [two_mul]
  exact hle

/-- **Finite-Dimensional Multiplicity Lower Bound**: if `M₂[𝔪]` is finite-dimensional over the
residue field `𝕋 ⧸ 𝔪`, then `2 * finrank (𝕋 ⧸ 𝔪) (M[𝔪]) ≤ finrank (𝕋 ⧸ 𝔪) (M₂[𝔪])`. -/
theorem two_mul_finrank_maximalTorsion_le_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M M₂ : Type*} [AddCommGroup M] [Module 𝕋 M] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : (M × M) →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    (𝔪 : Ideal 𝕋) [𝔪.IsMaximal] (h𝔪 : IsNonEisensteinMaximal H 𝔪)
    [Module.Finite (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M₂)] :
    2 * Module.finrank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M) ≤
      Module.finrank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M₂) := by
  let _ : Field (𝕋 ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let Φ : (maximalTorsion 𝔪 M × maximalTorsion 𝔪 M) →ₗ[𝕋 ⧸ 𝔪] maximalTorsion 𝔪 M₂ :=
    (maximalTorsionLinearMap 𝔪 δ).comp (maximalTorsionProdEquiv 𝔪 M M).symm.toLinearMap
  have hinj : Function.Injective Φ :=
    injective_prod_maximalTorsion_of_nonEisenstein H δ hker h𝔪
  have _ : Module.Finite (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M × maximalTorsion 𝔪 M) :=
    Module.Finite.of_injective Φ hinj
  have _ : Module.Finite (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M) :=
    Module.Finite.of_injective
      (LinearMap.inl (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M) (maximalTorsion 𝔪 M))
      LinearMap.inl_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, ← two_mul] at hle
  exact hle

/-- Non-multiplicity-one consequence of Ihara injectivity: if `0 < finrank (𝕋 ⧸ 𝔪) (M[𝔪])` at a
non-Eisenstein maximal ideal `𝔪`, then `2 ≤ finrank (𝕋 ⧸ 𝔪) (M₂[𝔪])`. -/
theorem two_le_finrank_maximalTorsion_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M M₂ : Type*} [AddCommGroup M] [Module 𝕋 M] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : (M × M) →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    (𝔪 : Ideal 𝕋) [𝔪.IsMaximal] (h𝔪 : IsNonEisensteinMaximal H 𝔪)
    [Module.Finite (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M₂)]
    (hpos : 0 < Module.finrank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M)) :
    2 ≤ Module.finrank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 M₂) := by
  have hbound := two_mul_finrank_maximalTorsion_le_of_nonEisenstein H δ hker 𝔪 h𝔪
  omega

/-- Finite-cardinality form of the double-degeneracy bound: if `maximalTorsion 𝔪 M₂` is finite,
then `Nat.card (maximalTorsion 𝔪 M) ^ 2 ≤ Nat.card (maximalTorsion 𝔪 M₂)`. -/
theorem natCard_sq_maximalTorsion_le_of_nonEisenstein
    (H : HeckeOperatorAlgebra 𝕋 ι)
    {M M₂ : Type*} [AddCommGroup M] [Module 𝕋 M] [AddCommGroup M₂] [Module 𝕋 M₂]
    (δ : (M × M) →ₗ[𝕋] M₂) (hker : IsLocallyEisensteinNilpotent H (LinearMap.ker δ))
    {𝔪 : Ideal 𝕋} (h𝔪 : IsNonEisensteinMaximal H 𝔪)
    [Finite (maximalTorsion 𝔪 M₂)] :
    Nat.card (maximalTorsion 𝔪 M) ^ 2 ≤ Nat.card (maximalTorsion 𝔪 M₂) := by
  have hinj := injective_prod_maximalTorsion_of_nonEisenstein H δ hker h𝔪
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, ← sq] at hcard
  exact hcard

end EisensteinModules

/-! ### 7. Concrete Classical Producers and Mazur's Level-$11$ Congruence Hecke Algebra -/

/-- Congruence fiber-product subring $\mathcal{R}_d = \{(x, y) \in \mathbb{Z} \times \mathbb{Z}
\mid d \mid (x - y)\}$ modeling integral Hecke algebras of congruent Eisenstein and cusp forms. -/
def eisensteinCuspSubring (d : ℕ) : Subring (ℤ × ℤ) where
  carrier := { p : ℤ × ℤ | (d : ℤ) ∣ (p.1 - p.2) }
  mul_mem' {a b} ha hb := by
    change (d : ℤ) ∣ (a.1 * b.1 - a.2 * b.2)
    have hsplit : a.1 * b.1 - a.2 * b.2 = (a.1 - a.2) * b.1 + a.2 * (b.1 - b.2) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ha b.1) (dvd_mul_of_dvd_right hb a.2)
  one_mem' := ⟨0, (mul_zero (d : ℤ)).symm⟩
  add_mem' {a b} ha hb := by
    change (d : ℤ) ∣ ((a.1 + b.1) - (a.2 + b.2))
    have hsplit : (a.1 + b.1) - (a.2 + b.2) = (a.1 - a.2) + (b.1 - b.2) := by ring
    rw [hsplit]
    exact dvd_add ha hb
  zero_mem' := ⟨0, (mul_zero (d : ℤ)).symm⟩
  neg_mem' {a} ha := by
    change (d : ℤ) ∣ (-a.1 - -a.2)
    have hsplit : -a.1 - -a.2 = -(a.1 - a.2) := by ring
    rw [hsplit]
    exact dvd_neg.mpr ha

/-- Carrier commutative ring of `eisensteinCuspSubring d`. At $d = 5$, `EisensteinCuspRing 5` is
Mazur's integral weight-$2$ Hecke algebra on $\Gamma_0(11)$. -/
abbrev EisensteinCuspRing (d : ℕ) : Type :=
  eisensteinCuspSubring d

/-- First-coordinate (Eisenstein eigenvalue) ring homomorphism $\pi_{\mathrm{eis}} :
\mathcal{R}_d \to \mathbb{Z}$. -/
def eisCoordHom (d : ℕ) : EisensteinCuspRing d →+* ℤ :=
  (RingHom.fst ℤ ℤ).comp (eisensteinCuspSubring d).subtype

/-- Second-coordinate (cuspidal eigenvalue) ring homomorphism $\pi_{\mathrm{cusp}} :
\mathcal{R}_d \to \mathbb{Z}$. -/
def cuspCoordHom (d : ℕ) : EisensteinCuspRing d →+* ℤ :=
  (RingHom.snd ℤ ℤ).comp (eisensteinCuspSubring d).subtype

/-- The first four good primes $p \in \{2, 3, 5, 7\}$ away from prime level $N = 11$. -/
inductive Level11Prime : Type
  | p2
  | p3
  | p5
  | p7

/-- Underlying prime number $p \in \{2, 3, 5, 7\}$ of a `Level11Prime` index. -/
def Level11Prime.primeVal : Level11Prime → ℕ
  | .p2 => 2
  | .p3 => 3
  | .p5 => 5
  | .p7 => 7

/-- Classical Hecke eigenvalue $a_p(f_{11}) \in \{-2, -1, 1, -2\}$ of the unique normalized
weight-$2$ newform $f_{11}(\tau) = q \prod_{n \ge 1} (1 - q^n)^2 (1 - q^{11n})^2$ on
$\Gamma_0(11)$ at $p \in \{2, 3, 5, 7\}$. -/
def Level11Prime.cuspAp : Level11Prime → ℤ
  | .p2 => -2
  | .p3 => -1
  | .p5 => 1
  | .p7 => -2

/-- Good-prime Hecke operator $T_p = (p + 1, a_p(f_{11})) \in \mathcal{R}_5$, witnessing Mazur's
Ramanujan-type mod-$5$ congruence $a_p(f_{11}) \equiv p + 1 \pmod{5}$. -/
def level11HeckeOp (q : Level11Prime) : EisensteinCuspRing 5 :=
  ⟨((q.primeVal + 1 : ℕ), q.cuspAp), by
    cases q with
    | p2 => exact ⟨1, by decide⟩
    | p3 => exact ⟨1, by decide⟩
    | p5 => exact ⟨1, by decide⟩
    | p7 => exact ⟨2, by decide⟩⟩

/-- Producer 1 (`level11HeckeSystem`): Mazur's classical weight-$2$, level-$N = 11$ Hecke system
over `EisensteinCuspRing 5`. -/
def level11HeckeSystem : HeckeOperatorAlgebra (EisensteinCuspRing 5) Level11Prime :=
  ofTrivialDiamond level11HeckeOp Level11Prime.primeVal

/-- Associated Eichler--Shimura Galois trace system on $\Gamma_0(11)$. -/
def level11GaloisTrace : GaloisTraceAlgebra (EisensteinCuspRing 5) Level11Prime :=
  toGaloisTrace level11HeckeSystem

/-- Mod-$3$ cuspidal reduction $\mathcal{R}_5 \to \mathbb{Z} / 3\mathbb{Z}$ sending $(x, y)
\mapsto y \bmod 3$. -/
def level11CuspMod3Hom : EisensteinCuspRing 5 →+* ZMod 3 :=
  (Int.castRingHom (ZMod 3)).comp (cuspCoordHom 5)

/-- The cuspidal maximal ideal $\mathfrak{m}_3 = \{(x, y) \in \mathcal{R}_5 \mid 3 \mid y\}$
attached to $f_{11} \bmod 3$. -/
def level11CuspMaximal3 : Ideal (EisensteinCuspRing 5) :=
  RingHom.ker level11CuspMod3Hom

/-- Mod-$5$ Eisenstein congruence reduction $\mathcal{R}_5 \to \mathbb{Z} / 5\mathbb{Z}$ sending
$(x, y) \mapsto x \equiv y \pmod 5$. -/
def level11Mod5Hom : EisensteinCuspRing 5 →+* ZMod 5 :=
  (Int.castRingHom (ZMod 5)).comp (eisCoordHom 5)

/-- Mazur's $\ell = 5$ Eisenstein maximal ideal $\mathfrak{m}_5 = \ker(\text{mod } 5) \subset
\mathcal{R}_5$ on $\Gamma_0(11)$. -/
def level11EisensteinMaximal5 : Ideal (EisensteinCuspRing 5) :=
  RingHom.ker level11Mod5Hom

/-- One-dimensional mod-$5$ Eisenstein boundary module $B_5 = \mathcal{R}_5 / \mathfrak{m}_5
\simeq \mathbb{Z} / 5\mathbb{Z}$. -/
abbrev Level11Boundary5 : Type :=
  EisensteinCuspRing 5 ⧸ level11EisensteinMaximal5

/-- Producer 2a (`intScalarHeckeSystem`): constant scalar Hecke system over `ℤ` with $T_\ast = c$
and norm degree $q_\ast = r$. -/
def intScalarHeckeSystem (c : ℤ) (r : ℕ) : HeckeOperatorAlgebra ℤ PUnit :=
  ofTrivialDiamond (fun _ ↦ c) (fun _ ↦ r)

/-- Producer 2b (`polyUniversalHeckeSystem`): universal single-operator polynomial Hecke system
over `ℤ[X]` with $T_\ast = X$ and norm degree $q_\ast = r$ ($\eta_\ast = X - (r + 1)$). -/
noncomputable def polyUniversalHeckeSystem (r : ℕ) : HeckeOperatorAlgebra (Polynomial ℤ) PUnit :=
  ofTrivialDiamond (fun _ ↦ Polynomial.X) (fun _ ↦ r)

/-- Associated universal Galois trace system over `ℤ[X]`. -/
noncomputable def polyUniversalGaloisTrace (r : ℕ) : GaloisTraceAlgebra (Polynomial ℤ) PUnit :=
  toGaloisTrace (polyUniversalHeckeSystem r)

/-- Rank-$2$ generalized Eisenstein Jordan-block module $\mathbb{Z}[X] / ((X - 3)^2)$ under
`polyUniversalHeckeSystem 2`. -/
abbrev PolyEisensteinJordan2 : Type :=
  Polynomial ℤ ⧸ Ideal.span {(Polynomial.X - 3 : Polynomial ℤ) ^ 2}

/-! ### 8. Level-$11$ Non-Eisenstein Vanishing, $\ell = 5$ Sharpness, and Jordan Blocks -/

/-- Explicit evaluation of `level11HeckeSystem.eisensteinElt .p2` as `(0, -5)`. -/
private theorem level11_eisensteinElt_p2 :
    level11HeckeSystem.eisensteinElt .p2 = ⟨(0, -5), ⟨1, by decide⟩⟩ :=
  Subtype.ext (Prod.ext rfl rfl)

/-- Exact structural identification of Mazur's Eisenstein ideal on $\Gamma_0(11)$:
$\mathcal{I}_{\mathrm{Eis}}(H_{11}) = \ker(\pi_{\mathrm{eis}}) = \{(0, 5k) \mid k \in
\mathbb{Z}\}$. -/
theorem eisensteinIdeal_level11HeckeSystem_eq_ker_eisCoord :
    eisensteinIdeal level11HeckeSystem = RingHom.ker (eisCoordHom 5) := by
  apply le_antisymm
  · rw [eisensteinIdeal_le_iff]
    intro q
    rw [RingHom.mem_ker]
    cases q with
    | p2 => rfl
    | p3 => rfl
    | p5 => rfl
    | p7 => rfl
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hx1 : x.1.1 = 0 := hx
    have hdvd : (5 : ℤ) ∣ (x.1.1 - x.1.2) := x.2
    rw [hx1, zero_sub, dvd_neg] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have hmul : (-k : EisensteinCuspRing 5) * level11HeckeSystem.eisensteinElt .p2 = x := by
      rw [level11_eisensteinElt_p2]
      ext
      · change (-k) * (0 : ℤ) = x.1.1
        rw [mul_zero, hx1]
      · change (-k) * (-5 : ℤ) = x.1.2
        linarith
    rw [← hmul]
    exact Ideal.mul_mem_left _ _ (eisensteinElt_mem_eisensteinIdeal level11HeckeSystem .p2)

/-- Surjectivity helper for `level11CuspMod3Hom`. -/
private theorem level11CuspMod3Hom_surjective : Function.Surjective level11CuspMod3Hom := by
  intro z
  refine ⟨(z.val : EisensteinCuspRing 5), ?_⟩
  change ((z.val : ℤ) : ZMod 3) = z
  simp

/-- Maximality of the $\ell = 3$ cuspidal ideal `level11CuspMaximal3`. -/
theorem isMaximal_level11CuspMaximal3 : level11CuspMaximal3.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective level11CuspMod3Hom level11CuspMod3Hom_surjective

/-- Scoped `IsMaximal` instance for `level11CuspMaximal3`. -/
scoped instance instIsMaximalLevel11CuspMaximal3 : level11CuspMaximal3.IsMaximal :=
  isMaximal_level11CuspMaximal3

/-- **Concrete Non-Eisenstein Witness 1 ($\ell = 3$ on $\Gamma_0(11)$)**: the mod-$3$ cuspidal
ideal $\mathfrak{m}_3$ of $f_{11}$ is non-Eisenstein (`a₂ - 3 = -5 ≢ 0 (mod 3)`). -/
theorem isNonEisensteinMaximal_level11CuspMaximal3 :
    IsNonEisensteinMaximal level11HeckeSystem level11CuspMaximal3 := by
  rw [isNonEisensteinMaximal_iff level11HeckeSystem isMaximal_level11CuspMaximal3]
  refine ⟨.p2, ?_⟩
  rw [level11CuspMaximal3, RingHom.mem_ker, level11_eisensteinElt_p2]
  change ((-5 : ℤ) : ZMod 3) ≠ 0
  decide

/-- Consequently, every `EisensteinCuspRing 5`-linear map with locally Eisenstein-nilpotent kernel
is injective on $\mathfrak{m}_3$-torsion. -/
theorem level11CuspMaximal3_torsion_injective
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (EisensteinCuspRing 5) M₁]
    [AddCommGroup M₂] [Module (EisensteinCuspRing 5) M₂]
    (δ : M₁ →ₗ[EisensteinCuspRing 5] M₂)
    (hker : IsLocallyEisensteinNilpotent level11HeckeSystem (LinearMap.ker δ)) :
    Function.Injective (maximalTorsionMap level11CuspMaximal3 δ) :=
  injective_on_maximalTorsion_of_nonEisenstein level11HeckeSystem δ hker
    isNonEisensteinMaximal_level11CuspMaximal3

/-- Explicit coordinate characterization of Mazur's $\ell = 5$ ideal:
$\mathfrak{m}_5 = \{(x, y) \in \mathcal{R}_5 \mid 5 \mid x \land 5 \mid y\}$. -/
theorem mem_level11EisensteinMaximal5_iff (x : EisensteinCuspRing 5) :
    x ∈ level11EisensteinMaximal5 ↔ (5 : ℤ) ∣ x.1.1 ∧ (5 : ℤ) ∣ x.1.2 := by
  rw [level11EisensteinMaximal5, RingHom.mem_ker]
  change ((x.1.1 : ℤ) : ZMod 5) = 0 ↔ (5 : ℤ) ∣ x.1.1 ∧ (5 : ℤ) ∣ x.1.2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun h1 ↦ ⟨h1, ?_⟩, fun h ↦ h.1⟩
  have hsub : (5 : ℤ) ∣ (x.1.1 - x.1.2) := x.2
  have heq : x.1.2 = x.1.1 - (x.1.1 - x.1.2) := by ring
  rw [heq]
  exact dvd_sub h1 hsub

/-- Local `Fact (Nat.Prime 5)` instance enabling the residue field structure on `ZMod 5`. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) :=
  ⟨Nat.prime_five⟩

/-- Surjectivity helper for `level11Mod5Hom`. -/
private theorem level11Mod5Hom_surjective : Function.Surjective level11Mod5Hom := by
  intro z
  refine ⟨(z.val : EisensteinCuspRing 5), ?_⟩
  change ((z.val : ℤ) : ZMod 5) = z
  simp

/-- Maximality of Mazur's $\ell = 5$ congruence ideal `level11EisensteinMaximal5`. -/
theorem isMaximal_level11EisensteinMaximal5 : level11EisensteinMaximal5.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective level11Mod5Hom level11Mod5Hom_surjective

/-- Scoped `IsMaximal` instance for `level11EisensteinMaximal5`. -/
scoped instance instIsMaximalLevel11EisensteinMaximal5 : level11EisensteinMaximal5.IsMaximal :=
  isMaximal_level11EisensteinMaximal5

/-- **Concrete Eisenstein Witness 1 ($\ell = 5$ Mazur Ideal on $\Gamma_0(11)$)**:
`level11EisensteinMaximal5` is an Eisenstein maximal ideal of `level11HeckeSystem`. -/
theorem isEisensteinIdeal_level11EisensteinMaximal5 :
    IsEisensteinIdeal level11HeckeSystem level11EisensteinMaximal5 := by
  refine ⟨isMaximal_level11EisensteinMaximal5, ?_⟩
  rw [eisensteinIdeal_level11HeckeSystem_eq_ker_eisCoord]
  intro x hx
  rw [RingHom.mem_ker] at hx
  rw [level11EisensteinMaximal5, RingHom.mem_ker, level11Mod5Hom, RingHom.comp_apply, hx, map_zero]

/-- `level11EisensteinMaximal5` is NOT a non-Eisenstein maximal ideal. -/
theorem not_isNonEisensteinMaximal_level11EisensteinMaximal5 :
    ¬ IsNonEisensteinMaximal level11HeckeSystem level11EisensteinMaximal5 := fun h ↦
  not_isEisensteinIdeal_and_isNonEisensteinMaximal level11HeckeSystem level11EisensteinMaximal5
    ⟨isEisensteinIdeal_level11EisensteinMaximal5, h⟩

/-- The mod-$5$ boundary module `Level11Boundary5` is Eisenstein-annihilated under
`level11HeckeSystem`. -/
theorem isEisensteinAnnihilated_level11Boundary5 :
    IsEisensteinAnnihilated level11HeckeSystem Level11Boundary5 := by
  rw [isEisensteinAnnihilated_iff_eisensteinIdeal_le_annihilator]
  intro t ht
  rw [Module.mem_annihilator]
  intro q
  refine Submodule.Quotient.induction_on level11EisensteinMaximal5 q fun r ↦ ?_
  have ht5 : t ∈ level11EisensteinMaximal5 :=
    isEisensteinIdeal_level11EisensteinMaximal5.2 ht
  change Ideal.Quotient.mk level11EisensteinMaximal5 (t * r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right r level11EisensteinMaximal5 ht5

/-- `Level11Boundary5` is locally Eisenstein-nilpotent under `level11HeckeSystem`. -/
theorem isLocallyEisensteinNilpotent_level11Boundary5 :
    IsLocallyEisensteinNilpotent level11HeckeSystem Level11Boundary5 :=
  isEisensteinAnnihilated_level11Boundary5.isLocallyEisensteinNilpotent

/-- **Sharpness of Non-Eisenstein Vanishing ($\ell = 5$ on $\Gamma_0(11)$)**: localizing the
Eisenstein-annihilated boundary module `Level11Boundary5` at Mazur's Eisenstein ideal
`level11EisensteinMaximal5` does NOT vanish! -/
theorem not_subsingleton_localizedModule_level11Boundary5 :
    ¬ Subsingleton
      (LocalizedModule level11EisensteinMaximal5.primeCompl Level11Boundary5) := by
  rw [LocalizedModule.subsingleton_iff]
  intro hall
  rcases hall (1 : Level11Boundary5) with ⟨s, hs, hkill⟩
  rw [Algebra.smul_def, mul_one] at hkill
  exact hs (Ideal.Quotient.eq_zero_iff_mem.mp hkill)

/-- Explicit second-coordinate cuspidal projection $\delta_5 : B_5 \times B_5 \to B_5$ on
$\Gamma_0(11)$ mod $5$ whose kernel $B_5 \times \{0\}$ is $1$-dimensional Eisenstein. -/
def level11SharpnessMap :
    (Level11Boundary5 × Level11Boundary5) →ₗ[EisensteinCuspRing 5] Level11Boundary5 :=
  LinearMap.snd (EisensteinCuspRing 5) Level11Boundary5 Level11Boundary5

/-- The kernel of `level11SharpnessMap` is Eisenstein-annihilated under `level11HeckeSystem`. -/
theorem isEisensteinAnnihilated_ker_level11SharpnessMap :
    IsEisensteinAnnihilated level11HeckeSystem (LinearMap.ker level11SharpnessMap) :=
  fun q x ↦ Subtype.ext (Prod.ext (isEisensteinAnnihilated_level11Boundary5 q x.1.1)
    (isEisensteinAnnihilated_level11Boundary5 q x.1.2))

/-- Nonzero witness helper: `(1 : Level11Boundary5) ≠ 0`. -/
private theorem one_ne_zero_level11Boundary5 : (1 : Level11Boundary5) ≠ 0 := fun h10 ↦
  isMaximal_level11EisensteinMaximal5.ne_top (Ideal.eq_top_of_isUnit_mem level11EisensteinMaximal5
    (Ideal.Quotient.eq_zero_iff_mem.mp h10) isUnit_one)

/-- **Sharpness of $\mathfrak{m}$-Torsion Injectivity ($\ell = 5$ on $\Gamma_0(11)$)**: although
`ker level11SharpnessMap` is Eisenstein-annihilated, `maximalTorsionMap level11EisensteinMaximal5
level11SharpnessMap` is NOT injective because `level11EisensteinMaximal5` is Eisenstein. -/
theorem not_injective_maximalTorsion_level11SharpnessMap :
    ¬ Function.Injective
      (maximalTorsionMap level11EisensteinMaximal5 level11SharpnessMap) := by
  intro hinj
  have hv_mem : ((1 : Level11Boundary5), (0 : Level11Boundary5)) ∈
      maximalTorsion level11EisensteinMaximal5 (Level11Boundary5 × Level11Boundary5) := by
    intro t ht
    refine Prod.ext ?_ (smul_zero t)
    change Ideal.Quotient.mk level11EisensteinMaximal5 t * 1 = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact ht
  have hmap : maximalTorsionMap level11EisensteinMaximal5 level11SharpnessMap
      ⟨(1, 0), hv_mem⟩ = 0 := Subtype.ext rfl
  have heq := hinj (hmap.trans (map_zero _).symm)
  exact one_ne_zero_level11Boundary5 (congr_arg (fun z ↦ z.1.1) heq)

/-- **Sharpness of Localized Injectivity ($\ell = 5$ on $\Gamma_0(11)$)**: `LocalizedModule.map`
of `level11SharpnessMap` at `level11EisensteinMaximal5.primeCompl` is also NOT injective. -/
theorem not_injective_localizedModule_level11SharpnessMap :
    ¬ Function.Injective
      (LocalizedModule.map level11EisensteinMaximal5.primeCompl level11SharpnessMap) := by
  intro hinj
  let z : LocalizedModule level11EisensteinMaximal5.primeCompl
      (Level11Boundary5 × Level11Boundary5) := LocalizedModule.mk (1, 0) 1
  have hz_map : LocalizedModule.map level11EisensteinMaximal5.primeCompl
      level11SharpnessMap z = 0 := by simp [z, level11SharpnessMap]
  have hz0 : z = 0 := hinj (hz_map.trans (map_zero _).symm)
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hz0
  rcases hz0 with ⟨s, hs⟩
  have hs1 : (s : EisensteinCuspRing 5) • (1 : Level11Boundary5) = 0 := by
    have hfst := congr_arg Prod.fst hs
    simpa only [one_smul, smul_zero, Submonoid.smul_def, Prod.smul_fst, Prod.fst_zero] using hfst
  rw [Algebra.smul_def, mul_one] at hs1
  exact s.2 (Ideal.Quotient.eq_zero_iff_mem.mp hs1)

/-- Maximality helper for the prime ideal `(2) ⊂ ℤ`. -/
private theorem isMaximal_span_two_int : (Ideal.span {(2 : ℤ)}).IsMaximal := by
  have hker : Ideal.span {(2 : ℤ)} = RingHom.ker (Int.castRingHom (ZMod 2)) := by
    ext n
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl
  rw [hker]
  refine RingHom.ker_isMaximal_of_surjective (Int.castRingHom (ZMod 2)) fun z ↦ ?_
  refine ⟨z.val, ?_⟩
  simp

/-- **Concrete Eisenstein Witness 2 (Scalar System over `ℤ`)**: for $c = 3, r = 2$, the prime
ideal `(2) ⊂ ℤ` is an Eisenstein maximal ideal of `intScalarHeckeSystem 3 2`. -/
theorem isEisensteinIdeal_intScalar_two :
    IsEisensteinIdeal (intScalarHeckeSystem 3 2) (Ideal.span {(2 : ℤ)}) := by
  refine ⟨isMaximal_span_two_int, ?_⟩
  rw [eisensteinIdeal_le_iff]
  intro _
  have hzero : (intScalarHeckeSystem 3 2).eisensteinElt PUnit.unit = 0 := by
    simp [intScalarHeckeSystem]
  rw [hzero]
  exact Ideal.zero_mem _

/-- **Concrete Non-Eisenstein Witness 2 (Scalar System over `ℤ`)**: for $c = 0, r = 2$, the prime
ideal `(2) ⊂ ℤ` is a non-Eisenstein maximal ideal of `intScalarHeckeSystem 0 2` since
$\eta_\ast = -3 \notin 2\mathbb{Z}$. -/
theorem isNonEisensteinMaximal_intScalar_two :
    IsNonEisensteinMaximal (intScalarHeckeSystem 0 2) (Ideal.span {(2 : ℤ)}) := by
  rw [isNonEisensteinMaximal_iff _ isMaximal_span_two_int]
  refine ⟨PUnit.unit, ?_⟩
  rw [Ideal.mem_span_singleton]
  have hval : (intScalarHeckeSystem 0 2).eisensteinElt PUnit.unit = -3 := by
    simp [intScalarHeckeSystem]
  rw [hval]
  omega

/-- **Universal Eisenstein Quotient Producer**: for every `HeckeOperatorAlgebra`, the quotient
`𝕋 ⧸ eisensteinIdeal H` is Eisenstein-annihilated. -/
theorem isEisensteinAnnihilated_quotient_eisensteinIdeal
    {𝕋 : Type*} [CommRing 𝕋] {ι : Type*} (H : HeckeOperatorAlgebra 𝕋 ι) :
    IsEisensteinAnnihilated H (𝕋 ⧸ eisensteinIdeal H) := by
  rw [isEisensteinAnnihilated_iff_eisensteinIdeal_le_annihilator]
  intro t ht
  rw [Module.mem_annihilator]
  intro q
  refine Submodule.Quotient.induction_on (eisensteinIdeal H) q fun r ↦ ?_
  change Ideal.Quotient.mk (eisensteinIdeal H) (t * r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right r (eisensteinIdeal H) ht

/-- **Concrete Jordan-Block Nilpotent Producer**: the rank-$2$ module
`PolyEisensteinJordan2 = ℤ[X] ⧸ ((X - 3) ^ 2)` is locally Eisenstein-nilpotent (with uniform
exponent `k = 2`) under `polyUniversalHeckeSystem 2`. -/
theorem isLocallyEisensteinNilpotent_polyEisensteinJordan2 :
    IsLocallyEisensteinNilpotent (polyUniversalHeckeSystem 2) PolyEisensteinJordan2 := by
  intro _ q
  refine Submodule.Quotient.induction_on _ q fun p ↦ ⟨2, ?_⟩
  have hη : (polyUniversalHeckeSystem 2).eisensteinElt PUnit.unit = Polynomial.X - 3 := by
    simp [polyUniversalHeckeSystem]
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X - 3 : Polynomial ℤ) ^ 2})
      (((polyUniversalHeckeSystem 2).eisensteinElt PUnit.unit ^ 2) * p) = 0
  rw [hη, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right p _ (Ideal.mem_span_singleton_self _)

/-- **Strict Separation of Nilpotent Support from Semisimple Annihilation**:
`PolyEisensteinJordan2 = ℤ[X] ⧸ ((X - 3) ^ 2)` is NOT Eisenstein-annihilated under
`polyUniversalHeckeSystem 2`, proving that `IsLocallyEisensteinNilpotent` is strictly weaker than
`IsEisensteinAnnihilated`. -/
theorem not_isEisensteinAnnihilated_polyEisensteinJordan2 :
    ¬ IsEisensteinAnnihilated (polyUniversalHeckeSystem 2) PolyEisensteinJordan2 := by
  intro hann
  have h1 := hann PUnit.unit (1 : PolyEisensteinJordan2)
  have hη : (polyUniversalHeckeSystem 2).eisensteinElt PUnit.unit = Polynomial.X - 3 := by
    simp [polyUniversalHeckeSystem]
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X - 3 : Polynomial ℤ) ^ 2})
      ((polyUniversalHeckeSystem 2).eisensteinElt PUnit.unit * 1) = 0 at h1
  rw [hη, mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  rcases h1 with ⟨Q, hQ⟩
  have hnz : (Polynomial.X - 3 : Polynomial ℤ) ≠ 0 := by
    intro hz
    have hev := congr_arg (fun f : Polynomial ℤ ↦ f.eval 4) hz
    simp at hev
  have hcancel : (Polynomial.X - 3 : Polynomial ℤ) * 1 =
      (Polynomial.X - 3) * ((Polynomial.X - 3) * Q) := by
    calc
      (Polynomial.X - 3 : Polynomial ℤ) * 1 = Polynomial.X - 3 := mul_one _
      _ = (Polynomial.X - 3) ^ 2 * Q := hQ
      _ = (Polynomial.X - 3) * ((Polynomial.X - 3) * Q) := by ring
  have hone : (1 : Polynomial ℤ) = (Polynomial.X - 3) * Q := mul_left_cancel₀ hnz hcancel
  have hev3 := congr_arg (fun f : Polynomial ℤ ↦ f.eval 3) hone
  simp at hev3

end NumberTheory.GaloisRepresentations.EisensteinLocalization
