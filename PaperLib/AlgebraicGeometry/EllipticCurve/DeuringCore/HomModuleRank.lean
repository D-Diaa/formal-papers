module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.IsogenyRankBound
import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
import PaperLib.AlgebraicGeometry.EllipticCurve.SupersingularAut
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.ComputeDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Supersingular Noncommutativity, Homomorphism Rank Four, and Torsion Surjectivity

Building on `PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.IsogenyRankBound`, this
module proves under standard Lean axioms that every supersingular elliptic curve `W` over an
algebraically closed field of prime characteristic `p` has noncommutative endomorphism ring of
`ℤ`-rank `4` surjecting onto `End(W[ℓ])` for primes `ℓ ≠ p`.

## Main results

- `PaperLib.WeierstrassCurve.exists_mul_ne_end_of_isSupersingular`: `End(W)` is noncommutative.
- `PaperLib.WeierstrassCurve.hom_free_finrank_eq_four_of_isSupersingular`: `End(W)` is finitely
  generated, torsion-free, and free over `ℤ` of rank `4`.
- `PaperLib.WeierstrassCurve.hom_free_finrank_eq_four_of_isogenous_of_isSupersingular`: for an
  isogeny `φ : W₁ → W₂` with `W₁` supersingular, `Hom(W₁, W₂)` is free over `ℤ` of rank `4`.
- `PaperLib.WeierstrassCurve.end_torsionRepresentation_surjective_of_isSupersingular`: the
  `ℓ`-torsion representation `End(W) → End(W[ℓ])` is surjective for `ℓ ≠ p`.

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Hansischen Univ. **14** (1941), 197–272.
- W. C. Waterhouse, *Abelian varieties over finite fields*,
  Ann. Sci. École Norm. Sup. (4) **2** (1969), 521–560.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 106, Springer, 2009.
- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics, vol. 288, Springer, 2021.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

open TauCeti

universe u

noncomputable section

/-! ### Supersingular noncommutativity, rank `= 4`, and torsion surjectivity -/

section SupersingularNoncomm

private lemma comm_of_isogeny {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve.Affine K}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
    (hcomm : ∀ f g : Isogeny.Hom W₁ W₁, f * g = g * f)
    (f g : Isogeny.Hom W₂ W₂) : f * g = g * f := by
  let φ₀ := Isogeny.Hom.ofIsogeny φ; let d : ℤ := φ.degree
  have hd0 : d ≠ 0 := Int.natCast_ne_zero.mpr φ.degree_pos.ne'
  have hφd : φ₀.comp φ₀.dual = d • Isogeny.Hom.id W₂ := by
    rw [Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, ← natCast_zsmul]
  have hconj : ∀ u v : Isogeny.Hom W₂ W₂,
      (φ₀.dual.comp (u.comp φ₀)) * (φ₀.dual.comp (v.comp φ₀)) =
        d • (φ₀.dual.comp ((u * v).comp φ₀)) := fun u v ↦ by
    change (φ₀.dual.comp (u.comp φ₀)).comp (φ₀.dual.comp (v.comp φ₀)) = _
    rw [Isogeny.Hom.comp_assoc, Isogeny.Hom.comp_assoc, ← Isogeny.Hom.comp_assoc φ₀ φ₀.dual, hφd,
      Isogeny.Hom.zsmul_comp, Isogeny.Hom.id_comp, Isogeny.Hom.comp_zsmul,
      Isogeny.Hom.comp_zsmul, ← Isogeny.Hom.comp_assoc u v φ₀]; rfl
  let _ := isTorsionFree_hom_of_isElliptic W₁ W₁; let _ := isTorsionFree_hom_of_isElliptic W₂ W₂
  have hmid' : φ₀.dual.comp ((f * g).comp φ₀) = φ₀.dual.comp ((g * f).comp φ₀) :=
    smul_right_injective _ hd0 (by dsimp only; rw [← hconj f g, ← hconj g f]; exact hcomm _ _)
  have hwrap : ∀ w : Isogeny.Hom W₂ W₂,
      φ₀.comp ((φ₀.dual.comp (w.comp φ₀)).comp φ₀.dual) = (d * d) • w := fun w ↦ by
    rw [← Isogeny.Hom.comp_assoc, ← Isogeny.Hom.comp_assoc φ₀ φ₀.dual (w.comp φ₀), hφd,
      Isogeny.Hom.zsmul_comp, Isogeny.Hom.id_comp, Isogeny.Hom.zsmul_comp,
      Isogeny.Hom.comp_assoc w φ₀ φ₀.dual, hφd, Isogeny.Hom.comp_zsmul, Isogeny.Hom.comp_id,
      smul_smul]
  exact smul_right_injective _ (mul_ne_zero hd0 hd0)
    (by dsimp only; rw [← hwrap (f * g), ← hwrap (g * f), hmid'])

private lemma isSupersingular_j_pow_sq_aux {K : Type*} [Field K] {p : ℕ} [ExpChar K p]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.IsSupersingular p) :
    W.j ^ (p ^ 2) = W.j := by
  have hp0 : (p : ℤ) ≠ 0 := mod_cast expChar_ne_zero K p
  set φ := Isogeny.mulByIntIsogenyOfNeZero W.toAffine (n := p) hp0
  have hsep : φ.separableDegree = 1 :=
    (isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one p W).mp hW
  have hins : φ.inseparableDegree = p ^ 2 := by
    have hmul := φ.separableDegree_mul_inseparableDegree
    rw [hsep, one_mul, show φ.degree = p ^ 2 by simp [φ]] at hmul; exact hmul
  obtain ⟨χ, hχ, -⟩ := Isogeny.existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hins
  have _ := Isogeny.isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hins hχ
  have hχdeg : χ.degree = 1 := by
    rw [Isogeny.degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ, hsep]
  have _ : (W.toAffine.map (iterateFrobenius K p 2)).IsElliptic :=
    inferInstanceAs (W.map (iterateFrobenius K p 2)).IsElliptic
  obtain ⟨C, hC, -⟩ := Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχdeg
  have hj' : (C • W.map (iterateFrobenius K p 2)).j = W.j := by
    have : C • W.map (iterateFrobenius K p 2) = W := hC; congr 1
  rw [variableChange_j, map_j] at hj'; simpa [iterateFrobenius_def] using hj'

private lemma exists_root_monic_quad {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (b c : Ω) :
    ∃ r : Ω, r ^ 2 + b * r + c = 0 := by
  let P : Polynomial Ω := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hdeg : P.degree ≠ 0 := by
    have hn : P.natDegree = 2 := by dsimp [P]; compute_degree!
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at hn), hn]; decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  exact ⟨r, by simpa [P, Polynomial.IsRoot] using hr⟩

private lemma exists_mul_ne_of_j_eq_autGroup {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {W D₀ : WeierstrassCurve Ω} [W.IsElliptic] [D₀.IsElliptic] (hj : W.j = D₀.j)
    (hne : ∃ g h : D₀.toAffine.autGroup, g * h ≠ h * g) :
    ∃ f g : Isogeny.Hom W.toAffine W.toAffine, f * g ≠ g * f := by
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq W D₀ hj
  let φ := Isogeny.variableChangeIsogeny C (congrArg WeierstrassCurve.toAffine hC)
  obtain ⟨g, h, hgh⟩ := hne; let ι := Isogeny.Hom.autGroupToUnits D₀.toAffine
  by_contra hcomm; push Not at hcomm
  apply hgh (Isogeny.Hom.autGroupToUnits_injective D₀.toAffine (Units.ext ?_))
  simpa only [Units.val_mul, map_mul] using comm_of_isogeny φ hcomm (ι g) (ι h)

private lemma exists_mul_ne_end_of_char_two {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2]
    (W : WeierstrassCurve Ω) [W.IsElliptic] (hW : W.IsSupersingular 2) :
    ∃ f g : Isogeny.Hom W.toAffine W.toAffine, f * g ≠ g * f := by
  let D₀ : WeierstrassCurve Ω := deuringNormalForm 0
  have _ : D₀.IsElliptic := isElliptic_deuringNormalForm_zero_of_char_two
  obtain ⟨ω, hω⟩ := exists_root_monic_quad (1 : Ω) 1
  exact exists_mul_ne_of_j_eq_autGroup
    ((isSupersingular_iff_j_eq_zero_of_char_two (W := W)).mp hW |>.trans
      j_deuringNormalForm_zero_of_char_two.symm)
    (exists_mul_ne_autGroup_deuringNormalForm_zero_of_sq_add_self_add_one (by simpa using hω))

private lemma exists_mul_ne_end_of_char_three {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
    (W : WeierstrassCurve Ω) [W.IsElliptic] (hW : W.IsSupersingular 3) :
    ∃ f g : Isogeny.Hom W.toAffine W.toAffine, f * g ≠ g * f := by
  let D₀ : WeierstrassCurve Ω := CurveX3SubX.curve Ω
  have _ : D₀.IsElliptic := inferInstance
  obtain ⟨i, hi⟩ := exists_root_monic_quad (0 : Ω) 1
  exact exists_mul_ne_of_j_eq_autGroup
    ((isSupersingular_iff_j_eq_zero_of_char_three (W := W)).mp hW |>.trans
      j_curveX3SubX_of_char_three.symm)
    (exists_mul_ne_autGroup_curveX3SubX_of_sq_eq_neg_one
      (eq_neg_of_add_eq_zero_left (by simpa using hi)))

private lemma exists_odd_prime_ne_not_isSquare {D : ℤ} (hD : D < 0) {p : ℕ} (hp1 : 1 < p) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ p ∧ ¬ IsSquare (D : ZMod ℓ) := by
  have hDpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD.ne
  let M : ℕ := p * D.natAbs; have hM : 2 ≤ M := by dsimp [M]; nlinarith
  let B : ℕ := 4 * M - 1; have hB_odd : Odd B := Nat.odd_iff.mpr (by dsimp [B]; omega)
  have hdvd : 4 * D.natAbs ∣ 1 + B := ⟨p, by rw [show 1 + B = 4 * M by dsimp [B]; omega]; ring⟩
  have hJ : jacobiSym D B = -1 := by
    rw [jacobiSym_eq_sign_mul_of_dvd_add D odd_one hdvd, jacobiSym.one_right, mul_one,
      Int.sign_eq_neg_one_of_neg hD]
  obtain ⟨ℓ, hℓp, hℓB, hℓJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have hℓ2 : ℓ ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hB_odd) (even_iff_two_dvd.mpr (h2 ▸ hℓB))
  have hℓp' : ℓ ≠ p := fun hp_eq ↦ by
    have hp1' : p ∣ 1 := (Nat.dvd_add_right (hp_eq ▸ hℓB)).mp
      ⟨4 * D.natAbs, by rw [show B + 1 = 4 * M by dsimp [B]; omega]; ring⟩
    have : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hp1'; omega
  have : Fact ℓ.Prime := ⟨hℓp⟩
  exact ⟨ℓ, hℓp, hℓ2, hℓp', by
    rw [← legendreSym.eq_neg_one_iff ℓ, jacobiSym.legendreSym.to_jacobiSym]; exact hℓJ⟩

private lemma sq_sub_mul_sq_eq_mul_pow_imp {ℓ : ℕ} [Fact ℓ.Prime] {D C : ℤ}
    (hnsq : ¬ IsSquare (D : ZMod ℓ)) (hC : ¬ (ℓ : ℤ) ∣ C) :
    ∀ (k : ℕ) (a b : ℤ), a ^ 2 - D * b ^ 2 = C * (ℓ : ℤ) ^ k →
      Even k ∧ ((ℓ : ℤ) ^ (k / 2) ∣ a) ∧ ((ℓ : ℤ) ^ (k / 2) ∣ b) := by
  have hdvd_step : ∀ {k : ℕ} {a b : ℤ},
      a ^ 2 - D * b ^ 2 = C * (ℓ : ℤ) ^ (k + 1) → (ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b := fun {k a b} hab ↦ by
    have hz : (a : ZMod ℓ) ^ 2 = (D : ZMod ℓ) * (b : ZMod ℓ) ^ 2 := sub_eq_zero.mp (calc
      (a : ZMod ℓ) ^ 2 - (D : ZMod ℓ) * (b : ZMod ℓ) ^ 2
          = ((a ^ 2 - D * b ^ 2 : ℤ) : ZMod ℓ) := by push_cast; rfl
      _ = ((C * (ℓ : ℤ) ^ (k + 1) : ℤ) : ZMod ℓ) := congrArg (Int.cast (R := ZMod ℓ)) hab
      _ = 0 := by push_cast; rw [pow_succ', ZMod.natCast_self, zero_mul, mul_zero])
    have hb0 : (b : ZMod ℓ) = 0 := by
      by_contra hbne; refine hnsq ⟨(a : ZMod ℓ) / (b : ZMod ℓ), ?_⟩
      rw [mul_comm, ← sq, div_pow, eq_div_iff (pow_ne_zero 2 hbne), mul_comm, hz, mul_comm]
    have ha0 : (a : ZMod ℓ) = 0 := mul_self_eq_zero.mp (by rw [← sq, hz, hb0]; ring)
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a ℓ).mp ha0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b ℓ).mp hb0⟩
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b hab
    have hℓ_ne0 : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    rcases k with _ | _ | k
    · exact ⟨Even.zero, by simp, by simp⟩
    · rcases hdvd_step hab with ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
      exact absurd ⟨a' ^ 2 - D * b' ^ 2, mul_right_cancel₀ hℓ_ne0 (by linear_combination -hab)⟩ hC
    · rcases hdvd_step hab with ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
      have hab' : a' ^ 2 - D * b' ^ 2 = C * (ℓ : ℤ) ^ k := mul_left_cancel₀ (pow_ne_zero 2 hℓ_ne0)
        (by calc (ℓ : ℤ) ^ 2 * (a' ^ 2 - D * b' ^ 2)
                = ((ℓ : ℤ) * a') ^ 2 - D * ((ℓ : ℤ) * b') ^ 2 := by ring
              _ = C * (ℓ : ℤ) ^ (k + 2) := hab
              _ = (ℓ : ℤ) ^ 2 * (C * (ℓ : ℤ) ^ k) := by rw [pow_add]; ring)
      obtain ⟨hk_even, ha', hb'⟩ := ih k (by omega) a' b' hab'
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ']
      exact ⟨hk_even.add (by decide : Even 2), mul_dvd_mul_left _ ha', mul_dvd_mul_left _ hb'⟩

private structure WalkState (Ω : Type u) [Field Ω] [DecidableEq Ω] (ℓ : ℕ) where
  curve : WeierstrassCurve Ω
  ell : curve.IsElliptic
  bad : AddSubgroup curve.toAffine.Point
  bad_fin : Finite bad
  bad_card : Nat.card bad ≤ ℓ

private def nextWalkState {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) (s : WalkState Ω ℓ) :
    Σ s' : WalkState Ω ℓ, let _ := s.ell; let _ := s'.ell
      { φ : Isogeny s.curve.toAffine s'.curve.toAffine // φ.degree = ℓ ∧
        (∀ Q ∈ s.bad, Q ≠ 0 → (Isogeny.Hom.ofIsogeny φ).pointMap Q ≠ 0) ∧
        (∀ P : s.curve.toAffine.Point, (ℓ : ℤ) • P = 0 →
          (Isogeny.Hom.ofIsogeny φ).pointMap P ∈ s'.bad) ∧
        (∃ P : AddSubgroup.torsionBy s.curve.toAffine.Point (ℓ : ℤ),
          (Isogeny.Hom.ofIsogeny φ).pointMap P.1 ≠ 0) } := by
  classical
  let E := s.curve; let _ := s.ell; let Bad := s.bad; let _ := s.bad_fin
  let T := AddSubgroup.torsionBy E.toAffine.Point (ℓ : ℤ)
  let b := Classical.choice (E.nonempty_basis_torsionBy ℓ hℓ)
  have hcard_T : Nat.card T = ℓ ^ 2 := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hℓ_gt1 : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  have hpick : ∃ i : Fin 2, (b i : E.toAffine.Point) ∉ Bad := by
    by_contra hboth; push Not at hboth
    have hmem_T : ∀ P : T, (P : E.toAffine.Point) ∈ Bad := fun P ↦ by
      have hsm : ∀ (c : ZMod ℓ) (x : T), (x : E.toAffine.Point) ∈ Bad →
          ((c • x : T) : E.toAffine.Point) ∈ Bad := fun c x hx ↦ by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]; exact Bad.nsmul_mem hx c.val
      rw [(b.sum_repr P).symm.trans (Fin.sum_univ_two _)]
      exact Bad.add_mem (hsm _ _ (hboth 0)) (hsm _ _ (hboth 1))
    have hle : ℓ ^ 2 ≤ ℓ := (hcard_T ▸ Nat.card_le_card_of_injective
      (fun P : T ↦ (⟨P.1, hmem_T P⟩ : Bad))
      (fun _ _ h ↦ Subtype.ext
        (congrArg (fun x : Bad ↦ (x : E.toAffine.Point)) h))).trans s.bad_card
    nlinarith
  let P₀ : T := b (Classical.choose hpick)
  have hP₀_not : (P₀ : E.toAffine.Point) ∉ Bad := Classical.choose_spec hpick
  have hP₀_ne : (P₀ : E.toAffine.Point) ≠ 0 := fun h0 ↦ hP₀_not (h0 ▸ Bad.zero_mem)
  have hP₀_ord : addOrderOf (P₀ : E.toAffine.Point) = ℓ := by
    have hns : ℓ • (P₀ : E.toAffine.Point) = 0 := by
      rw [← natCast_zsmul]; exact (Submodule.mem_torsionBy_iff (ℓ : ℤ) _).mp P₀.2
    have hne1 : addOrderOf (P₀ : E.toAffine.Point) ≠ 1 := fun h1 ↦ hP₀_ne <| by
      rw [← one_nsmul (P₀ : E.toAffine.Point), ← h1]; exact addOrderOf_nsmul_eq_zero _
    exact ((Nat.Prime.dvd_iff_eq (Fact.out : ℓ.Prime) hne1).mp
      (addOrderOf_dvd_of_nsmul_eq_zero hns)).symm
  let Φ_raw : AddSubgroup E.toAffine.Point := AddSubgroup.zmultiples (P₀ : E.toAffine.Point)
  have hdisjoint : ∀ Q ∈ Bad, Q ≠ 0 → Q ∉ Φ_raw := fun Q hQ hQ0 hQΦ ↦ by
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp hQΦ
    by_cases hcd : (ℓ : ℤ) ∣ c
    · obtain ⟨k, rfl⟩ := hcd; apply hQ0
      rw [← hc, mul_comm, mul_smul, (Submodule.mem_torsionBy_iff (ℓ : ℤ) _).mp P₀.2, smul_zero]
    · have hcz : (c : ZMod ℓ) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd c ℓ).mp hcd
      let u : ℤ := ((c : ZMod ℓ)⁻¹).val
      obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u * c - 1) ℓ).mp (by
        push_cast; dsimp [u]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, inv_mul_cancel₀ hcz, sub_self])
      have hP_eq : (P₀ : E.toAffine.Point) = u • Q := by
        calc (P₀ : E.toAffine.Point) = ((1 : ℤ) + (ℓ : ℤ) * v) • (P₀ : E.toAffine.Point) := by
              rw [add_smul, one_smul, mul_comm (ℓ : ℤ) v, mul_smul,
                (Submodule.mem_torsionBy_iff (ℓ : ℤ) _).mp P₀.2, smul_zero, add_zero]
          _ = (u * c) • (P₀ : E.toAffine.Point) := by congr 1; linarith
          _ = u • Q := by rw [mul_smul, hc]
      exact hP₀_not (hP_eq ▸ Bad.zsmul_mem hQ u)
  let e₀ := Affine.Point.equivBaseChangeSelf E.toAffine
  let Φ : AddSubgroup (E.toAffine.baseChange Ω).toAffine.Point := Φ_raw.map e₀.toAddMonoidHom
  have hΦ_card : Nat.card Φ = ℓ := by
    let eqv : Φ_raw ≃ Φ := Equiv.ofBijective
      (fun x ↦ ⟨e₀ x.1, AddSubgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext (e₀.injective (congrArg Subtype.val h)),
       fun ⟨_, hy⟩ ↦ let ⟨x, hx, hxy⟩ := AddSubgroup.mem_map.mp hy; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    rw [← Nat.card_congr eqv, Nat.card_zmultiples, hP₀_ord]
  have _ : Finite Φ :=
    Nat.finite_of_card_ne_zero (by rw [hΦ_card]; exact (Fact.out : ℓ.Prime).ne_zero)
  let E' : WeierstrassCurve Ω := E.toAffine.veluCurve Φ
  let _ : E'.IsElliptic := Affine.isElliptic_veluCurve E.toAffine Φ
  let φ : Isogeny E.toAffine E'.toAffine := E.toAffine.veluIsogeny Φ
  have hφ_deg : φ.degree = ℓ := (E.toAffine.degree_veluIsogeny Φ).trans hΦ_card
  have _ : Algebra.IsSeparable (↥φ.dual.fieldPullback.fieldRange) E'.toAffine.FunctionField := by
    have hmul_sep : Algebra.IsSeparable
        (↥(φ.dual.comp φ).fieldPullback.fieldRange) E.toAffine.FunctionField := by
      rw [Isogeny.dual_comp φ]; dsimp [Isogeny.mulByIntIsogenyOfNeZero]
      exact (Isogeny.isSeparable_mulByIntIsogeny_iff E.toAffine _).mpr
        (by simpa [φ, hφ_deg] using hℓ)
    exact ((Isogeny.isSeparable_comp_iff φ.dual φ).mp hmul_sep).1
  have hdual_ker_card : Nat.card φ.dual.ker = ℓ := by
    rw [Isogeny.card_ker_eq_degree φ.dual, Isogeny.degree_dual, hφ_deg]
  let e₁ := Affine.Point.equivBaseChangeSelf E'.toAffine
  let Bad' : AddSubgroup E'.toAffine.Point := φ.dual.ker.comap e₁.toAddMonoidHom
  have _ : Finite φ.dual.ker :=
    Nat.finite_of_card_ne_zero (hdual_ker_card ▸ (Fact.out : ℓ.Prime).ne_zero)
  have hBad'_fin : Finite Bad' := Finite.of_injective
    (fun x : Bad' ↦ (⟨e₁ x.1, x.2⟩ : φ.dual.ker))
    (fun _ _ h ↦ Subtype.ext (e₁.injective (congrArg Subtype.val h)))
  have hBad'_card : Nat.card Bad' ≤ ℓ := by
    let eqv : Bad' ≃ φ.dual.ker := Equiv.ofBijective (fun x ↦ ⟨e₁ x.1, x.2⟩)
      ⟨fun _ _ h ↦ Subtype.ext (e₁.injective (congrArg Subtype.val h)),
       fun ⟨y, hy⟩ ↦ ⟨⟨e₁.symm y, by change e₁ (e₁.symm y) ∈ φ.dual.ker; simpa using hy⟩,
         Subtype.ext (e₁.apply_symm_apply y)⟩⟩
    rw [Nat.card_congr eqv, hdual_ker_card]
  refine ⟨⟨E', inferInstance, Bad', hBad'_fin, hBad'_card⟩, ⟨φ, hφ_deg, ?_, ?_, ?_⟩⟩
  · intro Q hQ hQ0 hmap0
    have hker : e₀ Q ∈ φ.ker := (φ.mem_ker_iff_toPointHom_eq_zero Q).mpr
      ((Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom φ Q).symm.trans hmap0)
    rw [E.toAffine.ker_veluIsogeny Φ] at hker
    obtain ⟨x, hx, hxe⟩ := AddSubgroup.mem_map.mp hker
    exact hdisjoint Q hQ hQ0 (e₀.injective hxe ▸ hx)
  · intro P hP
    have hdual0 : (Isogeny.Hom.ofIsogeny φ.dual).pointMap
        ((Isogeny.Hom.ofIsogeny φ).pointMap P) = 0 := by
      rw [Isogeny.pointMap_dual_pointMap φ P, hφ_deg, ← natCast_zsmul, hP]
    rw [Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom φ.dual] at hdual0
    exact (φ.dual.mem_ker_iff_toPointHom_eq_zero _).mpr hdual0
  · by_contra hall; push Not at hall
    have hto : ∀ P : T, e₀ P.1 ∈ Φ := fun P ↦ by
      rw [← E.toAffine.ker_veluIsogeny Φ]
      exact (φ.mem_ker_iff_toPointHom_eq_zero P.1).mpr
        ((Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom φ P.1).symm.trans (hall P))
    have hle : ℓ ^ 2 ≤ ℓ := (hcard_T ▸ hΦ_card ▸ Nat.card_le_card_of_injective
      (fun P : T ↦ (⟨e₀ P.1, hto P⟩ : Φ)) (fun _ _ h ↦ Subtype.ext (e₀.injective (congrArg
        (fun x : Φ ↦ (x : (E.toAffine.baseChange Ω).toAffine.Point)) h))))
    nlinarith

private def walkSeq {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) (s₀ : WalkState Ω ℓ) : ℕ → WalkState Ω ℓ
  | 0 => s₀
  | n + 1 => (nextWalkState hℓ (walkSeq hℓ s₀ n)).1

private def walkEdge {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) (s₀ : WalkState Ω ℓ) (n : ℕ) :
    Isogeny (walkSeq hℓ s₀ n).curve.toAffine (walkSeq hℓ s₀ (n + 1)).curve.toAffine :=
  (nextWalkState hℓ (walkSeq hℓ s₀ n)).2.1

private lemma walkEdge_degree {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) (s₀ : WalkState Ω ℓ) (n : ℕ) :
    (walkEdge hℓ s₀ n).degree = ℓ := (nextWalkState hℓ (walkSeq hℓ s₀ n)).2.2.1

private def walkFromZero {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) (s₀ : WalkState Ω ℓ) :
    ∀ n : ℕ, Isogeny s₀.curve.toAffine (walkSeq hℓ s₀ n).curve.toAffine
  | 0 => Isogeny.id _
  | n + 1 => (walkEdge hℓ s₀ n).comp (walkFromZero hℓ s₀ n)

private def walkComp {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) (s₀ : WalkState Ω ℓ) (a : ℕ) :
    ∀ m : ℕ, Isogeny (walkSeq hℓ s₀ a).curve.toAffine (walkSeq hℓ s₀ (a + m)).curve.toAffine
  | 0 => Isogeny.id _
  | m + 1 => (walkEdge hℓ s₀ (a + m)).comp (walkComp hℓ s₀ a m)

private lemma walkComp_degree {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) (s₀ : WalkState Ω ℓ) (a m : ℕ) :
    (walkComp hℓ s₀ a m).degree = ℓ ^ m := by
  induction m with
  | zero => rw [walkComp, Isogeny.degree_id, pow_zero]
  | succ m ih => rw [walkComp, Isogeny.degree_comp, walkEdge_degree, ih, pow_succ']

private lemma walkComp_not_dvd {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) (s₀ : WalkState Ω ℓ) (a k : ℕ)
    (g : Isogeny.Hom (walkSeq hℓ s₀ a).curve.toAffine
      (walkSeq hℓ s₀ (a + (k + 1))).curve.toAffine) :
    let _ := (walkSeq hℓ s₀ (a + (k + 1))).ell
    Isogeny.Hom.ofIsogeny (walkComp hℓ s₀ a (k + 1)) ≠ (ℓ : ℤ) • g := by
  have hex : ∀ m : ℕ,
      ∃ P : AddSubgroup.torsionBy (walkSeq hℓ s₀ a).curve.toAffine.Point (ℓ : ℤ),
        (let _ := (walkSeq hℓ s₀ a).ell; let _ := (walkSeq hℓ s₀ (a + (m + 1))).ell
        (Isogeny.Hom.ofIsogeny (walkComp hℓ s₀ a (m + 1))).pointMap P.1 ≠ 0 ∧
        (Isogeny.Hom.ofIsogeny (walkComp hℓ s₀ a (m + 1))).pointMap P.1 ∈
          (walkSeq hℓ s₀ (a + (m + 1))).bad) := fun m ↦ by
    induction m with
    | zero =>
      let _ := (walkSeq hℓ s₀ a).ell; let _ := (walkSeq hℓ s₀ (a + 1)).ell
      obtain ⟨P, hP⟩ := (nextWalkState hℓ (walkSeq hℓ s₀ a)).2.2.2.2.2
      refine ⟨P, by rw [walkComp, walkComp, Isogeny.comp_id]; exact hP, ?_⟩
      rw [walkComp, walkComp, Isogeny.comp_id]
      exact (nextWalkState hℓ (walkSeq hℓ s₀ a)).2.2.2.2.1 P.1
        ((Submodule.mem_torsionBy_iff (ℓ : ℤ) _).mp P.2)
    | succ m ih =>
      obtain ⟨P, hQ0, hQbad⟩ := ih
      let _ := (walkSeq hℓ s₀ a).ell
      let _ := (walkSeq hℓ s₀ (a + (m + 1))).ell; let _ := (walkSeq hℓ s₀ (a + (m + 2))).ell
      let Q := (Isogeny.Hom.ofIsogeny (walkComp hℓ s₀ a (m + 1))).pointMap P.1
      have hQtor : (ℓ : ℤ) • Q = 0 := by
        dsimp [Q]; rw [← Isogeny.Hom.pointMap_zsmul,
          (Submodule.mem_torsionBy_iff (ℓ : ℤ) _).mp P.2, ← Isogeny.Hom.pointMapHom_apply,
          map_zero]
      have hstep := (nextWalkState hℓ (walkSeq hℓ s₀ (a + (m + 1)))).2.2.2
      refine ⟨P, ?_, ?_⟩
      · change (Isogeny.Hom.ofIsogeny
            ((walkEdge hℓ s₀ (a + (m + 1))).comp (walkComp hℓ s₀ a (m + 1)))).pointMap P.1 ≠ 0
        rw [← Isogeny.Hom.ofIsogeny_comp_ofIsogeny, Isogeny.Hom.comp_pointMap]
        exact hstep.1 Q hQbad hQ0
      · change (Isogeny.Hom.ofIsogeny
            ((walkEdge hℓ s₀ (a + (m + 1))).comp (walkComp hℓ s₀ a (m + 1)))).pointMap P.1 ∈ _
        rw [← Isogeny.Hom.ofIsogeny_comp_ofIsogeny, Isogeny.Hom.comp_pointMap]
        exact hstep.2.1 Q hQtor
  let _ := (walkSeq hℓ s₀ a).ell; let _ := (walkSeq hℓ s₀ (a + (k + 1))).ell
  obtain ⟨P, hP0, -⟩ := hex k; dsimp only; intro heq; apply hP0
  rw [heq, ← Isogeny.Hom.torsionLinearMap_apply _ ℓ P, Isogeny.Hom.torsionLinearMap_zsmul]; simp

private lemma exists_end_not_dvd_of_isogeny_walk {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (E₀ : WeierstrassCurve Ω) [E₀.IsElliptic] (hE₀ : E₀.IsSupersingular p)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) :
    ∃ (E_a : WeierstrassCurve Ω) (_ : E_a.IsElliptic)
      (ψ : Isogeny E₀.toAffine E_a.toAffine) (g : Isogeny.Hom E_a.toAffine E_a.toAffine)
      (a m : ℕ), ψ.degree = ℓ ^ a ∧ 1 ≤ m ∧ g.degree = ℓ ^ m ∧
      (∀ h : Isogeny.Hom E_a.toAffine E_a.toAffine, g ≠ (ℓ : ℤ) • h) := by
  classical
  let s₀ : WalkState Ω ℓ :=
    ⟨E₀, inferInstance, ⊥, inferInstance, by simp [(Fact.out : ℓ.Prime).one_lt.le]⟩
  let _ : ∀ n, (walkSeq hℓ s₀ n).curve.IsElliptic := fun n ↦ (walkSeq hℓ s₀ n).ell
  have hss : ∀ n, (walkSeq hℓ s₀ n).curve.IsSupersingular p := fun n ↦
    (Isogeny.isSupersingular_iff (walkFromZero hℓ s₀ n) p).mp hE₀
  let poly : Polynomial Ω := Polynomial.X ^ (p ^ 2) - Polynomial.X
  have hpoly_deg : poly.natDegree = p ^ 2 := by
    dsimp [poly]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
      exact one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)), Polynomial.natDegree_X_pow]
  have hpoly_ne : poly ≠ 0 := fun h0 ↦
    pow_ne_zero 2 (Fact.out : p.Prime).ne_zero (by rw [← hpoly_deg, h0, Polynomial.natDegree_zero])
  let S : Finset Ω := poly.roots.toFinset
  have hS_card : S.card ≤ p ^ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' poly).trans hpoly_deg.le)
  have hj_mem : ∀ n : Fin (p ^ 2 + 1), (walkSeq hℓ s₀ n).curve.j ∈ S := fun n ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
    dsimp [poly]; rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact isSupersingular_j_pow_sq_aux _ (hss n)
  obtain ⟨x, y, hxy, hj_xy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (p ^ 2 + 1) ↦ (⟨(walkSeq hℓ s₀ n).curve.j, hj_mem n⟩ : S))
    (by rw [Fintype.card_coe, Fintype.card_fin]; omega)
  obtain ⟨a, b, hab, hj_ab⟩ :
      ∃ a b : ℕ, a < b ∧ (walkSeq hℓ s₀ a).curve.j = (walkSeq hℓ s₀ b).curve.j := by
    have hjeq := congrArg Subtype.val hj_xy
    rcases Nat.lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · exact ⟨x.1, y.1, hlt, hjeq⟩
    · exact absurd (Fin.ext heq) hxy
    · exact ⟨y.1, x.1, hgt, hjeq.symm⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  let m := k + 1; let E_a := (walkSeq hℓ s₀ a).curve; let E_b := (walkSeq hℓ s₀ (a + m)).curve
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq E_b E_a hj_ab.symm
  let u := Isogeny.variableChangeIsogeny C (congrArg WeierstrassCurve.toAffine hC)
  let uInv := Isogeny.variableChangeIsogeny C⁻¹
    (congrArg WeierstrassCurve.toAffine (inv_smul_eq_iff.mpr hC.symm))
  let ψ_ab := walkComp hℓ s₀ a m; let g := Isogeny.Hom.ofIsogeny (u.comp ψ_ab)
  have hwalk0_deg : ∀ n : ℕ, (walkFromZero hℓ s₀ n).degree = ℓ ^ n := fun n ↦ by
    induction n with
    | zero => exact (Isogeny.degree_id s₀.curve.toAffine).trans (pow_zero ℓ).symm
    | succ n ih => rw [walkFromZero, Isogeny.degree_comp, walkEdge_degree, ih, pow_succ']
  refine ⟨E_a, (walkSeq hℓ s₀ a).ell, walkFromZero hℓ s₀ a, g, a, m,
    hwalk0_deg a, Nat.succ_le_succ (Nat.zero_le k), ?_, ?_⟩
  · dsimp [g, ψ_ab]; rw [Isogeny.Hom.degree_ofIsogeny, Isogeny.degree_comp,
      Isogeny.degree_variableChangeIsogeny, one_mul]; exact walkComp_degree hℓ s₀ a m
  · intro h heq
    have hu_inv : uInv.comp u = Isogeny.id E_b.toAffine :=
      Isogeny.variableChangeIsogeny_inv_comp C _ _
    have hcomp : Isogeny.Hom.ofIsogeny ψ_ab = (ℓ : ℤ) • (Isogeny.Hom.ofIsogeny uInv).comp h := by
      calc Isogeny.Hom.ofIsogeny ψ_ab
          = (Isogeny.Hom.ofIsogeny uInv).comp g := by
            dsimp [g]; rw [Isogeny.Hom.ofIsogeny_comp_ofIsogeny, ← Isogeny.comp_assoc, hu_inv,
              Isogeny.id_comp]
        _ = (ℓ : ℤ) • (Isogeny.Hom.ofIsogeny uInv).comp h := by rw [heq, Isogeny.Hom.comp_zsmul]
    exact walkComp_not_dvd hℓ s₀ a k _ hcomp

private lemma false_of_comm_and_sq_eq_neg_mul {Ω : Type u} [Field Ω] {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (E : WeierstrassCurve (ZMod p)) [E.IsElliptic] (hEss : E.IsSupersingular p)
    (f : ZMod p →+* Ω)
    (hcomm : ∀ x y : Isogeny.Hom (E.map f).toAffine (E.map f).toAffine, x * y = y * x)
    {k : ℕ} (hk : k = 1 ∨ k = 3) (τ : Isogeny.Hom (E.map f).toAffine (E.map f).toAffine)
    (hτ : τ * τ = (-(k : ℤ)) • (1 : Isogeny.Hom (E.map f).toAffine (E.map f).toAffine)) :
    False := by
  let _ : (E.map f).IsElliptic := inferInstance
  let π₀ := Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny E.toAffine)
  have htr : E.frobeniusTrace = 0 :=
    (isSupersingular_iff_frobeniusTrace_eq_zero p E (Nat.card_zmod p) hp5).mp hEss
  have hπ₀_sq : π₀ * π₀ = (-(p : ℤ)) • (1 : Isogeny.Hom E.toAffine E.toAffine) := by
    have hcomp := Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny E.toAffine
    change π₀ * π₀ = E.frobeniusTrace • π₀ - Nat.card (ZMod p) • 1 at hcomp
    rw [htr, zero_zsmul, zero_sub, Nat.card_zmod, ← natCast_zsmul, ← neg_smul] at hcomp; exact hcomp
  let π := Isogeny.Hom.mapRingHom f π₀
  have hπ_sq : π * π = (-(p : ℤ)) • (1 : Isogeny.Hom (E.map f).toAffine (E.map f).toAffine) := by
    dsimp [π]; rw [← map_mul, hπ₀_sq, Isogeny.Hom.mapRingHom_apply, Isogeny.Hom.map_zsmul,
      Isogeny.Hom.map_one]
  let w := τ * π
  have hw_sq : w * w =
    ((k * p : ℕ) : ℤ) • (1 : Isogeny.Hom (E.map f).toAffine (E.map f).toAffine) := by
    calc w * w = (τ * τ) * (π * π) := by
          dsimp [w]; rw [mul_assoc, ← mul_assoc π τ π, hcomm π τ, mul_assoc, ← mul_assoc]
      _ = (-(k : ℤ)) • 1 * ((-(p : ℤ)) • 1) := by rw [hτ, hπ_sq]
      _ = ((k * p : ℕ) : ℤ) • 1 := by rw [smul_mul_smul_comm, mul_one, neg_mul_neg, Nat.cast_mul]
  have hw_deg : w.degree = k * p := Nat.pow_left_injective (by decide : 2 ≠ 0) (by
    have h1 : (w * w).degree = w.degree ^ 2 := by
      rw [Isogeny.Hom.mul_def, Isogeny.Hom.degree_comp, sq]
    dsimp only; rw [← h1, hw_sq, Isogeny.Hom.degree_zsmul, Isogeny.Hom.one_def,
      Isogeny.Hom.degree_id,
      mul_one, Int.natAbs_natCast])
  let t : ℤ := QuadraticMap.polar (fun h ↦ (h.degree : ℤ)) w 1
  have hquad := Isogeny.Hom.mul_self_eq_polar_smul_sub_degree w
  change w * w = t • w - (w.degree : ℤ) • 1 at hquad
  have htw : t • w = ((2 * (k * p) : ℕ) : ℤ) •
      (1 : Isogeny.Hom (E.map f).toAffine (E.map f).toAffine) := by
    rw [hw_sq, hw_deg] at hquad
    exact (eq_add_of_sub_eq hquad.symm).trans (by rw [← add_smul]; congr 1; push_cast; ring)
  have hdeg_tw := congrArg Isogeny.Hom.degree htw
  rw [Isogeny.Hom.degree_zsmul, Isogeny.Hom.degree_zsmul, Isogeny.Hom.one_def,
    Isogeny.Hom.degree_id, mul_one, Int.natAbs_natCast, hw_deg] at hdeg_tw
  have hkp_pos : 0 < k * p := Nat.mul_pos (by rcases hk with rfl | rfl <;> omega)
    (Fact.out : p.Prime).pos
  have hsq_eq : t.natAbs ^ 2 = 4 * k * p := mul_right_cancel₀ hkp_pos.ne' (by nlinarith [hdeg_tw])
  have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hsq_eq
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
  have h4k_ndvd : ¬ p ∣ 4 * k := fun hdvd ↦ by
    rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h4 | hk_dvd
    · have : p ≤ 4 := Nat.le_of_dvd (by decide) h4; omega
    · rcases hk with rfl | rfl
      · exact absurd hk_dvd (Nat.Prime.not_dvd_one Fact.out)
      · have : p ≤ 3 := Nat.le_of_dvd (by decide) hk_dvd; omega
  rw [Nat.factorization_mul (by rcases hk with rfl | rfl <;> decide) (Fact.out : p.Prime).ne_zero,
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h4k_ndvd,
    (Fact.out : p.Prime).factorization_self, zero_add] at hfac; omega

private lemma transfer_base_comm_ss {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime]
    [CharP Ω p] (E_a : WeierstrassCurve Ω) [E_a.IsElliptic] (hss : E_a.IsSupersingular p)
    (hcomm : ∀ u v : Isogeny.Hom E_a.toAffine E_a.toAffine, u * v = v * u)
    (E : WeierstrassCurve (ZMod p)) [E.IsElliptic] (f : ZMod p →+* Ω) (hj : E_a.j = (E.map f).j) :
    let _ : (E.map f).IsElliptic := inferInstance
    E.IsSupersingular p ∧
      ∀ u v : Isogeny.Hom (E.map f).toAffine (E.map f).toAffine, u * v = v * u := by
  let _ : Algebra (ZMod p) Ω := f.toAlgebra; let _ : (E.map f).IsElliptic := inferInstance
  obtain ⟨Iso, hIso⟩ := exists_variableChange_of_j_eq E_a (E.map f) hj
  let iso : Isogeny E_a.toAffine (E.map f).toAffine :=
    Isogeny.variableChangeIsogeny Iso (congrArg WeierstrassCurve.toAffine hIso)
  exact ⟨(E.isSupersingular_baseChange_iff Ω).mp
    ((Isogeny.isSupersingular_iff iso p).mp hss), comm_of_isogeny iso hcomm⟩

private lemma false_of_comm_of_isSupersingular_ge_five {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (hp5 : 5 ≤ p)
    (W : WeierstrassCurve Ω) [W.IsElliptic] (hW : W.IsSupersingular p)
    (hcomm : ∀ f g : Isogeny.Hom W.toAffine W.toAffine, f * g = g * f) :
    False := by
  classical
  have h2_ne : (2 : Ω) ≠ 0 := fun h2 ↦ by
    have : p ≤ 2 :=
      Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff Ω p 2).mp (by simpa using h2))
    omega
  obtain ⟨E_a, _, ψ₀, α, _, m₂, _, hm₂, hα_deg, hα_not_dvd⟩ :=
    exists_end_not_dvd_of_isogeny_walk W hW h2_ne
  have hE_a_ss : E_a.IsSupersingular p := (Isogeny.isSupersingular_iff ψ₀ p).mp hW
  have hcomm_Ea := comm_of_isogeny ψ₀ hcomm
  let _ := isTorsionFree_hom_of_isElliptic E_a.toAffine E_a.toAffine
  let tα : ℤ := QuadraticMap.polar (fun h ↦ (h.degree : ℤ)) α 1
  let α₀ : Isogeny.Hom E_a.toAffine E_a.toAffine := (2 : ℤ) • α - tα • 1
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
    have heq : (2 : ℤ) • α = tα • 1 := sub_eq_zero.mp h0
    have hdeg := congrArg Isogeny.Hom.degree heq
    rw [Isogeny.Hom.degree_zsmul, Isogeny.Hom.degree_zsmul, Isogeny.Hom.one_def,
      Isogeny.Hom.degree_id, mul_one, hα_deg, show (2 : ℤ).natAbs = 2 from rfl] at hdeg
    have hm2_pow : 2 ^ m₂ = 2 * 2 ^ (m₂ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm₂, pow_succ']
    obtain ⟨k_abs, hk_abs⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two
      ⟨4 * 2 ^ (m₂ - 1), by rw [← hdeg, hm2_pow]; ring⟩
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ tα := Int.natCast_dvd.mpr ⟨k_abs, hk_abs⟩
    have hα_eq : α = k • 1 := smul_right_injective _ (by decide : (2 : ℤ) ≠ 0)
      (by dsimp only; rw [heq, hk, mul_smul])
    have hdeg2 := congrArg Isogeny.Hom.degree hα_eq
    rw [hα_deg, Isogeny.Hom.degree_zsmul, Isogeny.Hom.one_def, Isogeny.Hom.degree_id,
      mul_one] at hdeg2
    obtain ⟨k'_abs, hk'_abs⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two
      ⟨2 ^ (m₂ - 1), by rw [← hdeg2, hm2_pow]⟩
    obtain ⟨k', hk'⟩ : (2 : ℤ) ∣ k := Int.natCast_dvd.mpr ⟨k'_abs, hk'_abs⟩
    exact hα_not_dvd (k' • 1) (by rw [hα_eq, hk', mul_smul, natCast_zsmul]; rfl)
  have hα₀_dual : α₀.dual = -α₀ := Isogeny.Hom.dual_two_nsmul_sub_polar_smul_one α
  have hα₀_sq : α₀ * α₀ = (-(α₀.degree : ℤ)) • (1 : Isogeny.Hom E_a.toAffine E_a.toAffine) :=
    (Isogeny.Hom.mul_self_eq_neg_degree_of_dual_eq_neg hα₀_dual).trans (neg_smul _ _).symm
  let D₀ : ℤ := -(α₀.degree : ℤ)
  have hD₀_neg : D₀ < 0 := neg_lt_zero.mpr (Int.natCast_pos.mpr
    (Nat.pos_of_ne_zero ((Isogeny.Hom.degree_eq_zero_iff α₀).not.mpr hα₀_ne)))
  obtain ⟨ℓ, hℓp, hℓ2, hℓp', hD₀_nsq⟩ := exists_odd_prime_ne_not_isSquare hD₀_neg (by omega : 1 < p)
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓ_ne : (ℓ : Ω) ≠ 0 := fun hℓ0 ↦ hℓp'
    ((Nat.prime_dvd_prime_iff_eq Fact.out hℓp).mp ((CharP.cast_eq_zero_iff Ω p ℓ).mp hℓ0)).symm
  obtain ⟨E_c, _, ψ, g, a', m, hψ_deg, hm_pos, hg_deg, hg_not_dvd⟩ :=
    exists_end_not_dvd_of_isogeny_walk E_a hE_a_ss hℓ_ne
  let _ := isTorsionFree_hom_of_isElliptic E_c.toAffine E_c.toAffine
  let ψ₀ := Isogeny.Hom.ofIsogeny ψ; let x : Isogeny.Hom E_a.toAffine E_a.toAffine :=
    ψ₀.dual.comp (g.comp ψ₀)
  have hx_deg : x.degree = ℓ ^ (2 * a' + m) := by
    dsimp [x, ψ₀]; rw [Isogeny.Hom.degree_comp, Isogeny.Hom.degree_comp, Isogeny.Hom.degree_dual,
      Isogeny.Hom.degree_ofIsogeny, hψ_deg, hg_deg,
      show ℓ ^ a' * (ℓ ^ m * ℓ ^ a') = ℓ ^ (2 * a' + m) by ring]
  let p₁ : ℤ := QuadraticMap.polar (fun h ↦ (h.degree : ℤ)) x 1
  let q : ℤ := QuadraticMap.polar (fun h ↦ (h.degree : ℤ)) (x * α₀) 1
  have hdual_xa₁ : (x * α₀).dual = (-p₁) • α₀ + x * α₀ := by
    rw [Isogeny.Hom.mul_def, Isogeny.Hom.dual_comp, hα₀_dual,
      Isogeny.Hom.dual_eq_polar_smul_one_sub x]
    change (-α₀) * (p₁ • 1 - x) = (-p₁) • α₀ + x * α₀
    rw [neg_mul, mul_sub, mul_smul_comm, mul_one, neg_sub, sub_eq_add_neg, neg_smul, add_comm,
      hcomm_Ea α₀ x]
  have h2xa : (2 : ℤ) • (x * α₀) = q • 1 + p₁ • α₀ := by
    have heq := hdual_xa₁.symm.trans (Isogeny.Hom.dual_eq_polar_smul_one_sub (x * α₀))
    calc (2 : ℤ) • (x * α₀)
        = (x * α₀ + (-p₁) • α₀) + (x * α₀ + p₁ • α₀) := by rw [two_zsmul, neg_smul]; abel
      _ = (q • 1 - x * α₀) + (x * α₀ + p₁ • α₀) := by rw [add_comm (x * α₀), heq]
      _ = q • 1 + p₁ • α₀ := by abel
  have hlin : (2 * D₀) • x = (p₁ * D₀) • 1 + q • α₀ := by
    have hmul := congrArg (fun z : Isogeny.Hom E_a.toAffine E_a.toAffine ↦ z * α₀) h2xa
    dsimp only [D₀]; rw [smul_mul_assoc, mul_assoc, hα₀_sq, mul_smul_comm, mul_one, smul_smul,
      add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hα₀_sq, smul_smul] at hmul
    rw [add_comm ((p₁ * -(α₀.degree : ℤ)) • 1)]; exact hmul
  let a : ℤ := p₁ * D₀; let b : ℤ := q
  have hdual_ab : (a • (1 : Isogeny.Hom E_a.toAffine E_a.toAffine) + b • α₀).dual =
      a • 1 - b • α₀ := by
    rw [Isogeny.Hom.dual_add, Isogeny.Hom.dual_zsmul, Isogeny.Hom.dual_zsmul, Isogeny.Hom.one_def,
      Isogeny.Hom.dual_id, ← Isogeny.Hom.one_def, hα₀_dual, smul_neg, sub_eq_add_neg]
  have hnorm_ab : (a • (1 : Isogeny.Hom E_a.toAffine E_a.toAffine) + b • α₀).comp
      (a • 1 + b • α₀).dual = (a ^ 2 - D₀ * b ^ 2) • Isogeny.Hom.id E_a.toAffine := by
    rw [hdual_ab, ← Isogeny.Hom.mul_def]
    change (a • 1 + b • α₀) * (a • 1 - b • α₀) = (a ^ 2 - D₀ * b ^ 2) • 1
    rw [add_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hα₀_sq, smul_smul]
    rw [mul_comm b a, sub_add_sub_cancel, ← sub_smul]; congr 1; ring
  have hnorm_x : ((2 * D₀) • x).comp ((2 * D₀) • x).dual =
      ((2 * D₀) ^ 2 * (ℓ : ℤ) ^ (2 * a' + m)) • Isogeny.Hom.id E_a.toAffine := by
    rw [Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_zsmul, hx_deg, ← natCast_zsmul]
    congr 1; push_cast; rw [sq_abs]
  have heq_norm : a ^ 2 - D₀ * b ^ 2 = (2 * D₀) ^ 2 * (ℓ : ℤ) ^ (2 * a' + m) :=
    Isogeny.Hom.zsmul_id_injective (W₁ := E_a.toAffine)
      (hnorm_ab.symm.trans (by dsimp only [a, b]; rw [← hlin, hnorm_x]))
  have hℓ_int : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hℓp)
  have h2D₀_ndvd : ¬ (ℓ : ℤ) ∣ 2 * D₀ := fun hdvd ↦ by
    rcases hℓ_int.dvd_mul.mp hdvd with h2' | hD'
    · exact hℓ2 (le_antisymm
        (Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp h2')) hℓp.two_le)
    · exact hD₀_nsq ⟨0, by rw [(ZMod.intCast_zmod_eq_zero_iff_dvd D₀ ℓ).mpr hD', mul_zero]⟩
  obtain ⟨heven, ha_dvd, hb_dvd⟩ := sq_sub_mul_sq_eq_mul_pow_imp hD₀_nsq
    (fun hdvd ↦ h2D₀_ndvd (hℓ_int.dvd_of_dvd_pow hdvd)) (2 * a' + m) a b heq_norm
  obtain ⟨s, rfl⟩ : Even m := by rcases heven with ⟨k, hk⟩; exact ⟨k - a', by omega⟩
  have hs_pos : 1 ≤ s := by omega
  rw [show (2 * a' + (s + s)) / 2 = a' + s by omega] at ha_dvd hb_dvd
  obtain ⟨a₁, ha₁⟩ := ha_dvd; obtain ⟨b₁, hb₁⟩ := hb_dvd
  let N : ℤ := (ℓ : ℤ) ^ (a' + s)
  obtain ⟨u, v, huv⟩ := (hℓ_int.coprime_iff_not_dvd.mpr h2D₀_ndvd).pow_left (m := a' + s)
  let y : Isogeny.Hom E_a.toAffine E_a.toAffine := u • x + v • (a₁ • 1 + b₁ • α₀)
  have hxy : x = N • y := by
    have hlinN : (2 * D₀) • x = N • (a₁ • 1 + b₁ • α₀) := by
      change (2 * D₀) • x = a • 1 + b • α₀ at hlin
      rw [hlin, ha₁, hb₁, smul_add, smul_smul, smul_smul]
    calc x = (u * N + v * (2 * D₀)) • x := by rw [huv, one_smul]
      _ = u • (N • x) + v • (N • (a₁ • 1 + b₁ • α₀)) := by
          rw [add_smul, mul_smul, mul_smul, hlinN]
      _ = N • y := by dsimp [y]; rw [smul_comm u N x, smul_comm v N, ← smul_add]
  have hy_deg : y.degree = 1 := by
    have hdeg_xy := congrArg Isogeny.Hom.degree hxy
    rw [hx_deg, Isogeny.Hom.degree_zsmul, show N.natAbs ^ 2 = ℓ ^ (2 * a' + (s + s)) by
      dsimp [N]; rw [Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul]; congr 1; omega] at hdeg_xy
    exact (mul_left_cancel₀ (pow_ne_zero _ hℓp.ne_zero) (by rw [mul_one, ← hdeg_xy])).symm
  have hy_ne : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → y ≠ ε • 1 := fun ε hε heq ↦ by
    have hwrap1 : ψ₀.comp (x.comp ψ₀.dual) = ((ℓ : ℤ) ^ (2 * a')) • g := by
      dsimp [x]; rw [← Isogeny.Hom.comp_assoc, ← Isogeny.Hom.comp_assoc ψ₀ ψ₀.dual,
        Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, hψ_deg, Isogeny.Hom.nsmul_comp,
        Isogeny.Hom.id_comp, Isogeny.Hom.nsmul_comp, Isogeny.Hom.comp_assoc g ψ₀ ψ₀.dual,
        Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, hψ_deg, Isogeny.Hom.comp_nsmul,
        Isogeny.Hom.comp_id, ← natCast_zsmul, ← natCast_zsmul, smul_smul,
        show ((ℓ ^ a' : ℕ) : ℤ) * ((ℓ ^ a' : ℕ) : ℤ) = (ℓ : ℤ) ^ (2 * a') by
          push_cast; rw [← pow_add, two_mul]]
    have hwrap2 : ψ₀.comp (x.comp ψ₀.dual) = ((ℓ : ℤ) ^ (2 * a')) • ((ε * (ℓ : ℤ) ^ s) • 1) := by
      rw [show x = (ε * N) • 1 by rw [hxy, heq, smul_smul, mul_comm ε N],
        Isogeny.Hom.zsmul_comp, Isogeny.Hom.one_def, Isogeny.Hom.id_comp, Isogeny.Hom.comp_zsmul,
        Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, hψ_deg, ← Isogeny.Hom.one_def,
        ← natCast_zsmul, smul_smul, smul_smul]
      congr 1; dsimp [N]; rw [show 2 * a' = a' + a' by omega, pow_add, pow_add]; ring
    have hg_eq : g = (ε * (ℓ : ℤ) ^ s) • 1 :=
      smul_right_injective _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hℓp.ne_zero))
        (hwrap1.symm.trans hwrap2)
    exact hg_not_dvd ((ε * (ℓ : ℤ) ^ (s - 1)) • 1) (by
      rw [hg_eq, smul_smul]; congr 1
      conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ']
      ring)
  have hy_r : y * y.dual = 1 := by
    rw [Isogeny.Hom.mul_def, Isogeny.Hom.comp_dual_self, hy_deg, one_nsmul, Isogeny.Hom.one_def]
  have hy_l : y.dual * y = 1 := by
    rw [Isogeny.Hom.mul_def, Isogeny.Hom.dual_comp_self, hy_deg, one_nsmul, Isogeny.Hom.one_def]
  obtain ⟨C, hC⟩ := Isogeny.Hom.autGroupToUnits_surjective E_a.toAffine ⟨y, y.dual, hy_r, hy_l⟩
  have hCy : (Isogeny.Hom.autGroupToUnits E_a.toAffine C :
      Isogeny.Hom E_a.toAffine E_a.toAffine) = y := congrArg Units.val hC
  have hj_spec : E_a.j = 0 ∨ E_a.j = 1728 := by
    by_contra hj_not; push Not at hj_not
    rcases eq_one_or_eq_negVariableChange_of_smul_eq (E := E_a.toAffine)
        hj_not.1 hj_not.2 (MulAction.mem_stabilizer_iff.mp C.2) with hC1 | hCneg
    · rw [show C = 1 from Subtype.ext hC1, map_one, Units.val_one] at hCy
      exact hy_ne 1 (Or.inl rfl) (by rw [← hCy, one_zsmul])
    · exact hy_ne (-1) (Or.inr rfl) (by
        rw [← hCy, Isogeny.Hom.coe_autGroupToUnits]; simp_rw [hCneg]
        rw [Isogeny.variableChangeIsogeny_negVariableChange, Isogeny.Hom.ofIsogeny_negIsogeny,
          neg_one_zsmul])
  let f : ZMod p →+* Ω := ZMod.castHom dvd_rfl Ω
  have hp_ndvd2 : ¬ p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  have hp_ndvd3 : ¬ p ∣ 3 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  have h2z_ne : (2 : ZMod p) ≠ 0 :=
    fun h ↦ hp_ndvd2 ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h))
  have h3z_ne : (3 : ZMod p) ≠ 0 :=
    fun h ↦ hp_ndvd3 ((CharP.cast_eq_zero_iff (ZMod p) p 3).mp (by simpa using h))
  rcases hj_spec with hj0 | hj1728
  · let E₀ : WeierstrassCurve (ZMod p) := shortCurve 0 1
    have hE₀_Δ : E₀.Δ ≠ 0 := by
      rw [Δ_of_isShortNF]; dsimp [E₀]; rw [shortCurve_a₄, shortCurve_a₆, zero_pow (by decide),
        mul_zero, zero_add, one_pow, mul_one, show (-16 : ZMod p) = -(2 : ZMod p) ^ 4 by ring,
        show (27 : ZMod p) = (3 : ZMod p) ^ 3 by ring]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h2z_ne)) (pow_ne_zero 3 h3z_ne)
    let _ : E₀.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hE₀_Δ⟩
    have hE₀_j : E₀.j = 0 :=
      j_eq_zero (W := E₀) (by rw [c₄_of_isShortNF]; dsimp [E₀]; rw [shortCurve_a₄, mul_zero])
    let _ : (E₀.map f).IsElliptic := inferInstance
    obtain ⟨hss0, hcomm0⟩ := transfer_base_comm_ss E_a hE_a_ss hcomm_Ea E₀ f
      (by rw [hj0, map_j, hE₀_j, map_zero])
    obtain ⟨ζ, hζ'⟩ := exists_root_monic_quad (1 : Ω) 1
    replace hζ' : ζ ^ 2 + ζ + 1 = 0 := by simpa using hζ'
    let uζ := cubeRootUnityUnit hζ'; let Cζ : VariableChange Ω := VariableChange.scaleHom uζ
    have hE₀_map : E₀.map f = shortCurve (0 : Ω) 1 := by
      dsimp [E₀]; rw [map_shortCurve, map_zero, map_one]
    have hζ3 : ζ ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (ζ - 1) * hζ')
    have hCζ_mem : Cζ ∈ (E₀.map f).toAffine.autGroup := MulAction.mem_stabilizer_iff.mpr
      (congrArg WeierstrassCurve.toAffine (by
        rw [hE₀_map, VariableChange.scaleHom_smul_shortCurve, mul_zero]
        congr 1; rw [coe_cubeRootUnityUnit_inv, show (ζ ^ 2) ^ 6 * 1 = (ζ ^ 3) ^ 4 by ring, hζ3,
          one_pow]))
    let σ : Isogeny.Hom (E₀.map f).toAffine (E₀.map f).toAffine :=
      (Isogeny.Hom.autGroupToUnits (E₀.map f).toAffine ⟨Cζ, hCζ_mem⟩ : _)
    have huζ_cube : uζ ^ 3 = 1 := Units.ext (by push_cast; rw [coe_cubeRootUnityUnit]; exact hζ3)
    have hσ_cube : σ ^ 3 = 1 := congrArg Units.val
      (show (Isogeny.Hom.autGroupToUnits (E₀.map f).toAffine ⟨Cζ, hCζ_mem⟩) ^ 3 = 1 by
        rw [← map_pow, show (⟨Cζ, hCζ_mem⟩ : (E₀.map f).toAffine.autGroup) ^ 3 = 1 from
          Subtype.ext (by change Cζ ^ 3 = 1; dsimp [Cζ]; rw [← map_pow, huζ_cube, map_one]),
          map_one])
    have hσ_ne1 : σ ≠ 1 := fun h1 ↦ by
      have hC1 : (⟨Cζ, hCζ_mem⟩ : (E₀.map f).toAffine.autGroup) = 1 :=
        Isogeny.Hom.autGroupToUnits_injective _ <|
          Units.ext (by rw [map_one, Units.val_one]; exact h1)
      have hCζ1 : Cζ = 1 := by simpa [Cζ] using congrArg Subtype.val hC1
      have hζ1 : ζ = 1 := (coe_cubeRootUnityUnit hζ').symm.trans
        (congrArg Units.val (VariableChange.scaleHom_injective (hCζ1.trans (map_one _).symm)))
      have hz := hζ'; rw [hζ1] at hz; norm_num at hz
      exact hp_ndvd3 ((CharP.cast_eq_zero_iff Ω p 3).mp (by simpa using hz))
    have hσ_quad : σ * σ + σ + 1 = 0 :=
      (mul_eq_zero.mp (calc (σ - 1) * (σ * σ + σ + 1) = σ ^ 3 - 1 := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hσ_cube)).resolve_left (sub_ne_zero.mpr hσ_ne1)
    let τ : Isogeny.Hom (E₀.map f).toAffine (E₀.map f).toAffine := (2 : ℤ) • σ + 1
    have hτ_sq : τ * τ = (-(3 : ℤ)) • 1 := by
      calc ((2 : ℤ) • σ + 1) * ((2 : ℤ) • σ + 1)
          = (4 : ℤ) • (σ * σ + σ + 1) + (-(3 : ℤ)) • 1 := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              smul_smul, smul_add]; abel_nf
        _ = (-(3 : ℤ)) • 1 := by rw [hσ_quad, smul_zero, zero_add]
    exact false_of_comm_and_sq_eq_neg_mul hp5 E₀ hss0 f hcomm0 (Or.inr rfl) τ hτ_sq
  · let E₁ : WeierstrassCurve (ZMod p) := shortCurve 1 0
    have hE₁_Δ : E₁.Δ ≠ 0 := by
      rw [Δ_of_isShortNF]; dsimp [E₁]; rw [shortCurve_a₄, shortCurve_a₆, one_pow, mul_one,
        zero_pow (by decide), mul_zero, add_zero]
      rw [show (-16 : ZMod p) * 4 = -(2 : ZMod p) ^ 6 by ring]
      exact neg_ne_zero.mpr (pow_ne_zero 6 h2z_ne)
    let _ : E₁.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hE₁_Δ⟩
    have hE₁_j : E₁.j = 1728 := (j_eq_1728_iff E₁).mpr
      (by rw [c₆_of_isShortNF]; dsimp [E₁]; rw [shortCurve_a₆, mul_zero])
    let _ : (E₁.map f).IsElliptic := inferInstance
    obtain ⟨hss1, hcomm1⟩ := transfer_base_comm_ss E_a hE_a_ss hcomm_Ea E₁ f
      (by rw [hj1728, map_j, hE₁_j]; exact (map_ofNat f 1728).symm)
    obtain ⟨i, hi⟩ := exists_root_monic_quad (0 : Ω) 1
    have hi' : i ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa using hi)
    let ui := unitOfSqEqNegOne hi'; let Ci : VariableChange Ω := VariableChange.scaleHom ui
    have hE₁_map : E₁.map f = shortCurve (1 : Ω) 0 := by
      dsimp [E₁]; rw [map_shortCurve, map_one, map_zero]
    have hCi_mem : Ci ∈ (E₁.map f).toAffine.autGroup := MulAction.mem_stabilizer_iff.mpr
      (congrArg WeierstrassCurve.toAffine (by
        rw [hE₁_map, VariableChange.scaleHom_smul_shortCurve, mul_zero]
        congr 1; rw [coe_unitOfSqEqNegOne_inv, show (-i) ^ 4 * 1 = (i ^ 2) ^ 2 by ring, hi']
        ring))
    let C₁ : (E₁.map f).toAffine.autGroup := ⟨Ci, hCi_mem⟩
    let τ : Isogeny.Hom (E₁.map f).toAffine (E₁.map f).toAffine :=
      (Isogeny.Hom.autGroupToUnits (E₁.map f).toAffine C₁ : _)
    have hCi_sq : Ci * Ci = (E₁.map f).toAffine.negVariableChange := by
      have hui_sq : ui ^ 2 = -1 := Units.ext (by push_cast; rw [coe_unitOfSqEqNegOne]; exact hi')
      rw [show Ci * Ci = VariableChange.scaleHom (ui ^ 2) from (by dsimp [Ci]; rw [sq, map_mul]),
        hui_sq]
      ext <;> simp [VariableChange.scaleHom_u, VariableChange.scaleHom_r, VariableChange.scaleHom_s,
        VariableChange.scaleHom_t, hE₁_map]
    have hC_sq : C₁ * C₁ = ⟨(E₁.map f).toAffine.negVariableChange,
        MulAction.mem_stabilizer_iff.mpr (hCi_sq ▸ MulAction.mem_stabilizer_iff.mp (C₁ * C₁).2)⟩ :=
      Subtype.ext hCi_sq
    have hτ_sq : τ * τ = (-(1 : ℤ)) • 1 := calc
      τ * τ = (Isogeny.Hom.autGroupToUnits (E₁.map f).toAffine (C₁ * C₁) :
          Isogeny.Hom (E₁.map f).toAffine _) := by rw [map_mul, Units.val_mul]
        _ = (-(1 : ℤ)) • 1 := by
          rw [hC_sq, Isogeny.Hom.coe_autGroupToUnits,
            Isogeny.variableChangeIsogeny_negVariableChange, Isogeny.Hom.ofIsogeny_negIsogeny,
            neg_one_zsmul]
    exact false_of_comm_and_sq_eq_neg_mul hp5 E₁ hss1 f hcomm1 (Or.inl rfl) τ hτ_sq

/-- Every supersingular elliptic curve over an algebraically closed field of prime
characteristic `p` has a noncommutative endomorphism ring. -/
theorem exists_mul_ne_end_of_isSupersingular {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (W : WeierstrassCurve Ω) [W.IsElliptic]
    (hW : W.IsSupersingular p) :
    ∃ f g : TauCeti.Isogeny.Hom W.toAffine W.toAffine, f * g ≠ g * f := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hp_odd
  · exact exists_mul_ne_end_of_char_two W hW
  · by_cases hp3 : p = 3
    · subst hp3; exact exists_mul_ne_end_of_char_three W hW
    · have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
      by_contra hcomm; push Not at hcomm
      exact false_of_comm_of_isSupersingular_ge_five hp5 W hW hcomm

/-- For any supersingular elliptic curve `W` over an algebraically closed field of prime
characteristic `p`, `End(W)` is finitely generated, torsion-free, and free of `ℤ`-rank `4`. -/
theorem hom_free_finrank_eq_four_of_isSupersingular {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (W : WeierstrassCurve Ω) [W.IsElliptic]
    (hW : W.IsSupersingular p) :
    Module.Finite ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) ∧
      Module.IsTorsionFree ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) ∧
      Module.Free ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) ∧
      Module.finrank ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 4 := by
  obtain ⟨hfin, htf, hfree, _⟩ := hom_finite_free_finrank_le_four W W
  exact ⟨hfin, htf, hfree,
    finrank_end_eq_four_of_exists_mul_ne W (exists_mul_ne_end_of_isSupersingular W hW)⟩

/-- If `W₁` is supersingular over an algebraically closed field and `φ : W₁ → W₂` is an
isogeny, then `Hom(W₁, W₂)` is finitely generated, torsion-free, and free of `ℤ`-rank `4`. -/
theorem hom_free_finrank_eq_four_of_isogenous_of_isSupersingular {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {W₁ W₂ : WeierstrassCurve Ω} [W₁.IsElliptic] [W₂.IsElliptic]
    (hW₁ : W₁.IsSupersingular p) (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    Module.Finite ℤ (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) ∧
      Module.IsTorsionFree ℤ (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) ∧
      Module.Free ℤ (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) ∧
      Module.finrank ℤ (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) = 4 := by
  obtain ⟨hfin, htf, hfree, hle⟩ := hom_finite_free_finrank_le_four W₁ W₂
  obtain ⟨_, _, _, h4⟩ := hom_free_finrank_eq_four_of_isSupersingular W₁ hW₁
  let φ₀ := Isogeny.Hom.ofIsogeny φ
  let L : Isogeny.Hom W₁.toAffine W₁.toAffine →ₗ[ℤ] Isogeny.Hom W₁.toAffine W₂.toAffine :=
    (Isogeny.Hom.compLeftHom φ₀).toIntLinearMap
  have hL_inj : Function.Injective L := fun f g hfg ↦ by
    have hcomp := congrArg φ₀.dual.comp
      (by simpa [L, Isogeny.Hom.compLeftHom_apply] using hfg : φ₀.comp f = φ₀.comp g)
    rw [← Isogeny.Hom.comp_assoc, ← Isogeny.Hom.comp_assoc, Isogeny.Hom.dual_comp_self,
      Isogeny.Hom.degree_ofIsogeny, Isogeny.Hom.nsmul_comp, Isogeny.Hom.nsmul_comp,
      Isogeny.Hom.id_comp, Isogeny.Hom.id_comp, ← natCast_zsmul, ← natCast_zsmul] at hcomp
    let _ := isTorsionFree_hom_of_isElliptic W₁.toAffine W₁.toAffine
    exact smul_right_injective _ (Int.natCast_ne_zero.mpr φ.degree_pos.ne') hcomp
  exact ⟨hfin, htf, hfree, le_antisymm hle (h4 ▸ LinearMap.finrank_le_finrank_of_injective hL_inj)⟩

/-- For every supersingular elliptic curve `W` over an algebraically closed field `Ω` of
characteristic `p` and every prime `ℓ` invertible in `Ω`, `torsionRepresentation W.toAffine ℓ`
surjects onto `End_{ℤ/ℓℤ}(W[ℓ])`. -/
theorem end_torsionRepresentation_surjective_of_isSupersingular {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] [DecidableEq Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (W : WeierstrassCurve Ω) [W.IsElliptic] (hW : W.IsSupersingular p)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) :
    Function.Surjective (TauCeti.Isogeny.Hom.torsionRepresentation W.toAffine ℓ) := by
  obtain ⟨_, _, _, hrank⟩ := hom_free_finrank_eq_four_of_isSupersingular W hW
  let R := Isogeny.Hom W.toAffine W.toAffine
  let T := AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ)
  let ρ := Isogeny.Hom.torsionRepresentation W.toAffine ℓ
  let bR : Module.Basis (Fin 4) ℤ R := (Module.finBasis ℤ R).reindex (finCongr hrank)
  let qMap : R →+ (Fin 4 → ZMod ℓ) :=
    { toFun := fun x i ↦ (bR.repr x i : ZMod ℓ)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hq_surj : Function.Surjective qMap := fun v ↦
    ⟨bR.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (v i).val), by ext i; simp [qMap]⟩
  have hq_ker : qMap.ker = (RingHom.ker ρ).toAddSubgroup := by
    ext x; simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, RingHom.mem_ker]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · choose c hc using fun i : Fin 4 ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp (congr_fun hx i)
      have hmul : x = (ℓ : R) * bR.repr.symm (Finsupp.equivFunOnFinite.symm c) :=
        bR.repr.injective (Finsupp.ext fun i ↦ by
          rw [show (ℓ : R) * _ = (ℓ : ℤ) • _ by rw [natCast_zsmul, nsmul_eq_mul], map_smul, hc i]
          simp)
      rw [hmul, map_mul, map_natCast]; ext v; simp
    · dsimp only [ρ] at hx; rw [Isogeny.Hom.torsionRepresentation_apply] at hx
      obtain ⟨g, rfl⟩ := exists_zsmul_eq_of_torsionLinearMap_eq_zero hℓ hx
      ext i; dsimp [qMap]; rw [map_smul]; simp
  let eQuot : R ⧸ RingHom.ker ρ ≃+ (Fin 4 → ZMod ℓ) :=
    (QuotientAddGroup.quotientAddEquivOfEq hq_ker).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective qMap hq_surj)
  have hcard_quot : Nat.card (R ⧸ RingHom.ker ρ) = ℓ ^ 4 := by
    rw [Nat.card_congr eQuot.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  obtain ⟨bT⟩ := W.nonempty_basis_torsionBy ℓ hℓ
  have hcard_end : Nat.card (Module.End (ZMod ℓ) T) = ℓ ^ 4 := by
    rw [Nat.card_congr ((LinearMap.toMatrix bT bT).toEquiv.trans Matrix.of.symm),
      Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; ring
  have hne4 : ℓ ^ 4 ≠ 0 := pow_ne_zero 4 (Fact.out : ℓ.Prime).ne_zero
  have _ : Finite (R ⧸ RingHom.ker ρ) := Nat.finite_of_card_ne_zero (hcard_quot ▸ hne4)
  have _ : Finite (Module.End (ZMod ℓ) T) := Nat.finite_of_card_ne_zero (hcard_end ▸ hne4)
  let _ := Fintype.ofFinite (R ⧸ RingHom.ker ρ); let _ := Fintype.ofFinite (Module.End (ZMod ℓ) T)
  have hbij : Function.Bijective (RingHom.kerLift ρ) :=
    (Fintype.bijective_iff_injective_and_card (RingHom.kerLift ρ)).mpr
      ⟨RingHom.kerLift_injective ρ, by
        simpa [Nat.card_eq_fintype_card] using hcard_quot.trans hcard_end.symm⟩
  intro u; obtain ⟨q, rfl⟩ := hbij.surjective u; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨f, rfl⟩

end SupersingularNoncomm

/-! ### Concrete rank-`4` witnesses in characteristics `2` and `3` -/

/- Over `AlgebraicClosure (ZMod 2)`, the Deuring curve `y² + y = x³` is supersingular and has
endomorphism ring of `ℤ`-rank `4`. -/
example :
    Module.finrank ℤ (TauCeti.Isogeny.Hom
      (WeierstrassCurve.deuringNormalForm (0 : AlgebraicClosure (ZMod 2))).toAffine
      (WeierstrassCurve.deuringNormalForm (0 : AlgebraicClosure (ZMod 2))).toAffine) = 4 := by
  let E := deuringNormalForm (0 : AlgebraicClosure (ZMod 2))
  have hss : E.IsSupersingular 2 :=
    (isSupersingular_iff_j_eq_zero_of_char_two).mpr j_deuringNormalForm_zero_of_char_two
  exact (hom_free_finrank_eq_four_of_isSupersingular E hss).2.2.2

/- Over `AlgebraicClosure (ZMod 3)`, the curve `y² = x³ - x` is supersingular and has
endomorphism ring of `ℤ`-rank `4`. -/
example :
    Module.finrank ℤ (TauCeti.Isogeny.Hom
      (TauCeti.CurveX3SubX.curve (AlgebraicClosure (ZMod 3))).toAffine
      (TauCeti.CurveX3SubX.curve (AlgebraicClosure (ZMod 3))).toAffine) = 4 := by
  let E := CurveX3SubX.curve (AlgebraicClosure (ZMod 3))
  have hss : E.IsSupersingular 3 :=
    (isSupersingular_iff_j_eq_zero_of_char_three).mpr j_curveX3SubX_of_char_three
  exact (hom_free_finrank_eq_four_of_isSupersingular E hss).2.2.2

end

end PaperLib.WeierstrassCurve

end
