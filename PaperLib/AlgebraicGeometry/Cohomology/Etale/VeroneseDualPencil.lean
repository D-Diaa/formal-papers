/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.VeroneseDualVariety
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.VanishingCycles.PicardLefschetz.MilnorLatticeMonodromy
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.BertiniPencil

/-!
# Lefschetz Pencils, Generic Dual Lines, and Vanishing-Cycle Monodromy Irreducibility

Lefschetz-pencil and vanishing-cycle monodromy machinery following Deligne–Katz (*SGA 7 II*,
Exposés XVII–XVIII) and Deligne (*La conjecture de Weil. I*, §§4–5), built on
`VeroneseDualVariety`.

## Main results

* **Weight preservation, pencil incidence, and generic dual lines**:
  * `norm_pow_eq_rpow_iff`: Frobenius norm-weight invariance under finite field extensions.
  * `pencilIncidence`, `pencilIncidence_fiber_unique_off_axis`,
    `pencilIncidence_fiber_univ_on_axis`: projective pencil incidence and its fibers off and on
    the axis.
  * `transverse_hyperplane_of_notMem_dualVariety`: hyperplanes outside `dualVariety` meet `Y`
    transversely at smooth points.
  * `exists_radical_veronese_pencil_section`: radical Bertini Veronese hyperplane sections in
    characteristic `0`.
  * `exists_eval_ne_zero_of_totalDegree_lt_card`: finite-field non-vanishing for polynomials of
    total degree `< |K|`.
  * `dualLinePoly`, `genericPencilPoly`, `irreducible_and_coprime_genericPencilPoly`:
    irreducibility and separability of `Δ(Y + T • H_∞)` over `FractionRing K[Y]`.
* **Critical roots and vanishing-cycle monodromy irreducibility**:
  * `mem_dualHypersurfaceSmoothLocus_of_simple_root`: simple roots of `dualLinePoly` lie in
    `dualHypersurfaceSmoothLocus`.
  * `transitive_gal_on_critical_roots`: transitive Galois action on roots of `genericPencilPoly`.
  * `submodule_le_radical_or_eq_vanishing_of_single_orbit`,
    `mem_vanishingRadical_iff_fixed_by_picardLefschetz`,
    `isSimple_vanishingQuotient_of_single_orbit`: Picard–Lefschetz irreducibility of
    `Van ⧸ (Van ∩ Van^⊥)` (*Weil I*, Cor. 5.5; *SGA 7 II*, Exp. XVIII §6).
* **Quadratic Veronese data and characteristic-`2` sharpness**:
  * `veroneseSurfacePatch`, `veroneseSurfaceConormal`, `veroneseDualCubic`: explicit affine patch,
    conormal frame, and dual cubic polynomial for `ν₂ : ℙ²_ℚ ↪ ℙ⁵_ℚ`.
  * `dropOne_charTwo_veroneseTwo_sharpness`: drop-one sharpness in characteristic `2` at `k = 2`.

## References
* P. Deligne and N. M. Katz (eds.), *Groupes de monodromie en géométrie algébrique. II* (SGA 7 II),
  LNM 340, Springer-Verlag, 1973, Exp. XVII (pp. 212–253) & Exp. XVIII (pp. 254–327),
  ISBN 3-540-06433-8, MR0354657, Zbl 0258.00005 / 0284.14006 / 0284.14007.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), 273–307, MR0340258,
  Zbl 0287.14001.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped BigOperators LinearAlgebra.Projectivization Matrix

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Weight Preservation, Pencil Incidence, and Generic Dual Lines -/

section WeightPreservationLefschetzPencil

/-- **Frobenius norm-weight invariance** under finite residue-field extensions `𝔽_q ⊂ 𝔽_{q^r}`
(`r ≥ 1`): `‖α ^ r‖ = (q ^ r) ^ (w / 2)` if and only if `‖α‖ = q ^ (w / 2)`. -/
theorem norm_pow_eq_rpow_iff {q r : ℕ} (hr : 1 ≤ r) (w : ℝ) (α : ℂ) :
    ‖α ^ r‖ = ((q ^ r : ℕ) : ℝ) ^ (w / 2) ↔ ‖α‖ = (q : ℝ) ^ (w / 2) := by
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  rw [norm_pow, show ((q ^ r : ℕ) : ℝ) ^ (w / 2) = ((q : ℝ) ^ (w / 2)) ^ r by
    rw [Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) r, ← Real.rpow_mul hq, mul_comm,
      Real.rpow_mul hq, Real.rpow_natCast]]
  exact pow_left_inj₀ (norm_nonneg α) (Real.rpow_nonneg hq (w / 2)) (by omega)

/-- Every finite field cardinality `q ≥ 2` admits `r ≥ 1` with `B < q ^ r`. -/
theorem exists_fieldExt_degree_gt {q : ℕ} (hq : 2 ≤ q) (B : ℕ) : ∃ r : ℕ, 1 ≤ r ∧ B < q ^ r :=
  ⟨B + 1, by omega, lt_of_lt_of_le (Nat.lt_succ_self B) <|
    le_trans (Nat.lt_two_pow_self (n := B + 1)).le (Nat.pow_le_pow_left hq (B + 1))⟩


section PencilIncidenceTransverseDualLine

/-- **Projective pencil incidence** (blow-up `Bl_Z(Y) ⊂ Y × ℙ¹` along `Z = Y ∩ H₀ ∩ H_∞`). -/
@[expose]
def pencilIncidence {K : Type*} [Field K] {M : ℕ} (Y : Set (ℙ K (Fin (M + 1) → K)))
    (H₀ H_inf : Fin (M + 1) → K) : Set (ℙ K (Fin (M + 1) → K) × ℙ K (Fin 2 → K)) :=
  {p | p.1 ∈ Y ∧ p.2.rep 0 * (H₀ ⬝ᵥ p.1.rep) + p.2.rep 1 * (H_inf ⬝ᵥ p.1.rep) = 0}

/-- Representative-independent membership criterion for `pencilIncidence`. -/
theorem mem_pencilIncidence_mk_iff {K : Type*} [Field K] {M : ℕ}
    {Y : Set (ℙ K (Fin (M + 1) → K))} {H₀ H_inf : Fin (M + 1) → K}
    {v : Fin (M + 1) → K} (hv : v ≠ 0) {w : Fin 2 → K} (hw : w ≠ 0) :
    (Projectivization.mk K v hv, Projectivization.mk K w hw) ∈ pencilIncidence Y H₀ H_inf ↔
      Projectivization.mk K v hv ∈ Y ∧ w 0 * (H₀ ⬝ᵥ v) + w 1 * (H_inf ⬝ᵥ v) = 0 := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp (Projectivization.mk K v hv).mk_rep
  obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp (Projectivization.mk K w hw).mk_rep
  have hdot (H : Fin (M + 1) → K) : H ⬝ᵥ (Projectivization.mk K v hv).rep = (c : K) * (H ⬝ᵥ v) := by
    rw [← hc, dotProduct_smul, Units.smul_def, smul_eq_mul]
  have hwi (i : Fin 2) : (Projectivization.mk K w hw).rep i = (d : K) * w i := by
    rw [← hd]; simp [Units.smul_def, smul_eq_mul]
  refine and_congr_right fun _ ↦ ?_
  rw [hdot H₀, hdot H_inf, hwi 0, hwi 1,
    show (d : K) * w 0 * ((c : K) * (H₀ ⬝ᵥ v)) + (d : K) * w 1 * ((c : K) * (H_inf ⬝ᵥ v)) =
      ((d : K) * (c : K)) * (w 0 * (H₀ ⬝ᵥ v) + w 1 * (H_inf ⬝ᵥ v)) by ring,
    mul_eq_zero, or_iff_right (mul_ne_zero d.ne_zero c.ne_zero)]

/-- Off the axis `Z = Y ∩ H₀ ∩ H_∞`, every `x ∈ Y \ Z` lies in a unique fiber of the pencil. -/
theorem pencilIncidence_fiber_unique_off_axis {K : Type*} [Field K] {M : ℕ}
    {Y : Set (ℙ K (Fin (M + 1) → K))} {H₀ H_inf : Fin (M + 1) → K}
    {x : ℙ K (Fin (M + 1) → K)} (hx : x ∈ Y) (hoff : H₀ ⬝ᵥ x.rep ≠ 0 ∨ H_inf ⬝ᵥ x.rep ≠ 0) :
    ∃! t : ℙ K (Fin 2 → K), (x, t) ∈ pencilIncidence Y H₀ H_inf := by
  let w : Fin 2 → K := ![-(H_inf ⬝ᵥ x.rep), H₀ ⬝ᵥ x.rep]
  have hw : w ≠ 0 := fun h0 ↦ hoff.elim (fun h ↦ h (by simpa [w] using congrFun h0 1))
    (fun h ↦ h (neg_eq_zero.mp (by simpa [w] using congrFun h0 0)))
  refine ⟨Projectivization.mk K w hw, ?_, fun t ht ↦ ?_⟩
  · dsimp only; rw [← x.mk_rep, mem_pencilIncidence_mk_iff]
    exact ⟨by simpa [x.mk_rep] using hx, by simp [w]; ring⟩
  · have ht2 : t.rep 0 * (H₀ ⬝ᵥ x.rep) + t.rep 1 * (H_inf ⬝ᵥ x.rep) = 0 := ht.2
    rw [← t.mk_rep, Projectivization.mk_eq_mk_iff]
    rcases hoff with h0 | h1
    · refine ⟨Units.mk0 (t.rep 1 * (H₀ ⬝ᵥ x.rep)⁻¹) (mul_ne_zero (fun ht1 ↦ t.rep_ne_zero
          (funext fun i ↦ by
            have ht0 := (mul_eq_zero.mp (by simpa [ht1] using ht2)).resolve_right h0
            fin_cases i <;> assumption)) (inv_ne_zero h0)), funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, w, Units.val_mk0]
        change t.rep 1 * (H₀ ⬝ᵥ x.rep)⁻¹ * -(H_inf ⬝ᵥ x.rep) = t.rep 0
        field_simp [h0]; linear_combination -ht2
      · simp [Units.smul_def, smul_eq_mul, w, h0]
    · refine ⟨Units.mk0 (-(t.rep 0 * (H_inf ⬝ᵥ x.rep)⁻¹)) (neg_ne_zero.mpr (mul_ne_zero
          (fun ht0 ↦ t.rep_ne_zero (funext fun i ↦ by
            have ht1 := (mul_eq_zero.mp (by simpa [ht0] using ht2)).resolve_right h1
            fin_cases i <;> assumption)) (inv_ne_zero h1))), funext fun i ↦ ?_⟩
      fin_cases i
      · simp [Units.smul_def, smul_eq_mul, w, h1]
      · simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, w, Units.val_mk0]
        change -(t.rep 0 * (H_inf ⬝ᵥ x.rep)⁻¹) * (H₀ ⬝ᵥ x.rep) = t.rep 1
        field_simp [h1]; linear_combination -ht2

/-- On the axis `Z = Y ∩ H₀ ∩ H_∞`, the exceptional fiber of `pencilIncidence → Y` is all `ℙ¹`. -/
theorem pencilIncidence_fiber_univ_on_axis {K : Type*} [Field K] {M : ℕ}
    {Y : Set (ℙ K (Fin (M + 1) → K))} {H₀ H_inf : Fin (M + 1) → K}
    {x : ℙ K (Fin (M + 1) → K)} (hx : x ∈ Y)
    (h0 : H₀ ⬝ᵥ x.rep = 0) (h1 : H_inf ⬝ᵥ x.rep = 0) (t : ℙ K (Fin 2 → K)) :
    (x, t) ∈ pencilIncidence Y H₀ H_inf := ⟨hx, by rw [h0, h1]; simp⟩

/-- **Transversality off `Y^∨`**: any `H ∉ dualVariety K Y` meets `Y` transversely at smooth `x`. -/
theorem transverse_hyperplane_of_notMem_dualVariety {K : Type*} [Field K] {M : ℕ}
    {Y : Set (ℙ K (Fin (M + 1) → K))} {x H : ℙ K (Fin (M + 1) → K)}
    (hx : Projectivization.IsSmoothPoint Y x) (hH : H ∉ dualVariety K Y) :
    ∃ v ∈ Projectivization.affineTangentSpace Y x, v ⬝ᵥ H.rep ≠ 0 := by
  by_contra! hall
  rw [dualVariety_eq_projZariskiClosure] at hH
  exact hH (Projectivization.subset_projZariskiClosure _
    ⟨(x, H), ⟨mem_tangentHyperplaneIncidence_iff.mpr
      ⟨((Projectivization.isSmoothPoint_def Y x).mp hx).1, hall⟩, hx⟩, rfl⟩)

/-- **Radical Bertini Veronese hyperplane section** (char `0`, algebraically closed `K`). -/
theorem exists_radical_veronese_pencil_section {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n s k : ℕ} (hk : 1 ≤ k) (g : Fin s → MvPolynomial (Fin (n + 1)) K) (d : Fin s → ℕ)
    (F₀ F_inf : MvPolynomial (Fin (n + 1)) K) (hg : ∀ j, (g j).IsHomogeneous (d j))
    (hF₀ : F₀.IsHomogeneous k) (hF_inf : F_inf.IsHomogeneous k)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (n + 1)) K)
      (List.ofFn g ++ [F₀, F_inf])) (hrad : (Ideal.ofList (List.ofFn g)).IsRadical) :
    ∃ ψ : MvPolynomial (Fin (n + 1)) K, ψ.IsHomogeneous 0 ∧
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin (n + 1)) K)
        (List.ofFn g ++ [F₀ - ψ * F_inf, F_inf]) ∧
      (Ideal.ofList (List.ofFn g ++ [F₀ - ψ * F_inf])).IsRadical := by
  simpa [Nat.sub_self] using
    MvPolynomial.exists_bertini_pencil_isRadical g d F₀ F_inf k k hk le_rfl hg hF₀ hF_inf hreg hrad

/-- **Finite-field non-vanishing bound**: every nonzero `P ∈ K[X₀, …, X_{n-1}]` with
`P.totalDegree < |K|` has a non-vanishing `K`-point. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_card {K : Type*} [Field K] [Fintype K] :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) K},
      P ≠ 0 → P.totalDegree < Fintype.card K → ∃ v : Fin n → K, eval v P ≠ 0
  | 0, P, hP, _ => ⟨Fin.elim0, fun h0 ↦ hP <| by
      have hC : P = C (P.coeff 0) := by
        ext s; rw [show s = 0 from Subsingleton.elim s 0, coeff_C]; simp
      rw [hC, eval_C] at h0; rw [hC, h0, map_zero]⟩
  | n + 1, P, hP, hdeg => by
    classical
    let Q := finSuccEquiv K n P
    have hlc0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
      (fun h0 ↦ hP ((finSuccEquiv K n).map_eq_zero_iff.mp h0))
    have hlc_deg : Q.leadingCoeff.totalDegree + Q.natDegree ≤ P.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree hlc0
    obtain ⟨v', hv'⟩ := exists_eval_ne_zero_of_totalDegree_lt_card hlc0 (by omega)
    let p₁ : Polynomial K := Q.map (eval v')
    have hp₁_deg : p₁.natDegree = Q.natDegree := le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by simpa [p₁, Polynomial.coeff_map] using hv'))
    have hp₁0 : p₁ ≠ 0 := fun h0 ↦ hv' (by
      have := congrArg (fun f : Polynomial K ↦ f.coeff Q.natDegree) h0
      simpa [p₁, Polynomial.coeff_map] using this)
    have hcard : p₁.roots.toFinset.card < Fintype.card K :=
      lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p₁)) (by omega)
    obtain ⟨a, ha⟩ : ∃ a : K, a ∉ p₁.roots.toFinset := by
      by_contra! hall
      have hle := Finset.card_le_card (s := Finset.univ) fun x _ ↦ hall x
      rw [Finset.card_univ] at hle; omega
    refine ⟨Fin.cons a v', fun h0 ↦ ha (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hp₁0).mpr ?_))⟩
    simpa [p₁, Q, Polynomial.eval_map, eval_eq_eval_mv_eval'] using h0

/-- Restriction of a dual hypersurface form `Δ` to the dual line `t ↦ H₀ + t • H_∞`. -/
@[expose] def dualLinePoly {K : Type*} [CommRing K] {M : ℕ}
    (H₀ H_inf : Fin (M + 1) → K) (Δ : MvPolynomial (Fin (M + 1)) K) : Polynomial K :=
  aeval (fun i ↦ Polynomial.C (H₀ i) + Polynomial.C (H_inf i) * Polynomial.X) Δ

/-- `dualLinePoly` on constant polynomials. -/
@[simp] theorem dualLinePoly_C {K : Type*} [CommRing K] {M : ℕ}
    (H₀ H_inf : Fin (M + 1) → K) (c : K) :
    dualLinePoly H₀ H_inf (C c) = Polynomial.C c := by
  simp [dualLinePoly]

/-- `dualLinePoly` on coordinate variables `X i`. -/
@[simp] theorem dualLinePoly_X {K : Type*} [CommRing K] {M : ℕ}
    (H₀ H_inf : Fin (M + 1) → K) (i : Fin (M + 1)) :
    dualLinePoly H₀ H_inf (X i) = Polynomial.C (H₀ i) + Polynomial.C (H_inf i) * Polynomial.X := by
  simp [dualLinePoly]

/-- Universal dual-line restriction `Δ(Y + T • H_∞) ∈ K[Y₀, …, Y_M][T]`. -/
@[expose] def genericPencilPoly {K : Type*} [CommRing K] {M : ℕ}
    (H_inf : Fin (M + 1) → K) (Δ : MvPolynomial (Fin (M + 1)) K) :
    Polynomial (MvPolynomial (Fin (M + 1)) K) :=
  aeval (fun i ↦ Polynomial.C (X i) + Polynomial.C (C (H_inf i)) * Polynomial.X) Δ

/-- `genericPencilPoly` on constant polynomials. -/
@[simp] theorem genericPencilPoly_C {K : Type*} [CommRing K] {M : ℕ}
    (H_inf : Fin (M + 1) → K) (c : K) :
    genericPencilPoly H_inf (C c) = Polynomial.C (C c) := by
  change aeval (R := K) _ (C c) = _; rw [aeval_C]; rfl

/-- `genericPencilPoly` on coordinate variables `X i`. -/
@[simp] theorem genericPencilPoly_X {K : Type*} [CommRing K] {M : ℕ}
    (H_inf : Fin (M + 1) → K) (i : Fin (M + 1)) :
    genericPencilPoly H_inf (X i) =
      Polynomial.C (X i) + Polynomial.C (C (H_inf i)) * Polynomial.X := by
  simp [genericPencilPoly]

private lemma map_eval_genericPencilPoly {K : Type*} [CommRing K] {M : ℕ}
    (H₀ H_inf : Fin (M + 1) → K) (Δ : MvPolynomial (Fin (M + 1)) K) :
    (genericPencilPoly H_inf Δ).map (eval H₀) = dualLinePoly H₀ H_inf Δ :=
  RingHom.congr_fun (by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.algebraMap_eq]
    · intro i; simp :
      (Polynomial.mapRingHom (eval H₀)).comp (aeval (R := K) (fun i ↦ Polynomial.C (X i) +
        Polynomial.C (C (H_inf i)) * Polynomial.X)).toRingHom =
      (aeval (R := K) (fun i ↦ Polynomial.C (H₀ i) +
        Polynomial.C (H_inf i) * Polynomial.X)).toRingHom) Δ

/-- Chain rule for `genericPencilPoly`: differentiating in `T` evaluates `∑ i, H_∞ i • ∂_i Δ`. -/
theorem derivative_genericPencilPoly {K : Type*} [CommRing K] {M : ℕ}
    (H_inf : Fin (M + 1) → K) (Δ : MvPolynomial (Fin (M + 1)) K) :
    (genericPencilPoly H_inf Δ).derivative =
      genericPencilPoly H_inf (∑ i : Fin (M + 1), C (H_inf i) * pderiv i Δ) := by
  induction Δ using MvPolynomial.induction_on with
  | C a => simp [genericPencilPoly]
  | add p q ihp ihq =>
    simp only [genericPencilPoly, map_add] at ihp ihq ⊢
    rw [ihp, ihq, ← map_add]; congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_add _ _ _).symm
  | mul_X p j ih =>
    simp only [genericPencilPoly, map_mul, aeval_X, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X, zero_add,
      mul_one] at ih ⊢
    rw [ih, show (∑ i, C (H_inf i) * pderiv i (p * X j)) =
        (∑ i, C (H_inf i) * pderiv i p) * X j + C (H_inf j) * p by
      simp_rw [pderiv_mul, pderiv_X, mul_add, Finset.sum_add_distrib, Finset.sum_mul]; congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp [mul_comm],
      map_add, map_mul, map_mul, aeval_X, aeval_C,
      show algebraMap K (Polynomial (MvPolynomial (Fin (M + 1)) K)) (H_inf j) =
        Polynomial.C (C (H_inf j)) from rfl]; ring

/-- Chain rule for `dualLinePoly`. -/
theorem derivative_dualLinePoly {K : Type*} [CommRing K] {M : ℕ}
    (H₀ H_inf : Fin (M + 1) → K) (Δ : MvPolynomial (Fin (M + 1)) K) :
    (dualLinePoly H₀ H_inf Δ).derivative =
      dualLinePoly H₀ H_inf (∑ i : Fin (M + 1), C (H_inf i) * pderiv i Δ) := by
  rw [← map_eval_genericPencilPoly, Polynomial.derivative_map, derivative_genericPencilPoly,
    map_eval_genericPencilPoly]

private lemma coeff_mul_add_of_natDegree_le {R : Type*} [CommRing R] {f g : Polynomial R}
    {a b : ℕ} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  by_cases ha : f.natDegree = a
  · by_cases hb : g.natDegree = b
    · rw [← ha, ← hb, Polynomial.natDegree_add_coeff_mul]
    · rw [Polynomial.natDegree_lt_coeff_mul (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hg hb), mul_zero]
  · rw [Polynomial.natDegree_lt_coeff_mul (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hf ha), zero_mul]

private lemma genericPencilPoly_coeff_of_isHomogeneous {K : Type*} [CommRing K] {M m : ℕ}
    (H_inf : Fin (M + 1) → K) {h : MvPolynomial (Fin (M + 1)) K} (hh : h.IsHomogeneous m) :
    (∀ k, m < k → (genericPencilPoly H_inf h).coeff k = 0) ∧
      (genericPencilPoly H_inf h).coeff m = C (eval H_inf h) := by
  let g (i : Fin (M + 1)) : Polynomial (MvPolynomial (Fin (M + 1)) K) :=
    Polynomial.C (X i) + Polynomial.C (C (H_inf i)) * Polynomial.X
  induction hh using IsWeightedHomogeneous.induction_on with
  | zero => simp [genericPencilPoly]
  | add p q _ _ ih₁ ih₂ =>
    have hadd : genericPencilPoly H_inf (p + q) =
        genericPencilPoly H_inf p + genericPencilPoly H_inf q := map_add _ p q
    exact ⟨fun k hk ↦ by rw [hadd, Polynomial.coeff_add, ih₁.1 k hk, ih₂.1 k hk, add_zero],
      by rw [hadd, Polynomial.coeff_add, ih₁.2, ih₂.2, map_add, map_add]⟩
  | monomial s a hs =>
    have hdeg_le (i : Fin (M + 1)) : (g i).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])))
    have hpow (i : Fin (M + 1)) (e : ℕ) :
        (g i ^ e).natDegree ≤ e ∧ (g i ^ e).coeff e = C (H_inf i ^ e) := by
      induction e with
      | zero => simp
      | succ e ihe =>
        rw [pow_succ]; refine ⟨Polynomial.natDegree_mul_le.trans (by have := hdeg_le i; omega), ?_⟩
        rw [coeff_mul_add_of_natDegree_le ihe.1 (hdeg_le i), ihe.2,
          show (g i).coeff 1 = C (H_inf i) by simp [g], ← map_mul, pow_succ]
    have hm : ∑ i ∈ s.support, s i = m := by simpa [Finsupp.weight_apply, Finsupp.sum] using hs
    have hprod : ∀ t : Finset (Fin (M + 1)), (∏ i ∈ t, g i ^ s i).natDegree ≤ ∑ i ∈ t, s i ∧
        (∏ i ∈ t, g i ^ s i).coeff (∑ i ∈ t, s i) = C (∏ i ∈ t, H_inf i ^ s i) := by
      intro t; classical
      induction t using Finset.induction with
      | empty => simp
      | @insert i t hi iht =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
        exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hpow i (s i)).1 iht.1), by
          rw [coeff_mul_add_of_natDegree_le (hpow i (s i)).1 iht.1, (hpow i (s i)).2, iht.2,
            ← map_mul]⟩
    obtain ⟨hpd, hpc⟩ := hprod s.support; rw [hm] at hpd hpc
    have hval : genericPencilPoly H_inf (monomial s a) =
        Polynomial.C (C a) * ∏ i ∈ s.support, g i ^ s i := by
      rw [genericPencilPoly, aeval_monomial]; rfl
    exact ⟨fun k hk ↦ by rw [hval, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpd hk), mul_zero],
      by rw [hval, Polynomial.coeff_C_mul, hpc, ← map_mul, eval_monomial]; rfl⟩

/-- Over any field `K`, for an irreducible homogeneous form `Δ` of degree `δ ≥ 1` and direction
`H_∞` with `eval H_∞ Δ ≠ 0` and `∑ i, H_∞ i • ∂_i Δ ≠ 0`, `Q_L(T) = Δ(Y + T • H_∞)` over
`FractionRing K[Y]` is irreducible of degree `δ` and separable (`IsCoprime Q_L Q_L'`). -/
theorem irreducible_and_coprime_genericPencilPoly {K : Type*} [Field K] {M δ : ℕ}
    {Δ : MvPolynomial (Fin (M + 1)) K} (hΔ_irr : Irreducible Δ) (hΔ_hom : Δ.IsHomogeneous δ)
    (hδ : 1 ≤ δ) {H_inf : Fin (M + 1) → K} (hinf : eval H_inf Δ ≠ 0)
    (hdir : (∑ i : Fin (M + 1), C (H_inf i) * pderiv i Δ) ≠ 0) :
    let R := MvPolynomial (Fin (M + 1)) K
    let Q := genericPencilPoly H_inf Δ
    let Q_L := Q.map (algebraMap R (FractionRing R))
    Q.natDegree = δ ∧ Q.leadingCoeff = C (eval H_inf Δ) ∧
      Irreducible Q_L ∧ IsCoprime Q_L Q_L.derivative := by
  intro R Q Q_L
  obtain ⟨hhigh, htop⟩ := genericPencilPoly_coeff_of_isHomogeneous H_inf hΔ_hom
  have hdeg : Q.natDegree = δ := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hhigh)
    (Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact C_ne_zero.mpr hinf))
  have hprim : Q.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨g, hg⟩ ↦ by
    have hcl := congrArg (fun f : Polynomial R ↦ f.coeff δ) hg
    rw [Polynomial.coeff_C_mul, htop] at hcl
    exact isUnit_of_dvd_unit ⟨g.coeff δ, hcl⟩ ((isUnit_iff_ne_zero.mpr hinf).map C)
  let sh (s : K) : R →+* Polynomial R := (aeval (R := K) (fun i ↦
    Polynomial.C (X i) + Polynomial.C (C (s * H_inf i)) * Polynomial.X)).toRingHom
  have hshC (s c : K) : sh s (C c) = Polynomial.C (C c) := by
    change aeval _ (C c) = _; rw [aeval_C]; rfl
  have hshX (s : K) (i : Fin (M + 1)) : sh s (X i) =
      Polynomial.C (X i) + Polynomial.C (C (s * H_inf i)) * Polynomial.X := aeval_X _ i
  have hsh1 (p : R) : sh 1 p = genericPencilPoly H_inf p := by
    simp only [sh, genericPencilPoly, one_mul]; rfl
  have hcomp (s : K) : (Polynomial.eval₂RingHom (sh s) Polynomial.X).comp
      (Polynomial.eval₂RingHom (sh (-s)) Polynomial.X) = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro c; simp [hshC]
      · intro i; simp [hshX, hshC, neg_mul, map_neg]
    · simp
  let eΦ : Polynomial R ≃+* Polynomial R :=
    { Polynomial.eval₂RingHom (sh 1) Polynomial.X with
      invFun := Polynomial.eval₂RingHom (sh (-1)) Polynomial.X
      left_inv := fun p ↦ by simpa using RingHom.congr_fun (hcomp (-1)) p
      right_inv := fun p ↦ RingHom.congr_fun (hcomp 1) p }
  have hCΔ_irr : Irreducible (Polynomial.C Δ : Polynomial R) := by
    refine ⟨fun hu ↦ hΔ_irr.not_isUnit (Polynomial.isUnit_C.mp hu), fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h ↦ hΔ_irr.ne_zero (by simpa [h] using hab)
    have hb0 : b ≠ 0 := fun h ↦ hΔ_irr.ne_zero (by simpa [h] using hab)
    have hnd := congrArg Polynomial.natDegree hab
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul ha0 hb0] at hnd
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : a.natDegree = 0),
      Polynomial.eq_C_of_natDegree_eq_zero (by omega : b.natDegree = 0)] at hab ⊢
    rw [← map_mul] at hab
    exact (hΔ_irr.isUnit_or_isUnit (Polynomial.C_injective hab)).imp
      (fun hu ↦ hu.map Polynomial.C) (fun hu ↦ hu.map Polynomial.C)
  have hQL_irr : Irreducible Q_L :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing R)).mp <|
      (show eΦ (Polynomial.C Δ) = Q from (Polynomial.eval₂_C _ _).trans (hsh1 Δ)) ▸
        (MulEquiv.irreducible_iff eΦ.toMulEquiv).mpr hCΔ_irr
  have hQ'_ne : Q.derivative ≠ 0 := fun h0 ↦ hdir <| by
    have hev0 : (Polynomial.evalRingHom (0 : R)).comp (sh 1) = RingHom.id R := by
      apply MvPolynomial.ringHom_ext
      · intro c; rw [RingHom.comp_apply, hshC]; simp [Polynomial.coe_evalRingHom]
      · intro i; rw [RingHom.comp_apply, hshX]; simp [Polynomial.coe_evalRingHom]; rfl
    have h0' := congrArg (Polynomial.evalRingHom (0 : R)) h0
    rw [derivative_genericPencilPoly, ← hsh1, map_zero] at h0'
    exact (RingHom.congr_fun hev0 _).symm.trans h0'
  have hQL'_ne : Q_L.derivative ≠ 0 := by
    rw [Polynomial.derivative_map]
    exact fun h0 ↦ hQ'_ne (Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))
      (by simpa using h0))
  have hQL_deg : Q_L.natDegree = δ := by
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)),
      hdeg]
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, htop], hQL_irr,
    hQL_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have hle := Polynomial.natDegree_le_of_dvd hdvd hQL'_ne
      have hlt := Polynomial.natDegree_derivative_lt (by omega : Q_L.natDegree ≠ 0); omega⟩


end PencilIncidenceTransverseDualLine

end WeightPreservationLefschetzPencil

/-! ### Section 2: Irreducible Dual Variety and Single Monodromy Orbit of Vanishing Cycles -/

section MonodromyOrbitVanishingCycles


/-- Every simple root `t` of `dualLinePoly H₀ H_inf Δ` gives a point in
`dualHypersurfaceSmoothLocus Δ`. -/
theorem mem_dualHypersurfaceSmoothLocus_of_simple_root {K : Type*} [Field K] {M δ : ℕ}
    {Δ : MvPolynomial (Fin (M + 1)) K} (hΔ_hom : Δ.IsHomogeneous δ)
    {H₀ H_inf : Fin (M + 1) → K} {t : K}
    (hroot : (dualLinePoly H₀ H_inf Δ).eval t = 0)
    (hder : (dualLinePoly H₀ H_inf Δ).derivative.eval t ≠ 0) (hv : H₀ + t • H_inf ≠ 0) :
    Projectivization.mk K (H₀ + t • H_inf) hv ∈ dualHypersurfaceSmoothLocus Δ := by
  have hev_line (p : MvPolynomial (Fin (M + 1)) K) :
      (dualLinePoly H₀ H_inf p).eval t = eval (H₀ + t • H_inf) p := RingHom.congr_fun (by
    apply MvPolynomial.ringHom_ext
    · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_evalRingHom, aeval_C, eval_C]; exact Polynomial.eval_C
    · intro i; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_evalRingHom, aeval_X, eval_X, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] :
      (Polynomial.evalRingHom t).comp (aeval (R := K) (fun i ↦ Polynomial.C (H₀ i) +
        Polynomial.C (H_inf i) * Polynomial.X)).toRingHom = eval (H₀ + t • H_inf)) p
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp
    (Projectivization.mk K (H₀ + t • H_inf) hv).mk_rep
  have hrep : (Projectivization.mk K (H₀ + t • H_inf) hv).rep = (c : K) • (H₀ + t • H_inf) :=
    hc.symm
  refine mem_dualHypersurfaceSmoothLocus_iff.mpr
    ⟨by rw [hrep, hΔ_hom.eval_smul, ← hev_line, hroot, mul_zero], ?_⟩
  rw [derivative_dualLinePoly, hev_line, map_sum] at hder
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hder
  have hpi : eval (H₀ + t • H_inf) (pderiv i Δ) ≠ 0 := by
    rw [map_mul, eval_C] at hi; exact right_ne_zero_of_mul hi
  have hpd_hom : (pderiv i Δ).IsHomogeneous (δ - 1) := fun m hm ↦ by
    rw [coeff_pderiv] at hm; have hw := hΔ_hom (fun h0 ↦ hm (by rw [h0, zero_mul]))
    change (Finsupp.weight fun _ ↦ (1 : ℕ)) (m + Finsupp.single i 1) = δ at hw
    change (Finsupp.weight fun _ ↦ (1 : ℕ)) m = δ - 1
    rw [← Finsupp.degree_eq_weight_one] at hw ⊢; rw [map_add, Finsupp.degree_single] at hw; omega
  exact ⟨i, by rw [hrep, hpd_hom.eval_smul]; exact mul_ne_zero (pow_ne_zero _ c.ne_zero) hpi⟩

/-- **Irreducible dual variety ⇒ transitive monodromy on critical values (*SGA 7 II*, XVII §3)**:
`Gal(E / FractionRing K[Y])` acts transitively on the roots of `Q_L(T) = Δ(Y + T • H_∞)`. -/
theorem transitive_gal_on_critical_roots {K : Type*} [Field K] {M δ : ℕ}
    {Δ : MvPolynomial (Fin (M + 1)) K} (hΔ_irr : Irreducible Δ) (hΔ_hom : Δ.IsHomogeneous δ)
    (hδ : 1 ≤ δ) {H_inf : Fin (M + 1) → K} (hinf : eval H_inf Δ ≠ 0)
    (hdir : (∑ i : Fin (M + 1), C (H_inf i) * pderiv i Δ) ≠ 0) :
    let F := FractionRing (MvPolynomial (Fin (M + 1)) K)
    let Q_L := (genericPencilPoly H_inf Δ).map (algebraMap _ F)
    Q_L.Separable ∧ ∀ (E : Type*) [Field E] [Algebra F E] [Normal F E] (s₁ s₂ : E),
      Polynomial.aeval s₁ Q_L = 0 → Polynomial.aeval s₂ Q_L = 0 →
      ∃ σ : E ≃ₐ[F] E, σ s₁ = s₂ := by
  intro F Q_L
  obtain ⟨_, _, hQL_irr, hcop⟩ :=
    irreducible_and_coprime_genericPencilPoly hΔ_irr hΔ_hom hδ hinf hdir
  refine ⟨hcop, fun E _ _ _ s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  have hlc0 : Q_L.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQL_irr.ne_zero
  let Q_m : Polynomial F := Polynomial.C Q_L.leadingCoeff⁻¹ * Q_L
  have hQm_mon : Q_m.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc0]
  have hQm_irr : Irreducible Q_m := (Associated.irreducible_iff
    ⟨((isUnit_iff_ne_zero.mpr (inv_ne_zero hlc0)).map Polynomial.C).unit,
      by change Q_L * Polynomial.C Q_L.leadingCoeff⁻¹ = Q_m; simp [Q_m, mul_comm]⟩).mp hQL_irr
  have hs₂m : Polynomial.aeval s₂ Q_m = 0 := by simp [Q_m, hs₂]
  have hmin : minpoly F s₂ = Q_m := (minpoly.eq_of_irreducible_of_monic hQm_irr hs₂m hQm_mon).symm
  exact minpoly.exists_algEquiv_of_root (⟨Q_m, hQm_mon.ne_zero, hs₂m⟩ : IsAlgebraic F s₂)
    (hmin ▸ by simp [Q_m, hs₁])

section VanishingOrbitIrreducibility

open PaperLib.AlgebraicGeometry.PicardLefschetz

/-- Vanishing submodule `Van = span_K {δ_s | s ∈ S}` generated by the vanishing cycles. -/
@[expose]
def vdpVanishingSubmodule {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (_Λ : VanishingCycleLattice K V) {S : Type*} (δ : S → V) : Submodule K V :=
  Submodule.span K (Set.range δ)

/-- Radical `Van ∩ Van^⊥` of the intersection pairing restricted to `Van`. -/
@[expose]
def vdpVanishingRadical {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (Λ : VanishingCycleLattice K V) {S : Type*} (δ : S → V) :
    Submodule K (vdpVanishingSubmodule Λ δ) where
  carrier := {x | ∀ y ∈ vdpVanishingSubmodule Λ δ, Λ.form x.1 y = 0}
  zero_mem' _ _ := by simp
  add_mem' ha hb y hy := by simp [ha y hy, hb y hy]
  smul_mem' c _ ha y hy := by simp [ha y hy]

private lemma plSign_cast_ne_zero {K : Type*} [Field K] (d : ℕ) : (plSign d : K) ≠ 0 := fun h0 ↦ by
  have h1 : (plSign d : K) * (plSign d : K) = 1 := by
    rw [← Int.cast_mul, plSign_mul_self, Int.cast_one]
  rw [h0, zero_mul] at h1; exact zero_ne_one h1

/-- **Deligne (*Weil I*, Cor. 5.5) & Katz (*SGA 7 II*, XVIII §6) Monodromy Irreducibility
Dichotomy**: if `G` contains all Picard–Lefschetz reflections `s_{δ_s}` and acts transitively on
`{±δ_s | s : S}` up to sign, every `G`-invariant `W ≤ Van` satisfies `W ≤ Van^⊥` or `W = Van`. -/
theorem submodule_le_radical_or_eq_vanishing_of_single_orbit {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (Λ : VanishingCycleLattice K V) {S : Type*} (δ : S → V)
    (hδ : ∀ s, δ s ∈ Λ.vanishingCycles) {G : Type*} [Group G] (ρ : G →* (V ≃ₗ[K] V))
    (hPL : ∀ s : S, ∃ g : G, ρ g = picardLefschetzReflection Λ (hδ s))
    (hTrans : ∀ s₁ s₂ : S, ∃ g : G, ρ g (δ s₁) = δ s₂ ∨ ρ g (δ s₁) = -δ s₂)
    (W : Submodule K V) (hW_le : W ≤ vdpVanishingSubmodule Λ δ)
    (hW_inv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W) :
    (∀ w ∈ W, ∀ y ∈ vdpVanishingSubmodule Λ δ, Λ.form w y = 0) ∨ W = vdpVanishingSubmodule Λ δ := by
  by_cases hrad : ∀ w ∈ W, ∀ s : S, Λ.form w (δ s) = 0
  · refine Or.inl fun w hw y hy ↦ Submodule.span_induction (fun _ ⟨s, hs⟩ ↦ hs ▸ hrad w hw s)
      (by simp) (fun _ _ _ _ ih1 ih2 ↦ by simp [ih1, ih2]) (fun _ _ _ ih ↦ by simp [ih]) hy
  · push Not at hrad; obtain ⟨w, hwW, s₀, hne⟩ := hrad; obtain ⟨g₀, hg₀⟩ := hPL s₀
    have hdiff : w - ρ g₀ w ∈ W := W.sub_mem hwW (hW_inv g₀ w hwW)
    rw [hg₀, picardLefschetzReflection_apply, sub_sub_cancel] at hdiff
    have hc_ne : plSign Λ.fiberDim • Λ.form w (δ s₀) ≠ 0 := by
      rw [zsmul_eq_mul]; exact mul_ne_zero (plSign_cast_ne_zero Λ.fiberDim) hne
    have hδ₀ : δ s₀ ∈ W := by
      have hsm := W.smul_mem (plSign Λ.fiberDim • Λ.form w (δ s₀))⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsm
    refine Or.inr (le_antisymm hW_le (Submodule.span_le.mpr ?_))
    rintro _ ⟨s, rfl⟩; obtain ⟨g, hgs | hgs⟩ := hTrans s₀ s
    · exact hgs ▸ hW_inv g (δ s₀) hδ₀
    · have := W.neg_mem (hW_inv g (δ s₀) hδ₀); rwa [hgs, neg_neg] at this

/-- An element of `Van` lies in `vdpVanishingRadical Λ δ` iff it is fixed by every `s_{δ_s}`. -/
theorem mem_vanishingRadical_iff_fixed_by_picardLefschetz {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (Λ : VanishingCycleLattice K V) {S : Type*} (δ : S → V)
    (hδ : ∀ s, δ s ∈ Λ.vanishingCycles) (x : vdpVanishingSubmodule Λ δ) :
    x ∈ vdpVanishingRadical Λ δ ↔ ∀ s : S, picardLefschetzReflection Λ (hδ s) x.1 = x.1 := by
  refine ⟨fun hx s ↦ picardLefschetzReflection_of_ortho Λ (hδ s)
      (hx (δ s) (Submodule.subset_span ⟨s, rfl⟩)), fun hfix y hy ↦
    Submodule.span_induction (fun _ ⟨s, hs⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ ih1 ih2 ↦ by simp [ih1, ih2]) (fun _ _ _ ih ↦ by simp [ih]) hy⟩
  subst hs
  by_cases h0 : δ s = 0
  · rw [h0, map_zero]
  · have hs' := hfix s
    rw [picardLefschetzReflection_apply, sub_eq_self, smul_eq_zero, zsmul_eq_mul] at hs'
    exact (mul_eq_zero.mp (hs'.resolve_right h0)).resolve_left (plSign_cast_ne_zero Λ.fiberDim)

/-- **Exact irreducibility of `Van ⧸ (Van ∩ Van^⊥)`** (*Weil I*, Cor. 5.5). -/
theorem isSimple_vanishingQuotient_of_single_orbit {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (Λ : VanishingCycleLattice K V) {S : Type*} (δ : S → V)
    (hδ : ∀ s, δ s ∈ Λ.vanishingCycles) {G : Type*} [Group G] (ρ : G →* (V ≃ₗ[K] V))
    (hPL : ∀ s : S, ∃ g : G, ρ g = picardLefschetzReflection Λ (hδ s))
    (hTrans : ∀ s₁ s₂ : S, ∃ g : G, ρ g (δ s₁) = δ s₂ ∨ ρ g (δ s₁) = -δ s₂)
    (hVan_inv : ∀ g : G, ∀ x ∈ vdpVanishingSubmodule Λ δ, ρ g x ∈ vdpVanishingSubmodule Λ δ)
    (U : Submodule K (vdpVanishingSubmodule Λ δ ⧸ vdpVanishingRadical Λ δ))
    (hU_inv : ∀ (g : G) (x : vdpVanishingSubmodule Λ δ), Submodule.Quotient.mk x ∈ U →
      Submodule.Quotient.mk (⟨ρ g x.1, hVan_inv g x.1 x.2⟩ : vdpVanishingSubmodule Λ δ) ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let W : Submodule K V :=
    (U.comap (vdpVanishingRadical Λ δ).mkQ).map (vdpVanishingSubmodule Λ δ).subtype
  have hW_le : W ≤ vdpVanishingSubmodule Λ δ := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hW_inv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨⟨ρ g x.1, hVan_inv g x.1 x.2⟩, hU_inv g x hx, rfl⟩
  rcases submodule_le_radical_or_eq_vanishing_of_single_orbit Λ δ hδ ρ hPL hTrans W hW_le hW_inv
    with hrad | htop
  · left; rw [eq_bot_iff]; rintro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.mem_bot K).mpr ((Submodule.Quotient.mk_eq_zero _).mpr (hrad x.1 ⟨x, hq, rfl⟩))
  · right; rw [eq_top_iff]; rintro q -
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy, hyx⟩ := (htop.symm ▸ x.2 : x.1 ∈ W); exact (Subtype.ext hyx : y = x) ▸ hy

end VanishingOrbitIrreducibility

end MonodromyOrbitVanishingCycles

/-! ### Section 3: Quadratic Veronese Dual Data and Characteristic-`2` Sharpness -/

section GroundRealizationsSharpness

/-- Standard affine patch of the quadratic Veronese surface `ν₂ : ℙ²_ℚ ↪ ℙ⁵_ℚ`. -/
@[expose] noncomputable def veroneseSurfacePatch : Fin 6 → MvPolynomial (Fin 2) ℚ :=
  ![1, X 0, X 1, X 0 ^ 2, X 0 * X 1, X 1 ^ 2]

/-- Explicit polynomial conormal frame of rank `3` along `veroneseSurfacePatch`. -/
@[expose] noncomputable def veroneseSurfaceConormal : Fin 3 → Fin 6 → MvPolynomial (Fin 2) ℚ :=
  ![![X 0 ^ 2, -2 * X 0, 0, 1, 0, 0], ![X 1 ^ 2, 0, -2 * X 1, 0, 0, 1],
    ![X 0 * X 1, -X 1, -X 0, 0, 1, 0]]

/-- Cubic determinant equation `4 det(A)` of the dual hypersurface `ν₂(ℙ²_ℚ)^∨ ⊂ (ℙ⁵_ℚ)^∨`. -/
@[expose] noncomputable def veroneseDualCubic : MvPolynomial (Fin 6) ℚ :=
  4 * X 0 * X 3 * X 5 + X 1 * X 2 * X 4 - X 0 * X 4 ^ 2 - X 3 * X 2 ^ 2 - X 5 * X 1 ^ 2


/-- **Drop-one sharpness in char `2` at `k = 2` (Frobenius inseparability)**:
`¬ IsLefschetzVeroneseDegree 2 2`, Frobenius-inseparable subspaces are nontrivial with every member
reducible, the Hessian determinant of `ν₂` at `u = (0, 0)` for the diagonal hyperplane
`H = (0, 0, 0, 1, 0, 1)` vanishes over `ZMod 2`, and `veroneseMinDegree 2` restores
`allPderivZeroSubmodule = ⊥`. -/
theorem dropOne_charTwo_veroneseTwo_sharpness :
    ¬ IsLefschetzVeroneseDegree 2 2 ∧ IsLefschetzVeroneseDegree 2 (veroneseMinDegree 2) ∧
      allPderivZeroSubmodule (AlgebraicClosure (ZMod 2)) 2 (veroneseMinDegree 2) = ⊥ ∧
      Module.finrank (AlgebraicClosure (ZMod 2))
        (allPderivZeroSubmodule (AlgebraicClosure (ZMod 2)) 2 4) = 6 ∧
      (∀ f ∈ allPderivZeroSubmodule (AlgebraicClosure (ZMod 2)) 3 2, ¬ Irreducible f.1) ∧
      (Matrix.of fun i j : Fin 2 ↦ ∑ k : Fin 6, (![0, 0, 0, 1, 0, 1] : Fin 6 → ZMod 2) k *
        eval (0 : Fin 2 → ZMod 2) (pderiv j (pderiv i ((![1, X 0, X 1, X 0 ^ 2, X 0 * X 1,
          X 1 ^ 2] : Fin 6 → MvPolynomial (Fin 2) (ZMod 2)) k)))).det = 0 := by
  have h24 := allPderivZeroSubmodule_frob_witness_two_four
  have h32 := allPderivZeroSubmodule_frob_witness_three_two
  refine ⟨fun h ↦ by have := h.2 rfl; omega, isLefschetzVeroneseDegree_veroneseMinDegree 2,
    ?_, h24.1, h32.2.2.2, ?_⟩
  · have hbot := allPderivZeroSubmodule_veroneseMinDegree_eq_bot (AlgebraicClosure (ZMod 2)) 2
    rwa [ringChar.eq (AlgebraicClosure (ZMod 2)) 2] at hbot
  · have h2 : (2 : ZMod 2) = 0 := rfl
    rw [Matrix.det_fin_two]; simp [Fin.sum_univ_six, pderiv_X, map_ofNat, h2]

end GroundRealizationsSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
