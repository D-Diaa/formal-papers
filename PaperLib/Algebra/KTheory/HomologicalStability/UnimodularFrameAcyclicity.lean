/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration
public import PaperLib.NumberTheory.Iwasawa.SouleChernStability.UnimodularFrameAcyclic

/-!
# High Acyclicity of Affine and Unimodular Partial Frame Complexes

Following W. van der Kallen (*Invent. Math.* **60** (1980), 269–295), this module proves
unconditional high acyclicity of the affine unimodular frame complex `uAffComplex R m k f` and
the ordered unimodular partial-frame complex `unimodularTupleComplex R N` over every commutative
ring `R` satisfying Bass stable range `Ring.HasStableRange 2 R` (in particular every Dedekind
domain and every ring of integers `𝓞 F`), with exact linear slope `2` (`2 * d + 1 ≤ k` and
`2 * d + 1 ≤ N`) under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main definitions

* `PaperLib.Algebra.KTheory.HomologicalStability.UnimodularFrameAcyclicity.uAffComplex`:
  van der Kallen's affine unimodular frame complex `U_aff(R; m, k, f)` with vertex type
  `I × (Fin k → R)`.
* `UnimodularFrameAcyclicity.unimodularTupleComplex`:
  ordered unimodular partial-frame complex `U_•(R^N)` as a `TupleComplex (Fin N → R)`.

## Main results

* `exists_linearShift_unimodular`: hyperplane-preserving linear shift over `Ring.HasStableRange 2 R`
  moving any unimodular vector in `R^m ⊕ R^k` (`k ≥ 2`) to a unimodular vector in `R^k`.
* `uAffComplex_tExact`: exactness of `uAffComplex R m k f` at degree `d` for `2 * d + 1 ≤ k`.
* `unimodularFrame_acyclic`: exactness of `unimodularTupleComplex R N` at degree `d` for
  `2 * d + 1 ≤ N`.
* `ker_unimodularFrameBoundary_eq_range`: exactness `ker(∂_p) = range(∂_{p+1})` of
  `unimodularFrameBoundary` for `2 * p + 5 ≤ N` (and `ker(ε) = range(∂_0)` for `3 ≤ N`).

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
* H. Bass, *K-theory and stable algebra*, Publ. Math. IHÉS **22** (1964), 5–60.
-/

public noncomputable section

open Matrix
open PaperLib.Algebra.KTheory.HomologyStability (exists_elementary_mulVec_eq_lastBasisVec
  hasStableRange_two_of_isDedekindDomain)
open PaperLib.Algebra.KTheory.SuslinLinearStability (IsUnimodularFrame UnimodularFrame
  frameActGL unimodularFrameFace unimodularFrameBoundary unimodularFrameBoundary_single
  unimodularFrameAugmentation)
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.UnimodularFrameAcyclic
  (isUnimodularFrame_cons_last_iff)
open PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration
  (TupleComplex TSimplex tFace tBoundary tBoundary_single TExact tExact_zero_of_nonempty
    tExact_of_simplexRetract tExact_of_equiv leftLink tExact_of_good_cone)
open scoped BigOperators Matrix NumberField

namespace PaperLib.Algebra.KTheory.HomologicalStability.UnimodularFrameAcyclicity

universe u

/-! ### 1. Hyperplane-Preserving Linear Shifts and Rank-`2` Unimodular Transitivity -/

private theorem isUnimodularFrame_perm {k n : ℕ} {R : Type u} [CommRing R]
    {v : Fin k → Fin n → R} (e : Fin k ≃ Fin k) (hv : IsUnimodularFrame v) :
    IsUnimodularFrame (v ∘ e) := by
  obtain ⟨w, hw⟩ := hv
  refine ⟨w ∘ e, fun a b ↦ ?_⟩
  simpa only [Function.comp_apply, e.injective.eq_iff] using hw (e a) (e b)

/-- Over any commutative ring `R`, `GL_2(R)` maps every unimodular vector in `R^2` to the last
standard basis vector `Pi.single (Fin.last 1) 1` (`\label{lem:hs-ufa-shift}`). -/
theorem exists_gl2_mulVec_eq_lastBasisVec {R : Type u} [CommRing R]
    {v : Fin 2 → R} (hv : Module.IsUnimodular R v) :
    ∃ g : GL (Fin 2) R, g.val *ᵥ v = Pi.single (Fin.last 1) 1 := by
  obtain ⟨w, hw⟩ := Matrix.isRightUnimodularRow_iff.mp
    (Matrix.isRightUnimodularRow_iff_isUnimodular.mpr hv)
  have hdet : w 0 * v 0 + w 1 * v 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hw
  let M : Matrix (Fin 2) (Fin 2) R := ![![v 1, -v 0], ![w 0, w 1]]
  let N : Matrix (Fin 2) (Fin 2) R := ![![w 1, v 0], ![-w 0, v 1]]
  have h01 : (0 : Fin 2) ≠ 1 := by omega
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  have hMN : M * N = 1 := by
    ext i j
    fin_cases i
    · fin_cases j
      · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp only [M, N, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ↓reduceIte]
        linear_combination hdet
      · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp only [M, N, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, h01, ↓reduceIte]
        ring
    · fin_cases j
      · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp only [M, N, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, h10, ↓reduceIte]
        ring
      · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp only [M, N, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ↓reduceIte]
        exact hdet
  have hNM : N * M = 1 := by
    ext i j
    fin_cases i
    · fin_cases j
      · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp only [M, N, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ↓reduceIte]
        linear_combination hdet
      · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp only [M, N, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, h01, ↓reduceIte]
        ring
    · fin_cases j
      · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp only [M, N, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, h10, ↓reduceIte]
        ring
      · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp only [M, N, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ↓reduceIte]
        linear_combination hdet
  refine ⟨⟨M, N, hMN, hNM⟩, ?_⟩
  ext i
  fin_cases i
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [M, Fin.last, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.single_apply, h01, ↓reduceIte]
    ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [M, Fin.last, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.single_apply, ↓reduceIte]
    exact hdet

/-- Over any commutative ring `R` with `Ring.HasStableRange 2 R` and `k ≥ 1`, `GL_{k+1}(R)` maps
every unimodular vector in `R^{k+1}` to `Pi.single (Fin.last k) 1`
(`\label{lem:hs-ufa-shift}`). -/
theorem exists_gl_mulVec_eq_lastBasisVec {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {k : ℕ} (hk : 1 ≤ k) {v : Fin (k + 1) → R}
    (hv : Module.IsUnimodular R v) :
    ∃ g : GL (Fin (k + 1)) R, g.val *ᵥ v = Pi.single (Fin.last k) 1 := by
  by_cases hk1 : k = 1
  · subst hk1
    exact exists_gl2_mulVec_eq_lastBasisVec hv
  · obtain ⟨g, -, hg⟩ := exists_elementary_mulVec_eq_lastBasisVec (by omega : 2 ≤ k) hv
    exact ⟨g, hg⟩

/-- **Hyperplane-Preserving Linear Shift Lemma**: over any commutative ring `R` with
`Ring.HasStableRange 2 R`, if `Fin.addCases v z` is unimodular in `R^m ⊕ R^k` with `2 ≤ k`, then
there exists `T : Matrix (Fin k) (Fin m) R` such that `z + T *ᵥ v` is unimodular in `R^k`
(`\label{lem:hs-ufa-shift}`). -/
theorem exists_linearShift_unimodular {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ∀ (v : Fin m → R) (z : Fin k → R),
      Module.IsUnimodular R (Fin.addCases v z : Fin (m + k) → R) →
        ∃ T : Matrix (Fin k) (Fin m) R, Module.IsUnimodular R (z + T *ᵥ v) := by
  induction m with
  | zero =>
    intro v z hvz
    refine ⟨0, ?_⟩
    rw [Matrix.zero_mulVec, add_zero]
    obtain ⟨w, hw⟩ := Matrix.isRightUnimodularRow_iff.mp
      (Matrix.isRightUnimodularRow_iff_isUnimodular.mpr hvz)
    refine Matrix.isRightUnimodularRow_iff_isUnimodular.mp (Matrix.isRightUnimodularRow_iff.mpr
      ⟨fun j ↦ w (Fin.natAdd 0 j), ?_⟩)
    rw [dotProduct] at hw ⊢
    rw [Fin.sum_univ_add, Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hw
    simpa only [Fin.addCases_right] using hw
  | succ m' ih =>
    intro v z hvz
    obtain ⟨w, hw⟩ := Matrix.isRightUnimodularRow_iff.mp
      (Matrix.isRightUnimodularRow_iff_isUnimodular.mpr hvz)
    let v' : Fin m' → R := Fin.init v
    let b : R := v (Fin.last m')
    let p : Fin (m' + 1) → R := fun i ↦ w (Fin.castAdd k i)
    let p' : Fin m' → R := Fin.init p
    let c : R := p (Fin.last m')
    let q : Fin k → R := fun j ↦ w (Fin.natAdd (m' + 1) j)
    have hsum1 : (Fin.addCases q p' : Fin (k + m') → R) ⬝ᵥ
        (Fin.addCases z v' : Fin (k + m') → R) + c * b = 1 := by
      rw [dotProduct, Fin.sum_univ_add] at hw
      simp only [Fin.addCases_left, Fin.addCases_right] at hw
      rw [Fin.sum_univ_castSucc] at hw
      rw [dotProduct, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have hcomm1 : (∑ x : Fin k, q x * z x) = ∑ x : Fin k, z x * q x :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hcomm2 : (∑ x : Fin m', p' x * v' x) = ∑ x : Fin m', v' x * p' x :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm1, hcomm2, mul_comm c b]
      dsimp only [v', b, p', c, p, q, Fin.init] at hw ⊢
      linear_combination hw
    obtain ⟨y, u, hy_zero, hu_unim⟩ :=
      Ring.HasStableRange.exists_unimodular_add_mul_of_le (d := 2) (m := k + m') (by omega) hsum1
    let yz : Fin k → R := fun i ↦ y (Fin.castAdd m' i)
    have hnew_unim : Module.IsUnimodular R (Fin.addCases v' (z + b • yz) : Fin (m' + k) → R) := by
      refine Matrix.isRightUnimodularRow_iff_isUnimodular.mp (Matrix.isRightUnimodularRow_iff.mpr
        ⟨Fin.addCases (fun i : Fin m' ↦ u (Fin.natAdd k i)) (fun j : Fin k ↦ u (Fin.castAdd m' j)),
          ?_⟩)
      rw [dotProduct, Fin.sum_univ_add] at hu_unim ⊢
      simp only [Fin.addCases_left, Fin.addCases_right] at hu_unim ⊢
      have hright_eq : (∑ j : Fin m', u (Fin.natAdd k j) * (v' j + y (Fin.natAdd k j) * b)) =
          ∑ j : Fin m', v' j * u (Fin.natAdd k j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hy_zero (Fin.natAdd k j) (by
          simp only [Fin.val_natAdd]
          omega), zero_mul, add_zero,
          mul_comm]
      have hleft_eq : (∑ i : Fin k, u (Fin.castAdd m' i) * (z i + y (Fin.castAdd m' i) * b)) =
          ∑ i : Fin k, (z + b • yz) i * u (Fin.castAdd m' i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yz]
        ring
      rw [hright_eq, hleft_eq] at hu_unim
      linear_combination hu_unim
    obtain ⟨T', hT'⟩ := ih v' (z + b • yz) hnew_unim
    let T : Matrix (Fin k) (Fin (m' + 1)) R :=
      Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ R) (T' i) (yz i) j
    refine ⟨T, ?_⟩
    have hvec : z + T *ᵥ v = (z + b • yz) + T' *ᵥ v' := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_castSucc, T, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, v', b,
        Fin.init]
      ring
    rwa [hvec]

/-! ### 2. Affine Unimodular Frame Complex and One-Step Peeling -/

/-- Van der Kallen's affine unimodular frame complex `U_aff(R; m, k, f)` with vertex type
`I × (Fin k → R)` (`\label{def:hs-ufa-uaff}`). -/
@[expose] def uAffComplex (R : Type u) [CommRing R] {I : Type u} (m k : ℕ) (f : I → Fin m → R) :
    TupleComplex (I × (Fin k → R)) where
  simplices r := { σ | IsUnimodularFrame (fun a : Fin r ↦ Fin.addCases (f (σ a).1) (σ a).2) }
  mem_zero := ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩
  mem_face i h := by
    obtain ⟨w, hw⟩ := h
    refine ⟨w ∘ i.succAbove, fun a b ↦ ?_⟩
    simpa only [Function.comp_apply, (Fin.strictMono_succAbove i).injective.eq_iff] using
      hw (i.succAbove a) (i.succAbove b)

private def uAffLinkComplex (R : Type u) [CommRing R] {I : Type u} (m k r : ℕ)
    (f : I → Fin m → R) (u : UnimodularFrame r (m + k) R) :
    TupleComplex (I × (Fin k → R)) where
  simplices a :=
    { g | IsUnimodularFrame (Fin.addCases (fun j : Fin a ↦ Fin.addCases (f (g j).1) (g j).2) u.1) }
  mem_zero := by
    obtain ⟨w, hw⟩ := u.2
    refine ⟨fun a ↦ w (Fin.cast (Nat.zero_add r) a), fun a b ↦ ?_⟩
    have hb : b = Fin.natAdd 0 (Fin.cast (Nat.zero_add r) b) := Fin.ext (by simp)
    have hval : (Fin.addCases (fun j : Fin 0 ↦
        Fin.addCases (f (Fin.elim0 j : I × (Fin k → R)).1)
          (Fin.elim0 j : I × (Fin k → R)).2) u.1 : Fin (0 + r) → Fin (m + k) → R) b =
        u.1 (Fin.cast (Nat.zero_add r) b) := by
      conv_lhs => rw [hb]
      exact Fin.addCases_right _
    rw [hval]
    have hiff : a = b ↔ Fin.cast (Nat.zero_add r) a = Fin.cast (Nat.zero_add r) b :=
      (Fin.cast_injective (Nat.zero_add r)).eq_iff.symm
    simpa only [hiff] using hw (Fin.cast (Nat.zero_add r) a) (Fin.cast (Nat.zero_add r) b)
  mem_face {a} {g} i h := by
    obtain ⟨w, hw⟩ := h
    let i' : Fin ((a + r) + 1) := ⟨i.1, by omega⟩
    let step : Fin (a + r) → Fin ((a + 1) + r) := fun j ↦
      Fin.cast (Nat.succ_add a r).symm (i'.succAbove j)
    have hstep_inj : Function.Injective step := fun x y hxy ↦
      (Fin.strictMono_succAbove i').injective ((Fin.cast_injective _).eq_iff.mp hxy)
    refine ⟨w ∘ step, fun x y ↦ ?_⟩
    have hval : ∀ j : Fin (a + r),
        (Fin.addCases (fun b : Fin (a + 1) ↦ Fin.addCases (f (g b).1) (g b).2) u.1 :
          Fin ((a + 1) + r) → Fin (m + k) → R) (step j) =
          (Fin.addCases (fun b : Fin a ↦ Fin.addCases (f ((g ∘ i.succAbove) b).1)
            ((g ∘ i.succAbove) b).2) u.1 : Fin (a + r) → Fin (m + k) → R) j := fun j ↦ by
      by_cases hj : j.1 < a
      · let ja : Fin a := ⟨j.1, hj⟩
        have hj_eq : j = Fin.castAdd r ja := Fin.ext rfl
        have hs_eq : step j = Fin.castAdd r (i.succAbove ja) := by
          apply Fin.ext
          simp only [step, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castAdd, i', ja]
          by_cases hji : j.1 < i.1
          · simp [hji]
          · simp [hji]
        rw [hs_eq, hj_eq]
        simp only [Fin.addCases_left, Function.comp_apply]
      · let jr : Fin r := ⟨j.1 - a, by omega⟩
        have hj_eq : j = Fin.natAdd a jr := Fin.ext (by
          dsimp only [Fin.natAdd, jr]
          omega)
        have hs_eq : step j = Fin.natAdd (a + 1) jr := by
          apply Fin.ext
          simp only [step, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_natAdd,
            Fin.val_castSucc, i', jr]
          have hnot : ¬ j.1 < i.1 := by omega
          simp only [hnot, ↓reduceIte, Fin.val_succ]
          omega
        rw [hs_eq, hj_eq]
        simp only [Fin.addCases_right]
    rw [Function.comp_apply, ← hval y]
    simpa only [hstep_inj.eq_iff] using hw (step x) (step y)

private theorem uAffLinkComplex_peel {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {I : Type u} {m k' r' : ℕ} (hk' : 1 ≤ k') (f : I → Fin m → R)
    (u : UnimodularFrame (r' + 1) (m + (k' + 1)) R) :
    ∃ (f' : (I × R) → Fin m → R) (u' : UnimodularFrame r' (m + k') R)
      (e : (I × (Fin (k' + 1) → R)) ≃ ((I × R) × (Fin k' → R))),
      ∀ {a : ℕ} (g : Fin a → I × (Fin (k' + 1) → R)),
        (uAffLinkComplex R m (k' + 1) (r' + 1) f u).mem a g ↔
          (uAffLinkComplex R m k' r' f' u').mem a (e ∘ g) := by
  let v₀ : Fin m → R := fun i ↦ u.1 0 (Fin.castAdd (k' + 1) i)
  let z₀ : Fin (k' + 1) → R := fun j ↦ u.1 0 (Fin.natAdd m j)
  have hu0_eq : Fin.addCases v₀ z₀ = u.1 0 := by
    ext x
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
    · simp [v₀]
    · simp [z₀]
  have hu0_unim : Module.IsUnimodular R (Fin.addCases v₀ z₀ : Fin (m + (k' + 1)) → R) := by
    rw [hu0_eq]
    obtain ⟨w, hw⟩ := u.2
    exact Matrix.isRightUnimodularRow_iff_isUnimodular.mp (Matrix.isRightUnimodularRow_iff.mpr
      ⟨w 0, by simpa [dotProduct, mul_comm] using hw 0 0⟩)
  obtain ⟨T, hT⟩ := exists_linearShift_unimodular (by omega : 2 ≤ k' + 1) m v₀ z₀ hu0_unim
  obtain ⟨A, hA⟩ := exists_gl_mulVec_eq_lastBasisVec hk' hT
  have hsplit : ∀ w : Fin (m + (k' + 1)) → R,
      Fin.addCases (fun i ↦ w (Fin.castAdd (k' + 1) i)) (fun j ↦ w (Fin.natAdd m j)) = w :=
    fun w ↦ funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
  let M1 : Matrix (Fin (m + (k' + 1))) (Fin (m + (k' + 1))) R :=
    Matrix.of fun p q ↦
      Fin.addCases (fun i ↦ Fin.addCases (fun i' ↦ if i = i' then 1 else 0) (fun _ ↦ 0) q)
        (fun j ↦ Fin.addCases (fun i' ↦ (A.val * T) j i') (fun j' ↦ A.val j j') q) p
  let N1 : Matrix (Fin (m + (k' + 1))) (Fin (m + (k' + 1))) R :=
    Matrix.of fun p q ↦
      Fin.addCases (fun i ↦ Fin.addCases (fun i' ↦ if i = i' then 1 else 0) (fun _ ↦ 0) q)
        (fun j ↦ Fin.addCases (fun i' ↦ (-T) j i') (fun j' ↦ A⁻¹.val j j') q) p
  have hM1_mulVec : ∀ (v : Fin m → R) (x : Fin (k' + 1) → R),
      M1 *ᵥ Fin.addCases v x = Fin.addCases v (A.val *ᵥ (x + T *ᵥ v)) := fun v x ↦ by
    ext p
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · simp only [M1, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul,
        Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    · simp only [M1, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
        Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec]
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, add_comm]
  have hN1_mulVec : ∀ (v : Fin m → R) (y : Fin (k' + 1) → R),
      N1 *ᵥ Fin.addCases v y = Fin.addCases v (A⁻¹.val *ᵥ y - T *ᵥ v) := fun v y ↦ by
    ext p
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · simp only [N1, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul,
        Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    · simp only [N1, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
        Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.sub_apply, Matrix.mulVec,
        dotProduct]
      ring
  have hM1N1 : M1 * N1 = 1 := by
    refine Matrix.ext_of_mulVec_single fun q ↦ ?_
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hsplit (Pi.single q 1), hN1_mulVec,
      hM1_mulVec, sub_add_cancel, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, hsplit]
  have hN1M1 : N1 * M1 = 1 := by
    refine Matrix.ext_of_mulVec_single fun q ↦ ?_
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hsplit (Pi.single q 1), hM1_mulVec,
      hN1_mulVec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, add_sub_cancel_right,
      hsplit]
  let L1 : GL (Fin (m + (k' + 1))) R := ⟨M1, N1, hM1N1, hN1M1⟩
  let M2 : Matrix (Fin (m + (k' + 1))) (Fin (m + (k' + 1))) R :=
    Matrix.of fun p q ↦
      Fin.addCases (fun i ↦ Fin.addCases (fun i' ↦ if i = i' then 1 else 0)
        (fun j' ↦ if j' = Fin.last k' then -v₀ i else 0) q)
        (fun j ↦ Fin.addCases (fun _ ↦ 0) (fun j' ↦ if j = j' then 1 else 0) q) p
  let N2 : Matrix (Fin (m + (k' + 1))) (Fin (m + (k' + 1))) R :=
    Matrix.of fun p q ↦
      Fin.addCases (fun i ↦ Fin.addCases (fun i' ↦ if i = i' then 1 else 0)
        (fun j' ↦ if j' = Fin.last k' then v₀ i else 0) q)
        (fun j ↦ Fin.addCases (fun _ ↦ 0) (fun j' ↦ if j = j' then 1 else 0) q) p
  have hM2_mulVec : ∀ (v : Fin m → R) (y : Fin (k' + 1) → R),
      M2 *ᵥ Fin.addCases v y = Fin.addCases (v - y (Fin.last k') • v₀) y := fun v y ↦ by
    ext p
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · simp only [M2, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq',
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [M2, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul,
        Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
  have hN2_mulVec : ∀ (v : Fin m → R) (y : Fin (k' + 1) → R),
      N2 *ᵥ Fin.addCases v y = Fin.addCases (v + y (Fin.last k') • v₀) y := fun v y ↦ by
    ext p
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · simp only [N2, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq',
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [N2, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul,
        Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
  have hM2N2 : M2 * N2 = 1 := by
    refine Matrix.ext_of_mulVec_single fun q ↦ ?_
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hsplit (Pi.single q 1), hN2_mulVec,
      hM2_mulVec, add_sub_cancel_right, hsplit]
  have hN2M2 : N2 * M2 = 1 := by
    refine Matrix.ext_of_mulVec_single fun q ↦ ?_
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hsplit (Pi.single q 1), hM2_mulVec,
      hN2_mulVec, sub_add_cancel, hsplit]
  let U1 : GL (Fin (m + (k' + 1))) R := ⟨M2, N2, hM2N2, hN2M2⟩
  let G : GL (Fin (m + (k' + 1))) R := U1 * L1
  have hG_apply : ∀ (v : Fin m → R) (x : Fin (k' + 1) → R),
      G.val *ᵥ Fin.addCases v x =
        Fin.addCases (v - (A.val *ᵥ (x + T *ᵥ v)) (Fin.last k') • v₀)
          (A.val *ᵥ (x + T *ᵥ v)) := fun v x ↦ by
    change (M2 * M1) *ᵥ Fin.addCases v x = _
    rw [← Matrix.mulVec_mulVec, hM1_mulVec, hM2_mulVec]
  have hGu0 : G.val *ᵥ u.1 0 = Pi.single (Fin.last (m + k')) 1 := by
    rw [← hu0_eq, hG_apply, hA, Pi.single_eq_same, one_smul, sub_self]
    ext p
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · have hne : Fin.castAdd (k' + 1) i ≠ Fin.last (m + k') := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_last] at this
        omega
      simp [hne]
    · by_cases hj : j = Fin.last k'
      · subst hj
        have heq : Fin.natAdd m (Fin.last k') = Fin.last (m + k') := Fin.ext rfl
        rw [Fin.addCases_right, heq, Pi.single_eq_same, Pi.single_eq_same]
      · have hjlt : j.1 < k' := Fin.val_lt_last hj
        have hne : Fin.natAdd m j ≠ Fin.last (m + k') := fun h ↦ by
          have := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_last] at this
          omega
        simp [hj, hne]
  have hact_gl : ∀ {d : ℕ} (M : GL (Fin (m + (k' + 1))) R) {v : Fin d → Fin (m + (k' + 1)) → R},
      IsUnimodularFrame v → IsUnimodularFrame (fun a ↦ M.val *ᵥ v a) := by
    intro d M v ⟨w, hw⟩
    refine ⟨fun a ↦ (M⁻¹).val.transpose *ᵥ w a, fun a b ↦ ?_⟩
    change ((M⁻¹).val.transpose *ᵥ w a) ⬝ᵥ (M.val *ᵥ v b) = _
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Units.inv_mul,
      Matrix.vecMul_one]
    exact hw a b
  have hu_G : IsUnimodularFrame (Fin.cons (Pi.single (Fin.last (m + k')) 1)
      (fun b : Fin r' ↦ G.val *ᵥ u.1 b.succ)) := by
    have hact := hact_gl G u.2
    convert hact using 1
    funext a
    refine Fin.cases ?_ (fun b ↦ ?_) a
    · exact hGu0.symm
    · rfl
  let u' : UnimodularFrame r' (m + k') R :=
    ⟨fun b j ↦ (G.val *ᵥ u.1 b.succ) j.castSucc,
      (isUnimodularFrame_cons_last_iff _).mp hu_G⟩
  let f' : (I × R) → Fin m → R := fun p ↦ f p.1 - p.2 • v₀
  let e : (I × (Fin (k' + 1) → R)) ≃ ((I × R) × (Fin k' → R)) :=
    { toFun := fun p ↦
        let y := A.val *ᵥ (p.2 + T *ᵥ f p.1)
        ((p.1, y (Fin.last k')), Fin.init y)
      invFun := fun q ↦ (q.1.1, A⁻¹.val *ᵥ Fin.snoc q.2 q.1.2 - T *ᵥ f q.1.1)
      left_inv := fun p ↦ by
        refine Prod.ext rfl ?_
        dsimp only
        rw [Fin.snoc_init_self, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
          add_sub_cancel_right]
      right_inv := fun q ↦ by
        dsimp only
        rw [sub_add_cancel, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
        refine Prod.ext (Prod.ext rfl (by simp)) (by simp) }
  refine ⟨f', u', e, fun {a} g ↦ ?_⟩
  have hcast_G : ∀ j : Fin a, ∀ q : Fin (m + k'),
      (G.val *ᵥ Fin.addCases (f (g j).1) (g j).2) q.castSucc =
        Fin.addCases (f' (e (g j)).1) (e (g j)).2 q := fun j q ↦ by
    rw [hG_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) q
    · have hc : (Fin.castAdd k' i).castSucc = Fin.castAdd (k' + 1) i := Fin.ext rfl
      rw [hc]
      simp only [Fin.addCases_left]
      rfl
    · have hc : (Fin.natAdd m s).castSucc = Fin.natAdd m s.castSucc := Fin.ext rfl
      rw [hc]
      simp only [Fin.addCases_right]
      rfl
  let perm : Fin ((a + r') + 1) ≃ Fin (a + (r' + 1)) :=
    { toFun := fun idx ↦
        Fin.cases (Fin.natAdd a (0 : Fin (r' + 1)))
          (fun rest ↦ Fin.addCases (fun j : Fin a ↦ Fin.castAdd (r' + 1) j)
            (fun b : Fin r' ↦ Fin.natAdd a b.succ) rest) idx
      invFun := fun idx ↦
        Fin.addCases (fun j : Fin a ↦ (Fin.castAdd r' j).succ)
          (fun b : Fin (r' + 1) ↦ Fin.cases 0 (fun b' ↦ (Fin.natAdd a b').succ) b) idx
      left_inv := fun idx ↦ by
        refine Fin.cases ?_ (fun rest ↦ ?_) idx
        · simp
        · refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) rest
      right_inv := fun idx ↦ by
        refine Fin.addCases (fun _ ↦ by simp)
          (fun b ↦ Fin.cases (by simp) (fun _ ↦ by simp) b) idx }
  let big : Fin (a + (r' + 1)) → Fin (m + (k' + 1)) → R :=
    Fin.addCases (fun j : Fin a ↦ Fin.addCases (f (g j).1) (g j).2) u.1
  have hcomp_eq : (fun x ↦ G.val *ᵥ big x) ∘ perm =
      Fin.cons (Pi.single (Fin.last (m + k')) 1)
        (Fin.addCases (fun j : Fin a ↦ G.val *ᵥ Fin.addCases (f (g j).1) (g j).2)
          (fun b : Fin r' ↦ G.val *ᵥ u.1 b.succ)) := by
    ext idx
    refine Fin.cases ?_ (fun rest ↦ ?_) idx
    · simp only [Function.comp_apply, perm, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cons_zero,
        big, Fin.addCases_right, hGu0]
    · refine Fin.addCases (fun _ ↦ by simp [perm, big]) (fun _ ↦ by simp [perm, big]) rest
  have hiff1 : IsUnimodularFrame big ↔ IsUnimodularFrame (fun x ↦ G.val *ᵥ big x) := by
    refine ⟨fun h ↦ hact_gl G h, fun h ↦ ?_⟩
    have hinv := hact_gl G⁻¹ h
    convert hinv using 1
    ext x
    simp [Matrix.mulVec_mulVec]
  have hiff2 : IsUnimodularFrame (fun x ↦ G.val *ᵥ big x) ↔
      IsUnimodularFrame ((fun x ↦ G.val *ᵥ big x) ∘ perm) := by
    refine ⟨fun h ↦ isUnimodularFrame_perm perm h, fun h ↦ ?_⟩
    have hsym := isUnimodularFrame_perm perm.symm h
    convert hsym using 1
    ext x
    simp
  change IsUnimodularFrame big ↔ _
  rw [hiff1, hiff2, hcomp_eq, isUnimodularFrame_cons_last_iff]
  have hproj_eq : (fun (x : Fin (a + r')) (q : Fin (m + k')) ↦
      Fin.addCases (fun j : Fin a ↦ G.val *ᵥ Fin.addCases (f (g j).1) (g j).2)
        (fun b : Fin r' ↦ G.val *ᵥ u.1 b.succ) x q.castSucc) =
      Fin.addCases (fun j : Fin a ↦ Fin.addCases (f' (e (g j)).1) (e (g j)).2) u'.1 := by
    ext x q
    refine Fin.addCases (fun j ↦ ?_) (fun b ↦ ?_) x
    · simp only [Fin.addCases_left, hcast_G]
    · simp [u']
  rw [hproj_eq]
  rfl

private theorem uAffLinkComplex_tExact {R : Type u} [CommRing R] [Ring.HasStableRange 2 R] :
    ∀ (r : ℕ) {I : Type u} [Nonempty I] {m k d : ℕ} (f : I → Fin m → R)
      (u : UnimodularFrame r (m + k) R),
      r + 1 ≤ k →
      (∀ {J : Type u} [Nonempty J] (f' : J → Fin m → R), TExact (uAffComplex R m (k - r) f') d) →
      TExact (uAffLinkComplex R m k r f u) d := by
  intro r
  induction r with
  | zero =>
    intro I _ m k d f u _ hbase
    refine tExact_of_equiv (Equiv.refl (I × (Fin k → R))) (fun {a} g ↦ ?_) (hbase f)
    change IsUnimodularFrame (fun j : Fin a ↦ Fin.addCases (f (g j).1) (g j).2) ↔
      IsUnimodularFrame (Fin.addCases (fun j : Fin a ↦ Fin.addCases (f (g j).1) (g j).2) u.1)
    have heq : (Fin.addCases (fun j : Fin a ↦ Fin.addCases (f (g j).1) (g j).2) u.1 :
        Fin (a + 0) → Fin (m + k) → R) =
        (fun j : Fin a ↦ Fin.addCases (f (g j).1) (g j).2) := by
      ext j x
      have hj : j = Fin.castAdd 0 j := Fin.ext rfl
      conv_lhs => rw [hj]
      simp only [Fin.addCases_left]
    rw [heq]
  | succ r' ih =>
    intro I _ m k d f u hrk hbase
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨f', u', e, hiff⟩ := uAffLinkComplex_peel (by omega : 1 ≤ k') f u
    have hneIR : Nonempty (I × R) := ⟨(Classical.arbitrary I, 0)⟩
    have hstep : TExact (uAffLinkComplex R m k' r' f' u') d :=
      ih f' u' (by omega) fun {J} _ f'' ↦ by
        have hsub : k' - r' = k' + 1 - (r' + 1) := by omega
        rw [hsub]
        exact hbase f''
    exact tExact_of_equiv e.symm (fun {a} g ↦ by
      rw [hiff (e.symm ∘ g)]
      have hcomp : e ∘ (e.symm ∘ g) = g := funext fun j ↦ e.apply_symm_apply (g j)
      rw [hcomp]) hstep

/-- **Van der Kallen Affine Unimodular Frame Acyclicity**: over any commutative ring `R` with
`Ring.HasStableRange 2 R`, `uAffComplex R m k f` is exact at degree `d` whenever `2 * d + 1 ≤ k`
and `I` is nonempty (`\label{thm:hs-ufa-uaff-acyclic}`). -/
theorem uAffComplex_tExact {R : Type u} [CommRing R] [Ring.HasStableRange 2 R] :
    ∀ (k : ℕ), ∀ {I : Type u} [Nonempty I] {m d : ℕ} (f : I → Fin m → R),
      2 * d + 1 ≤ k → TExact (uAffComplex R m k f) d := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro I _ m d f hdk
    cases d with
    | zero =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      let i₀ : I := Classical.arbitrary I
      let v : I × (Fin (k' + 1) → R) := (i₀, Pi.single 0 1)
      refine tExact_zero_of_nonempty _ ⟨⟨fun _ ↦ v, ?_⟩⟩
      refine ⟨fun _ ↦ Fin.addCases (0 : Fin m → R) (Pi.single 0 1), fun a b ↦ ?_⟩
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Fin.sum_univ_add]
      simp [v, Pi.single_apply]
    | succ p =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      let Good : Set (I × (Fin (k' + 1) → R)) := { v | v.2 0 = 0 }
      let i₀ : I := Classical.arbitrary I
      let v₀ : I × (Fin (k' + 1) → R) := (i₀, Pi.single 0 1)
      refine tExact_of_good_cone (uAffComplex R m (k' + 1) f) Good v₀ ?_ ?_
      · intro r σ hgood hmem
        obtain ⟨w, hw⟩ := hmem
        let wStar : Fin (m + (k' + 1)) → R := Fin.addCases (0 : Fin m → R) (Pi.single 0 1)
        let vStar : Fin (m + (k' + 1)) → R := Fin.addCases (f i₀) (Pi.single 0 1)
        have hwStar_vStar : wStar ⬝ᵥ vStar = 1 := by
          rw [dotProduct, Fin.sum_univ_add]
          simp [wStar, vStar, Pi.single_apply]
        have hwStar_σ : ∀ b : Fin r,
            wStar ⬝ᵥ Fin.addCases (f (σ b).1) (σ b).2 = 0 := fun b ↦ by
          have hb0 : (σ b).2 0 = 0 := hgood b
          rw [dotProduct, Fin.sum_univ_add]
          simp [wStar, Pi.single_apply, hb0]
        let ws : Fin r → Fin (m + (k' + 1)) → R :=
          fun a ↦ w a - (w a ⬝ᵥ vStar) • wStar
        refine ⟨Fin.cons wStar ws, fun a b ↦ ?_⟩
        refine Fin.cases (Fin.cases ?_ fun b' ↦ ?_) (fun a' ↦ Fin.cases ?_ fun b' ↦ ?_) a b
        · simp only [Fin.cons_zero, ↓reduceIte, v₀]
          exact hwStar_vStar
        · simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero b').symm, ↓reduceIte]
          exact hwStar_σ b'
        · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte, ws, v₀]
          change (w a' - (w a' ⬝ᵥ vStar) • wStar) ⬝ᵥ vStar = 0
          rw [sub_dotProduct, smul_dotProduct, hwStar_vStar, smul_eq_mul, mul_one, sub_self]
        · simp only [Fin.cons_succ, Fin.succ_inj, ws]
          change (w a' - (w a' ⬝ᵥ vStar) • wStar) ⬝ᵥ Fin.addCases (f (σ b').1) (σ b').2 = _
          rw [sub_dotProduct, smul_dotProduct, hwStar_σ b', smul_eq_mul, mul_zero, sub_zero]
          exact hw a' b'
      · intro t htp u hu _
        let f₀ : I → Fin (m + 1) → R := fun i ↦ Fin.snoc (f i) 0
        have hmk : m + (k' + 1) = (m + 1) + k' := by omega
        let u' : UnimodularFrame (t + 1) ((m + 1) + k') R :=
          ⟨fun a j ↦ Fin.addCases (f (u a).1) (u a).2 (Fin.cast hmk.symm j), by
            obtain ⟨w, hw⟩ := hu
            refine ⟨fun a j ↦ w a (Fin.cast hmk.symm j), fun a b ↦ ?_⟩
            rw [← hw a b]
            refine Finset.sum_bij (fun j _ ↦ Fin.cast hmk.symm j)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m + (k' + 1)) → ℕ) h))
              (fun j _ ↦ ⟨Fin.cast hmk j, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)⟩
        have hlink_ex : TExact (uAffLinkComplex R (m + 1) k' (t + 1) f₀ u') (p - t) :=
          uAffLinkComplex_tExact (t + 1) f₀ u' (by omega) fun {J} _ f' ↦
            ih (k' - (t + 1)) (by omega) f' (by omega)
        let embed : I × (Fin k' → R) → I × (Fin (k' + 1) → R) := fun p ↦ (p.1, Fin.cons 0 p.2)
        have hembed_vec : ∀ (x : I × (Fin k' → R)) (j : Fin ((m + 1) + k')),
            (Fin.addCases (f (embed x).1) (embed x).2 : Fin (m + (k' + 1)) → R)
                (Fin.cast hmk.symm j) =
              (Fin.addCases (f₀ x.1) x.2 : Fin ((m + 1) + k') → R) j := fun x j ↦ by
          refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) j
          · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
            · have hc : Fin.cast hmk.symm (Fin.castAdd k' (Fin.last m)) = Fin.natAdd m 0 :=
                Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_last, Fin.val_natAdd,
                  Fin.val_zero, add_zero])
              rw [hc]
              simp [embed, f₀]
            · have hc : Fin.cast hmk.symm (Fin.castAdd k' i'.castSucc) =
                  Fin.castAdd (k' + 1) i' := Fin.ext rfl
              rw [hc]
              simp [embed, f₀]
          · have hc : Fin.cast hmk.symm (Fin.natAdd (m + 1) s) = Fin.natAdd m s.succ :=
              Fin.ext (by
                simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
                omega)
            rw [hc]
            simp [embed]
        refine tExact_of_simplexRetract
          (T₁ := uAffLinkComplex R (m + 1) k' (t + 1) f₀ u')
          (T₂ := leftLink (uAffComplex R m (k' + 1) f) Good u hu)
          (fun a g ↦ ⟨embed ∘ g.1, fun _ ↦ rfl, by
            obtain ⟨w, hw⟩ := g.2
            refine ⟨fun x q ↦ w x (Fin.cast hmk q), fun x y ↦ ?_⟩
            rw [← hw x y]
            refine Finset.sum_bij (fun q _ ↦ Fin.cast hmk q)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin ((m + 1) + k') → ℕ) h))
              (fun q _ ↦ ⟨Fin.cast hmk.symm q, Finset.mem_univ _, by simp⟩) fun q _ ↦ ?_
            congr 1
            refine Fin.addCases (fun j ↦ ?_) (fun b ↦ ?_) y
            · simp only [Fin.addCases_left, Function.comp_apply]
              simpa using hembed_vec (g.1 j) (Fin.cast hmk q)
            · simp [u']⟩)
          (fun a g ↦ ⟨fun j ↦ ((g.1 j).1, Fin.tail (g.1 j).2), by
            obtain ⟨w, hw⟩ := g.2.2
            refine ⟨fun x q ↦ w x (Fin.cast hmk.symm q), fun x y ↦ ?_⟩
            rw [← hw x y]
            refine Finset.sum_bij (fun q _ ↦ Fin.cast hmk.symm q)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m + (k' + 1)) → ℕ) h))
              (fun q _ ↦ ⟨Fin.cast hmk q, Finset.mem_univ _, by simp⟩) fun q _ ↦ ?_
            congr 1
            refine Fin.addCases (fun j ↦ ?_) (fun b ↦ ?_) y
            · simp only [Fin.addCases_left]
              have hcons : embed ((g.1 j).1, Fin.tail (g.1 j).2) = g.1 j := by
                refine Prod.ext rfl (funext fun s ↦ ?_)
                refine Fin.cases ?_ (fun _ ↦ by simp [embed, Fin.tail]) s
                simpa [embed] using (g.2.1 j).symm
              simpa [hcons] using (hembed_vec ((g.1 j).1, Fin.tail (g.1 j).2) q).symm
            · simp [u']⟩)
          (fun a g ↦ Subtype.ext (funext fun j ↦ Prod.ext rfl (funext fun s ↦
            Fin.cases (by simpa [embed] using (g.2.1 j).symm)
              (fun _ ↦ by simp [embed, Fin.tail]) s)))
          (fun _ _ ↦ Subtype.ext rfl)
          (fun _ _ ↦ Subtype.ext rfl)
          hlink_ex

/-! ### 3. Unimodular Partial-Frame High Acyclicity and Ground Witness -/

/-- The ordered unimodular frame complex `U_•(R^N)` as a `TupleComplex (Fin N → R)`
(`\label{thm:hs-ufa-unim-acyclic}`). -/
@[expose] def unimodularTupleComplex (R : Type u) [CommRing R] (N : ℕ) :
    TupleComplex (Fin N → R) where
  simplices _ := { σ | IsUnimodularFrame σ }
  mem_zero := ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩
  mem_face i h := by
    obtain ⟨w, hw⟩ := h
    refine ⟨w ∘ i.succAbove, fun a b ↦ ?_⟩
    simpa only [Function.comp_apply, (Fin.strictMono_succAbove i).injective.eq_iff] using
      hw (i.succAbove a) (i.succAbove b)

/-- **Van der Kallen High Acyclicity of the Unimodular Frame Complex**: over any commutative ring
`R` with `Ring.HasStableRange 2 R`, the ordered unimodular frame complex `U_•(R^N)` is exact at
degree `k` whenever `2 * k + 1 ≤ N` (`\label{thm:hs-ufa-unim-acyclic}`). -/
theorem unimodularFrame_acyclic (R : Type u) [CommRing R] [Ring.HasStableRange 2 R]
    {k N : ℕ} (hkN : 2 * k + 1 ≤ N) :
    TExact (unimodularTupleComplex R N) k := by
  let f : PUnit.{u + 1} → Fin 0 → R := fun _ ↦ Fin.elim0
  have haff : TExact (uAffComplex R 0 N f) k := uAffComplex_tExact N f hkN
  let e : (PUnit.{u + 1} × (Fin N → R)) ≃ (Fin N → R) := Equiv.punitProd (Fin N → R)
  refine tExact_of_equiv e (fun {r} σ ↦ ?_) haff
  change IsUnimodularFrame (fun a : Fin r ↦ Fin.addCases (f (σ a).1) (σ a).2) ↔
    IsUnimodularFrame (fun a : Fin r ↦ (σ a).2)
  have heq : (fun a : Fin r ↦ Fin.addCases (f (σ a).1) (σ a).2) =
      (fun a : Fin r ↦ (σ a).2 ∘ Fin.cast (Nat.zero_add N)) := by
    ext a j
    have hj : j = Fin.natAdd 0 (Fin.cast (Nat.zero_add N) j) := Fin.ext (by simp)
    conv_lhs => rw [hj]
    exact Fin.addCases_right _
  rw [heq]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun a j ↦ w a (Fin.cast (Nat.zero_add N).symm j), fun a b ↦ ?_⟩
    rw [← hw a b]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast (Nat.zero_add N).symm j)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (0 + N) → ℕ) h))
      (fun j _ ↦ ⟨Fin.cast (Nat.zero_add N) j, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ by simp)
  · rintro ⟨w, hw⟩
    refine ⟨fun a j ↦ w a (Fin.cast (Nat.zero_add N) j), fun a b ↦ ?_⟩
    rw [← hw a b]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast (Nat.zero_add N) j)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
      (fun j _ ↦ ⟨Fin.cast (Nat.zero_add N).symm j, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)

/-- **Exactness of `tBoundary (unimodularTupleComplex R N)`**: over any commutative ring `R` with
`Ring.HasStableRange 2 R`, `ker(∂_p) = range(∂_{p+1})` whenever `2 * p + 3 ≤ N`
(`\label{thm:hs-ufa-unim-acyclic}`). -/
theorem ker_unimodularFrameBoundary_eq_range (R : Type u) [CommRing R] [Ring.HasStableRange 2 R]
    {p N : ℕ} (hpN : 2 * p + 3 ≤ N) :
    LinearMap.ker (tBoundary (unimodularTupleComplex R N) p) =
      LinearMap.range (tBoundary (unimodularTupleComplex R N) (p + 1)) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    exact unimodularFrame_acyclic R (k := p + 1) (by omega) z (LinearMap.mem_ker.mp hz)
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
      TupleComplexFiltration.tBoundary_comp_tBoundary, LinearMap.zero_apply]

/-- Concrete ground verification over `ℤ` and `ℚ`: unimodular frame acyclicity at `p = 0, N = 3` and
`p = 1, N = 5` (`\label{prop:hs-ufa-ground}`). -/
theorem unimodularFrameAcyclicity_ground_int_and_rat :
    LinearMap.ker (tBoundary (unimodularTupleComplex ℤ 3) 0) =
        LinearMap.range (tBoundary (unimodularTupleComplex ℤ 3) 1) ∧
      LinearMap.ker (tBoundary (unimodularTupleComplex ℚ 5) 1) =
        LinearMap.range (tBoundary (unimodularTupleComplex ℚ 5) 2) ∧
      TExact (unimodularTupleComplex ℤ 3) 1 := by
  have : Ring.HasStableRange 2 ℤ := hasStableRange_two_of_isDedekindDomain ℤ
  have : Ring.HasStableRange 2 ℚ := hasStableRange_two_of_isDedekindDomain ℚ
  exact ⟨ker_unimodularFrameBoundary_eq_range ℤ (by omega),
    ker_unimodularFrameBoundary_eq_range ℚ (by omega),
    unimodularFrame_acyclic ℤ (by omega)⟩

end PaperLib.Algebra.KTheory.HomologicalStability.UnimodularFrameAcyclicity
