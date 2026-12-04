/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.Determinant.Basic
import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean

/-!
# Local Split Pairs, Strong Approximation, Orbit Classification, and `H₂(ℬ̃_∞ / E(D)) = 0`

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the strong approximation and `E(D)`-orbit classification on the stabilized affine lattice building
`ℬ̃_∞` for any `LocalSplitPair F₀ v`:

1. **Local Split Pairs (`LocalSplitPair F₀ v`)**: axiomatizes a dense subring pair `(C, D)` inside
   `F₀` at a height-one prime `v` unifying `((S \ {v})-integers, S-integers)` and `(R_v, F₀)`, with
   surjective residue map `LocalSplitPair.piC` and elementary inclusion `LocalSplitPair.elemDToGL`.
2. **Strong Approximation on Vertices and Simplex Orbit Classification**: proves that `E(P.D)` acts
   transitively on vertices of each valuation degree (`exists_elemD_smul_canonLat`) and on
   `p`-simplices of each monotone valuation type (`exists_elemD_smul_canonSimplex`) via adapted
   flag bases over the residue field `k_v`.
3. **Quotient Homology Vanishing `H₂(ℬ̃_∞ / E(P.D); ℤ) = 0`**: deduces `building_hquot2` by
   combining orbit classification with the prism homotopy `prismHom_two_eq` on monotone integer
   tuples.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameBarStaircase
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding
open scoped BigOperators NumberField
open scoped PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding

namespace PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameOrbitAcyclicity

section LocalSplitOrbit

attribute [local instance] SimpGSet.instAct

variable (F₀ : Type) [Field F₀] [NumberField F₀] (v : HeightOneSpectrum (𝓞 F₀))

/-- Local split pair `(C, D)` inside `F₀` at `v`, covering `((S \ {v})-integers, S-integers)` and
`(R_v, F₀)` (`\label{def:gqk2-toa-split-pair}`). -/
structure LocalSplitPair where
  /-- Valuation-bounded subring `C = D ∩ R_v`. -/
  C : Subring F₀
  /-- Ambient subring `D ≤ F₀`. -/
  D : Subring F₀
  hCD : C ≤ D
  mem_C_iff : ∀ x : F₀, x ∈ C ↔ x ∈ D ∧ x ∈ Rv F₀ v
  dense : ∀ (x : F₀) (N : ℤ), ∃ b : D, v.valuation F₀ ((b : F₀) - x) ≤ WithZero.exp (-N)
  elem_C : ∀ {n : ℕ}, 4 ≤ n → ∀ M : GL (Fin n) C,
    Matrix.GeneralLinearGroup.det M = 1 → M ∈ TauCeti.elementarySubgroup (Fin n) C
  elem_D : ∀ {n : ℕ}, 4 ≤ n → ∀ M : GL (Fin n) D,
    Matrix.GeneralLinearGroup.det M = 1 → M ∈ TauCeti.elementarySubgroup (Fin n) D
  steinitz : ∀ m : ℤ, ∃ (a₁ a₂ b₁ b₂ : D),
    a₁ * b₁ + a₂ * b₂ = 1 ∧
    v.valuation F₀ (a₁ : F₀) ≤ WithZero.exp m ∧ v.valuation F₀ (a₂ : F₀) ≤ WithZero.exp m ∧
    v.valuation F₀ (b₁ : F₀) ≤ WithZero.exp (-m) ∧ v.valuation F₀ (b₂ : F₀) ≤ WithZero.exp (-m)

variable {F₀ v}

/-- Residue homomorphism `P.C →+* kv F₀ v` for a local split pair `P`. -/
@[expose] def LocalSplitPair.piC (P : LocalSplitPair F₀ v) : P.C →+* kv F₀ v :=
  (rvResidue F₀ v).comp (Subring.inclusion fun x hx ↦ (P.mem_C_iff x).mp hx |>.2)

lemma LocalSplitPair.piC_eq_zero_iff (P : LocalSplitPair F₀ v) (x : P.C) :
    P.piC x = 0 ↔ v.valuation F₀ (x : F₀) < 1 :=
  rvResidue_eq_zero_iff F₀ v ⟨x.1, (P.mem_C_iff x.1).mp x.2 |>.2⟩

lemma LocalSplitPair.piC_surjective (P : LocalSplitPair F₀ v) :
    Function.Surjective P.piC := fun y ↦ by
  obtain ⟨r, rfl⟩ := rvResidue_surjective F₀ v y
  obtain ⟨b, hb⟩ := P.dense r.1 1
  have hb_rv : (b : F₀) ∈ Rv F₀ v := by
    rw [mem_rv_iff, show (b : F₀) = ((b : F₀) - r.1) + r.1 by ring]
    exact (Valuation.map_add _ _ _).trans (max_le
      (hb.trans (WithZero.exp_le_exp.mpr (by omega))) ((mem_rv_iff F₀ v).mp r.2))
  refine ⟨⟨b.1, (P.mem_C_iff b.1).mpr ⟨b.2, hb_rv⟩⟩, ?_⟩
  apply sub_eq_zero.mp
  change rvResidue F₀ v ⟨b.1, hb_rv⟩ - rvResidue F₀ v r = 0
  rw [← map_sub, rvResidue_eq_zero_iff]
  exact hb.trans_lt (WithZero.exp_lt_exp.mpr (by omega))

/-- Canonical inclusion `E(P.D) →* GL(F₀)`. -/
def LocalSplitPair.elemDToGL (P : LocalSplitPair F₀ v) :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D →*
      TauCeti.StableGeneralLinearGroup F₀ :=
  (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.D.subtype).comp (Subgroup.subtype _)

lemma LocalSplitPair.elemDToGL_apply (P : LocalSplitPair F₀ v)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D) :
    P.elemDToGL g = PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.D.subtype g.1 := by
  rfl

private lemma transvectionUnit_inv {R : Type*} [Ring R] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (c : R) : (TauCeti.transvectionUnit hij c)⁻¹ = TauCeti.transvectionUnit hij (-c) := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  ext a b
  simp only [Units.val_mul, Units.val_one, TauCeti.coe_transvectionUnit_eq_one_add_single,
    Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases ha : a = i
  · subst a
    rw [Finset.sum_eq_add i j hij (fun k _ ⟨hki, hkj⟩ ↦ by simp [hki.symm, hkj.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [hij, hij.symm, and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add]
    by_cases hjb : j = b <;> by_cases hib : i = b <;> simp [hjb, hib]
  · rw [Finset.sum_eq_single a]
    · simp [Ne.symm ha]
    · intro k _ hka; simp [Ne.symm ha, hka.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

lemma mem_stdLat_iff (w : ℕ →₀ F₀) :
    w ∈ stdLat F₀ v ↔ ∀ k : ℕ, w k ∈ Rv F₀ v := by
  have h1 : diagFinGL F₀ 1 (fun _ ↦ 1) = 1 := by
    apply Units.ext; ext i j; fin_cases i; fin_cases j; change Matrix.diagonal _ 0 0 = _; simp
  have h2 : mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ 1
      (diagFinGL F₀ 1 (fun _ ↦ 1))) (stdLat F₀ v) = stdLat F₀ v := by
    rw [h1, map_one, mapLat_one]
  rw [← h2, mem_mapLat_diagFinGL_iff]
  constructor
  · rintro ⟨h0, hge⟩ k
    by_cases hk : k < 1
    · have hk0 : k = 0 := by omega
      subst hk0; simpa using h0 ⟨0, Nat.zero_lt_one⟩
    · exact hge k (not_lt.mp hk)
  · intro hw
    exact ⟨fun i ↦ by fin_cases i; simpa using hw 0, fun k _ ↦ hw k⟩

lemma mapLat_apply_mem (g : TauCeti.StableGeneralLinearGroup F₀)
    {L : Submodule (Rv F₀ v) (ℕ →₀ F₀)} {w : ℕ →₀ F₀} (hw : w ∈ L) :
    stableGLToAut F₀ g w ∈ mapLat F₀ v g L :=
  (mem_mapLat_iff F₀ v g L _).mpr (by
    have h1 : stableGLToAut F₀ g⁻¹ (stableGLToAut F₀ g w) = w := by
      rw [map_inv]; exact (stableGLToAut F₀ g).symm_apply_apply w
    rwa [h1])

@[simp]
lemma LocalSplitPair.elemDToGL_det (P : LocalSplitPair F₀ v)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D) :
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det F₀ (P.elemDToGL g) = 1 := by
  obtain ⟨n, u, hu, hgu⟩ := TauCeti.StableGeneralLinearGroup.mem_elementarySubgroup_iff.mp g.2
  refine det_eq_one_of_mem_stableElem ?_
  change PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.D.subtype g.1 ∈ _
  rw [← hgu, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
  refine TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup ?_
  have hle : (TauCeti.elementarySubgroup (Fin n) P.D).map
      (Units.map (P.D.subtype.mapMatrix (m := Fin n)).toMonoidHom) ≤
      TauCeti.elementarySubgroup (Fin n) F₀ := by
    refine Subgroup.map_le_iff_le_comap.mpr
      (TauCeti.elementarySubgroup_le_iff.mpr fun i j hij r ↦ ?_)
    rw [Subgroup.mem_comap]
    have hmap : Units.map (P.D.subtype.mapMatrix (m := Fin n)).toMonoidHom
        (TauCeti.transvectionUnit hij r) = TauCeti.transvectionUnit hij (P.D.subtype r) := by
      apply Units.ext; ext a b
      change P.D.subtype ((TauCeti.transvectionUnit hij r).1 a b) =
        (TauCeti.transvectionUnit hij (P.D.subtype r)).1 a b
      simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, map_add]
      split_ifs <;> simp
    rw [hmap]; exact TauCeti.transvectionUnit_mem_elementarySubgroup hij (P.D.subtype r)
  exact hle ⟨u, hu, rfl⟩

private lemma canonLat_zero_eq_mapLat_diag (m : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    (canonLat F₀ v m 0).1 = mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n
      (diagFinGL F₀ n fun i ↦ if i.1 = 0 then unifU F₀ v ^ (-m) else 1)) (stdLat F₀ v) := by
  have hm_inv : (((unifU F₀ v ^ (-m))⁻¹ : F₀ˣ) : F₀) = (unifF F₀ v) ^ m := by
    rw [_root_.zpow_neg, inv_inv, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  ext w; rw [mem_canonLat_iff, mem_mapLat_diagFinGL_iff]; constructor
  · rintro ⟨h0, _, hhi⟩
    refine ⟨fun i ↦ ?_, fun k hk ↦ (mem_rv_iff F₀ v).mpr (hhi k (by omega))⟩
    by_cases hi : i.1 = 0
    · simpa only [hi, ↓reduceIte, hm_inv] using (val_unif_mul_mem_rv F₀ v).mp (hi ▸ h0)
    · simpa [hi, mem_rv_iff] using hhi i.1 (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨(val_unif_mul_mem_rv F₀ v).mpr ?_, fun _ h1' h0' ↦ by omega, fun i hi ↦ ?_⟩
    · simpa only [↓reduceIte, hm_inv] using h1 ⟨0, hn⟩
    · by_cases hin : i < n
      · simpa [show i ≠ 0 by omega, mem_rv_iff] using h1 ⟨i, hin⟩
      · exact (mem_rv_iff F₀ v).mp (h2 i (not_lt.mp hin))

private lemma fix_canonLat_of_close (m : ℤ) (n : ℕ) (hn : 1 ≤ n) (u : GL (Fin n) F₀)
    (hu : ∀ i j : Fin n,
      v.valuation F₀ (u.1 i j - (1 : Matrix (Fin n) (Fin n) F₀) i j) ≤
        WithZero.exp (-(2 * |m| + 1))) :
    mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n u) (canonLat F₀ v m 0).1 =
      (canonLat F₀ v m 0).1 := by
  let D0 : GL (Fin n) F₀ := diagFinGL F₀ n fun i ↦ if i.1 = 0 then unifU F₀ v ^ (-m) else 1
  have hm_inv : (((unifU F₀ v ^ (-m))⁻¹ : F₀ˣ) : F₀) = (unifF F₀ v) ^ m := by
    rw [_root_.zpow_neg, inv_inv, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hcanon : (canonLat F₀ v m 0).1 =
      mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n D0) (stdLat F₀ v) :=
    canonLat_zero_eq_mapLat_diag m n hn
  let M' : GL (Fin n) F₀ := D0⁻¹ * u * D0
  have hM'_close : ∀ i j : Fin n,
      v.valuation F₀ (M'.1 i j - (1 : Matrix (Fin n) (Fin n) F₀) i j) ≤
        WithZero.exp (-1 : ℤ) := by
    intro i j
    have hent : M'.1 i j - (1 : Matrix (Fin n) (Fin n) F₀) i j =
        ((D0⁻¹).1 i i) * (u.1 i j - (1 : Matrix (Fin n) (Fin n) F₀) i j) * (D0.1 j j) := by
      have h1 : (D0⁻¹).1 * (1 : Matrix (Fin n) (Fin n) F₀) * D0.1 = 1 := by
        rw [Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hsub : M'.1 - 1 = (D0⁻¹).1 * (u.1 - 1) * D0.1 := by
        simp only [M', Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, h1]
      rw [show M'.1 i j - (1 : Matrix (Fin n) (Fin n) F₀) i j = (M'.1 - 1) i j from rfl, hsub,
        show D0.1 = Matrix.diagonal _ from rfl, show (D0⁻¹).1 = Matrix.diagonal _ from rfl]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [hl.symm]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      · intro l _ hl; simp [hl]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    rw [hent, map_mul, map_mul]
    have hd1 : v.valuation F₀ ((D0⁻¹).1 i i) ≤ WithZero.exp |m| := by
      change v.valuation F₀ (Matrix.diagonal (fun l : Fin n ↦
        (((if l.1 = 0 then unifU F₀ v ^ (-m) else 1)⁻¹ : F₀ˣ) : F₀)) i i) ≤ _
      rw [Matrix.diagonal_apply_eq]
      by_cases hi : i.1 = 0
      · rw [ite_eq_left hi, hm_inv, val_unifF_zpow F₀ v m]
        exact WithZero.exp_le_exp.mpr (neg_le_abs m)
      · rw [ite_eq_right hi, inv_one, Units.val_one, map_one]
        exact WithZero.exp_le_exp.mpr (abs_nonneg m)
    have hd2 : v.valuation F₀ (D0.1 j j) ≤ WithZero.exp |m| := by
      change v.valuation F₀ (Matrix.diagonal (fun l : Fin n ↦
        ((if l.1 = 0 then unifU F₀ v ^ (-m) else 1 : F₀ˣ) : F₀)) j j) ≤ _
      rw [Matrix.diagonal_apply_eq]
      by_cases hj : j.1 = 0
      · rw [ite_eq_left hj, val_unifU_zpow F₀ v (-m), neg_neg]
        exact WithZero.exp_le_exp.mpr (le_abs_self m)
      · rw [ite_eq_right hj, Units.val_one, map_one]
        exact WithZero.exp_le_exp.mpr (abs_nonneg m)
    exact ((mul_le_mul' (mul_le_mul' hd1 (hu i j)) hd2).trans_eq (by
      rw [← WithZero.exp_add, ← WithZero.exp_add]; congr 1; omega))
  have hM'_rv : ∀ i j : Fin n, M'.1 i j ∈ Rv F₀ v := fun i j ↦ by
    rw [mem_rv_iff, show M'.1 i j = (M'.1 i j - (1 : Matrix _ _ F₀) i j) +
      (1 : Matrix _ _ F₀) i j by ring]
    refine (Valuation.map_add _ _ _).trans (max_le
      ((hM'_close i j).trans (WithZero.exp_le_exp.mpr (by omega))) ?_)
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  let Mrv : Matrix (Fin n) (Fin n) (Rv F₀ v) := fun i j ↦ ⟨M'.1 i j, hM'_rv i j⟩
  have hMrv_res : ((rvResidue F₀ v).mapMatrix (m := Fin n)) Mrv = 1 := by
    ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply]; apply sub_eq_zero.mp
    have h1 : (1 : Matrix (Fin n) (Fin n) (kv F₀ v)) i j =
        rvResidue F₀ v ((1 : Matrix (Fin n) (Fin n) (Rv F₀ v)) i j) := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    rw [h1, ← map_sub, rvResidue_eq_zero_iff_le]
    change v.valuation F₀ (M'.1 i j - ((1 : Matrix (Fin n) (Fin n) (Rv F₀ v)) i j : F₀)) ≤ _
    by_cases hij : i = j
    · subst hij; simpa [Matrix.one_apply] using hM'_close i i
    · simpa [Matrix.one_apply_ne hij] using hM'_close i j
  have hdet_rv : v.valuation F₀ ((PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det F₀
      (TauCeti.StableGeneralLinearGroup.of F₀ n M') : F₀ˣ) : F₀) = 1 := by
    rw [PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of,
      Matrix.GeneralLinearGroup.val_det_apply]
    have hdetM : M'.1.det = (Mrv.det : F₀) := by
      have hmap : ((Rv F₀ v).subtype.mapMatrix (m := Fin n)) Mrv = M'.1 := Matrix.ext fun _ _ ↦ rfl
      rw [← hmap, ← RingHom.map_det]; rfl
    rw [hdetM]
    have hres_det : rvResidue F₀ v Mrv.det = 1 := by rw [RingHom.map_det, hMrv_res, Matrix.det_one]
    by_contra hne
    have hlt : v.valuation F₀ (Mrv.det : F₀) < 1 :=
      lt_of_le_of_ne ((mem_rv_iff F₀ v).mp Mrv.det.2) hne
    exact one_ne_zero (hres_det.symm.trans ((rvResidue_eq_zero_iff F₀ v Mrv.det).mpr hlt))
  have hfix : mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n M') (stdLat F₀ v) =
      stdLat F₀ v :=
    mapLat_eq_of_le_of_det_eq F₀ v ((mapLat_of_stdLat_le_iff F₀ v n M').mpr hM'_rv) hdet_rv
  rw [hcanon, ← mapLat_mul]
  have hmul : TauCeti.StableGeneralLinearGroup.of F₀ n u *
      TauCeti.StableGeneralLinearGroup.of F₀ n D0 =
      TauCeti.StableGeneralLinearGroup.of F₀ n D0 *
        TauCeti.StableGeneralLinearGroup.of F₀ n M' := by
    rw [← map_mul, ← map_mul]; congr 1; dsimp only [M']; group
  rw [hmul, mapLat_mul, hfix]

private lemma exists_elemD_approx_fin (P : LocalSplitPair F₀ v) (n : ℕ)
    (h : GL (Fin n) F₀) (hh : h ∈ TauCeti.elementarySubgroup (Fin n) F₀) :
    ∀ K : ℤ, ∃ g ∈ TauCeti.elementarySubgroup (Fin n) P.D,
      ∀ i j : Fin n, v.valuation F₀ (P.D.subtype (g.1 i j) - h.1 i j) ≤ WithZero.exp (-K) := by
  have htrans : ∀ {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) (c : F₀) (K : ℤ),
      ∃ g ∈ TauCeti.elementarySubgroup (Fin n) P.D,
        ∀ i j : Fin n, v.valuation F₀
          (P.D.subtype (g.1 i j) - (TauCeti.transvectionUnit hij c).1 i j) ≤
            WithZero.exp (-K) := by
    intro i₀ j₀ hij c K; obtain ⟨b, hb⟩ := P.dense c K
    refine ⟨TauCeti.transvectionUnit hij b, TauCeti.transvectionUnit_mem_elementarySubgroup hij b,
      fun i j ↦ ?_⟩
    simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, map_add, apply_ite P.D.subtype, map_one, map_zero]
    by_cases h' : i₀ = i ∧ j₀ = j
    · simp only [h'.1, h'.2, and_self, ↓reduceIte, add_sub_add_left_eq_sub]; exact hb
    · simp [h']
  have hmul_step : ∀ {h₁ h₂ : GL (Fin n) F₀},
      (∀ K : ℤ, ∃ g ∈ TauCeti.elementarySubgroup (Fin n) P.D,
        ∀ i j : Fin n, v.valuation F₀ (P.D.subtype (g.1 i j) - h₁.1 i j) ≤ WithZero.exp (-K)) →
      (∀ K : ℤ, ∃ g ∈ TauCeti.elementarySubgroup (Fin n) P.D,
        ∀ i j : Fin n, v.valuation F₀ (P.D.subtype (g.1 i j) - h₂.1 i j) ≤ WithZero.exp (-K)) →
      ∀ K : ℤ, ∃ g ∈ TauCeti.elementarySubgroup (Fin n) P.D,
        ∀ i j : Fin n, v.valuation F₀ (P.D.subtype (g.1 i j) - (h₁ * h₂).1 i j) ≤
          WithZero.exp (-K) := by
    classical
    intro h₁ h₂ ih₁ ih₂ K
    let fB : Fin n × Fin n → ℕ := fun p ↦
      max ((exists_val_le_exp F₀ v (h₁.1 p.1 p.2)).choose).toNat
          ((exists_val_le_exp F₀ v (h₂.1 p.1 p.2)).choose).toNat
    let B : ℕ := (Finset.univ : Finset (Fin n × Fin n)).sup fB
    have hb1 : ∀ i j, v.valuation F₀ (h₁.1 i j) ≤ WithZero.exp (B : ℤ) := fun i j ↦
      (exists_val_le_exp F₀ v _).choose_spec.trans (WithZero.exp_le_exp.mpr
        ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr
          ((le_max_left _ _).trans (Finset.le_sup (f := fB) (Finset.mem_univ (i, j)))))))
    have hb2 : ∀ i j, v.valuation F₀ (h₂.1 i j) ≤ WithZero.exp (B : ℤ) := fun i j ↦
      (exists_val_le_exp F₀ v _).choose_spec.trans (WithZero.exp_le_exp.mpr
        ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr
          ((le_max_right _ _).trans (Finset.le_sup (f := fB) (Finset.mem_univ (i, j)))))))
    let M : ℤ := max K 0 + (B : ℤ)
    obtain ⟨g₁, hg₁, hclose₁⟩ := ih₁ M
    obtain ⟨g₂, hg₂, hclose₂⟩ := ih₂ M
    have hg₁_bd : ∀ i j, v.valuation F₀ (P.D.subtype (g₁.1 i j)) ≤ WithZero.exp (B : ℤ) :=
      fun i j ↦ by
        rw [show P.D.subtype (g₁.1 i j) = (P.D.subtype (g₁.1 i j) - h₁.1 i j) + h₁.1 i j by ring]
        exact (Valuation.map_add _ _ _).trans (max_le
          ((hclose₁ i j).trans (WithZero.exp_le_exp.mpr (by dsimp [M]; omega))) (hb1 i j))
    refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, fun i j ↦ ?_⟩
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum,
      ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le (v.valuation F₀) fun l _ ↦ ?_
    rw [map_mul, show P.D.subtype (g₁.1 i l) * P.D.subtype (g₂.1 l j) - h₁.1 i l * h₂.1 l j =
      (P.D.subtype (g₁.1 i l) - h₁.1 i l) * h₂.1 l j +
        P.D.subtype (g₁.1 i l) * (P.D.subtype (g₂.1 l j) - h₂.1 l j) by ring]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc _ ≤ WithZero.exp (-M) * WithZero.exp (B : ℤ) := mul_le_mul' (hclose₁ i l) (hb2 l j)
        _ = WithZero.exp (-M + (B : ℤ)) := (WithZero.exp_add _ _).symm
        _ ≤ WithZero.exp (-K) := WithZero.exp_le_exp.mpr (by dsimp [M]; omega)
    · rw [map_mul]
      calc _ ≤ WithZero.exp (B : ℤ) * WithZero.exp (-M) := mul_le_mul' (hg₁_bd i l) (hclose₂ l j)
        _ = WithZero.exp ((B : ℤ) + -M) := (WithZero.exp_add _ _).symm
        _ ≤ WithZero.exp (-K) := WithZero.exp_le_exp.mpr (by dsimp [M]; omega)
  let S : Subgroup (GL (Fin n) F₀) :=
    { carrier := {x |
        (∀ K : ℤ, ∃ g ∈ TauCeti.elementarySubgroup (Fin n) P.D,
          ∀ i j : Fin n, v.valuation F₀ (P.D.subtype (g.1 i j) - x.1 i j) ≤ WithZero.exp (-K)) ∧
        (∀ K : ℤ, ∃ g ∈ TauCeti.elementarySubgroup (Fin n) P.D,
          ∀ i j : Fin n, v.valuation F₀ (P.D.subtype (g.1 i j) - (x⁻¹).1 i j) ≤ WithZero.exp (-K))}
      one_mem' := ⟨fun _ ↦ ⟨1, one_mem _, fun i j ↦ by
          simp only [Units.val_one, Matrix.one_apply, apply_ite P.D.subtype, map_one, map_zero,
            sub_self]; exact zero_le⟩,
        fun _ ↦ ⟨1, one_mem _, fun i j ↦ by
          simp only [inv_one, Units.val_one, Matrix.one_apply, apply_ite P.D.subtype, map_one,
            map_zero, sub_self]; exact zero_le⟩⟩
      mul_mem' := fun {x y} hx hy ↦
        ⟨hmul_step hx.1 hy.1, by rw [_root_.mul_inv_rev]; exact hmul_step hy.2 hx.2⟩
      inv_mem' := fun {x} hx ↦ ⟨hx.2, by simpa only [inv_inv] using hx.1⟩ }
  have hle : TauCeti.elementarySubgroup (Fin n) F₀ ≤ S :=
    TauCeti.elementarySubgroup_le_iff.mpr fun i₀ j₀ hij c ↦
      ⟨htrans hij c, fun K ↦ by rw [transvectionUnit_inv]; exact htrans hij (-c) K⟩
  exact (hle hh).1

/-- Strong approximation of `E(P.D)` acting transitively on vertices of each valuation degree
(`\label{thm:gqk2-toa-orbits}`). -/
theorem exists_elemD_smul_canonLat (P : LocalSplitPair F₀ v) (L : RvLattice F₀ v) :
    ∃ g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D,
      P.elemDToGL g • L = canonLat F₀ v (latVal F₀ v L) 0 := by
  classical
  obtain ⟨g₀, hg₀⟩ := L.2
  obtain ⟨n₀, u₀, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of g₀
  let n : ℕ := max n₀ 2
  let u : GL (Fin n) F₀ := TauCeti.stabilizeGL F₀ (le_max_left n₀ 2) u₀
  have hL : L.1 = mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n u) (stdLat F₀ v) := by
    rw [hg₀, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]
  let m : ℤ := latVal F₀ v L
  obtain ⟨D0, hD0⟩ : ∃ D : GL (Fin n) F₀,
      D = diagFinGL F₀ n fun i ↦ if i.1 = 0 then unifU F₀ v ^ (-m) else 1 := ⟨_, rfl⟩
  have hcanon : (canonLat F₀ v m 0).1 =
      mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n D0) (stdLat F₀ v) :=
    hD0 ▸ canonLat_zero_eq_mapLat_diag m n (by omega)
  obtain ⟨wdet, hwdet⟩ : ∃ w : F₀ˣ, w = Matrix.GeneralLinearGroup.det (D0 * u⁻¹) := ⟨_, rfl⟩
  have hw_val : v.valuation F₀ (wdet : F₀) = 1 := by
    have hd0 : v.valuation F₀ ((Matrix.GeneralLinearGroup.det D0 : F₀ˣ) : F₀) =
        WithZero.exp m := by
      rw [hD0, Matrix.GeneralLinearGroup.val_det_apply]
      change v.valuation F₀ (Matrix.diagonal _).det = _
      rw [Matrix.det_diagonal, map_prod, Finset.prod_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp only [↓reduceIte]; exact (val_unifU_zpow F₀ v (-m)).trans (by rw [neg_neg])
      · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    have hu_val : v.valuation F₀ ((Matrix.GeneralLinearGroup.det u : F₀ˣ) : F₀) =
        WithZero.exp m := by
      rw [← PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of, ← exp_latVal_of_eq F₀ v hL]
    rw [show wdet = Matrix.GeneralLinearGroup.det D0 * (Matrix.GeneralLinearGroup.det u)⁻¹ by
      rw [hwdet, map_mul, map_inv], Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      hd0, hu_val, mul_inv_cancel₀ WithZero.exp_ne_zero]
  obtain ⟨U, hU⟩ : ∃ U : GL (Fin n) F₀,
      U = diagFinGL F₀ n fun i ↦ if i.1 = 1 then wdet⁻¹ else 1 := ⟨_, rfl⟩
  have hU_fix : mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n U) (canonLat F₀ v m 0).1 =
      (canonLat F₀ v m 0).1 := by
    ext x; rw [mem_mapLat_iff, ← map_inv, mem_canonLat_iff, mem_canonLat_iff]
    have hx_at : ∀ k : ℕ, stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ n U⁻¹) x k =
        if k = 1 then (wdet : F₀) * x 1 else x k := fun k ↦ by
      have hUinv : (U⁻¹).1 = Matrix.diagonal fun l : Fin n ↦
          (((if l.1 = 1 then wdet⁻¹ else 1 : F₀ˣ)⁻¹ : F₀ˣ) : F₀) :=
        congrArg (fun g : GL (Fin n) F₀ ↦ (g⁻¹).1) hU
      by_cases hk : k < n
      · rw [stableGLToAut_of_apply_lt F₀ n U⁻¹ x hk, Finset.sum_eq_single ⟨k, hk⟩]
        · by_cases hk1 : k = 1
          · subst hk1; simp [hUinv]
          · simp [hUinv, hk1]
        · intro j _ hj; simp [hUinv, Matrix.diagonal_apply_ne _ hj.symm]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      · rw [stableGLToAut_of_apply_ge F₀ n U⁻¹ x (not_lt.mp hk), ite_eq_right (by omega)]
    simp only [hx_at, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
    refine and_congr_right fun _ ↦ and_congr
      (forall_congr' fun _ ↦ imp_congr_right fun h1 ↦ imp_congr_right fun h0 ↦ by omega)
      (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
    by_cases hi1 : i = 1
    · subst hi1; rw [ite_eq_left rfl, map_mul, hw_val, one_mul]
    · rw [ite_eq_right hi1]
  obtain ⟨h, hh⟩ : ∃ h : GL (Fin n) F₀, h = U * D0 * u⁻¹ := ⟨_, rfl⟩
  have hh_det : Matrix.GeneralLinearGroup.det h = 1 := by
    have hUdet : Matrix.GeneralLinearGroup.det U = wdet⁻¹ := by
      rw [hU]; apply Units.ext; rw [Matrix.GeneralLinearGroup.val_det_apply]
      change (Matrix.diagonal _).det = _
      rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨1, by omega⟩ : Fin n)]
      · simp
      · intro i _ hi; have hi1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h); simp [hi1]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    rw [show h = U * (D0 * u⁻¹) from hh.trans (mul_assoc U D0 u⁻¹), map_mul, hUdet, ← hwdet]
    exact inv_mul_cancel wdet
  have hh_elem : h ∈ TauCeti.elementarySubgroup (Fin n) F₀ :=
    TauCeti.mem_elementarySubgroup_of_isLocalRing_of_det_eq_one hh_det
  let fB : Fin n × Fin n → ℕ := fun p ↦ ((exists_val_le_exp F₀ v ((h⁻¹).1 p.1 p.2)).choose).toNat
  let B : ℕ := (Finset.univ : Finset (Fin n × Fin n)).sup fB
  have hB : ∀ i j, v.valuation F₀ ((h⁻¹).1 i j) ≤ WithZero.exp (B : ℤ) := fun i j ↦
    (exists_val_le_exp F₀ v _).choose_spec.trans (WithZero.exp_le_exp.mpr
      ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr
        (Finset.le_sup (f := fB) (Finset.mem_univ (i, j))))))
  obtain ⟨gD, hgD, hclose⟩ := exists_elemD_approx_fin P n h hh_elem (2 * |m| + 1 + (B : ℤ))
  obtain ⟨gF, hgF⟩ : ∃ gF : GL (Fin n) F₀,
      gF = Units.map (P.D.subtype.mapMatrix (m := Fin n)).toMonoidHom gD := ⟨_, rfl⟩
  have hgh_fix : mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n (gF * h⁻¹))
      (canonLat F₀ v m 0).1 = (canonLat F₀ v m 0).1 := by
    refine fix_canonLat_of_close m n (by omega) (gF * h⁻¹) fun i j ↦ ?_
    have hsub : (gF * h⁻¹).1 - 1 = (gF.1 - h.1) * (h⁻¹).1 := by
      have h1 : h.1 * (h⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [Matrix.sub_mul, h1]; rfl
    rw [show (gF * h⁻¹).1 i j - (1 : Matrix _ _ F₀) i j = ((gF * h⁻¹).1 - 1) i j from rfl, hsub,
      Matrix.mul_apply]
    refine Valuation.map_sum_le (v.valuation F₀) fun l _ ↦ ?_
    rw [map_mul, hgF]
    calc v.valuation F₀ (P.D.subtype (gD.1 i l) - h.1 i l) * v.valuation F₀ ((h⁻¹).1 l j)
        ≤ WithZero.exp (-(2 * |m| + 1 + (B : ℤ))) * WithZero.exp (B : ℤ) :=
          mul_le_mul' (hclose i l) (hB l j)
      _ = WithZero.exp (-(2 * |m| + 1)) := by rw [← WithZero.exp_add]; congr 1; omega
  refine ⟨⟨TauCeti.StableGeneralLinearGroup.of P.D n gD,
    TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup hgD⟩, Subtype.ext ?_⟩
  rw [smul_rvLattice_val]
  change mapLat F₀ v (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.D.subtype
    (TauCeti.StableGeneralLinearGroup.of P.D n gD)) L.1 = (canonLat F₀ v m 0).1
  rw [PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of, ← hgF, hL, ← mapLat_mul]
  have hfac : TauCeti.StableGeneralLinearGroup.of F₀ n gF *
      TauCeti.StableGeneralLinearGroup.of F₀ n u =
      TauCeti.StableGeneralLinearGroup.of F₀ n (gF * h⁻¹) *
        (TauCeti.StableGeneralLinearGroup.of F₀ n U *
          TauCeti.StableGeneralLinearGroup.of F₀ n D0) := by
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1; rw [hh]; group
  rw [hfac, mapLat_mul, mapLat_mul, ← hcanon, hU_fix, hgh_fix]

private lemma exists_flag_basis {K : Type} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ} (W : Fin (p + 1) → Submodule K (Fin N → K))
    (hWm : Monotone W) (hW0 : W 0 = ⊥) (hWtop : W (Fin.last p) ≠ ⊤) :
    ∃ (k : Fin (p + 1) → ℕ) (B : Module.Basis (Fin N) K (Fin N → K)),
      k 0 = 0 ∧ Monotone k ∧ k (Fin.last p) < N ∧
      ∀ i : Fin (p + 1),
        W i = Submodule.span K {x | ∃ j : Fin N, 1 ≤ j.1 ∧ j.1 ≤ k i ∧ B j = x} := by
  classical
  induction p with
  | zero =>
    refine ⟨fun _ ↦ 0, Pi.basisFun K (Fin N), rfl, fun _ _ _ ↦ le_rfl,
      by dsimp only; omega, fun i ↦ ?_⟩
    fin_cases i; dsimp only
    rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, hW0]
    symm; rw [Submodule.span_eq_bot]; rintro _ ⟨_, h1, h0, _⟩; omega
  | succ m ih =>
    let W' : Fin (m + 1) → Submodule K (Fin N → K) := fun i ↦ W i.castSucc
    have hW'top : W' (Fin.last m) ≠ ⊤ := fun ht ↦ hWtop (top_unique (ht ▸ hWm (Fin.le_last _)))
    obtain ⟨k', B', hk'0, hk'm, hk'lt, hW'eq⟩ :=
      ih W' (fun _ _ h ↦ hWm (Fin.castSucc_le_castSucc_iff.mpr h)) hW0 hW'top
    let d₁ := k' (Fin.last m)
    have hd₁_lt : d₁ < N := hk'lt
    let U : Submodule K (Fin N → K) := W' (Fin.last m)
    have hUeq : U = Submodule.span K {x | ∃ j : Fin N, 1 ≤ j.1 ∧ j.1 ≤ d₁ ∧ B' j = x} :=
      hW'eq (Fin.last m)
    let V : Submodule K (Fin N → K) := W (Fin.last (m + 1))
    have hUV : U ≤ V := hWm (Fin.le_last _)
    let C₁ : Submodule K (Fin N → K) :=
      Submodule.span K {x | ∃ j : Fin N, (j.1 = 0 ∨ d₁ < j.1) ∧ B' j = x}
    have hUC₁ : IsCompl U C₁ := by
      constructor
      · rw [Submodule.disjoint_def]; intro x hxU hxC
        have hxU' : ∀ j : Fin N, (j.1 = 0 ∨ d₁ < j.1) → B'.repr x j = 0 := by
          rw [hUeq] at hxU
          refine Submodule.span_induction (p := fun y _ ↦ ∀ j : Fin N, (j.1 = 0 ∨ d₁ < j.1) →
            B'.repr y j = 0) ?_ (by simp) (fun _ _ _ _ ha hb j hj ↦ by simp [ha j hj, hb j hj])
            (fun c _ _ ha j hj ↦ by simp [ha j hj]) hxU
          rintro _ ⟨l, h1, h2, rfl⟩ j hj
          rw [B'.repr_self, Finsupp.single_eq_of_ne (fun heq ↦ by subst heq; omega)]
        have hxC' : ∀ j : Fin N, 1 ≤ j.1 ∧ j.1 ≤ d₁ → B'.repr x j = 0 := by
          refine Submodule.span_induction (p := fun y _ ↦ ∀ j : Fin N, 1 ≤ j.1 ∧ j.1 ≤ d₁ →
            B'.repr y j = 0) ?_ (by simp) (fun _ _ _ _ ha hb j hj ↦ by simp [ha j hj, hb j hj])
            (fun c _ _ ha j hj ↦ by simp [ha j hj]) hxC
          rintro _ ⟨l, hl, rfl⟩ j hj
          rw [B'.repr_self, Finsupp.single_eq_of_ne (fun heq ↦ by subst heq; omega)]
        apply B'.repr.injective; ext j
        rw [map_zero, Finsupp.zero_apply]
        by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ d₁
        · exact hxC' j hj
        · exact hxU' j (by omega)
      · rw [codisjoint_iff, eq_top_iff]; intro x _
        rw [← B'.sum_repr x]
        refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
        by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ d₁
        · refine Submodule.mem_sup_left ?_
          rw [hUeq]; exact Submodule.subset_span ⟨j, hj.1, hj.2, rfl⟩
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, by omega, rfl⟩)
    let Vrem : Submodule K (Fin N → K) := V ⊓ C₁
    have hUVrem : U ⊔ Vrem = V := by
      refine le_antisymm (sup_le hUV inf_le_left) fun x hxV ↦ ?_
      have hxtop : x ∈ U ⊔ C₁ := by rw [hUC₁.sup_eq_top]; trivial
      obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hxtop
      have hcV : c ∈ V := (Submodule.add_mem_iff_right V (hUV hu)).mp hxV
      exact Submodule.mem_sup.mpr ⟨u, hu, c, ⟨hcV, hc⟩, rfl⟩
    obtain ⟨C₂', hC₂'⟩ := Submodule.exists_isCompl (Vrem.comap C₁.subtype)
    let C₂ : Submodule K (Fin N → K) := C₂'.map C₁.subtype
    have hVrem_C₂ : Disjoint Vrem C₂ ∧ Vrem ⊔ C₂ = C₁ := by
      refine ⟨Submodule.disjoint_def.mpr fun x hxV hxC ↦ ?_, le_antisymm
        (sup_le inf_le_right (Submodule.map_subtype_le _ _)) fun x hxC ↦ ?_⟩
      · obtain ⟨y, hy, rfl⟩ := hxC
        have hmem : y ∈ Vrem.comap C₁.subtype ⊓ C₂' := ⟨hxV, hy⟩
        rw [hC₂'.inf_eq_bot] at hmem; exact congrArg Subtype.val hmem
      · have htop : (⟨x, hxC⟩ : C₁) ∈ Vrem.comap C₁.subtype ⊔ C₂' := by
          rw [hC₂'.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
        exact Submodule.mem_sup.mpr ⟨a.1, ha, b.1, ⟨b, hb, rfl⟩, congrArg Subtype.val hab⟩
    let b₂ := Module.finBasis K Vrem
    let b₃ := Module.finBasis K C₂
    let r : ℕ := Module.finrank K Vrem
    let s : ℕ := Module.finrank K C₂
    have hdimU : Module.finrank K U = d₁ := by
      let bU_fun : Fin d₁ → U := fun t ↦
        ⟨B' ⟨t.1 + 1, by have := t.isLt; omega⟩, by
          rw [hUeq]; exact Submodule.subset_span
            ⟨⟨t.1 + 1, by have := t.isLt; omega⟩, by dsimp only; omega,
              by have := t.isLt; dsimp only; omega, rfl⟩⟩
      have hlin : LinearIndependent K bU_fun := LinearIndependent.of_comp U.subtype
        (B'.linearIndependent.comp (fun t : Fin d₁ ↦ (⟨t.1 + 1, by have := t.isLt; omega⟩ : Fin N))
          (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
      have hsp : ⊤ ≤ Submodule.span K (Set.range bU_fun) := fun y _ ↦ by
        have hmap : Submodule.map U.subtype (Submodule.span K (Set.range bU_fun)) = U := by
          refine (Submodule.map_span U.subtype _).trans (Eq.trans (congrArg (Submodule.span K) ?_)
            hUeq.symm)
          ext x; constructor
          · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
            exact ⟨⟨t.1 + 1, by have := t.isLt; omega⟩, by dsimp only; omega,
              by have := t.isLt; dsimp only; omega, rfl⟩
          · rintro ⟨j, h1, h2, rfl⟩
            refine ⟨bU_fun ⟨j.1 - 1, by omega⟩, ⟨_, rfl⟩, ?_⟩
            change B' ⟨j.1 - 1 + 1, _⟩ = B' j
            exact congrArg B' (Fin.ext (by dsimp only; omega))
        have hy' : y.1 ∈ Submodule.map U.subtype (Submodule.span K (Set.range bU_fun)) := by
          rw [hmap]; exact y.2
        obtain ⟨z, hz, hzy⟩ := hy'; exact Subtype.ext hzy ▸ hz
      exact (Module.finrank_eq_card_basis (Module.Basis.mk hlin hsp)).trans (Fintype.card_fin d₁)
    have hdimC₁ : Module.finrank K C₁ = r + s := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Vrem C₂
      rw [hVrem_C₂.2, disjoint_iff.mp hVrem_C₂.1, finrank_bot, add_zero] at h1; exact h1
    have htot : d₁ + r + s = N := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U C₁
      rw [hUC₁.sup_eq_top, hUC₁.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_pi, Fintype.card_fin, hdimU, hdimC₁] at h1; omega
    have hs_pos : 0 < s := by
      by_contra h0
      have hC₂bot : C₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hVtop : V = ⊤ := by
        rw [← hUVrem, ← hUC₁.sup_eq_top, ← hVrem_C₂.2, hC₂bot, sup_bot_eq]
      exact hWtop hVtop
    let d₂ := d₁ + r
    have hd₂ : d₂ = d₁ + r := rfl
    have hd₂_lt : d₂ < N := by omega
    have hBfun_lin : LinearIndependent K (fun j : Fin N ↦
      if hj0 : j.1 = 0 then (b₃ ⟨0, hs_pos⟩).1
      else if hj1 : j.1 ≤ d₁ then B' j
      else if hj2 : j.1 ≤ d₂ then (b₂ ⟨j.1 - d₁ - 1, by omega⟩).1
      else (b₃ ⟨j.1 - d₂, by omega⟩).1) := by
      let Bfun : Fin N → (Fin N → K) := fun j ↦
        if hj0 : j.1 = 0 then (b₃ ⟨0, hs_pos⟩).1
        else if hj1 : j.1 ≤ d₁ then B' j
        else if hj2 : j.1 ≤ d₂ then (b₂ ⟨j.1 - d₁ - 1, by omega⟩).1
        else (b₃ ⟨j.1 - d₂, by omega⟩).1
      change LinearIndependent K Bfun
      rw [Fintype.linearIndependent_iff]; intro c hc
      let S₁ : Finset (Fin N) := Finset.univ.filter fun j ↦ 1 ≤ j.1 ∧ j.1 ≤ d₁
      let S₂ : Finset (Fin N) := Finset.univ.filter fun j ↦ d₁ < j.1 ∧ j.1 ≤ d₂
      let S₃ : Finset (Fin N) := Finset.univ.filter fun j ↦ j.1 = 0 ∨ d₂ < j.1
      have hsplit : ∑ j : Fin N, c j • Bfun j =
          (∑ j ∈ S₁, c j • Bfun j) + (∑ j ∈ S₂, c j • Bfun j) + (∑ j ∈ S₃, c j • Bfun j) := by
        have hd12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun j hj h3 ↦ by
          have := (Finset.mem_filter.mp h3).2
          rcases Finset.mem_union.mp hj with h1 | h2
          · have := (Finset.mem_filter.mp h1).2; omega
          · have := (Finset.mem_filter.mp h2).2; omega
        have hun : S₁ ∪ S₂ ∪ S₃ = Finset.univ := by
          ext j; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          omega
        rw [← Finset.sum_union hd12, ← Finset.sum_union hd123, hun]
      rw [hsplit] at hc
      have hm1 : (∑ j ∈ S₁, c j • Bfun j) ∈ U := Submodule.sum_mem _ fun j hj ↦ by
        have h' := (Finset.mem_filter.mp hj).2
        have hB : Bfun j = B' j := by simp [Bfun, show j.1 ≠ 0 by omega, h'.2]
        rw [hB, hUeq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, h'.1, h'.2, rfl⟩)
      have hm2 : (∑ j ∈ S₂, c j • Bfun j) ∈ Vrem := Submodule.sum_mem _ fun j hj ↦ by
        have h' := (Finset.mem_filter.mp hj).2
        have hB : Bfun j = (b₂ ⟨j.1 - d₁ - 1, by omega⟩).1 := by
          simp [Bfun, show j.1 ≠ 0 by omega, show ¬ j.1 ≤ d₁ by omega, h'.2]
        rw [hB]; exact Submodule.smul_mem _ _ (b₂ _).2
      have hm3 : (∑ j ∈ S₃, c j • Bfun j) ∈ C₂ := Submodule.sum_mem _ fun j hj ↦ by
        have h' := (Finset.mem_filter.mp hj).2
        rcases h' with h0 | hgt
        · have hB : Bfun j = (b₃ ⟨0, hs_pos⟩).1 := by simp [Bfun, h0]
          rw [hB]; exact Submodule.smul_mem _ _ (b₃ _).2
        · have hB : Bfun j = (b₃ ⟨j.1 - d₂, by omega⟩).1 := by
            simp [Bfun, show j.1 ≠ 0 by omega, show ¬ j.1 ≤ d₁ by omega, show ¬ j.1 ≤ d₂ by omega]
          rw [hB]; exact Submodule.smul_mem _ _ (b₃ _).2
      have hm23 : (∑ j ∈ S₂, c j • Bfun j) + (∑ j ∈ S₃, c j • Bfun j) ∈ C₁ := by
        rw [← hVrem_C₂.2]; exact Submodule.add_mem_sup hm2 hm3
      have h10 : ∑ j ∈ S₁, c j • Bfun j = 0 := by
        have hneg : -(∑ j ∈ S₁, c j • Bfun j) ∈ C₁ := by
          have heq : -(∑ j ∈ S₁, c j • Bfun j) =
              (∑ j ∈ S₂, c j • Bfun j) + (∑ j ∈ S₃, c j • Bfun j) :=
            (eq_neg_of_add_eq_zero_right (by rwa [← add_assoc])).symm
          rw [heq]; exact hm23
        have hpos : (∑ j ∈ S₁, c j • Bfun j) ∈ C₁ := by simpa using C₁.neg_mem hneg
        exact Submodule.disjoint_def.mp hUC₁.disjoint _ hm1 hpos
      rw [h10, zero_add] at hc
      have h20 : ∑ j ∈ S₂, c j • Bfun j = 0 := by
        have hneg : -(∑ j ∈ S₂, c j • Bfun j) ∈ C₂ := by
          have heq : -(∑ j ∈ S₂, c j • Bfun j) = ∑ j ∈ S₃, c j • Bfun j :=
            (eq_neg_of_add_eq_zero_right hc).symm
          rw [heq]; exact hm3
        have hpos : (∑ j ∈ S₂, c j • Bfun j) ∈ C₂ := by simpa using C₂.neg_mem hneg
        exact Submodule.disjoint_def.mp hVrem_C₂.1 _ hm2 hpos
      rw [h20, zero_add] at hc
      intro j
      by_cases hj1 : 1 ≤ j.1 ∧ j.1 ≤ d₁
      · let c' : Fin N → K := fun l ↦ if 1 ≤ l.1 ∧ l.1 ≤ d₁ then c l else 0
        have hsum : ∑ l : Fin N, c' l • B' l = 0 := by
          have hf : ∑ l : Fin N, c' l • B' l = ∑ l ∈ S₁, c l • Bfun l := by
            rw [show S₁ = Finset.univ.filter (fun l : Fin N ↦ 1 ≤ l.1 ∧ l.1 ≤ d₁) from rfl,
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            by_cases hl : 1 ≤ l.1 ∧ l.1 ≤ d₁
            · simp [c', hl, Bfun, show l.1 ≠ 0 by omega]
            · simp [c', hl]
          rw [hf, h10]
        simpa [c', hj1] using Fintype.linearIndependent_iff.mp B'.linearIndependent c' hsum j
      · by_cases hj2 : d₁ < j.1 ∧ j.1 ≤ d₂
        · let c₂ : Fin r → K := fun t ↦ c ⟨d₁ + t.1 + 1, by omega⟩
          have hsum : ∑ t : Fin r, c₂ t • b₂ t = 0 := by
            apply Subtype.ext
            change Vrem.subtype (∑ t : Fin r, c₂ t • b₂ t) = 0
            rw [map_sum, ← h20]
            refine Finset.sum_bij (fun t _ ↦ (⟨d₁ + t.1 + 1, by omega⟩ : Fin N))
              (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
                by dsimp only; omega⟩)
              (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
              (fun l hl ↦ ⟨⟨l.1 - d₁ - 1, by have := (Finset.mem_filter.mp hl).2; omega⟩,
                Finset.mem_univ _, Fin.ext (by
                  have := (Finset.mem_filter.mp hl).2; dsimp only; omega)⟩)
              (fun t _ ↦ by
                have hB : Bfun ⟨d₁ + t.1 + 1, by omega⟩ = (b₂ t).1 := by
                  simp only [Bfun, show d₁ + t.1 + 1 ≠ 0 by omega,
                    show ¬ d₁ + t.1 + 1 ≤ d₁ by omega, show d₁ + t.1 + 1 ≤ d₂ by omega, ↓reduceDIte]
                  congr 2; ext; dsimp only; omega
                rw [hB]; rfl)
          have := Fintype.linearIndependent_iff.mp b₂.linearIndependent c₂ hsum
            ⟨j.1 - d₁ - 1, by omega⟩
          have hidx : (⟨d₁ + (j.1 - d₁ - 1) + 1, by omega⟩ : Fin N) = j :=
            Fin.ext (by dsimp only; omega)
          simpa [c₂, hidx] using this
        · let c₃ : Fin s → K := fun t ↦
            if t.1 = 0 then c ⟨0, by omega⟩ else c ⟨d₂ + t.1, by omega⟩
          have hsum : ∑ t : Fin s, c₃ t • b₃ t = 0 := by
            apply Subtype.ext
            change C₂.subtype (∑ t : Fin s, c₃ t • b₃ t) = 0
            rw [map_sum, ← hc]
            refine Finset.sum_bij
              (fun t _ ↦ if t.1 = 0 then (⟨0, by omega⟩ : Fin N) else ⟨d₂ + t.1, by omega⟩)
              (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                by_cases ht : t.1 = 0
                · simp [ht]
                · rw [ite_eq_right ht]; right; dsimp only; omega⟩)
              (fun a _ b _ h ↦ Fin.ext (by
                split_ifs at h with ha hb hb
                · omega
                · have := congrArg Fin.val h; dsimp at this; omega
                · have := congrArg Fin.val h; dsimp at this; omega
                · have := congrArg Fin.val h; dsimp at this; omega))
              (fun l hl ↦ by
                rcases (Finset.mem_filter.mp hl).2 with h0 | hgt
                · exact ⟨⟨0, hs_pos⟩, Finset.mem_univ _, by simp [Fin.ext_iff, h0]⟩
                · exact ⟨⟨l.1 - d₂, by omega⟩, Finset.mem_univ _, by
                    simp only [show l.1 - d₂ ≠ 0 by omega, ↓reduceIte]; ext; dsimp only; omega⟩)
              (fun t _ ↦ by
                by_cases ht : t.1 = 0
                · have ht0 : t = ⟨0, hs_pos⟩ := Fin.ext ht
                  subst ht0; simp [c₃, Bfun]
                · simp only [c₃, ht, ↓reduceIte]
                  have hB : Bfun ⟨d₂ + t.1, by omega⟩ = (b₃ t).1 := by
                    simp only [Bfun, show d₂ + t.1 ≠ 0 by omega,
                      show ¬ d₂ + t.1 ≤ d₁ by omega, show ¬ d₂ + t.1 ≤ d₂ by omega, ↓reduceDIte]
                    congr 2; ext; dsimp only; omega
                  rw [hB]; rfl)
          have h0 := Fintype.linearIndependent_iff.mp b₃.linearIndependent c₃ hsum
          by_cases hj0 : j.1 = 0
          · have := h0 ⟨0, hs_pos⟩; simp only [c₃, ↓reduceIte] at this
            rwa [show (⟨0, by omega⟩ : Fin N) = j from Fin.ext hj0.symm] at this
          · have := h0 ⟨j.1 - d₂, by omega⟩
            simp only [c₃, show j.1 - d₂ ≠ 0 by omega, ↓reduceIte] at this
            have hidx : (⟨d₂ + (j.1 - d₂), by omega⟩ : Fin N) = j :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx] at this
    let Bfun : Fin N → (Fin N → K) := fun j ↦
      if hj0 : j.1 = 0 then (b₃ ⟨0, hs_pos⟩).1
      else if hj1 : j.1 ≤ d₁ then B' j
      else if hj2 : j.1 ≤ d₂ then (b₂ ⟨j.1 - d₁ - 1, by omega⟩).1
      else (b₃ ⟨j.1 - d₂, by omega⟩).1
    have hBfun_span : Submodule.span K (Set.range Bfun) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hBfun_lin).trans (by
        rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin]))
    let B : Module.Basis (Fin N) K (Fin N → K) := Module.Basis.mk hBfun_lin hBfun_span.ge
    have hB_eq : ∀ j : Fin N, B j = Bfun j := fun j ↦ Module.Basis.mk_apply hBfun_lin _ j
    let k : Fin (m + 2) → ℕ := Fin.snoc k' d₂
    refine ⟨k, B, by simpa [k] using hk'0, ?_, by simpa [k] using hd₂_lt, fun i ↦ ?_⟩
    · intro a b hab; revert hab
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;>
        refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;> intro hab
      · exact le_rfl
      · exact False.elim (not_lt_of_ge hab (Fin.castSucc_lt_last b'))
      · simp only [k, Fin.snoc_castSucc, Fin.snoc_last]
        exact (hk'm (Fin.le_last a')).trans (Nat.le_add_right _ _)
      · simp only [k, Fin.snoc_castSucc]; exact hk'm (Fin.castSucc_le_castSucc_iff.mp hab)
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [k, Fin.snoc_last]; change V = _; rw [← hUVrem]
        refine le_antisymm (sup_le ?_ ?_) (Submodule.span_le.mpr ?_)
        · rw [hUeq]; refine Submodule.span_mono ?_
          rintro _ ⟨j, h1, h2, rfl⟩
          refine ⟨j, h1, h2.trans (Nat.le_add_right _ _), ?_⟩
          rw [hB_eq]; simp [Bfun, show j.1 ≠ 0 by omega, h2]
        · intro x hx
          have hrepr : x = ∑ t : Fin r, b₂.repr ⟨x, hx⟩ t • (b₂ t).1 := by
            have h1 := congrArg Vrem.subtype (b₂.sum_repr ⟨x, hx⟩).symm
            simpa only [Submodule.coe_subtype, map_sum, LinearMap.map_smul_of_tower] using h1
          rw [hrepr]
          refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          refine ⟨⟨d₁ + t.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          rw [hB_eq]
          simp only [Bfun, show d₁ + t.1 + 1 ≠ 0 by omega, show ¬ d₁ + t.1 + 1 ≤ d₁ by omega,
            show d₁ + t.1 + 1 ≤ d₂ by omega, ↓reduceDIte]
          congr 2; ext; dsimp only; omega
        · rintro _ ⟨j, h1, h2, rfl⟩; rw [hB_eq]
          by_cases hj1 : j.1 ≤ d₁
          · simp only [Bfun, show j.1 ≠ 0 by omega, hj1, ↓reduceDIte]
            refine Submodule.mem_sup_left ?_
            rw [hUeq]; exact Submodule.subset_span ⟨j, h1, hj1, rfl⟩
          · simp only [Bfun, show j.1 ≠ 0 by omega, hj1, h2, ↓reduceDIte]
            exact Submodule.mem_sup_right (b₂ _).2
      · simp only [k, Fin.snoc_castSucc]; rw [show W i'.castSucc = W' i' from rfl, hW'eq i']
        congr 1; ext x; constructor
        · rintro ⟨j, h1, h2, rfl⟩
          have hj1 : j.1 ≤ d₁ := h2.trans (hk'm (Fin.le_last i'))
          refine ⟨j, h1, h2, ?_⟩; rw [hB_eq]; simp [Bfun, show j.1 ≠ 0 by omega, hj1]
        · rintro ⟨j, h1, h2, rfl⟩
          have hj1 : j.1 ≤ d₁ := h2.trans (hk'm (Fin.le_last i'))
          refine ⟨j, h1, h2, ?_⟩; rw [hB_eq]; simp [Bfun, show j.1 ≠ 0 by omega, hj1]

private lemma val_le_of_mul_unif_zpow {k b : ℤ} {x : F₀}
    (h : v.valuation F₀ ((unifF F₀ v) ^ k * x) ≤ WithZero.exp b) :
    v.valuation F₀ x ≤ WithZero.exp (b + k) := by
  rw [map_mul, val_unifF_zpow F₀ v k] at h
  calc v.valuation F₀ x = WithZero.exp k * (WithZero.exp (-k) * v.valuation F₀ x) := by
        rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
    _ ≤ WithZero.exp k * WithZero.exp b := mul_le_mul' le_rfl h
    _ = WithZero.exp (b + k) := by rw [← WithZero.exp_add, add_comm]

private lemma val_le_of_mul_unif {b : ℤ} {x : F₀}
    (h : v.valuation F₀ (unifF F₀ v * x) ≤ WithZero.exp b) :
    v.valuation F₀ x ≤ WithZero.exp (b + 1) :=
  val_le_of_mul_unif_zpow (k := 1) (by simpa only [zpow_one] using h)

private lemma unifInvSmul_zero_mem_rv (m₀ : ℤ) {w : ℕ →₀ F₀}
    (hw : w ∈ unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1) :
    (unifF F₀ v) ^ (m₀ + 1) * w 0 ∈ Rv F₀ v := by
  have hw' := (mem_unifInvSmul_iff F₀ v _ _).mp hw
  rw [mem_canonLat_iff] at hw'
  exact (val_unif_mul_mem_rv F₀ v).mp (val_le_of_mul_unif (by
    simpa only [Finsupp.smul_apply, Subring.smul_def, smul_eq_mul] using hw'.1))

private lemma unifInvSmul_pos_mem_rv (m₀ : ℤ) {w : ℕ →₀ F₀}
    (hw : w ∈ unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1) {j : ℕ} (hj : j ≠ 0) :
    unifF F₀ v * w j ∈ Rv F₀ v := by
  have hw' := (mem_unifInvSmul_iff F₀ v _ _).mp hw
  rw [mem_canonLat_iff] at hw'
  exact (mem_rv_iff F₀ v).mpr (by
    simpa only [Finsupp.smul_apply, Subring.smul_def, smul_eq_mul] using
      hw'.2.2 j (by omega))

private def resProj (m₀ : ℤ) (N : ℕ) (w : unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1) (j : Fin N) :
    kv F₀ v :=
  if hj : j.1 = 0 then rvResidue F₀ v ⟨(unifF F₀ v) ^ (m₀ + 1) * w.1 0,
    unifInvSmul_zero_mem_rv m₀ w.2⟩
  else rvResidue F₀ v ⟨unifF F₀ v * w.1 j.1, unifInvSmul_pos_mem_rv m₀ w.2 hj⟩

private lemma lift_transvection_resProj (P : LocalSplitPair F₀ v) (m₀ : ℤ) (N : ℕ)
    {a b : Fin N} (hab : a ≠ b) (c : kv F₀ v) :
    ∃ g : GL (Fin N) P.D, g ∈ TauCeti.elementarySubgroup (Fin N) P.D ∧
      (let gF := TauCeti.StableGeneralLinearGroup.of F₀ N
          (Units.map (P.D.subtype.mapMatrix (m := Fin N)).toMonoidHom g)
        ∃ hfix : mapLat F₀ v gF (canonLat F₀ v m₀ 0).1 = (canonLat F₀ v m₀ 0).1,
        ∀ w : unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1,
          resProj m₀ N ⟨stableGLToAut F₀ gF w.1, by
            have h1 := unifInvSmul_mapLat F₀ v gF (canonLat F₀ v m₀ 0).1
            have hw := mapLat_apply_mem gF w.2
            rwa [← h1, hfix] at hw⟩ =
            (TauCeti.transvectionUnit hab c).1.mulVec (resProj m₀ N w)) := by
  obtain ⟨r, rfl⟩ := rvResidue_surjective F₀ v c
  let shift : ℤ := (if a.1 = 0 then -m₀ else 0) + (if b.1 = 0 then m₀ else 0)
  have habs_shift : |shift| ≤ |m₀| := by
    dsimp only [shift]; by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp [ha, hb]
  obtain ⟨xD, hxD⟩ := P.dense ((unifF F₀ v) ^ shift * (r : F₀)) (|m₀| + 1)
  have hshift_bd : v.valuation F₀ (xD : F₀) ≤ WithZero.exp (-shift) := by
    rw [show (xD : F₀) = ((xD : F₀) - (unifF F₀ v) ^ shift * (r : F₀)) +
      (unifF F₀ v) ^ shift * (r : F₀) by ring]
    refine (Valuation.map_add _ _ _).trans (max_le
      (hxD.trans (WithZero.exp_le_exp.mpr
        (neg_le_neg ((le_abs_self shift).trans (habs_shift.trans (by omega)))))) ?_)
    rw [map_mul, val_unifF_zpow F₀ v shift]
    exact (mul_le_mul' le_rfl ((mem_rv_iff F₀ v).mp r.2)).trans_eq (mul_one _)
  let xv : Rv F₀ v := ⟨(unifF F₀ v) ^ (-shift) * (xD : F₀), (val_unif_mul_mem_rv F₀ v).mp hshift_bd⟩
  have hshift_res : rvResidue F₀ v xv = rvResidue F₀ v r := by
    apply sub_eq_zero.mp; rw [← map_sub, rvResidue_eq_zero_iff_le]
    have hdiff : (unifF F₀ v) ^ (-shift) * (xD : F₀) - (r : F₀) =
        (unifF F₀ v) ^ (-shift) * ((xD : F₀) - (unifF F₀ v) ^ shift * (r : F₀)) := by
      rw [mul_sub, ← mul_assoc, ← zpow_add₀ (unifF_ne_zero F₀ v), neg_add_cancel, zpow_zero,
        one_mul]
    change v.valuation F₀ ((unifF F₀ v) ^ (-shift) * (xD : F₀) - (r : F₀)) ≤ _
    rw [hdiff, map_mul, val_unifF_zpow F₀ v (-shift), neg_neg]
    calc WithZero.exp shift * v.valuation F₀ ((xD : F₀) - (unifF F₀ v) ^ shift * (r : F₀))
        ≤ WithZero.exp shift * WithZero.exp (-(|m₀| + 1)) := mul_le_mul' le_rfl hxD
      _ = WithZero.exp (shift + -(|m₀| + 1)) := (WithZero.exp_add _ _).symm
      _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr
          ((Int.add_le_add_right ((le_abs_self shift).trans habs_shift) (-(|m₀| + 1))).trans_eq
            (by ring))
  have hmap_tr : Units.map (P.D.subtype.mapMatrix (m := Fin N)).toMonoidHom
      (TauCeti.transvectionUnit hab xD) = TauCeti.transvectionUnit hab (xD : F₀) := by
    apply Units.ext; ext i j
    change P.D.subtype ((TauCeti.transvectionUnit hab xD).1 i j) =
      (TauCeti.transvectionUnit hab (xD : F₀)).1 i j
    simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, map_add]; split_ifs <;> simp
  let tF := TauCeti.StableGeneralLinearGroup.of F₀ N
    (Units.map (P.D.subtype.mapMatrix (m := Fin N)).toMonoidHom (TauCeti.transvectionUnit hab xD))
  have hfix : mapLat F₀ v tF (canonLat F₀ v m₀ 0).1 = (canonLat F₀ v m₀ 0).1 := by
    have hstep_le : ∀ (s : F₀), v.valuation F₀ s ≤ WithZero.exp (-shift) →
        mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ N
          (TauCeti.transvectionUnit hab s)) (canonLat F₀ v m₀ 0).1 ≤
          (canonLat F₀ v m₀ 0).1 := fun s hs w hw ↦ by
      rw [mem_mapLat_iff, ← map_inv, transvectionUnit_inv] at hw
      let x := stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ N
        (TauCeti.transvectionUnit hab (-s))) w
      have hwx : w = stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ N
          (TauCeti.transvectionUnit hab s)) x := by
        change w = (stableGLToAut F₀ _ * stableGLToAut F₀ _) w
        rw [← map_mul, ← map_mul, ← transvectionUnit_inv, mul_inv_cancel, map_one, map_one]; rfl
      rw [hwx]; rw [mem_canonLat_iff] at hw ⊢
      refine ⟨?_, fun _ h1 h0 ↦ by omega, fun i hi ↦ ?_⟩
      · rw [stableGLToAut_transvectionUnit F₀ N hab s x 0]
        by_cases ha0 : (0 : ℕ) = a.1
        · rw [ite_eq_left ha0]
          have hb0 : b.1 ≠ 0 := fun hb ↦ hab (Fin.ext (by omega))
          refine (Valuation.map_add _ _ _).trans (max_le (ha0 ▸ hw.1) ?_)
          rw [map_mul]; have hsh : -shift = m₀ := by dsimp [shift]; simp [ha0.symm, hb0]
          exact (mul_le_mul' (hsh ▸ hs) (hw.2.2 b.1 (by omega))).trans_eq (mul_one _)
        · rw [ite_eq_right ha0]; exact hw.1
      · rw [stableGLToAut_transvectionUnit F₀ N hab s x i]
        by_cases hai : i = a.1
        · rw [ite_eq_left hai]; have ha0 : a.1 ≠ 0 := by omega
          refine (Valuation.map_add _ _ _).trans
            (max_le (show v.valuation F₀ (x a.1) ≤ 1 from hai ▸ hw.2.2 i hi) ?_)
          rw [map_mul]
          by_cases hb0 : b.1 = 0
          · have hsh : -shift = -m₀ := by dsimp [shift]; simp [ha0, hb0]
            exact (mul_le_mul' (hsh ▸ hs) (hb0 ▸ hw.1)).trans_eq (by
              rw [← WithZero.exp_add, neg_add_cancel]; rfl)
          · have hsh : -shift = 0 := by dsimp [shift]; simp [ha0, hb0]
            exact (mul_le_mul' (by simpa [hsh] using hs) (hw.2.2 b.1 (by omega))).trans_eq
              (mul_one _)
        · rw [ite_eq_right hai]; exact hw.2.2 i hi
    dsimp only [tF]; rw [hmap_tr]
    refine le_antisymm (hstep_le (xD : F₀) hshift_bd) fun w hw ↦ ?_
    rw [mem_mapLat_iff, ← map_inv, transvectionUnit_inv]
    exact hstep_le (-(xD : F₀)) (by rwa [Valuation.map_neg]) (mapLat_apply_mem _ hw)
  refine ⟨TauCeti.transvectionUnit hab xD, TauCeti.transvectionUnit_mem_elementarySubgroup hab xD,
    hfix, fun w ↦ funext fun j ↦ ?_⟩
  have htw : stableGLToAut F₀ tF w.1 ∈ unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1 := by
    have h1 := unifInvSmul_mapLat F₀ v tF (canonLat F₀ v m₀ 0).1
    have hw := mapLat_apply_mem tF w.2; rwa [← h1, hfix] at hw
  have hrhs : ((TauCeti.transvectionUnit hab (rvResidue F₀ v r)).1.mulVec (resProj m₀ N w)) j =
      if j = a then resProj m₀ N w a + rvResidue F₀ v r * resProj m₀ N w b
      else resProj m₀ N w j := by
    simp only [Matrix.mulVec, dotProduct, TauCeti.coe_transvectionUnit_eq_one_add_single,
      Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ l : Fin N, (1 : Matrix _ _ (kv F₀ v)) j l * resProj m₀ N w l) =
        resProj m₀ N w j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Matrix.one_apply_ne (Ne.symm hl)]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    have h2 : (∑ l : Fin N, Matrix.single a b (rvResidue F₀ v r) j l * resProj m₀ N w l) =
        if j = a then rvResidue F₀ v r * resProj m₀ N w b else 0 := by
      by_cases hja : j = a
      · subst j; rw [ite_eq_left rfl, Finset.sum_eq_single b]
        · simp
        · intro l _ hl; simp [hl.symm]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      · rw [ite_eq_right hja]; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hja]
    rw [h1, h2]; split_ifs with hja <;> simp [hja]
  rw [hrhs]
  by_cases hja : j = a
  · subst j; rw [ite_eq_left rfl]
    by_cases ha0 : a.1 = 0
    · have hb0 : b.1 ≠ 0 := fun hb ↦ hab (Fin.ext (by omega))
      have hsh : -shift = m₀ := by dsimp [shift]; simp [ha0, hb0]
      simp only [resProj, ha0, hb0, ↓reduceDIte]; rw [← hshift_res]
      have hrv : (⟨(unifF F₀ v) ^ (m₀ + 1) * (stableGLToAut F₀ tF w.1) 0,
          unifInvSmul_zero_mem_rv m₀ htw⟩ : Rv F₀ v) =
        ⟨(unifF F₀ v) ^ (m₀ + 1) * w.1 0, unifInvSmul_zero_mem_rv m₀ w.2⟩ +
        xv * ⟨unifF F₀ v * w.1 b.1, unifInvSmul_pos_mem_rv m₀ w.2 hb0⟩ := by
        apply Subtype.ext; dsimp only [tF, xv]
        rw [Subring.coe_add, Subring.coe_mul]; dsimp only
        have hact := stableGLToAut_transvectionUnit F₀ N hab (xD : F₀) w.1 0
        rw [hmap_tr, hact, ite_eq_left ha0.symm, ha0, hsh, zpow_add₀ (unifF_ne_zero F₀ v),
          zpow_one]; ring
      simpa only [map_add, map_mul] using congrArg (rvResidue F₀ v) hrv
    · by_cases hb0 : b.1 = 0
      · have hsh : -shift = -m₀ := by dsimp [shift]; simp [ha0, hb0]
        simp only [resProj, ha0, hb0, ↓reduceDIte]; rw [← hshift_res]
        have hrv : (⟨unifF F₀ v * (stableGLToAut F₀ tF w.1) a.1,
            unifInvSmul_pos_mem_rv m₀ htw ha0⟩ : Rv F₀ v) =
          ⟨unifF F₀ v * w.1 a.1, unifInvSmul_pos_mem_rv m₀ w.2 ha0⟩ +
          xv * ⟨(unifF F₀ v) ^ (m₀ + 1) * w.1 0, unifInvSmul_zero_mem_rv m₀ w.2⟩ := by
          apply Subtype.ext; dsimp only [tF, xv]
          rw [Subring.coe_add, Subring.coe_mul]; dsimp only
          rw [hmap_tr, stableGLToAut_transvectionUnit F₀ N hab (xD : F₀) w.1 a.1,
            ite_eq_left rfl, hb0, hsh, zpow_add₀ (unifF_ne_zero F₀ v), zpow_one]
          have hinv : (unifF F₀ v) ^ (-m₀) * (unifF F₀ v) ^ m₀ = 1 := by
            rw [← zpow_add₀ (unifF_ne_zero F₀ v), neg_add_cancel, zpow_zero]
          calc unifF F₀ v * (w.1 a.1 + (xD : F₀) * w.1 0)
              = unifF F₀ v * w.1 a.1 + ((unifF F₀ v) ^ (-m₀) * (unifF F₀ v) ^ m₀) *
                  (unifF F₀ v * (xD : F₀) * w.1 0) := by rw [hinv, one_mul]; ring
            _ = _ := by ring
        simpa only [map_add, map_mul] using congrArg (rvResidue F₀ v) hrv
      · have hsh : -shift = 0 := by dsimp [shift]; simp [ha0, hb0]
        simp only [resProj, ha0, hb0, ↓reduceDIte]; rw [← hshift_res]
        have hrv : (⟨unifF F₀ v * (stableGLToAut F₀ tF w.1) a.1,
            unifInvSmul_pos_mem_rv m₀ htw ha0⟩ : Rv F₀ v) =
          ⟨unifF F₀ v * w.1 a.1, unifInvSmul_pos_mem_rv m₀ w.2 ha0⟩ +
          xv * ⟨unifF F₀ v * w.1 b.1, unifInvSmul_pos_mem_rv m₀ w.2 hb0⟩ := by
          apply Subtype.ext; dsimp only [tF, xv]
          rw [Subring.coe_add, Subring.coe_mul]; dsimp only
          rw [hmap_tr, stableGLToAut_transvectionUnit F₀ N hab (xD : F₀) w.1 a.1,
            ite_eq_left rfl, hsh, zpow_zero, one_mul]; ring
        simpa only [map_add, map_mul] using congrArg (rvResidue F₀ v) hrv
  · rw [ite_eq_right hja]
    have hja_val : j.1 ≠ a.1 := fun h ↦ hja (Fin.ext h)
    by_cases hj0 : j.1 = 0
    · simp only [resProj, hj0, ↓reduceDIte]
      congr 1; apply Subtype.ext
      change (unifF F₀ v) ^ (m₀ + 1) * _ = (unifF F₀ v) ^ (m₀ + 1) * w.1 0
      have hact := stableGLToAut_transvectionUnit F₀ N hab (xD : F₀) w.1 0
      rw [hmap_tr, hact, ite_eq_right (hj0 ▸ hja_val)]
    · simp only [resProj, hj0, ↓reduceDIte]
      congr 1; apply Subtype.ext
      change unifF F₀ v * _ = unifF F₀ v * w.1 j.1
      rw [hmap_tr, stableGLToAut_transvectionUnit F₀ N hab (xD : F₀) w.1 j.1,
        ite_eq_right hja_val]

private lemma lift_elem_resProj (P : LocalSplitPair F₀ v) (m₀ : ℤ) (N : ℕ)
    (X : GL (Fin N) (kv F₀ v)) (hX : X ∈ TauCeti.elementarySubgroup (Fin N) (kv F₀ v)) :
    ∃ g : GL (Fin N) P.D, g ∈ TauCeti.elementarySubgroup (Fin N) P.D ∧
      (let gF := TauCeti.StableGeneralLinearGroup.of F₀ N
          (Units.map (P.D.subtype.mapMatrix (m := Fin N)).toMonoidHom g)
        ∃ hfix : mapLat F₀ v gF (canonLat F₀ v m₀ 0).1 = (canonLat F₀ v m₀ 0).1,
        ∀ w : unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1,
          resProj m₀ N ⟨stableGLToAut F₀ gF w.1, by
            have h1 := unifInvSmul_mapLat F₀ v gF (canonLat F₀ v m₀ 0).1
            have hw := mapLat_apply_mem gF w.2
            rwa [← h1, hfix] at hw⟩ = X.1.mulVec (resProj m₀ N w)) := by
  let Lsub : Subgroup (GL (Fin N) (kv F₀ v)) :=
    { carrier := {Y | ∃ g : GL (Fin N) P.D, g ∈ TauCeti.elementarySubgroup (Fin N) P.D ∧
        (let gF := TauCeti.StableGeneralLinearGroup.of F₀ N
            (Units.map (P.D.subtype.mapMatrix (m := Fin N)).toMonoidHom g)
          ∃ hfix : mapLat F₀ v gF (canonLat F₀ v m₀ 0).1 = (canonLat F₀ v m₀ 0).1,
          ∀ w : unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1,
            resProj m₀ N ⟨stableGLToAut F₀ gF w.1, by
              have h1 := unifInvSmul_mapLat F₀ v gF (canonLat F₀ v m₀ 0).1
              have hw := mapLat_apply_mem gF w.2
              rwa [← h1, hfix] at hw⟩ = Y.1.mulVec (resProj m₀ N w))}
      one_mem' := ⟨1, one_mem _, by simp [mapLat_one], fun w ↦ by simp⟩
      mul_mem' := by
        rintro X₁ X₂ ⟨g₁, hg₁, hf₁, hq₁⟩ ⟨g₂, hg₂, hf₂, hq₂⟩
        refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, by rw [map_mul, map_mul, mapLat_mul, hf₂, hf₁],
          fun w ↦ ?_⟩
        simp only [Units.val_mul, ← Matrix.mulVec_mulVec]; rw [← hq₂ w, ← hq₁]
        congr 1; apply Subtype.ext; dsimp only; rw [map_mul, map_mul, map_mul]; rfl
      inv_mem' := by
        rintro Y ⟨g, hg, hf, hq⟩
        refine ⟨g⁻¹, inv_mem hg, ?_, fun w ↦ ?_⟩
        · have h1 := congrArg (mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ N
            (Units.map (P.D.subtype.mapMatrix (m := Fin N)).toMonoidHom g⁻¹))) hf
          rw [← mapLat_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
            mapLat_one] at h1
          exact h1.symm
        · let gF := TauCeti.StableGeneralLinearGroup.of F₀ N
            (Units.map (P.D.subtype.mapMatrix (m := Fin N)).toMonoidHom g)
          have hinv : mapLat F₀ v gF⁻¹ (canonLat F₀ v m₀ 0).1 = (canonLat F₀ v m₀ 0).1 := by
            have h1 := congrArg (mapLat F₀ v gF⁻¹) hf
            rw [← mapLat_mul, inv_mul_cancel, mapLat_one] at h1; exact h1.symm
          let w' : unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1 :=
            ⟨stableGLToAut F₀ gF⁻¹ w.1, by
              have h2 := unifInvSmul_mapLat F₀ v gF⁻¹ (canonLat F₀ v m₀ 0).1
              have hw' := mapLat_apply_mem gF⁻¹ w.2; rwa [← h2, hinv] at hw'⟩
          have hback : ⟨stableGLToAut F₀ gF w'.1, by
              have h2 := unifInvSmul_mapLat F₀ v gF (canonLat F₀ v m₀ 0).1
              have hw'' := mapLat_apply_mem gF w'.2; rwa [← h2, hf] at hw''⟩ = w := Subtype.ext (by
            change (stableGLToAut F₀ gF * stableGLToAut F₀ gF⁻¹) w.1 = w.1
            rw [← map_mul, mul_inv_cancel, map_one]; rfl)
          have hq' := hq w'; rw [hback] at hq'
          have hm := congrArg (Y⁻¹).1.mulVec hq'
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec] at hm
          convert hm.symm using 2; apply Subtype.ext; simp [w', gF] }
  have hle : TauCeti.elementarySubgroup (Fin N) (kv F₀ v) ≤ Lsub :=
    TauCeti.elementarySubgroup_le_iff.mpr fun _ _ hab c ↦ lift_transvection_resProj P m₀ N hab c
  exact hle hX

/-- Transitivity of `E(P.D)` on `p`-simplices of each monotone valuation type
(`\label{thm:gqk2-toa-orbits}`). -/
theorem exists_elemD_smul_canonSimplex (P : LocalSplitPair F₀ v) {p : ℕ}
    (σ : BuildingSimplex F₀ v p) :
    ∃ g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D,
      ((buildingComplex F₀ v P.elemDToGL).instAct p).smul g σ =
        canonSimplex F₀ v (simplexType F₀ v σ) := by
  classical
  let K := buildingComplex F₀ v P.elemDToGL
  obtain ⟨g₀, hg₀⟩ := exists_elemD_smul_canonLat P (σ.1 0)
  let σ₁ : BuildingSimplex F₀ v p := (K.instAct p).smul g₀ σ
  let m₀ : ℤ := latVal F₀ v (σ.1 0)
  have hσ₁_0 : σ₁.1 0 = canonLat F₀ v m₀ 0 := hg₀
  choose g_of hg_of using fun i : Fin (p + 1) ↦ (σ₁.1 i).2
  choose n_of u_of hu_of using fun i : Fin (p + 1) ↦
    TauCeti.StableGeneralLinearGroup.exists_of (g_of i)
  let N₀ : ℕ := max (Finset.univ.sup n_of) 1
  let N : ℕ := N₀ + 1
  have hσ₁_agree : ∀ (i : Fin (p + 1)) (w : ℕ →₀ F₀),
      w ∈ (σ₁.1 i).1 → ∀ k : ℕ, N₀ ≤ k → w k ∈ Rv F₀ v := fun i w hw k hk ↦ by
    have hle : n_of i ≤ N₀ := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)
    rw [hg_of i, ← hu_of i, mem_mapLat_iff, ← map_inv, mem_stdLat_iff] at hw
    have hge := stableGLToAut_of_apply_ge F₀ (n_of i) (u_of i)⁻¹ w (hle.trans hk)
    exact hge ▸ hw k
  let q : unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1 → (Fin N → kv F₀ v) := resProj m₀ N
  have hq_zero : q 0 = 0 := funext fun j ↦ by
    by_cases hj : j.1 = 0 <;> (simp only [q, resProj, hj, ↓reduceDIte, ZeroMemClass.coe_zero,
      Finsupp.zero_apply, mul_zero, Pi.zero_apply]; exact map_zero _)
  have hq_add : ∀ x y, q (x + y) = q x + q y := fun x y ↦ funext fun j ↦ by
    by_cases hj : j.1 = 0
    · simp only [q, resProj, hj, ↓reduceDIte, Pi.add_apply]; rw [← (rvResidue F₀ v).map_add]
      congr 1; apply Subtype.ext
      change (unifF F₀ v) ^ (m₀ + 1) * (x.1 0 + y.1 0) =
        (unifF F₀ v) ^ (m₀ + 1) * x.1 0 + (unifF F₀ v) ^ (m₀ + 1) * y.1 0; ring
    · simp only [q, resProj, hj, ↓reduceDIte, Pi.add_apply]; rw [← (rvResidue F₀ v).map_add]
      congr 1; apply Subtype.ext
      change unifF F₀ v * (x.1 j.1 + y.1 j.1) = unifF F₀ v * x.1 j.1 + unifF F₀ v * y.1 j.1; ring
  have hq_sub : ∀ x y, q (x - y) = q x - q y := fun x y ↦ funext fun j ↦ by
    by_cases hj : j.1 = 0
    · simp only [q, resProj, hj, ↓reduceDIte, Pi.sub_apply]; rw [← (rvResidue F₀ v).map_sub]
      congr 1; apply Subtype.ext
      change (unifF F₀ v) ^ (m₀ + 1) * (x.1 0 - y.1 0) =
        (unifF F₀ v) ^ (m₀ + 1) * x.1 0 - (unifF F₀ v) ^ (m₀ + 1) * y.1 0; ring
    · simp only [q, resProj, hj, ↓reduceDIte, Pi.sub_apply]; rw [← (rvResidue F₀ v).map_sub]
      congr 1; apply Subtype.ext
      change unifF F₀ v * (x.1 j.1 - y.1 j.1) = unifF F₀ v * x.1 j.1 - unifF F₀ v * y.1 j.1; ring
  have hq_smul : ∀ (r : Rv F₀ v) x, q (r • x) = rvResidue F₀ v r • q x :=
    fun r x ↦ funext fun j ↦ by
      by_cases hj : j.1 = 0
      · simp only [q, resProj, hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        rw [← (rvResidue F₀ v).map_mul]; congr 1; apply Subtype.ext
        change (unifF F₀ v) ^ (m₀ + 1) * ((r : F₀) * x.1 0) =
          (r : F₀) * ((unifF F₀ v) ^ (m₀ + 1) * x.1 0); ring
      · simp only [q, resProj, hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        rw [← (rvResidue F₀ v).map_mul]; congr 1; apply Subtype.ext
        change unifF F₀ v * ((r : F₀) * x.1 j.1) = (r : F₀) * (unifF F₀ v * x.1 j.1); ring
  have hq_ker : ∀ (w : unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1),
      (∀ k : ℕ, N ≤ k → w.1 k ∈ Rv F₀ v) →
      (q w = 0 ↔ w.1 ∈ (canonLat F₀ v m₀ 0).1) := fun w hw_ge ↦ by
    rw [funext_iff, mem_canonLat_iff]; constructor
    · intro hq0; refine ⟨?_, fun _ h1 h0 ↦ by omega, fun i hi ↦ ?_⟩
      · have h0 := hq0 ⟨0, by omega⟩
        simp only [q, resProj, ↓reduceDIte, Pi.zero_apply, rvResidue_eq_zero_iff_le] at h0
        exact (val_le_of_mul_unif_zpow h0).trans_eq (by congr 1; omega)
      · by_cases hiN : i < N
        · have hi0 : i ≠ 0 := by omega
          have hqi := hq0 ⟨i, hiN⟩
          simp only [q, resProj, hi0, ↓reduceDIte, Pi.zero_apply, rvResidue_eq_zero_iff_le] at hqi
          exact (val_le_of_mul_unif hqi).trans_eq (by rw [neg_add_cancel]; rfl)
        · exact (mem_rv_iff F₀ v).mp (hw_ge i (not_lt.mp hiN))
    · rintro ⟨h0, _, hhi⟩ j; by_cases hj : j.1 = 0
      · simp only [q, resProj, hj, ↓reduceDIte, Pi.zero_apply, rvResidue_eq_zero_iff_le]
        rw [map_mul, val_unifF_zpow F₀ v (m₀ + 1)]
        calc WithZero.exp (-(m₀ + 1)) * v.valuation F₀ (w.1 0)
            ≤ WithZero.exp (-(m₀ + 1)) * WithZero.exp m₀ := mul_le_mul' le_rfl h0
          _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
      · simp only [q, resProj, hj, ↓reduceDIte, Pi.zero_apply, rvResidue_eq_zero_iff_le]
        rw [map_mul, val_unifF F₀ v]
        exact (mul_le_mul' le_rfl (hhi j.1 (by omega))).trans_eq (mul_one _)
  let V : Fin (p + 1) → Submodule (kv F₀ v) (Fin N → kv F₀ v) := fun i ↦
    { carrier := {y | ∃ w : unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1, w.1 ∈ (σ₁.1 i).1 ∧ q w = y}
      add_mem' := by rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
                     exact ⟨w₁ + w₂, (σ₁.1 i).1.add_mem hw₁ hw₂, hq_add w₁ w₂⟩
      zero_mem' := ⟨0, (σ₁.1 i).1.zero_mem, hq_zero⟩
      smul_mem' := by
        rintro c _ ⟨w, hw, rfl⟩; obtain ⟨r, rfl⟩ := rvResidue_surjective F₀ v c
        exact ⟨r • w, (σ₁.1 i).1.smul_mem r hw, hq_smul r w⟩ }
  have hV_lt_top : V (Fin.last p) ≠ ⊤ := fun htop ↦ by
    have hmem : Pi.single (⟨N₀, Nat.lt_succ_self N₀⟩ : Fin N) (1 : kv F₀ v) ∈ V (Fin.last p) :=
      htop ▸ Submodule.mem_top
    obtain ⟨w, hw, hqw⟩ := hmem
    have hge := hσ₁_agree (Fin.last p) w.1 hw N₀ le_rfl
    have h0 : q w ⟨N₀, Nat.lt_succ_self N₀⟩ = 0 := by
      simp only [q, resProj, show N₀ ≠ 0 by omega, ↓reduceDIte, rvResidue_eq_zero_iff_le]
      rw [map_mul, val_unifF F₀ v]
      exact (mul_le_mul' le_rfl ((mem_rv_iff F₀ v).mp hge)).trans_eq (mul_one _)
    have h1 := congrFun hqw ⟨N₀, Nat.lt_succ_self N₀⟩
    rw [h0, Pi.single_eq_same] at h1; exact zero_ne_one h1
  have hV0 : V 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro y ⟨w, hw, rfl⟩; rw [hσ₁_0] at hw
    exact (hq_ker w (fun k hk ↦ (mem_rv_iff F₀ v).mpr
      (((mem_canonLat_iff F₀ v m₀ 0 w.1).mp hw).2.2 k (by omega)))).mpr hw
  obtain ⟨k, B, _, hkm, hklt, hVeq⟩ :=
    exists_flag_basis (by omega : 1 ≤ N) V
      (fun _ _ hij _ ⟨w, hw, hy⟩ ↦ ⟨w, σ₁.1.monotone hij hw, hy⟩) hV0 hV_lt_top
  let Mbar : Matrix (Fin N) (Fin N) (kv F₀ v) := fun i j ↦ B j i
  have hMdet : Mbar.det ≠ 0 := by
    let Nbar : Matrix (Fin N) (Fin N) (kv F₀ v) := fun i j ↦ B.repr (Pi.single j (1 : kv F₀ v)) i
    have hMN : Mbar * Nbar = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsr := congrFun (B.sum_repr (Pi.single j (1 : kv F₀ v))) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsr
      exact (Finset.sum_congr rfl fun l _ ↦ mul_comm (B l i) _).trans hsr
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hMN, Matrix.det_one])
  let A0 : GL (Fin N) (kv F₀ v) := (Matrix.GeneralLinearGroup.mkOfDetNeZero Mbar hMdet)⁻¹
  let dA : (kv F₀ v)ˣ := Matrix.GeneralLinearGroup.det A0
  let S0 : GL (Fin N) (kv F₀ v) :=
    { val := Matrix.diagonal fun i : Fin N ↦ if i.1 = 0 then (dA⁻¹ : (kv F₀ v)ˣ) else 1
      inv := Matrix.diagonal fun i : Fin N ↦ if i.1 = 0 then (dA : (kv F₀ v)ˣ) else 1
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]; ext i j
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h1 h2 <;> simp_all
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]; ext i j
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h1 h2 <;> simp_all }
  let Abar : GL (Fin N) (kv F₀ v) := S0 * A0
  have hAbar_det : Matrix.GeneralLinearGroup.det Abar = 1 := by
    rw [map_mul]
    have hS0 : Matrix.GeneralLinearGroup.det S0 = dA⁻¹ := by
      apply Units.ext; rw [Matrix.GeneralLinearGroup.val_det_apply]
      change (Matrix.diagonal _).det = _
      rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, by omega⟩ : Fin N)]
      · simp
      · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    rw [hS0]; exact inv_mul_cancel dA
  have hAbar_elem : Abar ∈ TauCeti.elementarySubgroup (Fin N) (kv F₀ v) :=
    TauCeti.mem_elementarySubgroup_of_isLocalRing_of_det_eq_one hAbar_det
  obtain ⟨g₁D, hg₁D, hg₁_fix, hg₁_q⟩ := lift_elem_resProj P m₀ N Abar hAbar_elem
  let g₁ : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D :=
    ⟨TauCeti.StableGeneralLinearGroup.of P.D N g₁D,
      TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup hg₁D⟩
  let g₁F := P.elemDToGL g₁
  have hg₁F_eq : g₁F = TauCeti.StableGeneralLinearGroup.of F₀ N
      (Units.map (P.D.subtype.mapMatrix (m := Fin N)).toMonoidHom g₁D) :=
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of P.D.subtype N g₁D
  have hAbar_B : ∀ j : Fin N, Abar.1.mulVec (B j) =
      if j.1 = 0 then (dA⁻¹ : (kv F₀ v)ˣ) • Pi.single j (1 : kv F₀ v)
      else Pi.single j (1 : kv F₀ v) := fun j ↦ by
    have hA0 : A0.1.mulVec (B j) = Pi.single j (1 : kv F₀ v) := by
      have hcol : Mbar.mulVec (Pi.single j (1 : kv F₀ v)) = B j := by
        funext l; simp only [Mbar, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp
        · intro t _ htj; simp [Pi.single_eq_of_ne htj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [← hcol, Matrix.mulVec_mulVec]
      change ((Matrix.GeneralLinearGroup.mkOfDetNeZero Mbar hMdet)⁻¹.1 *
        (Matrix.GeneralLinearGroup.mkOfDetNeZero Mbar hMdet).1).mulVec _ = _
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    change (S0.1 * A0.1).mulVec (B j) = _
    rw [← Matrix.mulVec_mulVec, hA0]; funext l
    simp only [S0, Matrix.mulVec_diagonal, Pi.single_apply]
    by_cases hlj : l = j
    · subst l; by_cases hj0 : j.1 = 0 <;> simp [hj0, Units.smul_def]
    · by_cases hj0 : j.1 = 0 <;> simp [hj0, hlj]
  have hlat_eq : ∀ i : Fin (p + 1), g₁F • σ₁.1 i = canonLat F₀ v m₀ (k i) := fun i ↦ by
    apply Subtype.ext; ext w
    have hge_fix : ∀ x : ℕ →₀ F₀, (∀ l ≥ N, x l ∈ Rv F₀ v) →
        ∀ l ≥ N, stableGLToAut F₀ g₁F x l ∈ Rv F₀ v := fun x hx l hl ↦ by
      rw [hg₁F_eq, stableGLToAut_of_apply_ge F₀ N _ x hl]; exact hx l hl
    constructor
    · intro hw
      rw [smul_rvLattice_val, mem_mapLat_iff] at hw
      let x := stableGLToAut F₀ g₁F⁻¹ w
      have hwx : w = stableGLToAut F₀ g₁F x := by
        change w = (stableGLToAut F₀ g₁F * stableGLToAut F₀ g₁F⁻¹) w
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hwx]
      have hx : x ∈ (σ₁.1 i).1 := hw
      have hx_u : x ∈ unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1 :=
        hσ₁_0 ▸ (σ₁.1.monotone (Fin.le_last i) hx |> fun h ↦ σ₁.2 h)
      have hqx : q ⟨x, hx_u⟩ ∈ V i := ⟨⟨x, hx_u⟩, hx, rfl⟩
      rw [hVeq i] at hqx
      have himg : Abar.1.mulVec (q ⟨x, hx_u⟩) ∈ Submodule.span (kv F₀ v)
          {y | ∃ j : Fin N, 1 ≤ j.1 ∧ j.1 ≤ k i ∧ Pi.single j (1 : kv F₀ v) = y} := by
        have hlin := Submodule.mem_map_of_mem (f := Matrix.toLin' Abar.1) hqx
        rw [Submodule.map_span] at hlin
        refine Submodule.span_mono ?_ hlin
        rintro _ ⟨_, ⟨j, h1, h2, rfl⟩, rfl⟩
        exact ⟨j, h1, h2, by
          symm; change Abar.1.mulVec (B j) = _; rw [hAbar_B j, ite_eq_right (by omega)]⟩
      have hgx_u : stableGLToAut F₀ g₁F x ∈ unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1 := by
        have h1 := unifInvSmul_mapLat F₀ v g₁F (canonLat F₀ v m₀ 0).1
        have hw' := mapLat_apply_mem g₁F hx_u
        rwa [← h1, hg₁F_eq, hg₁_fix, ← hg₁F_eq] at hw'
      have hq_gx : q ⟨stableGLToAut F₀ g₁F x, hgx_u⟩ = Abar.1.mulVec (q ⟨x, hx_u⟩) := by
        simpa only [hg₁F_eq] using hg₁_q ⟨x, hx_u⟩
      rw [← hq_gx] at himg
      have hzero : ∀ j : Fin N, j.1 = 0 ∨ k i < j.1 →
          q ⟨stableGLToAut F₀ g₁F x, hgx_u⟩ j = 0 := fun j hj ↦ by
        refine Submodule.span_induction (p := fun y _ ↦ y j = 0) ?_ (by simp)
          (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun c _ _ ha ↦ by simp [ha]) himg
        rintro _ ⟨l, h1, h2, rfl⟩
        simp only [Pi.single_apply, ite_eq_right_iff]; intro heq; subst heq; omega
      have hgx_u' := (mem_unifInvSmul_iff F₀ v _ _).mp hgx_u
      rw [mem_canonLat_iff] at hgx_u' ⊢
      refine ⟨?_, fun l hl1 hlk ↦ ?_, fun l hl ↦ ?_⟩
      · have h0 := hzero ⟨0, by omega⟩ (Or.inl rfl)
        simp only [q, resProj, ↓reduceDIte, rvResidue_eq_zero_iff_le] at h0
        exact (val_le_of_mul_unif_zpow h0).trans_eq (by congr 1; omega)
      · have hl' := hgx_u'.2.2 l hl1
        exact (val_le_of_mul_unif (b := 0) (by
          simpa only [Finsupp.smul_apply, Subring.smul_def, smul_eq_mul, WithZero.exp_zero]
            using hl')).trans_eq (by rw [zero_add])
      · by_cases hlN : l < N
        · have hl0 : l ≠ 0 := by omega
          have hql := hzero ⟨l, hlN⟩ (Or.inr hl)
          simp only [q, resProj, hl0, ↓reduceDIte, rvResidue_eq_zero_iff_le] at hql
          exact (val_le_of_mul_unif hql).trans_eq (by rw [neg_add_cancel]; rfl)
        · exact (mem_rv_iff F₀ v).mp (hge_fix x (fun r hr ↦ hσ₁_agree i x hx r (by omega)) l
            (not_lt.mp hlN))
    · intro hw
      have hw_u : w ∈ unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1 :=
        canonLat_le_unifInvSmul_zero F₀ v m₀ (k i) hw
      have hqw : q ⟨w, hw_u⟩ ∈ Submodule.span (kv F₀ v)
          {y | ∃ j : Fin N, 1 ≤ j.1 ∧ j.1 ≤ k i ∧ Pi.single j (1 : kv F₀ v) = y} := by
        rw [show q ⟨w, hw_u⟩ = ∑ j : Fin N, (q ⟨w, hw_u⟩ j) • Pi.single j (1 : kv F₀ v) by
          funext l
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ k i
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj.1, hj.2, rfl⟩)
        · have h0 : q ⟨w, hw_u⟩ j = 0 := by
            rw [mem_canonLat_iff] at hw
            by_cases hj0 : j.1 = 0
            · simp only [q, resProj, hj0, ↓reduceDIte, rvResidue_eq_zero_iff_le]
              rw [map_mul, val_unifF_zpow F₀ v (m₀ + 1)]
              exact (mul_le_mul' le_rfl hw.1).trans_eq (by rw [← WithZero.exp_add]; congr 1; omega)
            · simp only [q, resProj, hj0, ↓reduceDIte, rvResidue_eq_zero_iff_le]
              rw [map_mul, val_unifF F₀ v]
              exact (mul_le_mul' le_rfl (hw.2.2 j.1 (by omega))).trans_eq (mul_one _)
          rw [h0, zero_smul]; exact zero_mem _
      have hpre_V : (Abar⁻¹).1.mulVec (q ⟨w, hw_u⟩) ∈ V i := by
        rw [hVeq i]
        have hlin := Submodule.mem_map_of_mem (f := Matrix.toLin' (Abar⁻¹).1) hqw
        rw [Submodule.map_span] at hlin
        refine Submodule.span_mono ?_ hlin
        rintro _ ⟨_, ⟨j, h1, h2, rfl⟩, rfl⟩
        refine ⟨j, h1, h2, ?_⟩
        have hAj := hAbar_B j; rw [ite_eq_right (by omega)] at hAj
        change B j = (Abar⁻¹).1.mulVec (Pi.single j 1)
        rw [← hAj, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec]
      obtain ⟨x, hx, hqx⟩ := hpre_V
      have hgx_mem : stableGLToAut F₀ g₁F x.1 ∈ (g₁F • σ₁.1 i).1 := by
        rw [smul_rvLattice_val]; exact mapLat_apply_mem g₁F hx
      have hgx_u : stableGLToAut F₀ g₁F x.1 ∈ unifInvSmul F₀ v (canonLat F₀ v m₀ 0).1 := by
        have h1 := unifInvSmul_mapLat F₀ v g₁F (canonLat F₀ v m₀ 0).1
        have hw' := mapLat_apply_mem g₁F x.2
        rwa [← h1, hg₁F_eq, hg₁_fix, ← hg₁F_eq] at hw'
      have hq_eq : q ⟨stableGLToAut F₀ g₁F x.1, hgx_u⟩ = q ⟨w, hw_u⟩ := by
        have h1 : q ⟨stableGLToAut F₀ g₁F x.1, hgx_u⟩ = Abar.1.mulVec (q x) := by
          simpa only [hg₁F_eq] using hg₁_q x
        rw [h1, hqx, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]
      have hdiff_ker : q (⟨w, hw_u⟩ - ⟨stableGLToAut F₀ g₁F x.1, hgx_u⟩) = 0 := by
        rw [hq_sub, hq_eq, sub_self]
      have hdiff_ge : ∀ l ≥ N, (w - stableGLToAut F₀ g₁F x.1) l ∈ Rv F₀ v := fun l hl ↦ by
        rw [Finsupp.sub_apply]
        have hw_l : w l ∈ Rv F₀ v := (mem_rv_iff F₀ v).mpr
          (((mem_canonLat_iff F₀ v m₀ (k i) w).mp hw).2.2 l (by
            have := (hkm (Fin.le_last i)).trans_lt hklt; omega))
        exact sub_mem hw_l (hge_fix x.1 (fun r hr ↦ hσ₁_agree i x.1 hx r (by omega)) l hl)
      have hdiff_c0 : w - stableGLToAut F₀ g₁F x.1 ∈ (canonLat F₀ v m₀ 0).1 :=
        (hq_ker (⟨w, hw_u⟩ - ⟨stableGLToAut F₀ g₁F x.1, hgx_u⟩) hdiff_ge).mp hdiff_ker
      have hdiff_in : w - stableGLToAut F₀ g₁F x.1 ∈ (g₁F • σ₁.1 i).1 := by
        have h0_le : (canonLat F₀ v m₀ 0).1 ≤ (g₁F • σ₁.1 i).1 := by
          rw [smul_rvLattice_val, ← hg₁_fix, ← hg₁F_eq]
          exact mapLat_mono F₀ v g₁F (hσ₁_0 ▸ σ₁.1.monotone (Fin.zero_le i))
        exact h0_le hdiff_c0
      have hsum := (g₁F • σ₁.1 i).1.add_mem hdiff_in hgx_mem
      rw [sub_add_cancel] at hsum; exact hsum
  refine ⟨g₁ * g₀, Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ ?_))⟩
  change P.elemDToGL (g₁ * g₀) • σ.1 i = canonLat F₀ v (latVal F₀ v (σ.1 0))
    (latVal F₀ v (σ.1 i) - latVal F₀ v (σ.1 0)).toNat
  rw [map_mul, mul_smul]
  have hcur : g₁F • σ₁.1 i = canonLat F₀ v m₀ (k i) := hlat_eq i
  have hki : k i = (latVal F₀ v (σ.1 i) - m₀).toNat := by
    have hv1 : latVal F₀ v (g₁F • σ₁.1 i) = latVal F₀ v (σ.1 i) := by
      rw [latVal_smul_of_det_eq_one F₀ v (P.elemDToGL_det g₁)]
      change latVal F₀ v (P.elemDToGL g₀ • σ.1 i) = _
      exact latVal_smul_of_det_eq_one F₀ v (P.elemDToGL_det g₀) (σ.1 i)
    rw [hcur, latVal_canonLat] at hv1; omega
  rw [← hki]; exact hcur

/-- Vanishing of `H₂(ℬ̃_∞ / E(P.D); ℤ)` for every `LocalSplitPair F₀ v`
(`\label{thm:gqk2-toa-hquot2}`). -/
theorem building_hquot2 (P : LocalSplitPair F₀ v) :
    let K := buildingComplex F₀ v P.elemDToGL
    ∀ w : K.X 2 →₀ ℤ,
      hFace0 K 1 w ∈ LinearMap.range
        (vD1 (G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D) (X := K.X 1)) →
      ∃ (t : K.X 3 →₀ ℤ) (s : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D × K.X 2 →₀ ℤ),
        w - hFace0 K 2 t =
          vD1 (G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D) (X := K.X 2) s := by
  classical
  let G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D
  intro K w hw
  let tp : ∀ p, (K.X p →₀ ℤ) →ₗ[ℤ] ((Fin (p + 1) →o ℤ) →₀ ℤ) :=
    fun p ↦ Finsupp.lmapDomain ℤ ℤ (fun σ : K.X p ↦ simplexType F₀ v σ)
  have htp_vD1 : ∀ p c, tp p (vD1 c) = 0 := fun p c ↦ by
    have hc : (tp p).comp (vD1 (G := G) (X := K.X p)) = 0 :=
      Finsupp.lhom_ext fun ⟨g, σ⟩ n ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, tp, vD1_single,
          map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        have hinv : simplexType F₀ v (g⁻¹ • σ) = simplexType F₀ v σ := by
          ext i; exact latVal_smul_of_det_eq_one F₀ v (P.elemDToGL_det g⁻¹) (σ.1 i)
        rw [hinv, sub_self]
    exact DFunLike.congr_fun hc c
  have htp_face : ∀ p c, tp p (hFace0 K p c) = orderBdry p (tp (p + 1) c) := fun p c ↦ by
    have hc : (tp p).comp (hFace0 K p) = (orderBdry p).comp (tp (p + 1)) :=
      Finsupp.lhom_ext fun σ n ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, tp, hFace0_single, map_sum, map_zsmul,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, orderBdry_single]; rfl
    exact DFunLike.congr_fun hc c
  let z : (Fin 3 →o ℤ) →₀ ℤ := tp 2 w
  have hz_cyc : orderBdry 1 z = 0 := by
    obtain ⟨u, hu⟩ := hw; rw [← htp_face 1 w, ← hu, htp_vD1 1 u]
  let M : ℤ :=
    ((z.support.biUnion fun m ↦ Finset.univ.image fun i : Fin 3 ↦ (m i).natAbs).sup id : ℕ)
  let f : ℤ →o ℤ := OrderHom.id
  let g : ℤ →o ℤ := ⟨fun x ↦ max x M, fun _ _ h ↦ max_le_max_right M h⟩
  have hfg : ∀ x : ℤ, f x ≤ g x := fun x ↦ le_max_left x M
  have hhom := prismHom_two_eq hfg z
  rw [hz_cyc, map_zero, add_zero] at hhom
  have hmap_f : Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 3 →o ℤ ↦ f.comp σ) z = z := by
    have hc : Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 3 →o ℤ ↦ f.comp σ) = LinearMap.id :=
      Finsupp.lhom_ext fun m n ↦ by simp [f]
    exact DFunLike.congr_fun hc z
  let c2 : Fin 3 →o ℤ := ⟨fun _ ↦ M, fun _ _ _ ↦ le_rfl⟩
  let c1 : Fin 2 →o ℤ := ⟨fun _ ↦ M, fun _ _ _ ↦ le_rfl⟩
  have hmap_g : Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 3 →o ℤ ↦ g.comp σ) z = 0 := by
    let α : ℤ := (Finsupp.lsum ℤ fun _ : Fin 3 →o ℤ ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) z
    have hconst : Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 3 →o ℤ ↦ g.comp σ) z =
        α • Finsupp.single c2 1 := by
      dsimp only [α]
      rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.lsum_single,
        LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1; ext i; change max (m i) M = M
      refine max_eq_right ((Int.le_natAbs).trans (Int.ofNat_le.mpr (Finset.le_sup (f := id)
        (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩))))
    have hbdry0 : orderBdry 1 (α • Finsupp.single c2 1) = 0 := by
      rw [← hconst]
      have hcomm : (orderBdry 1).comp (Finsupp.lmapDomain ℤ ℤ fun σ : Fin 3 →o ℤ ↦ g.comp σ) =
          (Finsupp.lmapDomain ℤ ℤ fun σ : Fin 2 →o ℤ ↦ g.comp σ).comp (orderBdry 1) :=
        Finsupp.lhom_ext fun m n ↦ by
          simp only [LinearMap.coe_comp, Function.comp_apply, orderBdry_single,
            Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum, map_zsmul]; rfl
      have h1 := DFunLike.congr_fun hcomm z
      simp only [LinearMap.coe_comp, Function.comp_apply, hz_cyc, map_zero] at h1
      exact h1
    have hbdry_c2 : orderBdry 1 (α • Finsupp.single c2 1) = α • Finsupp.single c1 1 := by
      rw [map_zsmul, orderBdry_single, Fin.sum_univ_three]
      have hf : ∀ i : Fin 3, orderFace 1 i c2 = c1 := fun _ ↦ OrderHom.ext _ _ rfl
      simp only [hf, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
        neg_one_smul, show (-1 : ℤ) ^ 2 = 1 by decide]
      congr 1; abel
    have hα0 : α = 0 := by
      have h1 : (α • Finsupp.single c1 (1 : ℤ)) c1 = 0 := by
        rw [← hbdry_c2, hbdry0, Finsupp.zero_apply]
      simpa using h1
    rw [hconst, hα0, zero_smul]
  rw [hmap_g, hmap_f, zero_sub] at hhom
  let tZ : (Fin 4 →o ℤ) →₀ ℤ := -(prismHom hfg 2 z)
  have htZ : orderBdry 2 tZ = z := by rw [map_neg, hhom, neg_neg]
  let canon3 : (Fin 4 →o ℤ) → K.X 3 := canonSimplex F₀ v
  let canon2 : (Fin 3 →o ℤ) → K.X 2 := canonSimplex F₀ v
  let t : K.X 3 →₀ ℤ := Finsupp.lmapDomain ℤ ℤ canon3 tZ
  have hdiff_tp : tp 2 (w - hFace0 K 2 t) = 0 := by
    rw [map_sub, htp_face 2 t]
    have htp_t : tp 3 t = tZ := by
      have hc : (tp 3).comp (Finsupp.lmapDomain ℤ ℤ canon3) = LinearMap.id :=
        Finsupp.lhom_ext fun m n ↦ by
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, tp,
            Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          exact congrArg (Finsupp.single · n) (simplexType_canonSimplex F₀ v m)
      exact DFunLike.congr_fun hc tZ
    rw [htp_t, htZ, sub_self]
  let u : K.X 2 →₀ ℤ := w - hFace0 K 2 t
  choose sec hsec using fun σ : K.X 2 ↦ exists_elemD_smul_canonSimplex P σ
  let lift2 : (K.X 2 →₀ ℤ) →ₗ[ℤ] (G × K.X 2 →₀ ℤ) :=
    Finsupp.lsum ℤ fun σ : K.X 2 ↦ Finsupp.lsingle (R := ℤ) ((sec σ)⁻¹, σ)
  let s : G × K.X 2 →₀ ℤ := -(lift2 u)
  refine ⟨t, s, ?_⟩
  have hvD1 : vD1 s = u - Finsupp.lmapDomain ℤ ℤ canon2 (tp 2 u) := by
    have hc : (vD1 (G := G) (X := K.X 2)).comp (-lift2) =
        LinearMap.id - (Finsupp.lmapDomain ℤ ℤ canon2).comp (tp 2) :=
      Finsupp.lhom_ext fun σ n ↦ by
        simp only [LinearMap.coe_comp, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.id_apply,
          Function.comp_apply, lift2, Finsupp.lsum_single, Finsupp.lsingle_apply, map_neg,
          vD1_single, inv_inv, tp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        have hs : sec σ • σ = canon2 (simplexType F₀ v σ) := hsec σ
        rw [hs]; abel
    exact DFunLike.congr_fun hc u
  rw [hvD1, hdiff_tp, map_zero, sub_zero]

/-- Ground witness for `LocalSplitPair.piC_surjective` and `elemDToGL_det` on `(R_v, F₀)`
over `ℚ` (`\label{prop:gqk2-toa-ground}`). -/
theorem ground_tame_orbit_acyclicity (v : HeightOneSpectrum (𝓞 ℚ)) (P : LocalSplitPair ℚ v) :
    Function.Surjective P.piC ∧
      PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det ℚ (P.elemDToGL 1) = 1 :=
  ⟨P.piC_surjective, P.elemDToGL_det 1⟩

end LocalSplitOrbit
end PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameOrbitAcyclicity
