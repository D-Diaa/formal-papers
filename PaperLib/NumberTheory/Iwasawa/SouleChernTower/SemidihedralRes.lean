/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralAlg

import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wall Resolution of `SD_{2^{a+4}}` and Degree-`3` Detection on `C_2 × C_2`

Constructs the spliced Wall projective resolution `sdRes a` (`P_0..P_4` with constructive exactness
spliced with `ProjectiveResolution.of (ker d_4)` via `EnoughProjectives`), the standard tensor
resolution `t2Res` of `KleinTwo`, and the explicit degree-`≤ 3` chain map lifted via
`Rep.freeLift`, proving that restriction `res_{T_2}^{SD_{2^{a+4}}}` is injective on
`H^3(-; ZMod 2)` (`map_t2ToSd_H3_injective`).

## References

* C. T. C. Wall, *Resolutions for extensions of groups*, Proc. Cambridge Philos. Soc. **57**
  (1961), 251–255.
* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Section 9.
-/

public noncomputable section

open CategoryTheory Limits Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.FreeMatComplex
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralAlg
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralRes

/-! ### 3. Wall Resolution `P_0..P_4` Spliced via `EnoughProjectives` and `T_2` Resolution -/

private def sdM1 (a : ℕ) : Fin 2 → Fin 1 → SdAlg a
  | 0, _ => sdDs a
  | 1, _ => sdDg a

private def sdM2 (a : ℕ) : Fin 3 → Fin 2 → SdAlg a
  | 0, 0 => sdDs a | 0, 1 => 0
  | 1, 0 => sdDg a | 1, 1 => sdX a
  | 2, 0 => 0      | 2, 1 => sdNg a

private def sdM3 (a : ℕ) : Fin 4 → Fin 3 → SdAlg a
  | 0, 0 => sdDs a | 0, 1 => 0      | 0, 2 => 0
  | 1, 0 => sdDg a | 1, 1 => sdX a  | 1, 2 => 1
  | 2, 0 => 0      | 2, 1 => sdNg a | 2, 2 => sdDs a
  | 3, 0 => 0      | 3, 1 => 0      | 3, 2 => sdDg a

private def sdM4 (a : ℕ) : Fin 5 → Fin 4 → SdAlg a
  | 0, 0 => sdDs a | 0, 1 => 0      | 0, 2 => 0      | 0, 3 => 0
  | 1, 0 => sdDg a | 1, 1 => sdX a  | 1, 2 => 1      | 1, 3 => maSingle (sdS a) * sdQr a
  | 2, 0 => 0      | 2, 1 => sdNg a | 2, 2 => sdDs a | 2, 3 => sdDg a ^ (2 ^ (a + 3) - 2)
  | 3, 0 => 0      | 3, 1 => 0      | 3, 2 => sdDg a | 3, 3 => sdX a
  | 4, 0 => 0      | 4, 1 => 0      | 4, 2 => 0      | 4, 3 => sdNg a

private lemma sdM2_mul_sdM1 (a : ℕ) :
    freeMatHom (sdM2 a) ≫ freeMatHom (sdM1 a) = 0 := by
  rw [freeMatHom_comp, ← freeMatHom_zero]; congr 1
  funext i k; fin_cases k; fin_cases i
  · simp [sdM2, sdM1, Fin.sum_univ_two, sdDs_sq]
  · simp [sdM2, sdM1, Fin.sum_univ_two, sdDg_mul_sdDs, ma_add_self]
  · simp [sdM2, sdM1, Fin.sum_univ_two, sdNg_mul_sdDg]

private lemma sdM3_mul_sdM2 (a : ℕ) :
    freeMatHom (sdM3 a) ≫ freeMatHom (sdM2 a) = 0 := by
  rw [freeMatHom_comp, ← freeMatHom_zero]; congr 1
  funext i k; fin_cases i <;> fin_cases k <;>
    simp [sdM3, sdM2, Fin.sum_univ_three, sdDs_sq, sdDg_mul_sdDs, sdX_sq, sdNg_mul_sdDg,
      sdNg_mul_sdX, sdDg_mul_sdNg, ma_add_self]

private lemma sdM4_mul_sdM3 (a : ℕ) :
    freeMatHom (sdM4 a) ≫ freeMatHom (sdM3 a) = 0 := by
  have hpow : sdDg a ^ (2 ^ (a + 3) - 2) * sdDg a = sdNg a := by
    rw [← pow_succ, show 2 ^ (a + 3) - 2 + 1 = 2 ^ (a + 3) - 1 by
      have : 8 ≤ 2 ^ (a + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega]
    exact sdDg_pow_eq_sdNg a
  rw [freeMatHom_comp, ← freeMatHom_zero]; congr 1
  funext i k; fin_cases i <;> fin_cases k <;>
    simp only [sdM4, sdM3, Fin.sum_univ_four, zero_mul, mul_zero, add_zero, zero_add,
      one_mul, mul_one, sdDs_sq, sdDg_mul_sdDs, sdX_sq, sdNg_mul_sdDg, sdNg_mul_sdX, sdDg_mul_sdNg,
      hpow, ma_add_self]
  · rw [← sdX_add_sdDs]; exact ma_add_self _

private lemma sd_exact_1 (a : ℕ) (v : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2))
    (hv : freeMatHom (sdM1 a) v = 0) :
    ∃ w : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3), freeMatHom (sdM2 a) w = v := by
  have hv0 : v 0 * sdDs a + v 1 * sdDg a = 0 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 1) ↦ f 0) hv
    rw [freeMatHom_apply_coord] at hc
    simpa [sdM1, Fin.sum_univ_two] using hc
  have haug : (v 0 * sdDs a) * sdNg a = 0 := by
    have h1 := congrArg (· * sdNg a) hv0
    rw [add_mul, mul_assoc (v 1), sdDg_mul_sdNg, mul_zero, add_zero, zero_mul] at h1
    exact h1
  have hv0_ng : ∃ c1 : SdAlg a, (v 0 + c1 * sdDg a) * sdDs a = 0 := by
    have hN : v 0 * (sdDs a * sdNg a) = 0 := by rwa [← mul_assoc]
    have hsum0 : maAug (v 0) = 0 := by
      have hc : (v 0 * (sdDs a * sdNg a)).coeff 1 = 0 := by rw [hN]; rfl
      have htot : sdDs a * sdNg a = ∑ g : SemidihedralGroup a, maSingle g :=
        sdDs_mul_sdNg_eq_sum a
      rw [htot, Finset.mul_sum, MonoidAlgebra.coeff_sum] at hc
      change (Finsupp.applyAddHom (1 : SemidihedralGroup a)) _ = 0 at hc
      rw [map_sum] at hc
      rw [maAug_eq_sum]
      refine (Fintype.sum_equiv (Equiv.inv (SemidihedralGroup a)) _ _ fun g ↦ ?_).trans hc
      simp only [Finsupp.applyAddHom_apply]
      rw [ma_coeff_mul_single, one_mul, Equiv.inv_apply, inv_inv]
    obtain ⟨p0, c1, hp⟩ := sd_exists_preimage_aug a (v 0) hsum0
    refine ⟨c1, ?_⟩
    rw [← hp]
    calc (p0 * sdDs a + c1 * sdDg a + c1 * sdDg a) * sdDs a
        = (p0 * sdDs a + (c1 * sdDg a + c1 * sdDg a)) * sdDs a := by abel
      _ = p0 * (sdDs a * sdDs a) := by rw [ma_add_self, add_zero, mul_assoc]
      _ = 0 := by rw [sdDs_sq, mul_zero]
  obtain ⟨c1, hc1⟩ := hv0_ng
  obtain ⟨c0, hc0⟩ := sd_ker_mul_sdDs a (v 0 + c1 * sdDg a) hc1
  have hrem_dg : (v 1 + c1 * sdX a) * sdDg a = 0 := by
    rw [add_mul, mul_assoc, ← sdDg_mul_sdDs, ← mul_assoc]
    calc v 1 * sdDg a + c1 * sdDg a * sdDs a
        = (v 0 * sdDs a + v 0 * sdDs a) + v 1 * sdDg a + c1 * sdDg a * sdDs a := by
            rw [ma_add_self, zero_add]
      _ = (v 0 * sdDs a + v 1 * sdDg a) + (v 0 + c1 * sdDg a) * sdDs a := by
            rw [add_mul]; abel
      _ = 0 := by rw [hv0, hc1, add_zero]
  have hker := sd_ker_mul_sdDg a (v 1 + c1 * sdX a) hrem_dg
  let c2 : SdAlg a :=
    (v 1 + c1 * sdX a).coeff 1 • 1 + (v 1 + c1 * sdX a).coeff (sdS a) • maSingle (sdS a)
  have hc2 : c2 * sdNg a = v 1 + c1 * sdX a := by
    simp only [c2, add_mul, smul_mul_assoc, one_mul]
    exact hker.symm
  refine ⟨Finsupp.single 0 c0 + Finsupp.single 1 c1 + Finsupp.single 2 c2,
    Finsupp.ext fun j ↦ ?_⟩
  rw [freeMatHom_apply_coord, Fin.sum_univ_three]
  fin_cases j
  · simp only [sdM2, Fin.isValue, mul_zero, add_zero, Finsupp.add_apply, Finsupp.single_apply]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
    rw [hc0]
    calc v 0 + c1 * sdDg a + c1 * sdDg a = v 0 + (c1 * sdDg a + c1 * sdDg a) := by abel
      _ = v 0 := by rw [ma_add_self, add_zero]
  · simp only [sdM2, Fin.isValue, mul_zero, zero_add, Finsupp.add_apply, Finsupp.single_apply]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
    rw [hc2]
    calc c1 * sdX a + (v 1 + c1 * sdX a) = v 1 + (c1 * sdX a + c1 * sdX a) := by abel
      _ = v 1 := by rw [ma_add_self, add_zero]

private lemma sd_exact_2 (a : ℕ) (v : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3))
    (hv : freeMatHom (sdM2 a) v = 0) :
    ∃ w : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 4), freeMatHom (sdM3 a) w = v := by
  have hv0 : v 0 * sdDs a + v 1 * sdDg a = 0 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2) ↦ f 0) hv
    rw [freeMatHom_apply_coord] at hc
    simpa [sdM2, Fin.sum_univ_three] using hc
  have hv1 : v 1 * sdX a + v 2 * sdNg a = 0 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2) ↦ f 1) hv
    rw [freeMatHom_apply_coord] at hc
    simpa [sdM2, Fin.sum_univ_three] using hc
  let v01 : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2) :=
    Finsupp.single 0 (v 0) + Finsupp.single 1 (v 1)
  have hv01 : freeMatHom (sdM1 a) v01 = 0 := Finsupp.ext fun j ↦ by
    fin_cases j
    rw [freeMatHom_apply_coord, Fin.sum_univ_two]
    simpa [v01, sdM1] using hv0
  obtain ⟨u, hu⟩ := sd_exact_1 a v01 hv01
  have hu0 : u 0 * sdDs a + u 1 * sdDg a = v 0 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2) ↦ f 0) hu
    rw [freeMatHom_apply_coord] at hc
    simpa [v01, sdM2, Fin.sum_univ_three] using hc
  have hu1 : u 1 * sdX a + u 2 * sdNg a = v 1 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2) ↦ f 1) hu
    rw [freeMatHom_apply_coord] at hc
    simpa [v01, sdM2, Fin.sum_univ_three] using hc
  have hng : (u 1 + u 2 * sdDs a + v 2) * sdNg a = 0 := by
    calc (u 1 + u 2 * sdDs a + v 2) * sdNg a
        = u 1 * (sdX a * sdX a) + u 2 * (sdNg a * sdX a) + v 2 * sdNg a := by
            rw [sdX_sq, sdNg_mul_sdX, add_mul, add_mul, mul_assoc]
      _ = (u 1 * sdX a + u 2 * sdNg a) * sdX a + v 2 * sdNg a := by
          rw [add_mul, mul_assoc, mul_assoc]
      _ = v 1 * sdX a + v 2 * sdNg a := by rw [hu1]
      _ = 0 := hv1
  obtain ⟨d3, hd3⟩ := sd_ker_mul_sdNg a (u 1 + u 2 * sdDs a + v 2) hng
  refine ⟨Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) + Finsupp.single 2 (u 2) +
    Finsupp.single 3 d3, Finsupp.ext fun j ↦ ?_⟩
  rw [freeMatHom_apply_coord, Fin.sum_univ_four]
  fin_cases j
  · simpa [sdM3, Finsupp.add_apply, Finsupp.single_apply] using hu0
  · simpa [sdM3, Finsupp.add_apply, Finsupp.single_apply] using hu1
  · simp only [sdM3, Fin.isValue, mul_zero, zero_add, mul_one, Finsupp.add_apply,
      Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero]
    rw [hd3]
    calc u 1 + u 2 * sdDs a + (u 1 + u 2 * sdDs a + v 2)
        = (u 1 + u 1) + (u 2 * sdDs a + u 2 * sdDs a) + v 2 := by abel
      _ = v 2 := by rw [ma_add_self, ma_add_self, zero_add, zero_add]

private lemma sd_exact_3 (a : ℕ) (v : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 4))
    (hv : freeMatHom (sdM3 a) v = 0) :
    ∃ w : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 5), freeMatHom (sdM4 a) w = v := by
  have hv0 : v 0 * sdDs a + v 1 * sdDg a = 0 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3) ↦ f 0) hv
    rw [freeMatHom_apply_coord] at hc
    simpa [sdM3, Fin.sum_univ_four] using hc
  have hv1 : v 1 * sdX a + v 2 * sdNg a = 0 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3) ↦ f 1) hv
    rw [freeMatHom_apply_coord] at hc
    simpa [sdM3, Fin.sum_univ_four] using hc
  have hv2 : v 1 + v 2 * sdDs a + v 3 * sdDg a = 0 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3) ↦ f 2) hv
    rw [freeMatHom_apply_coord] at hc
    simpa [sdM3, Fin.sum_univ_four] using hc
  let v012 : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3) :=
    Finsupp.single 0 (v 0) + Finsupp.single 1 (v 1) + Finsupp.single 2 (v 2)
  have hv012 : freeMatHom (sdM2 a) v012 = 0 := Finsupp.ext fun j ↦ by
    fin_cases j
    · rw [freeMatHom_apply_coord, Fin.sum_univ_three]; simpa [v012, sdM2] using hv0
    · rw [freeMatHom_apply_coord, Fin.sum_univ_three]; simpa [v012, sdM2] using hv1
  obtain ⟨u, hu⟩ := sd_exact_2 a v012 hv012
  have hu0 : u 0 * sdDs a + u 1 * sdDg a = v 0 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3) ↦ f 0) hu
    rw [freeMatHom_apply_coord] at hc
    simpa [v012, sdM3, Fin.sum_univ_four] using hc
  have hu1 : u 1 * sdX a + u 2 * sdNg a = v 1 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3) ↦ f 1) hu
    rw [freeMatHom_apply_coord] at hc
    simpa [v012, sdM3, Fin.sum_univ_four] using hc
  have hu2 : u 1 + u 2 * sdDs a + u 3 * sdDg a = v 2 := by
    have hc := congrArg (fun f : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3) ↦ f 2) hu
    rw [freeMatHom_apply_coord] at hc
    simpa [v012, sdM3, Fin.sum_univ_four] using hc
  have hpow : sdDg a ^ (2 ^ (a + 3) - 2) * sdDg a = sdNg a := by
    rw [← pow_succ, show 2 ^ (a + 3) - 2 + 1 = 2 ^ (a + 3) - 1 by
      have : 8 ≤ 2 ^ (a + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega]
    exact sdDg_pow_eq_sdNg a
  let rem : SdAlg a :=
    u 1 * (maSingle (sdS a) * sdQr a) + u 2 * sdDg a ^ (2 ^ (a + 3) - 2) + u 3 * sdX a + v 3
  have hrem_dg : rem * sdDg a = 0 := by
    have h1 : u 1 * (maSingle (sdS a) * sdQr a) * sdDg a = u 1 * sdX a + u 1 * sdDs a := by
      rw [mul_assoc, ← sdX_add_sdDs, mul_add]
    have h2 : u 2 * sdDg a ^ (2 ^ (a + 3) - 2) * sdDg a = u 2 * sdNg a := by
      rw [mul_assoc, hpow]
    have h3 : u 3 * sdX a * sdDg a = u 3 * sdDg a * sdDs a := by
      rw [mul_assoc, ← sdDg_mul_sdDs, mul_assoc]
    have h4 : (u 1 + u 2 * sdDs a + u 3 * sdDg a) * sdDs a =
        u 1 * sdDs a + u 3 * sdDg a * sdDs a := by
      rw [add_mul, add_mul, mul_assoc, sdDs_sq, mul_zero, add_zero]
    calc rem * sdDg a
        = (u 1 * sdX a + u 2 * sdNg a) +
            (u 1 + u 2 * sdDs a + u 3 * sdDg a) * sdDs a + v 3 * sdDg a := by
          simp only [rem, add_mul, h1, h2, h3, h4]; abel
      _ = v 1 + v 2 * sdDs a + v 3 * sdDg a := by rw [hu1, hu2]
      _ = 0 := hv2
  have hker := sd_ker_mul_sdDg a rem hrem_dg
  let e4 : SdAlg a := rem.coeff 1 • 1 + rem.coeff (sdS a) • maSingle (sdS a)
  have he4 : e4 * sdNg a = rem := by
    simp only [e4, add_mul, smul_mul_assoc, one_mul]; exact hker.symm
  refine ⟨Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) + Finsupp.single 2 (u 2) +
    Finsupp.single 3 (u 3) + Finsupp.single 4 e4, Finsupp.ext fun j ↦ ?_⟩
  rw [freeMatHom_apply_coord, Fin.sum_univ_five]
  fin_cases j
  · simpa [sdM4, Finsupp.add_apply, Finsupp.single_apply] using hu0
  · simpa [sdM4, Finsupp.add_apply, Finsupp.single_apply] using hu1
  · simpa [sdM4, Finsupp.add_apply, Finsupp.single_apply] using hu2
  · simp only [sdM4, Fin.isValue, mul_zero, zero_add, Finsupp.add_apply, Finsupp.single_apply,
      Fin.reduceEq, ↓reduceIte, add_zero]
    rw [he4]
    simp only [rem]
    calc (u 1 * (maSingle (sdS a) * sdQr a) + u 2 * sdDg a ^ (2 ^ (a + 3) - 2) + u 3 * sdX a) +
          (u 1 * (maSingle (sdS a) * sdQr a) + u 2 * sdDg a ^ (2 ^ (a + 3) - 2) + u 3 * sdX a +
            v 3)
        = ((u 1 * (maSingle (sdS a) * sdQr a) + u 2 * sdDg a ^ (2 ^ (a + 3) - 2) + u 3 * sdX a) +
            (u 1 * (maSingle (sdS a) * sdQr a) + u 2 * sdDg a ^ (2 ^ (a + 3) - 2) +
              u 3 * sdX a)) + v 3 := by abel
      _ = v 3 := by rw [ma_add_self, zero_add]

private lemma chainComplex_of_exact_succ {G : Type} [Group G]
    (X : ℕ → Rep.{0} (ZMod 2) G) (d : ∀ n, X (n + 1) ⟶ X n)
    (hd : ∀ n, d (n + 1) ≫ d n = 0) (k : ℕ)
    (hex : ∀ v : X (k + 1), d k v = 0 → ∃ w : X (k + 2), d (k + 1) w = v) :
    ((ChainComplex.of X d hd).sc (k + 1)).Exact := by
  let C := ChainComplex.of X d hd
  rw [rep_shortComplex_exact_iff]
  have hprev : (ComplexShape.down ℕ).prev (k + 1) = k + 2 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) from rfl)
  have hnext : (ComplexShape.down ℕ).next (k + 1) = k :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)
  have hd_prev : ∀ m (hm : m = k + 2),
      C.d m (k + 1) = eqToHom (congrArg C.X hm) ≫ d (k + 1) := by
    rintro _ rfl; exact (ChainComplex.of_d _ _ (k + 1)).trans (Category.id_comp _).symm
  have hd_next : ∀ m (hm : k = m),
      C.d (k + 1) m = d k ≫ eqToHom (congrArg C.X hm) := by
    rintro _ rfl; exact (ChainComplex.of_d _ _ k).trans (Category.comp_id _).symm
  intro v hv
  have hv0 : d k v = 0 := by
    have h1 := congrArg (eqToHom (congrArg C.X hnext)) hv
    rw [map_zero] at h1
    have hcomp : C.d (k + 1) ((ComplexShape.down ℕ).next (k + 1)) ≫
        eqToHom (congrArg C.X hnext) = d k := by
      rw [hd_next _ hnext.symm, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have h2 : (C.d (k + 1) ((ComplexShape.down ℕ).next (k + 1)) ≫
        eqToHom (congrArg C.X hnext)) v = 0 := h1
    rwa [hcomp] at h2
  obtain ⟨w, hw⟩ := hex v hv0
  refine ⟨eqToHom (congrArg C.X hprev.symm) w, ?_⟩
  change (eqToHom (congrArg C.X hprev.symm) ≫
    C.d ((ComplexShape.down ℕ).prev (k + 1)) (k + 1)) w = v
  rw [hd_prev _ hprev, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact hw

private def sdKer4 (a : ℕ) : Rep.{0} (ZMod 2) (SemidihedralGroup a) :=
  let d4 := freeMatHom (sdM4 a)
  let Kmod : Submodule (ZMod 2) (Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 5)) :=
    LinearMap.ker d4.hom.toLinearMap
  Rep.of
    ({ toFun := fun g ↦
        ({ toFun := fun x : Kmod ↦
            ⟨(Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 5)).ρ g x.1, by
              change d4 ((Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 5)).ρ g x.1) = 0
              have hcomm : d4 ((Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 5)).ρ g x.1) =
                  (Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 4)).ρ g (d4 x.1) :=
                congrArg (fun l ↦ l x.1) (d4.hom.2 g)
              have hx : d4 x.1 = 0 := x.2
              rw [hcomm, hx, map_zero]⟩
           map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
           map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) } : Kmod →ₗ[ZMod 2] Kmod)
       map_one' := by
         apply LinearMap.ext; intro x; apply Subtype.ext
         exact LinearMap.congr_fun (map_one _) x.1
       map_mul' := fun g₁ g₂ ↦ by
         apply LinearMap.ext; intro x; apply Subtype.ext
         exact LinearMap.congr_fun (map_mul _ g₁ g₂) x.1 } :
      Representation (ZMod 2) (SemidihedralGroup a) Kmod)

private def sdKer4Incl (a : ℕ) :
    sdKer4 a ⟶ Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 5) :=
  Rep.ofHom ⟨(LinearMap.ker (freeMatHom (sdM4 a)).hom.toLinearMap).subtype, fun _ ↦ rfl⟩

private def sdTailRes (a : ℕ) : ProjectiveResolution (sdKer4 a) :=
  ProjectiveResolution.of (sdKer4 a)

private def sdTailPi0 (a : ℕ) : (sdTailRes a).complex.X 0 ⟶ sdKer4 a :=
  (sdTailRes a).π.f 0

private def sdObj (a : ℕ) : ℕ → Rep.{0} (ZMod 2) (SemidihedralGroup a)
  | 0 => Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 1)
  | 1 => Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2)
  | 2 => Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3)
  | 3 => Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 4)
  | 4 => Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 5)
  | n + 5 => (sdTailRes a).complex.X n

private def sdDiff (a : ℕ) : ∀ n : ℕ, sdObj a (n + 1) ⟶ sdObj a n
  | 0 => freeMatHom (sdM1 a)
  | 1 => freeMatHom (sdM2 a)
  | 2 => freeMatHom (sdM3 a)
  | 3 => freeMatHom (sdM4 a)
  | 4 => sdTailPi0 a ≫ sdKer4Incl a
  | n + 5 => (sdTailRes a).complex.d (n + 1) n

private lemma sdDiff_sq (a : ℕ) (n : ℕ) : sdDiff a (n + 1) ≫ sdDiff a n = 0 := by
  match n with
  | 0 => exact sdM2_mul_sdM1 a
  | 1 => exact sdM3_mul_sdM2 a
  | 2 => exact sdM4_mul_sdM3 a
  | 3 =>
    change (sdTailPi0 a ≫ sdKer4Incl a) ≫ freeMatHom (sdM4 a) = 0
    rw [Category.assoc]
    have h0 : sdKer4Incl a ≫ freeMatHom (sdM4 a) = 0 := by
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
      apply LinearMap.ext; intro x; exact x.2
    rw [h0, comp_zero]
  | 4 =>
    change (sdTailRes a).complex.d 1 0 ≫ (sdTailPi0 a ≫ sdKer4Incl a) = 0
    rw [← Category.assoc]
    have h0 : (sdTailRes a).complex.d 1 0 ≫ sdTailPi0 a = 0 :=
      (sdTailRes a).complex_d_comp_π_f_zero
    rw [h0, zero_comp]
  | k + 5 => exact (sdTailRes a).complex.d_comp_d (k + 2) (k + 1) k

private def sdComplex (a : ℕ) : ChainComplex (Rep.{0} (ZMod 2) (SemidihedralGroup a)) ℕ :=
  ChainComplex.of (sdObj a) (sdDiff a) (sdDiff_sq a)

private lemma sdComplex_d_succ (a k : ℕ) : (sdComplex a).d (k + 1) k = sdDiff a k := by
  dsimp only [sdComplex]; exact ChainComplex.of_d _ _ k

private def sdPi (a : ℕ) :
    sdComplex a ⟶
      (ChainComplex.single₀ _).obj (Rep.trivial (ZMod 2) (SemidihedralGroup a) (ZMod 2)) :=
  (ChainComplex.toSingle₀Equiv (sdComplex a) _).symm ⟨freeAug (SemidihedralGroup a), by
    have h0 : freeMatHom (sdM1 a) ≫ freeAug (SemidihedralGroup a) = 0 := by
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
      change freeAug (SemidihedralGroup a) (freeMatHom (sdM1 a) v) = 0
      rw [freeAug_apply, freeMatHom_apply_coord, Fin.sum_univ_two, map_add, map_mul, map_mul]
      have hds : maAug (sdDs a) = 0 := maAug_sdDs a
      have hdg : maAug (sdDg a) = 0 := maAug_sdDg a
      simp [sdM1, hds, hdg]
    exact (congrArg (· ≫ freeAug (SemidihedralGroup a)) (sdComplex_d_succ a 0)).trans h0⟩

private lemma sdPi_f_zero (a : ℕ) : (sdPi a).f 0 = freeAug (SemidihedralGroup a) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private def sdRes (a : ℕ) :
    ProjectiveResolution (Rep.trivial (ZMod 2) (SemidihedralGroup a) (ZMod 2)) where
  complex := sdComplex a
  π := sdPi a
  projective n := by
    match n with
    | 0 | 1 | 2 | 3 | 4 => change Projective (Rep.free _ _ _); infer_instance
    | k + 5 => exact (sdTailRes a).projective k
  quasiIso := by
    refine quasiIso_toSingle₀_of_exact (sdComplex a) _ (sdPi a) ?_ ?_ ?_
    · intro c
      let c₀ : ZMod 2 := c
      refine ⟨Finsupp.single 0 (c₀ • (1 : SdAlg a)), ?_⟩
      change (sdPi a).f 0 (Finsupp.single 0 (c₀ • (1 : SdAlg a))) = c₀
      rw [sdPi_f_zero]
      change freeAug (SemidihedralGroup a) (Finsupp.single 0 (c₀ • (1 : SdAlg a))) = c₀
      rw [freeAug_apply]; simp
    · intro v hv
      let v₀ : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 1) := v
      have hv' : freeAug (SemidihedralGroup a) v₀ = 0 := by
        have h' : (sdPi a).f 0 v₀ = 0 := hv
        rwa [sdPi_f_zero] at h'
      rw [freeAug_apply] at hv'
      obtain ⟨a0, a1, ha⟩ := sd_exists_preimage_aug a (v₀ 0) hv'
      let w : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2) :=
        Finsupp.single 0 a0 + Finsupp.single 1 a1
      refine ⟨w, ?_⟩
      have hdw : ((sdComplex a).d 1 0) w = freeMatHom (sdM1 a) w :=
        congrArg (fun f ↦ f w) (sdComplex_d_succ a 0)
      change ((sdComplex a).d 1 0) w = v₀
      rw [hdw]
      refine Finsupp.ext fun j ↦ ?_
      fin_cases j
      rw [freeMatHom_apply_coord, Fin.sum_univ_two]
      simpa [w, sdM1] using ha
    · intro k
      refine chainComplex_of_exact_succ (sdObj a) (sdDiff a) (sdDiff_sq a) k ?_
      match k with
      | 0 => exact sd_exact_1 a
      | 1 => exact sd_exact_2 a
      | 2 => exact sd_exact_3 a
      | 3 =>
        intro x hx
        have hsurj : Function.Surjective (sdTailPi0 a) :=
          (Rep.epi_iff_surjective ((sdTailRes a).π.f 0)).1 inferInstance
        obtain ⟨w, hw⟩ := hsurj ⟨x, hx⟩
        refine ⟨w, ?_⟩
        change sdKer4Incl a (sdTailPi0 a w) = x
        rw [hw]; rfl
      | 4 =>
        intro x hx
        have hx0 : sdTailPi0 a x = 0 := Subtype.ext hx
        have hex0 := (sdTailRes a).exact₀
        rw [rep_shortComplex_exact_iff] at hex0
        exact hex0 x hx0
      | m + 5 =>
        intro x hx
        have hexm := (sdTailRes a).exact_succ m
        rw [rep_shortComplex_exact_iff] at hexm
        exact hexm x hx

/-! ### 4. Tensor Resolution of `KleinTwo` and Explicit Degree-`≤ 3` Chain Map -/

private abbrev T2Alg := MonoidAlgebra (ZMod 2) KleinTwo

private def t2S : KleinTwo := (Multiplicative.ofAdd (1 : ZMod 2), 1)

private def t2Z : KleinTwo := (1, Multiplicative.ofAdd (1 : ZMod 2))

private def t2Ds : T2Alg := 1 + maSingle t2S

private def t2Dz : T2Alg := 1 + maSingle t2Z

private lemma t2S_sq : t2S * t2S = 1 := by
  apply Prod.ext
  · simp only [t2S, Prod.fst_mul, Prod.fst_one]
    exact Multiplicative.toAdd.injective (by decide)
  · simp only [t2S, Prod.snd_mul, Prod.snd_one, mul_one]

private lemma t2Z_sq : t2Z * t2Z = 1 := by
  apply Prod.ext
  · simp only [t2Z, Prod.fst_mul, Prod.fst_one, mul_one]
  · simp only [t2Z, Prod.snd_mul, Prod.snd_one]
    exact Multiplicative.toAdd.injective (by decide)

private lemma kleinTwo_cases (x : KleinTwo) : x = 1 ∨ x = t2Z ∨ x = t2S ∨ x = t2S * t2Z := by
  rcases x with ⟨p1, p2⟩
  have hp1 : p1 = 1 ∨ p1 = Multiplicative.ofAdd (1 : ZMod 2) := by
    generalize h : p1.toAdd = y; fin_cases y
    · left; exact Multiplicative.toAdd.injective h
    · right; exact Multiplicative.toAdd.injective h
  have hp2 : p2 = 1 ∨ p2 = Multiplicative.ofAdd (1 : ZMod 2) := by
    generalize h : p2.toAdd = y; fin_cases y
    · left; exact Multiplicative.toAdd.injective h
    · right; exact Multiplicative.toAdd.injective h
  rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right
    apply Prod.ext <;> simp [t2S, t2Z]

private lemma sum_kleinTwo {M : Type*} [AddCommMonoid M] (f : KleinTwo → M) :
    ∑ g : KleinTwo, f g = f 1 + f t2Z + (f t2S + f (t2S * t2Z)) := by
  rw [Fintype.sum_prod_type]
  have hM : ∀ h : Multiplicative (ZMod 2) → M,
      ∑ x : Multiplicative (ZMod 2), h x = h 1 + h (Multiplicative.ofAdd (1 : ZMod 2)) :=
    fun h ↦ by
      rw [Fintype.sum_equiv Multiplicative.toAdd h (fun y : ZMod 2 ↦ h (Multiplicative.ofAdd y))
        (fun _ ↦ rfl)]
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      rfl
  rw [hM, hM, hM]
  have hsz : (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) =
      t2S * t2Z := by
    apply Prod.ext <;> simp [t2S, t2Z]
  rw [hsz]; rfl

private lemma t2Ds_sq : t2Ds * t2Ds = 0 := by
  simp only [t2Ds, add_mul, mul_add, one_mul, mul_one, maSingle_mul, t2S_sq, maSingle_one]
  calc (1 + maSingle t2S) + (maSingle t2S + 1)
      = (1 + 1) + (maSingle t2S + maSingle t2S) := by abel
    _ = 0 := by rw [ma_add_self, ma_add_self, add_zero]

private lemma t2Dz_sq : t2Dz * t2Dz = 0 := by
  simp only [t2Dz, add_mul, mul_add, one_mul, mul_one, maSingle_mul, t2Z_sq, maSingle_one]
  calc (1 + maSingle t2Z) + (maSingle t2Z + 1)
      = (1 + 1) + (maSingle t2Z + maSingle t2Z) := by abel
    _ = 0 := by rw [ma_add_self, ma_add_self, add_zero]

private lemma t2Ds_comm_t2Dz : t2Ds * t2Dz = t2Dz * t2Ds := by
  simp only [t2Ds, t2Dz, add_mul, mul_add, one_mul, mul_one, maSingle_mul, mul_comm t2S t2Z]
  abel

private lemma t2_ker_mul_t2Dz (u : T2Alg) (h : u * t2Dz = 0) : ∃ v : T2Alg, v * t2Dz = u := by
  have heq : ∀ x : KleinTwo, u.coeff (x * t2Z) = u.coeff x := fun x ↦ by
    have hc : (u * t2Dz).coeff x = 0 := by rw [h]; rfl
    simp only [t2Dz, mul_add, mul_one, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      ma_coeff_mul_single, inv_eq_of_mul_eq_one_right t2Z_sq] at hc
    have hneg : ∀ p q : ZMod 2, p + q = 0 → q = p := by decide
    exact hneg _ _ hc
  let v : T2Alg := u.coeff 1 • 1 + u.coeff t2S • maSingle t2S
  refine ⟨v, MonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_)⟩
  have h1s : (1 : KleinTwo) ≠ t2S := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.1.toAdd) h; simp [t2S] at this
  have h1z : (1 : KleinTwo) ≠ t2Z := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.2.toAdd) h; simp [t2Z] at this
  have h1sz : (1 : KleinTwo) ≠ t2S * t2Z := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.1.toAdd) h; simp [t2S, t2Z] at this
  have hsz_s : t2S * t2Z ≠ t2S := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.2.toAdd) h; simp [t2S, t2Z] at this
  have hsz_z : t2S * t2Z ≠ t2Z := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.1.toAdd) h; simp [t2S, t2Z] at this
  have hs_z : t2S ≠ t2Z := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.1.toAdd) h; simp [t2S, t2Z] at this
  have hv_eval : ∀ y : KleinTwo, (v * t2Dz).coeff y =
      if y = 1 ∨ y = t2Z then u.coeff 1 else u.coeff t2S := fun y ↦ by
    simp only [v, t2Dz, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, maSingle_mul,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply,
      ← maSingle_one, maSingle_coeff, Finsupp.single_apply]
    rcases kleinTwo_cases y with rfl | rfl | rfl | rfl
    · simp [h1z.symm, h1s.symm, h1sz.symm]
    · simp [h1z, hs_z, hsz_z]
    · simp [h1s, h1s.symm, hs_z, hs_z.symm, hsz_s]
    · simp [h1sz, h1sz.symm, h1s.symm, hsz_z.symm, hsz_s.symm]
  rw [hv_eval]
  rcases kleinTwo_cases x with rfl | rfl | rfl | rfl
  · simp
  · simp only [or_true, ↓reduceIte]; simpa using (heq 1).symm
  · simp [h1s.symm, hs_z]
  · simp only [h1sz.symm, hsz_z, or_self, ↓reduceIte]; exact (heq t2S).symm

private lemma t2_exists_preimage_aug (u : T2Alg) (h : maAug u = 0) :
    ∃ a b : T2Alg, a * t2Ds + b * t2Dz = u := by
  let a : T2Alg := u.coeff t2S • 1 + u.coeff (t2S * t2Z) • maSingle t2Z
  have h1s : (1 : KleinTwo) ≠ t2S := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.1.toAdd) h; simp [t2S] at this
  have h1z : (1 : KleinTwo) ≠ t2Z := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.2.toAdd) h; simp [t2Z] at this
  have h1sz : (1 : KleinTwo) ≠ t2S * t2Z := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.1.toAdd) h; simp [t2S, t2Z] at this
  have hsz_s : t2S * t2Z ≠ t2S := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.2.toAdd) h; simp [t2S, t2Z] at this
  have hsz_z : t2S * t2Z ≠ t2Z := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.1.toAdd) h; simp [t2S, t2Z] at this
  have hs_z : t2S ≠ t2Z := fun h ↦ by
    have := congrArg (fun p : KleinTwo ↦ p.1.toAdd) h; simp [t2S, t2Z] at this
  have hrem : (u + a * t2Ds) * t2Dz = 0 := by
    have h1 : ∀ y : KleinTwo, (a * t2Ds).coeff y =
        if y = 1 ∨ y = t2S then u.coeff t2S else u.coeff (t2S * t2Z) := fun y ↦ by
      simp only [a, t2Ds, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, maSingle_mul,
        mul_comm t2Z t2S, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply,
        Finsupp.smul_apply, ← maSingle_one, maSingle_coeff, Finsupp.single_apply]
      rcases kleinTwo_cases y with rfl | rfl | rfl | rfl
      · simp [h1s.symm, h1z.symm, h1sz.symm]
      · simp [h1z, h1z.symm, hs_z, hs_z.symm, hsz_z]
      · simp [h1s, hs_z.symm, hsz_s]
      · simp [h1sz, h1sz.symm, h1z.symm, hsz_z.symm, hsz_s.symm]
    have hsum : u.coeff 1 + u.coeff t2S + u.coeff t2Z + u.coeff (t2S * t2Z) = 0 := by
      rw [maAug_eq_sum, sum_kleinTwo] at h
      linear_combination h
    apply MonoidAlgebra.ext; ext x
    simp only [t2Dz, mul_add, mul_one, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero,
      Finsupp.add_apply, Finsupp.zero_apply, ma_coeff_mul_single,
      inv_eq_of_mul_eq_one_right t2Z_sq, h1]
    rcases kleinTwo_cases x with rfl | rfl | rfl | rfl
    · simp only [one_mul, true_or, ↓reduceIte, h1z.symm, hs_z.symm, or_self]
      linear_combination hsum
    · simp only [t2Z_sq, h1z.symm, hs_z.symm, or_self, ↓reduceIte, true_or]
      linear_combination hsum
    · simp only [or_true, ↓reduceIte, h1sz.symm, hsz_s, or_self]
      have h2 : ∀ p q : ZMod 2, (p + p) + (q + q) = 0 := by decide
      exact h2 _ _
    · simp only [mul_assoc, t2Z_sq, mul_one, h1sz.symm, hsz_s, or_self, ↓reduceIte, or_true]
      have h2 : ∀ p q : ZMod 2, (p + p) + (q + q) = 0 := by decide
      exact h2 _ _
  obtain ⟨b, hb⟩ := t2_ker_mul_t2Dz (u + a * t2Ds) hrem
  refine ⟨a, b, ?_⟩
  rw [hb]
  calc a * t2Ds + (u + a * t2Ds) = u + (a * t2Ds + a * t2Ds) := by abel
    _ = u := by rw [ma_add_self, add_zero]

private def t2Mat (n : ℕ) : Fin (n + 2) → Fin (n + 1) → T2Alg := fun i j ↦
  if i.1 = j.1 then t2Ds else if i.1 = j.1 + 1 then t2Dz else 0

private lemma t2Mat_sq (n : ℕ) : freeMatHom (t2Mat (n + 1)) ≫ freeMatHom (t2Mat n) = 0 := by
  rw [freeMatHom_comp, ← freeMatHom_zero]; congr 1
  funext i k
  by_cases hik0 : i.1 = k.1
  · rw [Finset.sum_eq_single ⟨k.1, by omega⟩]
    · simp [t2Mat, hik0, t2Ds_sq]
    · intro j _ hj; simp only [t2Mat, hik0]
      have hjne : j.1 ≠ k.1 := fun h ↦ hj (Fin.ext h)
      split_ifs <;> first | exact zero_mul _ | exact mul_zero _ | omega
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · by_cases hik1 : i.1 = k.1 + 1
    · have hpair : ∑ j : Fin (n + 2), t2Mat (n + 1) i j * t2Mat n j k =
          t2Mat (n + 1) i ⟨k.1, by omega⟩ * t2Mat n ⟨k.1, by omega⟩ k +
          t2Mat (n + 1) i ⟨k.1 + 1, by omega⟩ * t2Mat n ⟨k.1 + 1, by omega⟩ k := by
        rw [← Finset.sum_subset (s₁ := {⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩})
          (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hj
          simp only [t2Mat]
          have h1 : j.1 ≠ k.1 := hj.1
          have h2 : j.1 ≠ k.1 + 1 := hj.2
          simp [h1, h2]
      rw [hpair]
      simp only [t2Mat, hik1, Nat.add_eq_left, one_ne_zero, ↓reduceIte, t2Ds_comm_t2Dz,
        ma_add_self]
    · by_cases hik2 : i.1 = k.1 + 2
      · rw [Finset.sum_eq_single ⟨k.1 + 1, by omega⟩]
        · simp [t2Mat, hik2, t2Dz_sq]
        · intro j _ hj; simp only [t2Mat, hik2]
          have hjne : j.1 ≠ k.1 + 1 := fun h ↦ hj (Fin.ext h)
          split_ifs <;> first | exact zero_mul _ | exact mul_zero _ | omega
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [t2Mat]
        split_ifs <;> first | exact zero_mul _ | exact mul_zero _ | omega

private def t2Complex : ChainComplex (Rep.{0} (ZMod 2) KleinTwo) ℕ :=
  ChainComplex.of (fun n ↦ Rep.free (ZMod 2) KleinTwo (Fin (n + 1)))
    (fun n ↦ freeMatHom (t2Mat n)) t2Mat_sq

private lemma t2Complex_d_succ (k : ℕ) : t2Complex.d (k + 1) k = freeMatHom (t2Mat k) := by
  dsimp only [t2Complex]; exact ChainComplex.of_d _ _ k

private def t2Pi :
    t2Complex ⟶ (ChainComplex.single₀ _).obj (Rep.trivial (ZMod 2) KleinTwo (ZMod 2)) :=
  (ChainComplex.toSingle₀Equiv t2Complex _).symm ⟨freeAug KleinTwo, by
    have h0 : freeMatHom (t2Mat 0) ≫ freeAug KleinTwo = 0 := by
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
      change freeAug KleinTwo (freeMatHom (t2Mat 0) v) = 0
      rw [freeAug_apply, freeMatHom_apply_coord, Fin.sum_univ_two, map_add, map_mul, map_mul]
      have hds : maAug t2Ds = 0 := by simp [t2Ds, maAug_single, zmod2_one_add_one]
      have hdz : maAug t2Dz = 0 := by simp [t2Dz, maAug_single, zmod2_one_add_one]
      simp [t2Mat, hds, hdz]
    exact (congrArg (· ≫ freeAug KleinTwo) (t2Complex_d_succ 0)).trans h0⟩

private lemma t2Pi_f_zero : t2Pi.f 0 = freeAug KleinTwo :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private def t2Res : ProjectiveResolution (Rep.trivial (ZMod 2) KleinTwo (ZMod 2)) where
  complex := t2Complex
  π := t2Pi
  projective _ := by change Projective (Rep.free _ _ _); infer_instance
  quasiIso := by
    refine quasiIso_toSingle₀_of_exact t2Complex _ t2Pi ?_ ?_ ?_
    · intro c
      let c₀ : ZMod 2 := c
      refine ⟨Finsupp.single 0 (c₀ • (1 : T2Alg)), ?_⟩
      change t2Pi.f 0 (Finsupp.single 0 (c₀ • (1 : T2Alg))) = c₀
      rw [t2Pi_f_zero]
      change freeAug KleinTwo (Finsupp.single 0 (c₀ • (1 : T2Alg))) = c₀
      rw [freeAug_apply]; simp
    · intro v hv
      let v₀ : Rep.free (ZMod 2) KleinTwo (Fin 1) := v
      have hv' : freeAug KleinTwo v₀ = 0 := by
        have h' : t2Pi.f 0 v₀ = 0 := hv
        rwa [t2Pi_f_zero] at h'
      rw [freeAug_apply] at hv'
      obtain ⟨a0, a1, ha⟩ := t2_exists_preimage_aug (v₀ 0) hv'
      let w : Rep.free (ZMod 2) KleinTwo (Fin 2) :=
        Finsupp.single 0 a0 + Finsupp.single 1 a1
      refine ⟨w, ?_⟩
      have hdw : (t2Complex.d 1 0) w = freeMatHom (t2Mat 0) w :=
        congrArg (fun f ↦ f w) (t2Complex_d_succ 0)
      change (t2Complex.d 1 0) w = v₀
      rw [hdw]
      refine Finsupp.ext fun j ↦ ?_
      fin_cases j
      rw [freeMatHom_apply_coord, Fin.sum_univ_two]
      simpa [w, t2Mat] using ha
    · intro n
      refine chainComplex_of_exact_succ (fun k ↦ Rep.free (ZMod 2) KleinTwo (Fin (k + 1)))
        (fun k ↦ freeMatHom (t2Mat k)) t2Mat_sq n ?_
      intro v hv
      have hvj : ∀ j : Fin (n + 1),
          v ⟨j.1, by omega⟩ * t2Ds + v ⟨j.1 + 1, by omega⟩ * t2Dz = 0 := fun j ↦ by
        have hc := congrArg (fun f : Rep.free (ZMod 2) KleinTwo (Fin (n + 1)) ↦ f j) hv
        rw [freeMatHom_apply_coord] at hc
        have hpair : ∑ i : Fin (n + 2), v i * t2Mat n i j =
            v ⟨j.1, by omega⟩ * t2Ds + v ⟨j.1 + 1, by omega⟩ * t2Dz := by
          rw [← Finset.sum_subset (s₁ := {⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩})
            (Finset.subset_univ _)]
          · rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
            simp [t2Mat]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
            simp [t2Mat, hi.1, hi.2]
        exact hpair.symm.trans hc
      have hv0_aug : maAug (v 0) = 0 := by
        have h0 := hvj 0
        have hm := congrArg (· * t2Dz) h0
        rw [add_mul, mul_assoc (v ⟨(0 : Fin (n + 1)).1 + 1, _⟩), t2Dz_sq, mul_zero, add_zero,
          zero_mul] at hm
        have h0eq : (⟨(0 : Fin (n + 1)).1, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext rfl
        rw [h0eq] at hm
        have htot : t2Ds * t2Dz = ∑ g : KleinTwo, maSingle g := by
          simp only [t2Ds, t2Dz, add_mul, mul_add, one_mul, mul_one, maSingle_mul,
            ← maSingle_one]
          rw [sum_kleinTwo]; abel
        have hc : (Finsupp.applyAddHom (1 : KleinTwo)) (v 0 * (t2Ds * t2Dz)).coeff = 0 := by
          change (v 0 * (t2Ds * t2Dz)).coeff 1 = 0
          rw [← mul_assoc, hm]; rfl
        rw [htot, Finset.mul_sum, MonoidAlgebra.coeff_sum, map_sum] at hc
        rw [maAug_eq_sum]
        refine (Fintype.sum_equiv (Equiv.inv KleinTwo) _ _ fun g ↦ ?_).trans hc
        simp only [Finsupp.applyAddHom_apply]
        rw [ma_coeff_mul_single, one_mul, Equiv.inv_apply, inv_inv]
      obtain ⟨w0, w1, hw0⟩ := t2_exists_preimage_aug (v 0) hv0_aug
      have hexist : ∀ (k : ℕ) (hk : k ≤ n + 1),
          ∃ f : Fin (k + 2) → T2Alg, ∀ j : Fin (k + 1),
            f ⟨j.1, by omega⟩ * t2Ds + f ⟨j.1 + 1, by omega⟩ * t2Dz =
              v ⟨j.1, by omega⟩ := by
        intro k hk; induction k with
        | zero =>
          refine ⟨fun i ↦ if i.1 = 0 then w0 else w1, fun j ↦ ?_⟩
          fin_cases j; simpa using hw0
        | succ k ih =>
          obtain ⟨f, hf⟩ := ih (by omega)
          have hdz : (v ⟨k + 1, by omega⟩ + f ⟨k + 1, by omega⟩ * t2Ds) * t2Dz = 0 := by
            have hprev := hf ⟨k, by omega⟩
            have hvk := hvj ⟨k, by omega⟩
            calc (v ⟨k + 1, by omega⟩ + f ⟨k + 1, by omega⟩ * t2Ds) * t2Dz
                = v ⟨k + 1, by omega⟩ * t2Dz + f ⟨k + 1, by omega⟩ * t2Dz * t2Ds := by
                    rw [add_mul, mul_assoc, t2Ds_comm_t2Dz, ← mul_assoc]
              _ = v ⟨k + 1, by omega⟩ * t2Dz +
                    (f ⟨k, by omega⟩ * t2Ds + f ⟨k + 1, by omega⟩ * t2Dz) * t2Ds := by
                    rw [add_mul, mul_assoc (f ⟨k, by omega⟩), t2Ds_sq, mul_zero, zero_add]
              _ = v ⟨k + 1, by omega⟩ * t2Dz + v ⟨k, by omega⟩ * t2Ds := by rw [hprev]
              _ = v ⟨k, by omega⟩ * t2Ds + v ⟨k + 1, by omega⟩ * t2Dz := add_comm _ _
              _ = 0 := hvk
          obtain ⟨wnext, hwnext⟩ := t2_ker_mul_t2Dz _ hdz
          refine ⟨fun i ↦ if h : i.1 < k + 2 then f ⟨i.1, h⟩ else wnext, fun j ↦ ?_⟩
          by_cases hj : j.1 < k + 1
          · simp only [show j.1 < k + 2 by omega, show j.1 + 1 < k + 2 by omega, ↓reduceDIte]
            exact hf ⟨j.1, hj⟩
          · have hjeq : j.1 = k + 1 := by omega
            simp only [hjeq, show k + 1 < k + 2 by omega, show ¬ (k + 1 + 1 < k + 2) by omega,
              ↓reduceDIte]
            rw [hwnext]
            calc f ⟨k + 1, by omega⟩ * t2Ds +
                  (v ⟨k + 1, by omega⟩ + f ⟨k + 1, by omega⟩ * t2Ds)
                = v ⟨k + 1, by omega⟩ +
                    (f ⟨k + 1, by omega⟩ * t2Ds + f ⟨k + 1, by omega⟩ * t2Ds) := by abel
              _ = v ⟨k + 1, by omega⟩ := by rw [ma_add_self, add_zero]
      obtain ⟨f, hf⟩ := hexist (n + 1) le_rfl
      refine ⟨∑ i : Fin (n + 3), Finsupp.single i (f i), ?_⟩
      refine Finsupp.ext fun j ↦ ?_
      rw [freeMatHom_apply_coord]
      have hcoord : ∀ i : Fin (n + 3),
          (∑ k : Fin (n + 3), Finsupp.single k (f k)) i = f i := fun i ↦ by
        change (Finsupp.applyAddHom i) _ = _
        rw [map_sum, Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      simp_rw [hcoord]
      have hpair : ∑ i : Fin (n + 3), f i * t2Mat (n + 1) i j =
          f ⟨j.1, by omega⟩ * t2Ds + f ⟨j.1 + 1, by omega⟩ * t2Dz := by
        rw [← Finset.sum_subset (s₁ := {⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩})
          (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
          simp [t2Mat]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
          simp [t2Mat, hi.1, hi.2]
      exact hpair.trans (hf j)

private def sdPhi1 (a : ℕ) : Fin 2 → Fin 2 → SdAlg a
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 0 | 1, 1 => sdA a

private def sdPhi2 (a : ℕ) : Fin 3 → Fin 3 → SdAlg a
  | 0, 0 => 1 | 0, 1 => 0     | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => sdA a | 1, 2 => maSingle (sdS a)
  | 2, 0 => 0 | 2, 1 => 0     | 2, 2 => 1

private def sdPhi3 (a : ℕ) : Fin 4 → Fin 4 → SdAlg a
  | 0, 0 => 1 | 0, 1 => 0     | 0, 2 => 0                | 0, 3 => 0
  | 1, 0 => 0 | 1, 1 => sdA a | 1, 2 => maSingle (sdS a) | 1, 3 => sdB a
  | 2, 0 => 0 | 2, 1 => 0     | 2, 2 => 1                | 2, 3 => maSingle (sdS a) * sdA a
  | 3, 0 => 0 | 3, 1 => 0     | 3, 2 => 0                | 3, 3 => sdA a

private lemma sdDz_mul_sdA (a : ℕ) : sdDz a * sdA a = sdNg a :=
  (sdDz_mul_sdA_comm a).trans (sdA_mul_sdDz a)

private lemma mapDomain_t2Ds (a : ℕ) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (t2ToSd a) t2Ds = sdDs a := by
  simp only [t2Ds, sdDs_eq_one_add, map_add, map_one, mapDomain_maSingle]
  have h : t2ToSd a t2S = sdS a := by
    apply SemidihedralGroup.ext
    · change decide ((1 : ZMod 2) = 1) = true; decide
    · change (if (0 : ZMod 2) = 1 then ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) else 0) = 0; simp
  rw [h]

private lemma mapDomain_t2Dz (a : ℕ) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (t2ToSd a) t2Dz = sdDz a := by
  simp only [t2Dz, sdDz_eq_one_add, map_add, map_one, mapDomain_maSingle]
  have h : t2ToSd a t2Z = sdZ a := by
    apply SemidihedralGroup.ext
    · change decide ((0 : ZMod 2) = 1) = false; decide
    · change (if (1 : ZMod 2) = 1 then ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) else 0) = _
      simp [sdZ_i]
  rw [h]

private lemma sdPhi_comm_1 (a : ℕ) :
    freeMatHom (t2Mat 0) ≫
        freeResMatHom (t2ToSd a) (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : SdAlg a)) =
      freeResMatHom (t2ToSd a) (sdPhi1 a) ≫
        (Rep.resFunctor (t2ToSd a)).map (freeMatHom (sdM1 a)) := by
  rw [freeMatHom_comp_freeResMatHom, freeResMatHom_comp_res_freeMatHom]; congr 1
  funext i k; fin_cases k; fin_cases i
  · rw [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [t2Mat, sdPhi1, sdM1, Fin.val_zero, ↓reduceIte, mapDomain_t2Ds, mul_one, one_mul,
      zero_mul, add_zero]
  · rw [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [t2Mat, sdPhi1, sdM1, Fin.val_zero, Nat.one_ne_zero, ↓reduceIte,
      mapDomain_t2Dz, mul_one, zero_mul, zero_add, sdA_mul_sdDg]

private lemma sdPhi_comm_2 (a : ℕ) :
    freeMatHom (t2Mat 1) ≫ freeResMatHom (t2ToSd a) (sdPhi1 a) =
      freeResMatHom (t2ToSd a) (sdPhi2 a) ≫
        (Rep.resFunctor (t2ToSd a)).map (freeMatHom (sdM2 a)) := by
  rw [freeMatHom_comp_freeResMatHom, freeResMatHom_comp_res_freeMatHom]; congr 1
  funext i k; fin_cases i <;> fin_cases k <;>
    (rw [Fin.sum_univ_two, Fin.sum_univ_three]
     simp only [t2Mat, sdPhi1, sdPhi2, sdM2, Fin.val_zero, Fin.val_one, ↓reduceIte,
       Nat.one_ne_zero, zero_ne_one, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero, add_zero,
       zero_add, one_mul, mul_one, mapDomain_t2Ds, mapDomain_t2Dz, sdA_mul_sdDg, sdDz_mul_sdA])
  · have h := sdA_mul_sdX_add a
    calc sdDs a * sdA a = (sdA a * sdX a + sdDs a * sdA a) + sdA a * sdX a := by
            calc sdDs a * sdA a = (sdA a * sdX a + sdA a * sdX a) + sdDs a * sdA a := by
                  rw [ma_add_self, zero_add]
              _ = _ := by abel
      _ = maSingle (sdS a) * sdNg a + sdA a * sdX a := by rw [h]
      _ = sdA a * sdX a + maSingle (sdS a) * sdNg a := add_comm _ _

private lemma sdPhi_comm_3 (a : ℕ) :
    freeMatHom (t2Mat 2) ≫ freeResMatHom (t2ToSd a) (sdPhi2 a) =
      freeResMatHom (t2ToSd a) (sdPhi3 a) ≫
        (Rep.resFunctor (t2ToSd a)).map (freeMatHom (sdM3 a)) := by
  have hs_comm_Ds : maSingle (sdS a) * sdDs a = sdDs a * maSingle (sdS a) :=
    maSingle_sdS_mul_sdDs a
  have hDz_comm_s : sdDz a * maSingle (sdS a) = maSingle (sdS a) * sdDz a :=
    sdDz_mul_maSingle_sdS a
  rw [freeMatHom_comp_freeResMatHom, freeResMatHom_comp_res_freeMatHom]; congr 1
  funext i k; fin_cases i <;> fin_cases k <;>
    (rw [Fin.sum_univ_three, Fin.sum_univ_four]
     simp only [t2Mat, sdPhi2, sdPhi3, sdM3, Fin.val_zero, Fin.val_one, Fin.val_two,
       ↓reduceIte, Nat.one_ne_zero, zero_ne_one, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero,
       add_zero, zero_add, one_mul, mul_one, mapDomain_t2Ds, mapDomain_t2Dz, sdA_mul_sdDg,
       sdDz_mul_sdA, sdB_mul_sdDg])
  · have h := sdA_mul_sdX_add a
    calc sdDs a * sdA a = (sdA a * sdX a + sdDs a * sdA a) + sdA a * sdX a := by
            calc sdDs a * sdA a = (sdA a * sdX a + sdA a * sdX a) + sdDs a * sdA a := by
                  rw [ma_add_self, zero_add]
              _ = _ := by abel
      _ = maSingle (sdS a) * sdNg a + sdA a * sdX a := by rw [h]
      _ = sdA a * sdX a + maSingle (sdS a) * sdNg a := add_comm _ _
  · rw [hs_comm_Ds]
    calc sdDs a * maSingle (sdS a)
        = (sdA a + sdA a) + sdDs a * maSingle (sdS a) := by rw [ma_add_self, zero_add]
      _ = sdA a + sdDs a * maSingle (sdS a) + sdA a := by abel
  · rw [mul_assoc (maSingle (sdS a)), sdA_mul_sdDg, hDz_comm_s, add_comm]

private lemma sdChainStep (a n : ℕ)
    (fn : t2Res.complex.X (n + 3) ⟶
      (Rep.resFunctor (t2ToSd a)).obj ((sdRes a).complex.X (n + 3)))
    (hprev : t2Res.complex.d (n + 4) (n + 3) ≫ fn ≫
      (Rep.resFunctor (t2ToSd a)).map ((sdRes a).complex.d (n + 3) (n + 2)) = 0) :
    ∃ fn1 : t2Res.complex.X (n + 4) ⟶
        (Rep.resFunctor (t2ToSd a)).obj ((sdRes a).complex.X (n + 4)),
      t2Res.complex.d (n + 4) (n + 3) ≫ fn =
        fn1 ≫ (Rep.resFunctor (t2ToSd a)).map ((sdRes a).complex.d (n + 4) (n + 3)) := by
  have hex := ((sdRes a).exact_succ (n + 2)).map (Rep.resFunctor (t2ToSd a))
  rw [rep_shortComplex_exact_iff] at hex
  have hlift : ∀ i : Fin (n + 5), ∃ y : (Rep.resFunctor (t2ToSd a)).obj
      ((sdRes a).complex.X (n + 4)),
      (Rep.resFunctor (t2ToSd a)).map ((sdRes a).complex.d (n + 4) (n + 3)) y =
        (t2Res.complex.d (n + 4) (n + 3) ≫ fn) (Finsupp.single i (1 : T2Alg)) := fun i ↦ by
    have h0 : ((Rep.resFunctor (t2ToSd a)).map ((sdRes a).complex.d (n + 3) (n + 2)))
        ((t2Res.complex.d (n + 4) (n + 3) ≫ fn) (Finsupp.single i (1 : T2Alg))) = 0 := by
      have hcomp := congrArg (fun φ ↦ φ (Finsupp.single i (1 : T2Alg))) hprev
      exact hcomp
    exact hex _ h0
  let fn1 : Rep.free (ZMod 2) KleinTwo (Fin (n + 5)) ⟶
      (Rep.resFunctor (t2ToSd a)).obj ((sdRes a).complex.X (n + 4)) :=
    Rep.freeLift (ZMod 2) KleinTwo _ (fun i ↦ (hlift i).choose)
  refine ⟨fn1, ?_⟩
  let gL : Rep.free (ZMod 2) KleinTwo (Fin (n + 5)) ⟶
      (Rep.resFunctor (t2ToSd a)).obj ((sdRes a).complex.X (n + 3)) :=
    t2Res.complex.d (n + 4) (n + 3) ≫ fn
  let gR : Rep.free (ZMod 2) KleinTwo (Fin (n + 5)) ⟶
      (Rep.resFunctor (t2ToSd a)).obj ((sdRes a).complex.X (n + 3)) :=
    fn1 ≫ (Rep.resFunctor (t2ToSd a)).map ((sdRes a).complex.d (n + 4) (n + 3))
  change gL = gR
  apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
  have hv : v = ∑ i : Fin (n + 5), Finsupp.single i (v i) := Finsupp.ext fun i ↦ by
    change v i = (Finsupp.applyAddHom i) _; rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  change gL v = gR v
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize v i = u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [Finsupp.single_add, map_add, map_add, hp, hq]
  | single g c =>
    have h1 : Finsupp.single i (MonoidAlgebra.single g c) =
        c • ((Rep.free (ZMod 2) KleinTwo (Fin (n + 5))).ρ g (Finsupp.single i 1)) := by
      rw [free_rho_single, mul_one, Finsupp.smul_single]
      congr 1; apply MonoidAlgebra.ext; ext x
      simp [maSingle_coeff, MonoidAlgebra.coeff_single]
    rw [h1, map_smul, map_smul]; congr 1
    have hL : gL (((Rep.free (ZMod 2) KleinTwo (Fin (n + 5))).ρ g) (Finsupp.single i 1)) =
        (((Rep.resFunctor (t2ToSd a)).obj ((sdRes a).complex.X (n + 3))).ρ g)
          (gL (Finsupp.single i 1)) :=
      congrArg (fun l ↦ l (Finsupp.single i (1 : T2Alg))) (gL.hom.2 g)
    have hR : gR (((Rep.free (ZMod 2) KleinTwo (Fin (n + 5))).ρ g) (Finsupp.single i 1)) =
        (((Rep.resFunctor (t2ToSd a)).obj ((sdRes a).complex.X (n + 3))).ρ g)
          (gR (Finsupp.single i 1)) :=
      congrArg (fun l ↦ l (Finsupp.single i (1 : T2Alg))) (gR.hom.2 g)
    rw [hL, hR]; congr 1
    have hfn1 : fn1 (Finsupp.single i (1 : T2Alg)) = (hlift i).choose := by
      change Representation.freeLift _ (fun j ↦ (hlift j).choose)
        (Finsupp.single i (MonoidAlgebra.single (1 : KleinTwo) (1 : ZMod 2))) = _
      rw [Representation.freeLift_single_single, one_smul, map_one, one_apply_eq_self]
    change (t2Res.complex.d (n + 4) (n + 3) ≫ fn) (Finsupp.single i (1 : T2Alg)) =
      ((Rep.resFunctor (t2ToSd a)).map ((sdRes a).complex.d (n + 4) (n + 3)))
        (fn1 (Finsupp.single i (1 : T2Alg)))
    rw [hfn1]
    exact ((hlift i).choose_spec).symm

private def sdChainBuild (a : ℕ) : (n : ℕ) →
    { p : (t2Res.complex.X n ⟶ (Rep.resFunctor (t2ToSd a)).obj ((sdRes a).complex.X n)) ×
          (t2Res.complex.X (n + 1) ⟶
            (Rep.resFunctor (t2ToSd a)).obj ((sdRes a).complex.X (n + 1))) //
      t2Res.complex.d (n + 1) n ≫ p.1 =
        p.2 ≫ (Rep.resFunctor (t2ToSd a)).map ((sdRes a).complex.d (n + 1) n) }
  | 0 => ⟨(freeResMatHom (t2ToSd a) (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : SdAlg a)),
      freeResMatHom (t2ToSd a) (sdPhi1 a)), by
      have hL : (t2Complex.d 1 0 : Rep.free (ZMod 2) KleinTwo (Fin 2) ⟶
          Rep.free (ZMod 2) KleinTwo (Fin 1)) = freeMatHom (t2Mat 0) := t2Complex_d_succ 0
      have hR : ((sdComplex a).d 1 0 : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2) ⟶
          Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 1)) = freeMatHom (sdM1 a) :=
        sdComplex_d_succ a 0
      let f0 := freeResMatHom (t2ToSd a) (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : SdAlg a))
      let f1 := freeResMatHom (t2ToSd a) (sdPhi1 a)
      exact (congrArg (· ≫ f0) hL).trans
        ((sdPhi_comm_1 a).trans
          (congrArg (fun d ↦ f1 ≫ (Rep.resFunctor (t2ToSd a)).map d) hR.symm))⟩
  | 1 => ⟨(freeResMatHom (t2ToSd a) (sdPhi1 a), freeResMatHom (t2ToSd a) (sdPhi2 a)), by
      have hL : (t2Complex.d 2 1 : Rep.free (ZMod 2) KleinTwo (Fin 3) ⟶
          Rep.free (ZMod 2) KleinTwo (Fin 2)) = freeMatHom (t2Mat 1) := t2Complex_d_succ 1
      have hR : ((sdComplex a).d 2 1 : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3) ⟶
          Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 2)) = freeMatHom (sdM2 a) :=
        sdComplex_d_succ a 1
      let f1 := freeResMatHom (t2ToSd a) (sdPhi1 a)
      let f2 := freeResMatHom (t2ToSd a) (sdPhi2 a)
      exact (congrArg (· ≫ f1) hL).trans
        ((sdPhi_comm_2 a).trans
          (congrArg (fun d ↦ f2 ≫ (Rep.resFunctor (t2ToSd a)).map d) hR.symm))⟩
  | 2 => ⟨(freeResMatHom (t2ToSd a) (sdPhi2 a), freeResMatHom (t2ToSd a) (sdPhi3 a)), by
      have hL : (t2Complex.d 3 2 : Rep.free (ZMod 2) KleinTwo (Fin 4) ⟶
          Rep.free (ZMod 2) KleinTwo (Fin 3)) = freeMatHom (t2Mat 2) := t2Complex_d_succ 2
      have hR : ((sdComplex a).d 3 2 : Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 4) ⟶
          Rep.free (ZMod 2) (SemidihedralGroup a) (Fin 3)) = freeMatHom (sdM3 a) :=
        sdComplex_d_succ a 2
      let f2 := freeResMatHom (t2ToSd a) (sdPhi2 a)
      let f3 := freeResMatHom (t2ToSd a) (sdPhi3 a)
      exact (congrArg (· ≫ f2) hL).trans
        ((sdPhi_comm_3 a).trans
          (congrArg (fun d ↦ f3 ≫ (Rep.resFunctor (t2ToSd a)).map d) hR.symm))⟩
  | n + 3 =>
    let prev := sdChainBuild a (n + 2)
    have h0 : t2Res.complex.d (n + 4) (n + 3) ≫ prev.1.2 ≫
        (Rep.resFunctor (t2ToSd a)).map ((sdRes a).complex.d (n + 3) (n + 2)) = 0 := by
      rw [← prev.2, ← Category.assoc, t2Res.complex.d_comp_d, zero_comp]
    ⟨(prev.1.2, (sdChainStep a n prev.1.2 h0).choose),
      (sdChainStep a n prev.1.2 h0).choose_spec⟩

private lemma sdChainBuild_cons (a n : ℕ) :
    (sdChainBuild a (n + 1)).1.1 = (sdChainBuild a n).1.2 := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => rfl

private def sdChainLift (a : ℕ) :
    t2Res.complex ⟶
      ((Rep.resFunctor (t2ToSd a)).mapHomologicalComplex _).obj (sdRes a).complex where
  f n := (sdChainBuild a n).1.1
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    change (sdChainBuild a (j + 1)).1.1 ≫
        (Rep.resFunctor (t2ToSd a)).map ((sdRes a).complex.d (j + 1) j) =
      t2Res.complex.d (j + 1) j ≫ (sdChainBuild a j).1.1
    rw [sdChainBuild_cons a j]
    exact (sdChainBuild a j).2.symm

private lemma moduleCat_homologyπ_eq_zero_iff (S : ShortComplex (ModuleCat.{0} (ZMod 2)))
    (y : S.cycles) : S.homologyπ y = 0 ↔ ∃ w : S.X₁, S.toCycles w = y := by
  constructor
  · intro h
    have h1 : S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom y) = 0 := by
      have h' := congrArg (fun f ↦ f y) S.π_moduleCatCyclesIso_hom
      simp only [ConcreteCategory.comp_apply, h, map_zero] at h'
      exact h'.symm
    have hmem : S.moduleCatCyclesIso.hom y ∈ LinearMap.range S.moduleCatToCycles :=
      (Submodule.Quotient.mk_eq_zero _).1 h1
    obtain ⟨w, hw⟩ := hmem
    refine ⟨w, (ModuleCat.mono_iff_injective S.moduleCatCyclesIso.hom).1 inferInstance ?_⟩
    have htc := congrArg (fun f ↦ f w) S.toCycles_moduleCatCyclesIso_hom
    exact htc.trans hw
  · rintro ⟨w, rfl⟩
    have h0 := ConcreteCategory.congr_hom S.toCycles_comp_homologyπ w
    rw [ConcreteCategory.comp_apply] at h0
    exact h0

/-- **Degree-`3` Semidihedral-to-Torus Detection**: restriction along `t2ToSd a : KleinTwo →*
SemidihedralGroup a` is injective on `H^3(-; ZMod 2)` for every `a : ℕ`
(`\label{thm:sct-smt-sd-h3}`). -/
theorem map_t2ToSd_H3_injective (a : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) (SemidihedralGroup a) (ZMod 2))
        (B := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
        (t2ToSd a) (𝟙 _) 3) := by
  let G := SemidihedralGroup a
  let P := sdRes a
  let Q := t2Res
  let α := sdChainLift a
  have hα0 : α.f 0 ≫ (Rep.resFunctor (t2ToSd a)).map (P.π.f 0) = Q.π.f 0 := by
    change freeResMatHom (t2ToSd a) (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : SdAlg a)) ≫
        (Rep.resFunctor (t2ToSd a)).map (P.π.f 0) = Q.π.f 0
    have hP0 : P.π.f 0 = freeAug G := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
    have hQ0 : Q.π.f 0 = freeAug KleinTwo := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
    rw [hP0, hQ0]
    apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
    have hv : v = Finsupp.single 0 (v 0) := Finsupp.ext fun j ↦ by
      fin_cases j; simp
    change freeAug G (freeResMatHom (t2ToSd a) _ v) = freeAug KleinTwo v
    rw [hv, freeResMatHom_apply_single, Fin.sum_univ_one, mul_one, freeAug_apply, freeAug_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_same]
    exact maAug_mapDomain (t2ToSd a) (v 0)
  let A_G := Rep.trivial (ZMod 2) G (ZMod 2)
  let A_T := Rep.trivial (ZMod 2) KleinTwo (ZMod 2)
  let φtriv : Rep.res (t2ToSd a) A_G ⟶ A_T := 𝟙 _
  let ψ := (t2ToSd a).linearYonedaObjMap φtriv α
  let CG := P.complex.linearYonedaObj (ZMod 2) A_G
  let CT := Q.complex.linearYonedaObj (ZMod 2) A_T
  have hnat := (t2ToSd a).groupCohomologyIso_hom_naturality φtriv Q P α hα0 3
  intro z₁ z₂ hz
  apply sub_eq_zero.1
  let z := z₁ - z₂
  have hz0 : groupCohomology.map (t2ToSd a) φtriv 3 z = 0 := by
    rw [map_sub]; exact sub_eq_zero.2 hz
  obtain ⟨zc, hzc⟩ := ((ModuleCat.epi_iff_surjective (CG.homologyπ 3)).1 inferInstance)
    ((groupCohomologyIso A_G 3 P).hom z)
  have hz_eq : z = (groupCohomologyIso A_G 3 P).inv (CG.homologyπ 3 zc) := by
    rw [hzc]; exact (ConcreteCategory.congr_hom (groupCohomologyIso A_G 3 P).hom_inv_id z).symm
  have hT0 : CT.homologyπ 3 (HomologicalComplex.cyclesMap ψ 3 zc) = 0 := by
    have h1 := congrArg (fun l ↦ l z) hnat
    simp only [ConcreteCategory.comp_apply, hz0, map_zero] at h1
    rw [← hzc] at h1
    have hnatπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ 3) zc
    simp only [ConcreteCategory.comp_apply] at hnatπ
    exact hnatπ.symm.trans h1.symm
  have hprev3 : (ComplexShape.up ℕ).prev 3 = 2 :=
    (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 2 3 from rfl)
  obtain ⟨wt', hwt'⟩ := (moduleCat_homologyπ_eq_zero_iff (CT.sc 3) _).1 hT0
  let wt : CT.X 2 := eqToHom (congrArg CT.X hprev3) wt'
  have hwt_val : CT.d 2 3 wt = CT.iCycles 3 (HomologicalComplex.cyclesMap ψ 3 zc) := by
    have hi := congrArg ((CT.sc 3).iCycles) hwt'
    have h1 : (CT.sc 3).f wt' = CT.iCycles 3 (HomologicalComplex.cyclesMap ψ 3 zc) := by
      rw [← ConcreteCategory.comp_apply, ShortComplex.toCycles_i] at hi
      exact hi
    have hdeq : ∀ m (hm : m = 2),
        CT.d m 3 = eqToHom (congrArg CT.X hm) ≫ CT.d 2 3 := by
      rintro _ rfl; exact (Category.id_comp _).symm
    have h2 : (CT.sc 3).f wt' = CT.d 2 3 wt := by
      change CT.d ((ComplexShape.up ℕ).prev 3) 3 wt' = _
      rw [hdeq _ hprev3]; rfl
    exact h2.symm.trans h1
  have hd2_T : CT.d 2 3 wt = 0 := by
    let wt0 : Rep.free (ZMod 2) KleinTwo (Fin 3) ⟶ A_T := wt
    have hcomp : t2Complex.d 3 2 ≫ wt0 = freeMatHom (t2Mat 2) ≫ wt0 :=
      congrArg (· ≫ wt0) (t2Complex_d_succ 2)
    change t2Complex.d 3 2 ≫ wt0 = (0 : Rep.free (ZMod 2) KleinTwo (Fin 4) ⟶ A_T)
    rw [hcomp]
    apply (freeTrivHomEquiv 4).injective
    rw [map_zero]; funext i
    rw [freeTrivHomEquiv_comp_freeMatHom]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hm0 : maAug (t2Mat 2 i j) = 0 := by
      simp only [t2Mat]; split_ifs <;>
        simp [t2Ds, t2Dz, maAug_single, zmod2_one_add_one]
    rw [hm0, zero_mul]
  have hψzc0 : ψ.f 3 (CG.iCycles 3 zc) = 0 := by
    have hi := congrArg (fun f ↦ f zc) (HomologicalComplex.cyclesMap_i ψ 3)
    have h1 : CT.iCycles 3 (HomologicalComplex.cyclesMap ψ 3 zc) = ψ.f 3 (CG.iCycles 3 zc) := hi
    rw [← h1, ← hwt_val, hd2_T]
  let g3 : Rep.free (ZMod 2) G (Fin 4) ⟶ A_G := CG.iCycles 3 zc
  let v : Fin 4 → ZMod 2 := freeTrivHomEquiv 4 g3
  have hcoc : freeMatHom (sdM4 a) ≫ g3 = 0 := by
    have h0 := ConcreteCategory.congr_hom (CG.iCycles_d 3 4) zc
    rw [ConcreteCategory.comp_apply] at h0
    have hcomp : (sdComplex a).d 4 3 ≫ g3 = freeMatHom (sdM4 a) ≫ g3 :=
      congrArg (· ≫ g3) (sdComplex_d_succ a 3)
    exact hcomp.symm.trans h0
  have hv_coc : v 2 = v 3 := by
    have h1 : freeTrivHomEquiv 5 (freeMatHom (sdM4 a) ≫ g3) 1 = 0 := by
      have h' := congrArg (fun f ↦ freeTrivHomEquiv 5 f 1) hcoc
      rw [map_zero] at h'; exact h'
    rw [freeTrivHomEquiv_comp_freeMatHom, Fin.sum_univ_four] at h1
    have haug_dg : maAug (sdDg a) = 0 := maAug_sdDg a
    have haug_x : maAug (sdX a) = 0 := maAug_sdX a
    have haug_qr : maAug (maSingle (sdS a) * sdQr a) = 1 := by
      rw [map_mul, maAug_single, one_mul, maAug_sdQr]
    simp only [sdM4, Fin.isValue, haug_dg, haug_x, haug_qr, map_one, zero_mul, one_mul, zero_add]
      at h1
    have hneg : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
    exact hneg _ _ h1
  have haug_A : maAug (sdA a) = 0 := maAug_sdA a
  have haug_B : maAug (sdB a) = 0 := maAug_sdB a
  have hψ3 : freeResMatHom (t2ToSd a) (sdPhi3 a) ≫ (Rep.resFunctor (t2ToSd a)).map g3 =
      (0 : Rep.free (ZMod 2) KleinTwo (Fin 4) ⟶ A_T) := by
    have h1 := MonoidHom.linearYonedaObjMap_f_apply (t2ToSd a) φtriv α 3 g3
    have h2 : ψ.f 3 g3 = freeResMatHom (t2ToSd a) (sdPhi3 a) ≫
        (Rep.resFunctor (t2ToSd a)).map g3 :=
      h1.trans (by
        change freeResMatHom (t2ToSd a) (sdPhi3 a) ≫
          (Rep.resFunctor (t2ToSd a)).map g3 ≫ 𝟙 _ = _
        rw [Category.comp_id])
    exact h2.symm.trans hψzc0
  have hv0 : v 0 = 0 := by
    have h0 : freeTrivHomEquiv 4 (freeResMatHom (t2ToSd a) (sdPhi3 a) ≫
        (Rep.resFunctor (t2ToSd a)).map g3) 0 = 0 :=
      (congrArg (fun f : Rep.free (ZMod 2) KleinTwo (Fin 4) ⟶ A_T ↦
        freeTrivHomEquiv 4 f 0) hψ3).trans (by simp)
    rw [freeTrivHomEquiv_comp_freeResMatHom, Fin.sum_univ_four] at h0
    simpa [sdPhi3, v] using h0
  have hv2 : v 2 = 0 := by
    have h1 : freeTrivHomEquiv 4 (freeResMatHom (t2ToSd a) (sdPhi3 a) ≫
        (Rep.resFunctor (t2ToSd a)).map g3) 1 = 0 :=
      (congrArg (fun f : Rep.free (ZMod 2) KleinTwo (Fin 4) ⟶ A_T ↦
        freeTrivHomEquiv 4 f 1) hψ3).trans (by simp)
    rw [freeTrivHomEquiv_comp_freeResMatHom, Fin.sum_univ_four] at h1
    simpa [sdPhi3, v, haug_A, haug_B, maAug_single] using h1
  have hv3 : v 3 = 0 := hv_coc.symm.trans hv2
  have hcob : CG.homologyπ 3 zc = 0 := by
    change (CG.sc 3).homologyπ zc = 0
    rw [moduleCat_homologyπ_eq_zero_iff (CG.sc 3)]
    let u2 : Rep.free (ZMod 2) G (Fin 3) ⟶ A_G :=
      (freeTrivHomEquiv 3).symm (fun j ↦ if j = 2 then v 1 else 0)
    refine ⟨eqToHom (congrArg CG.X hprev3.symm) u2,
      (ModuleCat.mono_iff_injective (CG.sc 3).iCycles).1 inferInstance ?_⟩
    rw [← ConcreteCategory.comp_apply, ShortComplex.toCycles_i]
    have hdeq : ∀ m (hm : m = 2),
        CG.d m 3 = eqToHom (congrArg CG.X hm) ≫ CG.d 2 3 := by
      rintro _ rfl; exact (Category.id_comp _).symm
    have h2 : (CG.sc 3).f (eqToHom (congrArg CG.X hprev3.symm) u2) = CG.d 2 3 u2 := by
      change (eqToHom (congrArg CG.X hprev3.symm) ≫
        CG.d ((ComplexShape.up ℕ).prev 3) 3) u2 = _
      rw [hdeq _ hprev3, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [h2]
    have hcomp : (sdComplex a).d 3 2 ≫ u2 = freeMatHom (sdM3 a) ≫ u2 :=
      congrArg (· ≫ u2) (sdComplex_d_succ a 2)
    change (sdComplex a).d 3 2 ≫ u2 = g3
    rw [hcomp]
    apply (freeTrivHomEquiv 4).injective
    funext i
    rw [freeTrivHomEquiv_comp_freeMatHom, Fin.sum_univ_three]
    have haug_ds : maAug (sdDs a) = 0 := maAug_sdDs a
    have haug_dg : maAug (sdDg a) = 0 := maAug_sdDg a
    have haug_ng : maAug (sdNg a) = 0 := maAug_sdNg a
    have hu2 : ∀ j : Fin 3, freeTrivHomEquiv 3 u2 j = if j = 2 then v 1 else 0 := fun j ↦
      congrFun (LinearEquiv.apply_symm_apply (freeTrivHomEquiv 3) _) j
    simp_rw [hu2]
    change _ = v i
    fin_cases i
    · simp [sdM3, hv0]
    · simp [sdM3]
    · simp [sdM3, haug_ds, hv2]
    · simp [sdM3, haug_dg, hv3]
  change z = 0
  rw [hz_eq, hcob, map_zero]

/-! ### 5. Ground Witnesses and Sharpness -/

/-- Ground witnesses and sharpness for `SemidihedralRes`:
restriction `res_{T_2}^{SD_{2^{a+4}}}` is injective on `H^3(-; ZMod 2)` for `a = 0` (`SD_{16}`)
and `a = 1` (`SD_{32}`), while `|SD_{16}| = 16 ≠ 4 = |KleinTwo|`
(`\label{prop:sct-sdr-ground}`). -/
theorem ground_and_sharpness_semidihedralRes :
    Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 2) (SemidihedralGroup 0) (ZMod 2))
          (B := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
          (t2ToSd 0) (𝟙 _) 3) ∧
      Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 2) (SemidihedralGroup 1) (ZMod 2))
          (B := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
          (t2ToSd 1) (𝟙 _) 3) ∧
      Nat.card (SemidihedralGroup 0) ≠ Nat.card KleinTwo := by
  refine ⟨map_t2ToSd_H3_injective 0, map_t2ToSd_H3_injective 1, ?_⟩
  rw [natCard_semidihedralGroup]
  have h4 : Nat.card KleinTwo = 4 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  omega

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralRes
