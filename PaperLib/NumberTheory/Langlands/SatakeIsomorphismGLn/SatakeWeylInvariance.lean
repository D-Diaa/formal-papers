module

public import PaperLib.NumberTheory.Langlands.SatakeIsomorphismGLn.SatakeGL2Invariance

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.NumberTheory.HeckeRing.Basic
import TauCeti.NumberTheory.LocalField.NormalizedValuation

/-!
# Weyl-Group Invariance of the Orbital Satake Transform for $\mathrm{GL}_n(F)$

Over a nonarchimedean local field `F`, we prove that the image of the modular-character-twisted
unipotent orbital-integral Satake transform `satakeOrbitalMap F n` on `SphericalHeckeGLn F n ℂ`
is invariant under the symmetric group `Equiv.Perm (Fin n)` acting on coweights
`Multiplicative (Fin n → ℤ)`.

Building on `S_2`-invariance for `GL_2(F)` from `SatakeGL2Invariance`, we propagate invariance
to every adjacent transposition `Equiv.swap i.castSucc i.succ` in `GL_{m+1}(F)` by decomposing
`U_{m+1}(F) / U_{m+1}(𝒪[F])` along the root subgroup `adjRootElem i` and its kernel
`(adjEntryHom F i).ker`, factoring the resulting orbital sum through a finite `GL_2` spherical
Hecke sum, and concluding for all permutations via `Equiv.Perm.mclosure_swap_castSucc_succ`.

## Main declarations

* `satakeOrbitalMap_mem_wInvariantSubalgebra`: the image of `satakeOrbitalMap F n` lies in
  `HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ))`.
* `satakeOrbitalMap_coeff_perm`: pointwise coefficient invariance under `Equiv.Perm (Fin n)`.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open scoped HeckeCosetModule

namespace NumberTheory.HyperbolaSatakeProth

section SnInvariance

private def embedAdj2Mat {F : Type*} [CommRing F] {m : ℕ} (i : Fin m)
    (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun a b ↦
    if a = i.castSucc then if b = i.castSucc then M 0 0 else if b = i.succ then M 0 1 else 0
    else if a = i.succ then if b = i.castSucc then M 1 0 else if b = i.succ then M 1 1 else 0
    else if a = b then 1 else 0

private lemma embedAdj2Mat_mul {F : Type*} [CommRing F] {m : ℕ} (i : Fin m)
    (A B : Matrix (Fin 2) (Fin 2) F) :
    embedAdj2Mat i (A * B) = embedAdj2Mat i A * embedAdj2Mat i B := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  ext a b; rw [Matrix.mul_apply]; dsimp [embedAdj2Mat]
  by_cases ha0 : a = i.castSucc
  · subst ha0
    rw [Finset.sum_eq_add i.castSucc i.succ hne _ (by simp) (by simp)]
    · by_cases hb0 : b = i.castSucc
      · subst hb0; simp [hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hb1 : b = i.succ
        · subst hb1; simp [hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [hb0, hb1]
    · rintro k _ ⟨hk0, hk1⟩; simp [hk0, hk1]
  · by_cases ha1 : a = i.succ
    · subst ha1
      rw [Finset.sum_eq_add i.castSucc i.succ hne _ (by simp) (by simp)]
      · by_cases hb0 : b = i.castSucc
        · subst hb0; simp [hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
        · by_cases hb1 : b = i.succ
          · subst hb1; simp [hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
          · simp [hne.symm, hb0, hb1]
      · rintro k _ ⟨hk0, hk1⟩; simp [hk0, hk1]
    · rw [Finset.sum_eq_single a (fun k _ hka ↦ by simp [ha0, ha1, hka.symm]) (by simp)]
      simp [ha0, ha1]

private lemma embedAdj2Mat_one {F : Type*} [CommRing F] {m : ℕ} (i : Fin m) :
    embedAdj2Mat i (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext a b; dsimp [embedAdj2Mat]
  split_ifs <;> simp_all [Matrix.one_apply, eq_comm, (Fin.castSucc_lt_succ (i := i)).ne]

private def embedAdj2 (F : Type*) [Field F] {m : ℕ} (i : Fin m) :
    GL (Fin 2) F →* GL (Fin (m + 1)) F where
  toFun M := ⟨embedAdj2Mat i M.1, embedAdj2Mat i (↑M⁻¹ : Matrix (Fin 2) (Fin 2) F),
    by rw [← embedAdj2Mat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, embedAdj2Mat_one],
    by rw [← embedAdj2Mat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, embedAdj2Mat_one]⟩
  map_one' := Units.ext (embedAdj2Mat_one i)
  map_mul' A B := Units.ext (embedAdj2Mat_mul i A.1 B.1)

private lemma embedAdj2_mem_integral {F : Type*} [Field F] [ValuativeRel F] {m : ℕ} (i : Fin m)
    {M : GL (Fin 2) F} (hM : M ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F]) :
    embedAdj2 F i M ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F] := by
  have hmat (N : GL (Fin 2) F) (hN : ∀ r c, (N : Matrix (Fin 2) (Fin 2) F) r c ∈ 𝒪[F])
      (a b : Fin (m + 1)) : embedAdj2Mat i (N : Matrix (Fin 2) (Fin 2) F) a b ∈ 𝒪[F] := by
    dsimp [embedAdj2Mat]; split_ifs <;> first | exact hN _ _ | exact one_mem _ | exact zero_mem _
  exact ⟨hmat M hM.1, fun a b ↦ hmat M⁻¹ hM.2 a b⟩

private lemma embedAdj2Mat_eq_zero_of {F : Type*} [CommRing F] {m : ℕ} (i : Fin m)
    (A : Matrix (Fin 2) (Fin 2) F) {a c : Fin (m + 1)} (hac : a ≠ c)
    (h : (a ≠ i.castSucc ∧ a ≠ i.succ) ∨ (c ≠ i.castSucc ∧ c ≠ i.succ)) :
    embedAdj2Mat i A a c = 0 := by
  dsimp [embedAdj2Mat]
  rcases h with ⟨ha0, ha1⟩ | ⟨hc0, hc1⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h ha1), ite_eq_right_iff.mpr (fun h ↦ absurd h hac)]
  · split_ifs <;> simp_all

private lemma embedAdj2_conj_unipAdjKernel {F : Type*} [Field F] {m : ℕ} (i : Fin m)
    (M : GL (Fin 2) F) {u : GL (Fin (m + 1)) F}
    (hu : ∃ hu' : u ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) F,
      ⟨u, hu'⟩ ∈ (adjEntryHom F i).ker) :
    ∃ hconj : embedAdj2 F i M * u * (embedAdj2 F i M)⁻¹ ∈
        TauCeti.upperUnitriangularGroup (Fin (m + 1)) F,
      ⟨_, hconj⟩ ∈ (adjEntryHom F i).ker := by
  obtain ⟨hu_mem, huker⟩ := hu
  have hu' := hu_mem
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hu'
  have hu0 : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ = 0 :=
    (mem_ker_adjEntryHom_iff i ⟨u, hu_mem⟩).mp huker
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have hMi : ((embedAdj2 F i M)⁻¹ : GL (Fin (m + 1)) F) = embedAdj2 F i M⁻¹ :=
    (map_inv (embedAdj2 F i) M).symm
  have hentry (a b : Fin (m + 1)) :
      ((embedAdj2 F i M * u * (embedAdj2 F i M)⁻¹ : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b =
        ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
          embedAdj2Mat i M.1 a c * (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) c d *
            embedAdj2Mat i (↑M⁻¹ : Matrix (Fin 2) (Fin 2) F) d b := by
    rw [Units.val_mul, Units.val_mul, hMi]
    change (embedAdj2Mat i M.1 * (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
      embedAdj2Mat i ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) a b = _
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have h2x2 (a b : Fin (m + 1)) (ha : a = i.castSucc ∨ a = i.succ)
      (hb : b = i.castSucc ∨ b = i.succ) :
      ((embedAdj2 F i M * u * (embedAdj2 F i M)⁻¹ : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b = if a = b then 1 else 0 := by
    rw [hentry a b]
    have hkc (c : Fin (m + 1)) (hc : c ≠ i.castSucc ∧ c ≠ i.succ) :
        embedAdj2Mat i M.1 a c = 0 :=
      embedAdj2Mat_eq_zero_of i M.1
        (by rcases ha with rfl | rfl <;> [exact hc.1.symm; exact hc.2.symm]) (Or.inr hc)
    have hkd (d : Fin (m + 1)) (hd : d ≠ i.castSucc ∧ d ≠ i.succ) :
        embedAdj2Mat i (↑M⁻¹ : Matrix (Fin 2) (Fin 2) F) d b = 0 :=
      embedAdj2Mat_eq_zero_of i _ (by rcases hb with rfl | rfl <;> [exact hd.1; exact hd.2])
        (Or.inl hd)
    have hsub (c : Fin (m + 1)) :
        (∑ d : Fin (m + 1), embedAdj2Mat i M.1 a c *
          (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) c d *
            embedAdj2Mat i (↑M⁻¹ : Matrix (Fin 2) (Fin 2) F) d b) =
          if c = i.castSucc ∨ c = i.succ then embedAdj2Mat i M.1 a c *
            embedAdj2Mat i (↑M⁻¹ : Matrix (Fin 2) (Fin 2) F) c b else 0 := by
      split_ifs with hc
      · rw [Finset.sum_eq_add i.castSucc i.succ hne _ (by simp) (by simp)]
        · rcases hc with rfl | rfl
          · have hud0 : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.castSucc = 1 :=
              hu'.2 i.castSucc
            rw [hud0, hu0]; ring
          · have hud1 : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ i.succ = 1 :=
              hu'.2 i.succ
            have hu10 : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ i.castSucc = 0 :=
              hu'.1 (Fin.castSucc_lt_succ (i := i))
            rw [hud1, hu10]; ring
        · rintro d _ ⟨hd0, hd1⟩; rw [hkd d ⟨hd0, hd1⟩, mul_zero]
      · push Not at hc; exact Finset.sum_eq_zero fun d _ ↦ by rw [hkc c hc, zero_mul, zero_mul]
    simp_rw [hsub]
    rw [Finset.sum_eq_add i.castSucc i.succ hne _ (by simp) (by simp),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h)]
    · have hid := congrFun (congrFun (show (embedAdj2Mat i M.1 : Matrix _ _ _) *
          embedAdj2Mat i ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 by
        rw [← embedAdj2Mat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          embedAdj2Mat_one]) a) b
      rw [Matrix.mul_apply, Finset.sum_eq_add i.castSucc i.succ hne _ (by simp) (by simp)] at hid
      · rwa [Matrix.one_apply] at hid
      · rintro k _ ⟨hk0, hk1⟩; rw [hkc k ⟨hk0, hk1⟩, zero_mul]
    · rintro c _ ⟨hc0, hc1⟩
      rw [ite_eq_right_iff]; rintro (rfl | rfl) <;> [exact absurd rfl hc0; exact absurd rfl hc1]
  have hnot_betw (x : Fin (m + 1)) (hx0 : x ≠ i.castSucc) (hx1 : x ≠ i.succ) :
      (x < i.castSucc ↔ x < i.succ) ∧ (i.succ < x ↔ i.castSucc < x) := by
    have hnx0 : x.1 ≠ i.1 := by simpa [Fin.ext_iff, Fin.val_castSucc] using hx0
    have hnx1 : x.1 ≠ i.1 + 1 := by simpa [Fin.ext_iff, Fin.val_succ] using hx1
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
  have hconj : embedAdj2 F i M * u * (embedAdj2 F i M)⁻¹ ∈
      TauCeti.upperUnitriangularGroup (Fin (m + 1)) F := by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
    · change b < a at hab
      by_cases ha : a = i.castSucc ∨ a = i.succ <;> by_cases hb : b = i.castSucc ∨ b = i.succ
      · rw [h2x2 a b ha hb, ite_eq_right_iff.mpr fun h ↦ absurd h hab.ne']
      · rw [hentry a b]; refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        push Not at hb
        by_cases hc : c = i.castSucc ∨ c = i.succ
        · by_cases hdb : d = b
          · subst hdb
            have hbi0 : d < i.castSucc := (hnot_betw d hb.1 hb.2).1.mpr (by
              rcases ha with rfl | rfl <;>
                [exact lt_trans hab (Fin.castSucc_lt_succ (i := i)); exact hab])
            have hdc : d < c := by
              rcases hc with rfl | rfl <;>
                [exact hbi0; exact lt_trans hbi0 (Fin.castSucc_lt_succ (i := i))]
            rw [hu'.1 hdc, mul_zero, zero_mul]
          · rw [embedAdj2Mat_eq_zero_of i _ hdb (Or.inr hb), mul_zero]
        · push Not at hc
          have hac : a ≠ c := by rcases ha with rfl | rfl <;> [exact hc.1.symm; exact hc.2.symm]
          rw [embedAdj2Mat_eq_zero_of i _ hac (Or.inr hc), zero_mul, zero_mul]
      · rw [hentry a b]; refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        push Not at ha
        by_cases hca : c = a
        · subst hca
          by_cases hd : d = i.castSucc ∨ d = i.succ
          · have hi1c : i.succ < c := (hnot_betw c ha.1 ha.2).2.mpr (by
              rcases hb with rfl | rfl <;>
                [exact hab; exact lt_trans (Fin.castSucc_lt_succ (i := i)) hab])
            have hdc : d < c := by
              rcases hd with rfl | rfl <;>
                [exact lt_trans (Fin.castSucc_lt_succ (i := i)) hi1c; exact hi1c]
            rw [hu'.1 hdc, mul_zero, zero_mul]
          · push Not at hd
            have hdb : d ≠ b := by rcases hb with rfl | rfl <;> [exact hd.1; exact hd.2]
            rw [embedAdj2Mat_eq_zero_of i _ hdb (Or.inl hd), mul_zero]
        · rw [embedAdj2Mat_eq_zero_of i _ (Ne.symm hca) (Or.inl ha), zero_mul, zero_mul]
      · rw [hentry a b]; refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        push Not at ha hb
        by_cases hca : c = a
        · by_cases hdb : d = b
          · subst hca hdb; rw [hu'.1 hab, mul_zero, zero_mul]
          · rw [embedAdj2Mat_eq_zero_of i _ hdb (Or.inr hb), mul_zero]
        · rw [embedAdj2Mat_eq_zero_of i _ (Ne.symm hca) (Or.inl ha), zero_mul, zero_mul]
    · by_cases ha : a = i.castSucc ∨ a = i.succ
      · rw [h2x2 a a ha ha, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · push Not at ha; rw [hentry a a]
        rw [Finset.sum_eq_single a (fun c _ hca ↦ Finset.sum_eq_zero fun d _ ↦ by
          rw [embedAdj2Mat_eq_zero_of i _ (Ne.symm hca) (Or.inl ha), zero_mul, zero_mul]) (by simp)]
        rw [Finset.sum_eq_single a (fun d _ hda ↦ by
          rw [embedAdj2Mat_eq_zero_of i _ hda (Or.inr ha), mul_zero]) (by simp)]
        have hdiag : ∀ A : Matrix (Fin 2) (Fin 2) F, embedAdj2Mat i A a a = 1 := fun A ↦ by
          dsimp [embedAdj2Mat]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha.1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h ha.2), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [hdiag, hdiag, hu'.2 a, mul_one, one_mul]
  exact ⟨hconj, (mem_ker_adjEntryHom_iff i ⟨_, hconj⟩).mpr (by
    rw [h2x2 i.castSucc i.succ (Or.inl rfl) (Or.inr rfl),
      ite_eq_right_iff.mpr fun h ↦ absurd h hne])⟩

private def embedWeight {m : ℕ} (i : Fin m) (ν : Multiplicative (Fin (m + 1) → ℤ))
    (μ : Multiplicative (Fin 2 → ℤ)) : Multiplicative (Fin (m + 1) → ℤ) :=
  Multiplicative.ofAdd fun j : Fin (m + 1) ↦
    if j = i.castSucc then Multiplicative.toAdd μ 0
    else if j = i.succ then Multiplicative.toAdd μ 1
    else Multiplicative.toAdd ν j

private lemma embedAdj2_adjRootElem {F : Type*} [Field F] {m : ℕ} (i : Fin m) (x : F) :
    embedAdj2 F i (adjRootElem (0 : Fin 1) x : GL (Fin 2) F) =
      (adjRootElem i x : GL (Fin (m + 1)) F) := by
  apply Units.ext; ext a b
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  change embedAdj2Mat i ((adjRootElem (0 : Fin 1) x).1 : Matrix (Fin 2) (Fin 2) F) a b =
    ((adjRootElem i x).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b
  dsimp [embedAdj2Mat]
  rw [adjRootElem_entry i x]
  simp only [adjRootElem_entry (0 : Fin 1) x]
  have h0c : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
  have h0s : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  rw [h0c, h0s]
  by_cases ha0 : a = i.castSucc
  · subst ha0
    by_cases hb0 : b = i.castSucc
    · subst hb0; simp [hne]
    · by_cases hb1 : b = i.succ
      · subst hb1; simp [hne, hne.symm]
      · simp [hb0, hb1, Ne.symm hb0]
  · by_cases ha1 : a = i.succ
    · subst ha1
      by_cases hb0 : b = i.castSucc
      · subst hb0; simp [hne.symm]
      · by_cases hb1 : b = i.succ
        · subst hb1; simp [hne.symm]
        · simp [hne.symm, hb0, hb1, Ne.symm hb1]
    · by_cases hab : a = b
      · subst hab; simp [ha0, ha1]
      · simp [ha0, ha1, hab]

private noncomputable def restDiag {F : Type*} [Field F] {m : ℕ} (i : Fin m) (π : Fˣ)
    (ν : Multiplicative (Fin (m + 1) → ℤ)) : GL (Fin (m + 1)) F :=
  Matrix.GeneralLinearGroup.cartanDiag π
    (Multiplicative.ofAdd fun j ↦
      if j = i.castSucc ∨ j = i.succ then 0 else Multiplicative.toAdd ν j)

private lemma restDiag_comm_embedAdj2 {F : Type*} [Field F] {m : ℕ} (i : Fin m) (π : Fˣ)
    (ν : Multiplicative (Fin (m + 1) → ℤ)) (M : GL (Fin 2) F) :
    restDiag i π ν * embedAdj2 F i M = embedAdj2 F i M * restDiag i π ν := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  apply Units.ext; ext a b
  rw [Units.val_mul, Units.val_mul]
  change ((restDiag i π ν : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * embedAdj2Mat i M.1) a b =
    (embedAdj2Mat i M.1 * (restDiag i π ν : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) a b
  rw [restDiag, Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  dsimp [embedAdj2Mat]; split_ifs <;> simp_all [hne.symm]

private lemma cartanDiag_embedWeight {F : Type*} [Field F] {m : ℕ} (i : Fin m) (π : Fˣ)
    (ν : Multiplicative (Fin (m + 1) → ℤ)) (μ : Multiplicative (Fin 2 → ℤ)) :
    (Matrix.GeneralLinearGroup.cartanDiag π (embedWeight i ν μ) : GL (Fin (m + 1)) F) =
      embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ) * restDiag i π ν := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  apply Units.ext; ext a b
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.diagonal_apply]
  change _ = (embedAdj2Mat i (Matrix.GeneralLinearGroup.cartanDiag π μ : Matrix (Fin 2) (Fin 2) F) *
    (restDiag i π ν : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) a b
  have hR : (restDiag i π ν : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      Matrix.diagonal fun j ↦ (π : F) ^ Multiplicative.toAdd
        (Multiplicative.ofAdd fun j ↦
          if j = i.castSucc ∨ j = i.succ then 0 else Multiplicative.toAdd ν j) j := by
    rw [restDiag, Matrix.GeneralLinearGroup.coe_cartanDiag]
  rw [hR, Matrix.mul_diagonal, Matrix.GeneralLinearGroup.coe_cartanDiag]
  dsimp [embedAdj2Mat, embedWeight]
  split_ifs with hab ha0 ha1 <;> simp_all [hne.symm]

private lemma sum_embedWeight {m : ℕ} (i : Fin m) (ν : Multiplicative (Fin (m + 1) → ℤ))
    (μ : Multiplicative (Fin 2 → ℤ)) :
    (∑ j : Fin (m + 1), Multiplicative.toAdd (embedWeight i ν μ) j) =
      Multiplicative.toAdd μ 0 + Multiplicative.toAdd μ 1 +
        ∑ j : Fin (m + 1),
          if j = i.castSucc ∨ j = i.succ then 0 else Multiplicative.toAdd ν j := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have hL : ∑ j : Fin (m + 1), Multiplicative.toAdd (embedWeight i ν μ) j =
      Multiplicative.toAdd μ 0 + Multiplicative.toAdd μ 1 +
        ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))) \ {i.castSucc, i.succ},
          Multiplicative.toAdd ν j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ {i.castSucc, i.succ}),
      Finset.sum_pair hne, add_comm]
    congr 1
    · simp [embedWeight, hne.symm]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [embedWeight, hj.2.1, hj.2.2]
  have hR : (∑ j : Fin (m + 1),
        if j = i.castSucc ∨ j = i.succ then 0 else Multiplicative.toAdd ν j) =
      ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))) \ {i.castSucc, i.succ},
        Multiplicative.toAdd ν j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ {i.castSucc, i.succ}), Finset.sum_pair hne,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), add_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact ite_eq_right_iff.mpr fun h ↦ by
      rcases h with rfl | rfl <;> [exact absurd rfl hj.2.1; exact absurd rfl hj.2.2]
  rw [hL, hR]

private lemma modularHalfChar_embedWeight_eq {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {m : ℕ} (i : Fin m)
    (ν : Multiplicative (Fin (m + 1) → ℤ)) (x y : ℤ) :
    let μ := Multiplicative.ofAdd (fun j : Fin 2 ↦ if j = 0 then x else y)
    modularHalfChar F (m + 1) (embedWeight i ν μ) =
      (sqrtResCardUnit F) ^ ((2 * (i : ℤ) + 1 - (m : ℤ)) * (x + y) +
        ∑ j : Fin (m + 1), if j = i.castSucc ∨ j = i.succ then 0 else
          (2 * (j : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) * Multiplicative.toAdd ν j) *
        modularHalfChar F 2 μ := by
  intro μ
  rw [modularHalfChar_apply, modularHalfChar_apply, ← _root_.zpow_add]
  congr 1
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have hL : (∑ j : Fin (m + 1),
        (2 * (j : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) *
          Multiplicative.toAdd (embedWeight i ν μ) j) =
      ((2 * (i : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) * x +
        (2 * ((i : ℤ) + 1) + 1 - ((m + 1 : ℕ) : ℤ)) * y) +
        ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))) \ {i.castSucc, i.succ},
          (2 * (j : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) * Multiplicative.toAdd ν j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ {i.castSucc, i.succ}),
      Finset.sum_pair hne, add_comm]
    congr 1
    · simp [embedWeight, μ, hne.symm]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [embedWeight, hj.2.1, hj.2.2]
  have hR : (∑ j : Fin (m + 1), if j = i.castSucc ∨ j = i.succ then 0 else
        (2 * (j : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) * Multiplicative.toAdd ν j) =
      ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))) \ {i.castSucc, i.succ},
        (2 * (j : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) * Multiplicative.toAdd ν j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ {i.castSucc, i.succ}), Finset.sum_pair hne,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), add_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact ite_eq_right_iff.mpr fun h ↦ by
      rcases h with rfl | rfl <;> [exact absurd rfl hj.2.1; exact absurd rfl hj.2.2]
  have h2 : (∑ j : Fin 2, (2 * (j : ℤ) + 1 - ((2 : ℕ) : ℤ)) * Multiplicative.toAdd μ j) =
      y - x := by
    rw [Fin.sum_univ_two]; simp [μ]; ring
  rw [hL, hR, h2]; push_cast; ring

private abbrev adjKerQuot (F : Type*) [Field F] [ValuativeRel F] {m : ℕ} (i : Fin m) :=
  (adjEntryHom F i).ker ⧸
    (upperUnitriangularIntegral F (m + 1)).subgroupOf (adjEntryHom F i).ker

private lemma finite_dominant_of_adjCoset {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {m : ℕ} (i : Fin m) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (g : GL (Fin (m + 1)) F)
    (ν : Multiplicative (Fin (m + 1) → ℤ)) :
    { μ : HeckeCosetModule.DominantCoweight 2 | ∃ q : adjKerQuot F i,
      embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ.val) * restDiag i π ν *
        (q.out.1 : GL (Fin (m + 1)) F) ∈
        DoubleCoset.doubleCoset g (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]) }.Finite := by
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]
  obtain ⟨lam_g, hlam_g⟩ := Matrix.GeneralLinearGroup.exists_cartan_decomp hπ g
  let k_low : ℤ := Multiplicative.toAdd lam_g.val (Fin.last m)
  let c_det : ℤ := (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det g)).toAdd -
    ∑ j : Fin (m + 1), if j = i.castSucc ∨ j = i.succ then 0 else Multiplicative.toAdd ν j
  have hmem_int : ∀ μ : HeckeCosetModule.DominantCoweight 2,
      (∃ q : adjKerQuot F i,
        embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ.val) * restDiag i π ν *
          (q.out.1 : GL (Fin (m + 1)) F) ∈ DoubleCoset.doubleCoset g K₀ K₀) →
      Multiplicative.toAdd μ.val 1 ∈ Finset.Icc k_low (c_det - k_low) ∧
        Multiplicative.toAdd μ.val 0 = c_det - Multiplicative.toAdd μ.val 1 := by
    rintro μ ⟨q, hM⟩
    let M : GL (Fin (m + 1)) F :=
      embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ.val) * restDiag i π ν *
        (q.out.1 : GL (Fin (m + 1)) F)
    have hM_eq : M = Matrix.GeneralLinearGroup.cartanDiag π (embedWeight i ν μ.val) *
        (q.out.1 : GL (Fin (m + 1)) F) := by
      dsimp [M]; rw [cartanDiag_embedWeight]
    have hM_lam : M ∈ DoubleCoset.doubleCoset
        (Matrix.GeneralLinearGroup.cartanDiag π lam_g.val : GL (Fin (m + 1)) F) K₀ K₀ := by
      rw [← DoubleCoset.doubleCoset_eq_of_mem hlam_g]; exact hM
    obtain ⟨k₁, hk₁, k₂, hk₂, hMk⟩ := DoubleCoset.mem_doubleCoset.mp hM_lam
    have hlow : (π : F) ^ (-k_low) * (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ i.succ ∈
        𝒪[F] := by
      rw [hMk, Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
      refine sum_mem fun x _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine sum_mem fun y _ ↦ ?_
      rw [Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.diagonal_apply]
      split_ifs with hyx
      · subst hyx
        have hk_le : k_low ≤ Multiplicative.toAdd lam_g.val y := lam_g.antitone (Fin.le_last y)
        have hpow : (π : F) ^ (-k_low) *
            ((k₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ y *
              (π : F) ^ (Multiplicative.toAdd lam_g.val y) *
              (k₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) y i.succ) =
            (k₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ y *
              ((π : F) ^ (Multiplicative.toAdd lam_g.val y - k_low)) *
              (k₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) y i.succ := by
          have hz : (π : F) ^ (-k_low) * (π : F) ^ (Multiplicative.toAdd lam_g.val y) =
              (π : F) ^ (Multiplicative.toAdd lam_g.val y - k_low) := by
            rw [← zpow_add₀ π.ne_zero, neg_add_eq_sub]
          calc (π : F) ^ (-k_low) *
                ((k₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ y *
                  (π : F) ^ (Multiplicative.toAdd lam_g.val y) *
                  (k₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) y i.succ)
              = (k₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ y *
                  ((π : F) ^ (-k_low) * (π : F) ^ (Multiplicative.toAdd lam_g.val y)) *
                  (k₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) y i.succ := by ring
            _ = _ := by rw [hz]
        rw [hpow]
        exact mul_mem (mul_mem (hk₁.1 _ _)
          ((uniformizer_zpow_mem_integer_iff hπ _).mpr (sub_nonneg.mpr hk_le))) (hk₂.1 _ _)
      · simp [zero_mem]
    have hM_entry : (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ i.succ =
        (π : F) ^ (Multiplicative.toAdd μ.val 1) := by
      rw [hM_eq, Units.val_mul, Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.diagonal_mul,
        TauCeti.UpperUnitriangularGroup.apply_diag q.out.1 i.succ, mul_one]
      simp [embedWeight, (Fin.castSucc_lt_succ (i := i)).ne']
    rw [hM_entry, ← zpow_add₀ π.ne_zero, uniformizer_zpow_mem_integer_iff hπ] at hlow
    have hdet_M : (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det M)).toAdd =
        (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det g)).toAdd := by
      obtain ⟨a₁, ha₁, a₂, ha₂, hMa⟩ := DoubleCoset.mem_doubleCoset.mp hM
      change M = a₁ * g * a₂ at hMa
      rw [hMa, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul,
        normalizedValuation_det_mem_integral ha₁, normalizedValuation_det_mem_integral ha₂,
        one_mul, mul_one]
    have hdet_M' : (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det M)).toAdd =
        Multiplicative.toAdd μ.val 0 + Multiplicative.toAdd μ.val 1 +
          ∑ j : Fin (m + 1), if j = i.castSucc ∨
            j = i.succ then 0 else Multiplicative.toAdd ν j := by
      rw [hM_eq, MonoidHom.map_mul, det_upperUnitriangular q.out.1, mul_one, det_cartanDiag,
        toAdd_normalizedValuation_uniformizer_zpow hπ, sum_embedWeight]
    have hsum : Multiplicative.toAdd μ.val 0 + Multiplicative.toAdd μ.val 1 = c_det := by omega
    have hle : Multiplicative.toAdd μ.val 1 ≤ Multiplicative.toAdd μ.val 0 :=
      μ.antitone (Fin.zero_le 1)
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  refine Set.Finite.of_finite_image (f := fun μ ↦ Multiplicative.toAdd μ.val 1)
    ((Finset.finite_toSet (Finset.Icc k_low (c_det - k_low))).subset ?_) ?_
  · rintro _ ⟨μ, hμ, rfl⟩; exact (hmem_int μ hμ).1
  · rintro μ₁ hμ₁ μ₂ hμ₂ hEq
    apply HeckeCosetModule.DominantCoweight.ext; apply Multiplicative.toAdd.injective; ext j
    fin_cases j
    · dsimp; dsimp only at hEq
      rw [(hmem_int μ₁ hμ₁).2, (hmem_int μ₂ hμ₂).2, hEq]
    · exact hEq

private lemma finite_adjKerQuot_of_coset {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {m : ℕ} (i : Fin m) (π : Fˣ)
    (g : GL (Fin (m + 1)) F) (ν : Multiplicative (Fin (m + 1) → ℤ))
    (μ : Multiplicative (Fin 2 → ℤ)) :
    { q : adjKerQuot F i | embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ) *
        restDiag i π ν * (q.out.1 : GL (Fin (m + 1)) F) ∈
        DoubleCoset.doubleCoset g (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]) }.Finite := by
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]
  let φ : adjKerQuot F i →
      TauCeti.upperUnitriangularGroup (Fin (m + 1)) F ⧸ upperUnitriangularIntegral F (m + 1) :=
    fun q ↦ QuotientGroup.mk q.out.1
  have hφ_inj : Function.Injective φ := fun q₁ q₂ hEq ↦ by
    dsimp [φ] at hEq
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp hEq))
  refine Set.Finite.of_finite_image
    ((unipotentCoset_finite π g (embedWeight i ν μ)).subset ?_) hφ_inj.injOn
  rintro _ ⟨q, hq, rfl⟩
  change Matrix.GeneralLinearGroup.cartanDiag π (embedWeight i ν μ) *
    ((φ q).out : GL (Fin (m + 1)) F) ∈ DoubleCoset.doubleCoset g K₀ K₀
  have hmem_int : (q.out.1⁻¹ * (φ q).out : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) ∈
      upperUnitriangularIntegral F (m + 1) :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (φ q)).symm
  have hK₀ : ((q.out.1⁻¹ * (φ q).out : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) :
      GL (Fin (m + 1)) F) ∈ K₀ :=
    mem_upperUnitriangularIntegral_iff_mem_integralSubgroup.mp hmem_int
  have hmul : (Matrix.GeneralLinearGroup.cartanDiag π (embedWeight i ν μ) : GL (Fin (m + 1)) F) *
      ((φ q).out : GL (Fin (m + 1)) F) =
      1 * (embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ) * restDiag i π ν *
        (q.out.1 : GL (Fin (m + 1)) F)) *
        ((q.out.1⁻¹ * (φ q).out : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) :
          GL (Fin (m + 1)) F) := by
    rw [cartanDiag_embedWeight, one_mul]
    change _ * ((φ q).out : GL (Fin (m + 1)) F) =
      (_ * _ * (q.out.1 : GL (Fin (m + 1)) F)) *
        ((q.out.1 : GL (Fin (m + 1)) F)⁻¹ * ((φ q).out : GL (Fin (m + 1)) F))
    group
  rw [hmul]
  exact DoubleCoset.mul_mul_mem_doubleCoset K₀.one_mem hq hK₀

private noncomputable def conjAdjKer (F : Type*) [Field F] [ValuativeRel F] {m : ℕ} (i : Fin m)
    (k : GL (Fin 2) F) (q : adjKerQuot F i) : adjKerQuot F i :=
  let hres := embedAdj2_conj_unipAdjKernel i k ⟨q.out.1.2, q.out.2⟩
  QuotientGroup.mk (s := (upperUnitriangularIntegral F (m + 1)).subgroupOf (adjEntryHom F i).ker)
    ⟨⟨_, hres.1⟩, hres.2⟩

private lemma conjAdjKer_rep {F : Type*} [Field F] [ValuativeRel F] {m : ℕ} (i : Fin m)
    (k : GL (Fin 2) F) (q : adjKerQuot F i) :
    ∃ u_int ∈ upperUnitriangularIntegral F (m + 1),
      ((conjAdjKer F i k q).out.1 : GL (Fin (m + 1)) F) =
        embedAdj2 F i k * (q.out.1 : GL (Fin (m + 1)) F) * (embedAdj2 F i k)⁻¹ *
          (u_int : GL (Fin (m + 1)) F) := by
  let hres := embedAdj2_conj_unipAdjKernel i k ⟨q.out.1.2, q.out.2⟩
  let u' : (adjEntryHom F i).ker := ⟨⟨_, hres.1⟩, hres.2⟩
  have hmk : QuotientGroup.mk
      (s := (upperUnitriangularIntegral F (m + 1)).subgroupOf (adjEntryHom F i).ker) u' =
      conjAdjKer F i k q := rfl
  have hq : u'⁻¹ * (conjAdjKer F i k q).out ∈
      (upperUnitriangularIntegral F (m + 1)).subgroupOf (adjEntryHom F i).ker :=
    QuotientGroup.eq.mp (by rw [hmk, QuotientGroup.out_eq'])
  rw [Subgroup.mem_subgroupOf] at hq
  refine ⟨u'.1⁻¹ * (conjAdjKer F i k q).out.1, hq, ?_⟩
  change _ = (u'.1 : GL (Fin (m + 1)) F) * ((u'.1 : GL (Fin (m + 1)) F)⁻¹ * _)
  group

private lemma conjAdjKer_left_inv {F : Type*} [Field F] [ValuativeRel F] {m : ℕ} (i : Fin m)
    (k : GL (Fin 2) F) (hk : k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
    (q : adjKerQuot F i) : conjAdjKer F i k⁻¹ (conjAdjKer F i k q) = q := by
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]
  let K₂ := Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F]
  obtain ⟨u_int, hu_int, hrep⟩ := conjAdjKer_rep i k q
  have hki : embedAdj2 F i k⁻¹ ∈ K₀ := embedAdj2_mem_integral i (K₂.inv_mem hk)
  have hke : embedAdj2 F i k ∈ K₀ := embedAdj2_mem_integral i hk
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [conjAdjKer]
  apply QuotientGroup.eq.mpr
  rw [Subgroup.mem_subgroupOf, mem_upperUnitriangularIntegral_iff]
  let uconj : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F :=
    ⟨embedAdj2 F i k⁻¹ * ((conjAdjKer F i k q).out.1 : GL (Fin (m + 1)) F) * (embedAdj2 F i k⁻¹)⁻¹,
      (embedAdj2_conj_unipAdjKernel i k⁻¹ ⟨(conjAdjKer F i k q).out.1.2,
        (conjAdjKer F i k q).out.2⟩).1⟩
  have heq : (((uconj⁻¹ * q.out.1 : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) :
        GL (Fin (m + 1)) F)) =
      embedAdj2 F i k⁻¹ * (u_int : GL (Fin (m + 1)) F)⁻¹ * embedAdj2 F i k := by
    have hinvk : (embedAdj2 F i k⁻¹)⁻¹ = embedAdj2 F i k := by rw [map_inv, inv_inv]
    change (uconj.1⁻¹ * (q.out.1 : GL (Fin (m + 1)) F)) = _
    dsimp [uconj]
    rw [hrep, hinvk, map_inv]; group
  have huK₀ : (u_int : GL (Fin (m + 1)) F) ∈ K₀ :=
    mem_upperUnitriangularIntegral_iff_mem_integralSubgroup.mp hu_int
  have hmemK₀ : embedAdj2 F i k⁻¹ * (u_int : GL (Fin (m + 1)) F)⁻¹ * embedAdj2 F i k ∈ K₀ :=
    K₀.mul_mem (K₀.mul_mem hki (K₀.inv_mem huK₀)) hke
  intro a b _
  have hmat := hmemK₀.1 a b
  have hin := congrFun (congrFun (congrArg (fun x : GL (Fin (m + 1)) F ↦
    (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) heq) a) b
  change ((uconj⁻¹ * q.out.1 : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F).1 :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b ∈ 𝒪[F]
  rw [hin]; exact hmat

private noncomputable def conjAdjKerEquiv (F : Type*) [Field F] [ValuativeRel F] {m : ℕ}
    (i : Fin m) (k : Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F]) :
    adjKerQuot F i ≃ adjKerQuot F i where
  toFun := conjAdjKer F i k.1
  invFun := conjAdjKer F i k.1⁻¹
  left_inv := conjAdjKer_left_inv i k.1 k.2
  right_inv q := by
    have h := conjAdjKer_left_inv i k.1⁻¹
      ((Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F]).inv_mem k.2) q
    rwa [inv_inv] at h

private lemma mem_doubleCoset_sandwich_iff {G : Type*} [Group G] {H K : Subgroup G} {g x h₁ k₂ : G}
    (hh₁ : h₁ ∈ H) (hk₂ : k₂ ∈ K) :
    h₁ * x * k₂ ∈ DoubleCoset.doubleCoset g H K ↔ x ∈ DoubleCoset.doubleCoset g H K := by
  constructor
  · intro hx
    have h1 := DoubleCoset.mul_mul_mem_doubleCoset (H.inv_mem hh₁) hx (K.inv_mem hk₂)
    simpa [mul_assoc] using h1
  · intro hx
    exact DoubleCoset.mul_mul_mem_doubleCoset hh₁ hx hk₂

private lemma adjCoset_conj_iff {F : Type*} [Field F] [ValuativeRel F] {m : ℕ} (i : Fin m)
    (π : Fˣ) (g : GL (Fin (m + 1)) F) (ν : Multiplicative (Fin (m + 1) → ℤ))
    (A k₁ k₂ : GL (Fin 2) F)
    (hk₁ : k₁ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
    (hk₂ : k₂ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
    (q : adjKerQuot F i) :
    (embedAdj2 F i (k₁ * A * k₂) * restDiag i π ν * (q.out.1 : GL (Fin (m + 1)) F) ∈
        DoubleCoset.doubleCoset g (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])) ↔
      (embedAdj2 F i A * restDiag i π ν * ((conjAdjKer F i k₂ q).out.1 : GL (Fin (m + 1)) F) ∈
        DoubleCoset.doubleCoset g (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])) := by
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]
  obtain ⟨u_int, hu_int, hrep⟩ := conjAdjKer_rep i k₂ q
  have hke₁ : embedAdj2 F i k₁ ∈ K₀ := embedAdj2_mem_integral i hk₁
  have hke₂ : embedAdj2 F i k₂ ∈ K₀ := embedAdj2_mem_integral i hk₂
  have huK₀ : (u_int : GL (Fin (m + 1)) F) ∈ K₀ :=
    mem_upperUnitriangularIntegral_iff_mem_integralSubgroup.mp hu_int
  have hlhs : embedAdj2 F i (k₁ * A * k₂) * restDiag i π ν * (q.out.1 : GL (Fin (m + 1)) F) =
      embedAdj2 F i k₁ *
        (embedAdj2 F i A * restDiag i π ν * ((conjAdjKer F i k₂ q).out.1 : GL (Fin (m + 1)) F)) *
        ((u_int : GL (Fin (m + 1)) F)⁻¹ * embedAdj2 F i k₂) := by
    rw [map_mul, map_mul, hrep]
    calc embedAdj2 F i k₁ * embedAdj2 F i A * embedAdj2 F i k₂ * restDiag i π ν *
          (q.out.1 : GL (Fin (m + 1)) F)
        = embedAdj2 F i k₁ * (embedAdj2 F i A * (embedAdj2 F i k₂ * restDiag i π ν) *
            (q.out.1 : GL (Fin (m + 1)) F)) := by group
      _ = embedAdj2 F i k₁ * (embedAdj2 F i A * (restDiag i π ν * embedAdj2 F i k₂) *
            (q.out.1 : GL (Fin (m + 1)) F)) := by rw [← restDiag_comm_embedAdj2]
      _ = _ := by group
  rw [hlhs]
  exact mem_doubleCoset_sandwich_iff hke₁ (K₀.mul_mem (K₀.inv_mem huK₀) hke₂)

private noncomputable def unipotentOrbital_embedWeight_equiv_xbar {F : Type*} [Field F]
    [ValuativeRel F] {m : ℕ} (i : Fin m)
    (π : Fˣ) (g : GL (Fin (m + 1)) F) (ν : Multiplicative (Fin (m + 1) → ℤ))
    (μ₂ : Multiplicative (Fin 2 → ℤ)) :
    { ubar : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F ⧸
          upperUnitriangularIntegral F (m + 1) //
        (Matrix.GeneralLinearGroup.cartanDiag π (embedWeight i ν μ₂) : GL (Fin (m + 1)) F) *
          (ubar.out : GL (Fin (m + 1)) F) ∈
          DoubleCoset.doubleCoset g
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]) } ≃
      { p : (F ⧸ (𝒪[F] : Subring F).toAddSubgroup) × adjKerQuot F i //
        embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ₂ *
            (adjRootElem (0 : Fin 1) p.1.out : GL (Fin 2) F)) * restDiag i π ν *
            (p.2.out.1 : GL (Fin (m + 1)) F) ∈
          DoubleCoset.doubleCoset g
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]) } :=
  Equiv.subtypeEquiv (upperUnitriangularQuotEquiv F i).symm fun ubar ↦ by
    let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]
    let p := (upperUnitriangularQuotEquiv F i).symm ubar
    have hq : QuotientGroup.mk (s := upperUnitriangularIntegral F (m + 1)) ubar.out =
        QuotientGroup.mk (adjRootElem i p.1.out * (p.2.out : _)) := by
      rw [QuotientGroup.out_eq', ← (upperUnitriangularQuotEquiv F i).apply_symm_apply ubar]
      exact upperUnitriangularQuotEquiv_apply i p
    have hmem_int : (adjRootElem i p.1.out * (p.2.out : _))⁻¹ * ubar.out ∈
        upperUnitriangularIntegral F (m + 1) :=
      QuotientGroup.eq.mp hq.symm
    have hKdiff : (((adjRootElem i p.1.out * (p.2.out : _))⁻¹ * ubar.out :
        TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) : GL (Fin (m + 1)) F) ∈ K₀ :=
      mem_upperUnitriangularIntegral_iff_mem_integralSubgroup.mp hmem_int
    have hmul : (Matrix.GeneralLinearGroup.cartanDiag π (embedWeight i ν μ₂) :
          GL (Fin (m + 1)) F) * (ubar.out : GL (Fin (m + 1)) F) =
        1 * (embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ₂ *
            (adjRootElem (0 : Fin 1) p.1.out : GL (Fin 2) F)) * restDiag i π ν *
          (p.2.out.1 : GL (Fin (m + 1)) F)) *
          (((adjRootElem i p.1.out * (p.2.out : _))⁻¹ * ubar.out :
            TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) : GL (Fin (m + 1)) F) := by
      rw [cartanDiag_embedWeight, map_mul, embedAdj2_adjRootElem, one_mul]
      have hcm := restDiag_comm_embedAdj2 i π ν (adjRootElem (0 : Fin 1) p.1.out : GL (Fin 2) F)
      rw [embedAdj2_adjRootElem] at hcm
      change _ * (ubar.out : GL (Fin (m + 1)) F) =
        (_ * (adjRootElem i p.1.out : GL (Fin (m + 1)) F) * _ *
          (p.2.out.1 : GL (Fin (m + 1)) F)) *
          (((adjRootElem i p.1.out : GL (Fin (m + 1)) F) *
            (p.2.out.1 : GL (Fin (m + 1)) F))⁻¹ * (ubar.out : GL (Fin (m + 1)) F))
      calc embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ₂) * restDiag i π ν *
            (ubar.out : GL (Fin (m + 1)) F)
          = embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ₂) *
              (restDiag i π ν * (adjRootElem i p.1.out : GL (Fin (m + 1)) F)) *
              ((adjRootElem i p.1.out : GL (Fin (m + 1)) F)⁻¹ *
                (ubar.out : GL (Fin (m + 1)) F)) := by group
        _ = embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ₂) *
              ((adjRootElem i p.1.out : GL (Fin (m + 1)) F) * restDiag i π ν) *
              ((adjRootElem i p.1.out : GL (Fin (m + 1)) F)⁻¹ *
                (ubar.out : GL (Fin (m + 1)) F)) := by rw [hcm]
        _ = _ := by group
    have hiff := mem_doubleCoset_sandwich_iff K₀.one_mem hKdiff (g := g)
      (x := embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ₂ *
          (adjRootElem (0 : Fin 1) p.1.out : GL (Fin 2) F)) * restDiag i π ν *
        (p.2.out.1 : GL (Fin (m + 1)) F))
    dsimp only [p] at hiff hmul
    rw [hmul]
    exact hiff

private noncomputable def unipotentOrbital_embedWeight_equiv_u2q {F : Type*} [Field F]
    [ValuativeRel F] {m : ℕ} (i : Fin m)
    (π : Fˣ) (g : GL (Fin (m + 1)) F) (ν : Multiplicative (Fin (m + 1) → ℤ))
    (μ₂ : Multiplicative (Fin 2 → ℤ)) :
    { ubar : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F ⧸
          upperUnitriangularIntegral F (m + 1) //
        (Matrix.GeneralLinearGroup.cartanDiag π (embedWeight i ν μ₂) : GL (Fin (m + 1)) F) *
          (ubar.out : GL (Fin (m + 1)) F) ∈
          DoubleCoset.doubleCoset g
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]) } ≃
      { p : (TauCeti.upperUnitriangularGroup (Fin 2) F ⧸ upperUnitriangularIntegral F 2) ×
          adjKerQuot F i //
        embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ₂ *
            (p.1.out : GL (Fin 2) F)) * restDiag i π ν * (p.2.out.1 : GL (Fin (m + 1)) F) ∈
          DoubleCoset.doubleCoset g
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]) } := by
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]
  let K₂ := Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F]
  let U₂ := TauCeti.upperUnitriangularGroup (Fin 2) F ⧸ upperUnitriangularIntegral F 2
  have hku (xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup) :
      (((adjRootElem (0 : Fin 1) xbar.out)⁻¹ *
          (unip2QuotEquiv F xbar).out : TauCeti.upperUnitriangularGroup (Fin 2) F) :
        GL (Fin 2) F) ∈ K₂ := by
    have hq : QuotientGroup.mk (s := upperUnitriangularIntegral F 2)
        (adjRootElem (0 : Fin 1) xbar.out) = QuotientGroup.mk (unip2QuotEquiv F xbar).out := by
      rw [QuotientGroup.out_eq', unip2QuotEquiv_apply]
    exact mem_upperUnitriangularIntegral_iff_mem_integralSubgroup.mp (QuotientGroup.eq.mp hq)
  have hcong : ∀ {a b : F ⧸ (𝒪[F] : Subring F).toAddSubgroup} (h : a = b) (q : adjKerQuot F i),
      conjAdjKerEquiv F i ⟨_, hku a⟩ ((conjAdjKerEquiv F i ⟨_, hku b⟩).symm q) = q :=
    fun h q ↦ by subst h; exact (conjAdjKerEquiv F i _).apply_symm_apply q
  let e_xbar_u2q : (F ⧸ (𝒪[F] : Subring F).toAddSubgroup) × adjKerQuot F i ≃ U₂ × adjKerQuot F i :=
    { toFun p := (unip2QuotEquiv F p.1, (conjAdjKerEquiv F i ⟨_, hku p.1⟩).symm p.2)
      invFun p := ((unip2QuotEquiv F).symm p.1,
        conjAdjKerEquiv F i ⟨_, hku ((unip2QuotEquiv F).symm p.1)⟩ p.2)
      left_inv p := by
        rcases p with ⟨xbar, q⟩; ext
        · exact (unip2QuotEquiv F).symm_apply_apply xbar
        · exact hcong ((unip2QuotEquiv F).symm_apply_apply xbar) q
      right_inv p := by
        rcases p with ⟨u2, q⟩; ext
        · exact (unip2QuotEquiv F).apply_symm_apply u2
        · exact (conjAdjKerEquiv F i ⟨_, hku ((unip2QuotEquiv F).symm u2)⟩).symm_apply_apply q }
  have heq_xbar_u2q :
      { p : (F ⧸ (𝒪[F] : Subring F).toAddSubgroup) × adjKerQuot F i //
        embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ₂ *
            (adjRootElem (0 : Fin 1) p.1.out : GL (Fin 2) F)) * restDiag i π ν *
            (p.2.out.1 : GL (Fin (m + 1)) F) ∈
          DoubleCoset.doubleCoset g
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]) } ≃
      { p : U₂ × adjKerQuot F i //
        embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ₂ *
            (p.1.out : GL (Fin 2) F)) * restDiag i π ν * (p.2.out.1 : GL (Fin (m + 1)) F) ∈
          DoubleCoset.doubleCoset g
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F])
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]) } :=
    Equiv.subtypeEquiv e_xbar_u2q (fun ⟨xbar, q⟩ ↦ by
      let k_u := (((adjRootElem (0 : Fin 1) xbar.out)⁻¹ *
        (unip2QuotEquiv F xbar).out : TauCeti.upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F)
      have hA : Matrix.GeneralLinearGroup.cartanDiag π μ₂ *
          ((unip2QuotEquiv F xbar).out : GL (Fin 2) F) =
          (1 : GL (Fin 2) F) * (Matrix.GeneralLinearGroup.cartanDiag π μ₂ *
            (adjRootElem (0 : Fin 1) xbar.out : GL (Fin 2) F)) * k_u := by
        change _ = 1 * (Matrix.GeneralLinearGroup.cartanDiag π μ₂ *
          (adjRootElem (0 : Fin 1) xbar.out : GL (Fin 2) F)) *
          ((adjRootElem (0 : Fin 1) xbar.out : GL (Fin 2) F)⁻¹ *
            ((unip2QuotEquiv F xbar).out : GL (Fin 2) F))
        group
      dsimp [e_xbar_u2q]
      rw [hA, adjCoset_conj_iff i π g ν _ 1 k_u K₂.one_mem (hku xbar)]
      have hinv : conjAdjKer F i k_u ((conjAdjKerEquiv F i ⟨k_u, hku xbar⟩).symm q) = q :=
        (conjAdjKerEquiv F i ⟨k_u, hku xbar⟩).apply_symm_apply q
      dsimp only [k_u] at hinv ⊢
      push_cast at hinv ⊢
      rw [hinv])
  exact (unipotentOrbital_embedWeight_equiv_xbar i π g ν μ₂).trans heq_xbar_u2q

private lemma unipotentOrbitalCount_embedWeight_eq {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {m : ℕ} (i : Fin m) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (g : GL (Fin (m + 1)) F)
    (ν : Multiplicative (Fin (m + 1) → ℤ)) (μ₂ : Multiplicative (Fin 2 → ℤ)) :
    let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]
    let finDoms := (finite_dominant_of_adjCoset i hπ g ν).toFinset
    (unipotentOrbitalCount F (m + 1) π g (embedWeight i ν μ₂) : ℂ) =
      ∑ μ ∈ finDoms,
        (Nat.card { q : adjKerQuot F i //
            embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ.val) * restDiag i π ν *
              (q.out.1 : GL (Fin (m + 1)) F) ∈ DoubleCoset.doubleCoset g K₀ K₀ } : ℂ) *
          (unipotentOrbitalCount F 2 π (Matrix.GeneralLinearGroup.cartanDiag π μ.val) μ₂ : ℂ) := by
  classical
  intro K₀ finDoms
  let K₂ := Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F]
  let U₂ := TauCeti.upperUnitriangularGroup (Fin 2) F ⧸ upperUnitriangularIntegral F 2
  let P (A : GL (Fin 2) F) (q : adjKerQuot F i) : Prop :=
    embedAdj2 F i A * restDiag i π ν * (q.out.1 : GL (Fin (m + 1)) F) ∈
      DoubleCoset.doubleCoset g K₀ K₀
  let piece (μ : HeckeCosetModule.DominantCoweight 2) :=
    { u₂ : U₂ // (Matrix.GeneralLinearGroup.cartanDiag π μ₂ : GL (Fin 2) F) *
        (u₂.out : GL (Fin 2) F) ∈
      DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.cartanDiag π μ.val : GL (Fin 2) F)
        K₂ K₂ }
  let U₂_supp := { u₂ : U₂ // ∃ μ ∈ finDoms,
    (Matrix.GeneralLinearGroup.cartanDiag π μ₂ : GL (Fin 2) F) * (u₂.out : GL (Fin 2) F) ∈
      DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.cartanDiag π μ.val : GL (Fin 2) F)
        K₂ K₂ }
  let S_u2q := { p : U₂ × adjKerQuot F i //
    P (Matrix.GeneralLinearGroup.cartanDiag π μ₂ * (p.1.out : GL (Fin 2) F)) p.2 }
  have hp_supp (p : S_u2q) : ∃ μ ∈ finDoms,
      (Matrix.GeneralLinearGroup.cartanDiag π μ₂ : GL (Fin 2) F) * (p.1.1.out : GL (Fin 2) F) ∈
        DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.cartanDiag π μ.val : GL (Fin 2) F)
          K₂ K₂ := by
    obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.exists_cartan_decomp hπ
      (Matrix.GeneralLinearGroup.cartanDiag π μ₂ * (p.1.1.out : GL (Fin 2) F))
    obtain ⟨k₁, hk₁, k₂, hk₂, hA⟩ := DoubleCoset.mem_doubleCoset.mp hμ
    have hp' : P (Matrix.GeneralLinearGroup.cartanDiag π μ.val) (conjAdjKer F i k₂ p.1.2) := by
      have hp2 := p.2; dsimp [P] at hp2 ⊢
      rw [hA] at hp2
      exact (adjCoset_conj_iff i π g ν _ k₁ k₂ hk₁ hk₂ p.1.2).mp hp2
    exact ⟨μ, (Set.Finite.mem_toFinset _).mpr ⟨_, hp'⟩, hμ⟩
  let e₁ : S_u2q ≃ Σ u₂ : U₂_supp,
      { q : adjKerQuot F i //
        P (Matrix.GeneralLinearGroup.cartanDiag π μ₂ * (u₂.1.out : GL (Fin 2) F)) q } :=
    { toFun p := ⟨⟨p.1.1, hp_supp p⟩, ⟨p.1.2, p.2⟩⟩
      invFun s := ⟨(s.1.1, s.2.1), s.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let μ_of (u₂ : U₂_supp) : finDoms := ⟨Classical.choose u₂.2, (Classical.choose_spec u₂.2).1⟩
  let e_fib (u₂ : U₂_supp) :
      { q : adjKerQuot F i //
          P (Matrix.GeneralLinearGroup.cartanDiag π μ₂ * (u₂.1.out : GL (Fin 2) F)) q } ≃
        { q : adjKerQuot F i //
          P (Matrix.GeneralLinearGroup.cartanDiag π (μ_of u₂).1.val) q } :=
    let hmc := DoubleCoset.mem_doubleCoset.mp (Classical.choose_spec u₂.2).2
    let k₁ := Classical.choose hmc
    let hk₁ := (Classical.choose_spec hmc).1
    let k₂ := Classical.choose (Classical.choose_spec hmc).2
    let hk₂ := (Classical.choose_spec (Classical.choose_spec hmc).2).1
    let hA := (Classical.choose_spec (Classical.choose_spec hmc).2).2
    Equiv.subtypeEquiv (conjAdjKerEquiv F i ⟨k₂, hk₂⟩) fun q ↦ by
      dsimp [P, conjAdjKerEquiv]
      rw [hA]
      exact adjCoset_conj_iff i π g ν _ k₁ k₂ hk₁ hk₂ q
  let S_mid := Σ u₂ : U₂_supp,
    { q : adjKerQuot F i // P (Matrix.GeneralLinearGroup.cartanDiag π (μ_of u₂).1.val) q }
  let S_fin := Σ μ : finDoms,
    piece μ.1 × { q : adjKerQuot F i // P (Matrix.GeneralLinearGroup.cartanDiag π μ.1.val) q }
  have huniq_μ : ∀ (u₂ : U₂) (μ_a μ_b : finDoms),
      (Matrix.GeneralLinearGroup.cartanDiag π μ₂ * (u₂.out : GL (Fin 2) F) ∈
        DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.cartanDiag π μ_a.1.val : GL (Fin 2) F)
          K₂ K₂) →
      (Matrix.GeneralLinearGroup.cartanDiag π μ₂ * (u₂.out : GL (Fin 2) F) ∈
        DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.cartanDiag π μ_b.1.val : GL (Fin 2) F)
          K₂ K₂) → μ_a = μ_b := fun u₂ μ_a μ_b h1 h2 ↦
    Subtype.ext ((Matrix.GeneralLinearGroup.cartan_eq_iff hπ).mp
      ((DoubleCoset.doubleCoset_eq_of_mem h1).symm.trans (DoubleCoset.doubleCoset_eq_of_mem h2)))
  have heq_sub : ∀ {u a : U₂_supp} (h : u = a)
      {q₁ : { q : adjKerQuot F i // P (Matrix.GeneralLinearGroup.cartanDiag π (μ_of u).1.val) q }}
      {q₂ : { q : adjKerQuot F i // P (Matrix.GeneralLinearGroup.cartanDiag π (μ_of a).1.val) q }},
      q₁.1 = q₂.1 → HEq q₁ q₂ := fun h q₁ q₂ hq ↦ by
    subst h; exact heq_of_eq (Subtype.ext hq)
  have heq_prod : ∀ {μ_a μ_b : finDoms} (h : μ_a = μ_b)
      {a₁ : piece μ_a.1} {a₂ : piece μ_b.1}
      {b₁ : { q : adjKerQuot F i // P (Matrix.GeneralLinearGroup.cartanDiag π μ_a.1.val) q }}
      {b₂ : { q : adjKerQuot F i // P (Matrix.GeneralLinearGroup.cartanDiag π μ_b.1.val) q }},
      a₁.1 = a₂.1 → b₁.1 = b₂.1 → HEq (a₁, b₁) (a₂, b₂) := fun h a₁ a₂ b₁ b₂ ha hb ↦ by
    subst h; exact heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb))
  let e_mid_fin : S_mid ≃ S_fin :=
    { toFun s := ⟨μ_of s.1, (⟨s.1.1, (Classical.choose_spec s.1.2).2⟩, s.2)⟩
      invFun t :=
        let u₂' : U₂_supp := ⟨t.2.1.1, ⟨t.1.1, t.1.2, t.2.1.2⟩⟩
        let hμ_eq : μ_of u₂' = t.1 :=
          huniq_μ t.2.1.1 (μ_of u₂') t.1 (Classical.choose_spec u₂'.2).2 t.2.1.2
        ⟨u₂', ⟨t.2.2.1, by rw [hμ_eq]; exact t.2.2.2⟩⟩
      left_inv s := by
        rcases s with ⟨⟨u₂, hu₂⟩, ⟨q, hq⟩⟩
        exact Sigma.ext (Subtype.ext rfl) (heq_sub (Subtype.ext rfl) rfl)
      right_inv t := by
        rcases t with ⟨⟨μ, hμ⟩, ⟨⟨u₂, hu₂⟩, ⟨q, hq⟩⟩⟩
        let u₂' : U₂_supp := ⟨u₂, ⟨μ, hμ, hu₂⟩⟩
        have hμ_eq : μ_of u₂' = ⟨μ, hμ⟩ :=
          huniq_μ u₂ (μ_of u₂') ⟨μ, hμ⟩ (Classical.choose_spec u₂'.2).2 hu₂
        exact Sigma.ext hμ_eq (heq_prod hμ_eq rfl rfl) }
  have : ∀ μ : finDoms, Finite (piece μ.1) := fun μ ↦
    (unipotentCoset_finite π (Matrix.GeneralLinearGroup.cartanDiag π μ.1.val) μ₂).to_subtype
  have : ∀ μ : finDoms,
      Finite { q : adjKerQuot F i // P (Matrix.GeneralLinearGroup.cartanDiag π μ.1.val) q } :=
    fun μ ↦ (finite_adjKerQuot_of_coset i π g ν μ.1.val).to_subtype
  have hcard : unipotentOrbitalCount F (m + 1) π g (embedWeight i ν μ₂) =
      ∑ μ ∈ finDoms,
        Nat.card { q : adjKerQuot F i // P (Matrix.GeneralLinearGroup.cartanDiag π μ.val) q } *
          unipotentOrbitalCount F 2 π (Matrix.GeneralLinearGroup.cartanDiag π μ.val) μ₂ := by
    simp only [unipotentOrbitalCount_def]
    rw [Nat.card_congr ((unipotentOrbital_embedWeight_equiv_u2q i π g ν μ₂).trans
        (e₁.trans ((Equiv.sigmaCongrRight e_fib).trans e_mid_fin))),
      Nat.card_sigma, ← Finset.sum_coe_sort finDoms]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Nat.card_prod, mul_comm]
  rw [hcard]; push_cast; rfl

private lemma satakeOrbitalMap_single_swap_coeff {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {m : ℕ} (i : Fin m) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (g : GL (Fin (m + 1)) F)
    (ν : Multiplicative (Fin (m + 1) → ℤ)) :
    let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]
    (satakeOrbitalMap F (m + 1) (HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₀ K₀ ⟨g, Submonoid.mem_top g⟩) 1)).coeff
        (Equiv.swap i.castSucc i.succ • ν) =
      (satakeOrbitalMap F (m + 1) (HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₀ K₀ ⟨g, Submonoid.mem_top g⟩) 1)).coeff ν := by
  intro K₀
  let K₂ := Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F]
  let finDoms := (finite_dominant_of_adjCoset i hπ g ν).toFinset
  let x := Multiplicative.toAdd ν i.castSucc
  let y := Multiplicative.toAdd ν i.succ
  have heval (a b : ℤ) :
      let μ₂ : Multiplicative (Fin 2 → ℤ) :=
        Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then a else b
      (satakeOrbitalMap F (m + 1) (HeckeCosetModule.single ℂ
          (HeckeCoset.mk K₀ K₀ ⟨g, Submonoid.mem_top g⟩) 1)).coeff (embedWeight i ν μ₂) =
        (sqrtResCardUnit F : ℂ) ^ ((2 * (i : ℤ) + 1 - (m : ℤ)) * (a + b) +
          ∑ j : Fin (m + 1), if j = i.castSucc ∨ j = i.succ then 0 else
            (2 * (j : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) * Multiplicative.toAdd ν j) *
          ∑ μ ∈ finDoms,
            (Nat.card { q : adjKerQuot F i //
                embedAdj2 F i (Matrix.GeneralLinearGroup.cartanDiag π μ.val) * restDiag i π ν *
                  (q.out.1 : GL (Fin (m + 1)) F) ∈ DoubleCoset.doubleCoset g K₀ K₀ } : ℂ) *
              (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ (HeckeCoset.mk K₂ K₂
                ⟨Matrix.GeneralLinearGroup.cartanDiag π μ.val,
                  Submonoid.mem_top _⟩) 1)).coeff μ₂ := by
    intro μ₂
    rw [satakeOrbitalMap_coeff_eq_unipotentOrbitalSum F (m + 1) hπ g,
      modularHalfChar_embedWeight_eq i ν a b, unipotentOrbitalCount_embedWeight_eq i hπ g ν μ₂,
      Units.val_mul, Units.val_zpow_eq_zpow_val, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mul_left_comm, ← satakeOrbitalMap_coeff_eq_unipotentOrbitalSum F 2 hπ]
  have hL : Equiv.swap i.castSucc i.succ • ν =
      embedWeight i ν (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then y else x) := by
    apply Multiplicative.toAdd.injective; ext j
    rw [HeckeCosetModule.perm_smul_multiplicative_apply, Equiv.swap_inv]
    dsimp [embedWeight]; by_cases hj0 : j = i.castSucc
    · subst hj0; simp [y]
    · by_cases hj1 : j = i.succ
      · subst hj1; simp [x, y, (Fin.castSucc_lt_succ (i := i)).ne']
      · simp [hj0, hj1, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
  have hR : ν = embedWeight i ν (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x else y) := by
    apply Multiplicative.toAdd.injective; ext j
    dsimp [embedWeight]; by_cases hj0 : j = i.castSucc
    · subst hj0; simp [x]
    · by_cases hj1 : j = i.succ
      · subst hj1; simp [y, (Fin.castSucc_lt_succ (i := i)).ne']
      · simp [hj0, hj1]
  have hswap2 : (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then y else x) =
      Equiv.swap (0 : Fin 2) 1 •
        Multiplicative.ofAdd (fun j : Fin 2 ↦ if j = 0 then x else y) := by
    apply Multiplicative.toAdd.injective; ext j; fin_cases j <;> simp
  conv_lhs => rw [hL]
  conv_rhs => rw [hR]
  rw [heval y x, heval x y, add_comm y x, hswap2]
  congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [satakeOrbitalMap_gl2_mem_wInvariant]

/-- **S_n-Invariance of the Satake Transform**: the image of `satakeOrbitalMap F n` lies inside
`HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ))`. -/
theorem satakeOrbitalMap_mem_wInvariantSubalgebra (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (f : SphericalHeckeGLn F n ℂ) :
    satakeOrbitalMap F n f ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) := by
  classical
  rw [HeckeCosetModule.mem_wInvariantSubalgebra_iff]
  rcases n with _ | m
  · intro w ν; rw [Subsingleton.elim w 1, one_smul]
  · obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
    let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪[F]
    have hswap (i : Fin m) (ν : Multiplicative (Fin (m + 1) → ℤ)) :
        (satakeOrbitalMap F (m + 1) f).coeff (Equiv.swap i.castSucc i.succ • ν) =
          (satakeOrbitalMap F (m + 1) f).coeff ν := by
      induction f using HeckeCosetModule.induction_linear with
      | h0 => simp
      | hadd f₁ f₂ ih₁ ih₂ => simp [map_add, MonoidAlgebra.coeff_add, ih₁, ih₂]
      | hsingle D b =>
        rw [← HeckeCosetModule.smul_single_one, AlgHom.map_smul_of_tower,
          MonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply]
        have hD : D = HeckeCoset.mk K₀ K₀ ⟨D.rep.1, Submonoid.mem_top _⟩ :=
          (HeckeCoset.mk_rep D).symm
        rw [hD, satakeOrbitalMap_single_swap_coeff i hπ D.rep.1 ν]
    intro w
    have hw : w ∈ Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]; trivial
    induction hw using Submonoid.closure_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩; exact hswap i
    | one => intro ν; rw [one_smul]
    | mul x y _ _ hx hy => intro ν; rw [mul_smul, hx, hy]

/-- Pointwise `S_n`-invariance of the orbital Satake transform: permuting a coweight by any
`w : Equiv.Perm (Fin n)` leaves the corresponding coefficient of `satakeOrbitalMap F n f`
unchanged. -/
theorem satakeOrbitalMap_coeff_perm (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (f : SphericalHeckeGLn F n ℂ) (w : Equiv.Perm (Fin n)) (ν : Multiplicative (Fin n → ℤ)) :
    (satakeOrbitalMap F n f).coeff (w • ν) = (satakeOrbitalMap F n f).coeff ν :=
  (HeckeCosetModule.mem_wInvariantSubalgebra_iff.mp
    (satakeOrbitalMap_mem_wInvariantSubalgebra F n f)) w ν

/-- Concrete non-vacuity witness over `ℚ_[2]`: for `n = 2`, there exist a spherical Hecke
element `f : SphericalHeckeGLn ℚ_[2] 2 ℂ` and a coweight `ν` moved non-trivially by
`Equiv.swap (0 : Fin 2) 1` such that `satakeOrbitalMap ℚ_[2] 2 f` lies in the `S_2`-invariant
subalgebra and takes the same nonzero value (with square `2`) at `ν` and
`Equiv.swap (0 : Fin 2) 1 • ν`. -/
theorem satakeOrbitalMap_wInvariant_padic_witness :
    ∃ (f : SphericalHeckeGLn ℚ_[2] 2 ℂ) (ν : Multiplicative (Fin 2 → ℤ)),
      Equiv.swap (0 : Fin 2) 1 • ν ≠ ν ∧
        satakeOrbitalMap ℚ_[2] 2 f ∈
          HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ
            (Multiplicative (Fin 2 → ℤ)) ∧
        (satakeOrbitalMap ℚ_[2] 2 f).coeff (Equiv.swap (0 : Fin 2) 1 • ν) =
          (satakeOrbitalMap ℚ_[2] 2 f).coeff ν ∧
        (satakeOrbitalMap ℚ_[2] 2 f).coeff ν ≠ 0 ∧
        ((satakeOrbitalMap ℚ_[2] 2 f).coeff ν) ^ 2 = 2 := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := ℚ_[2])
  let K₂ := Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[ℚ_[2]]
  let f : SphericalHeckeGLn ℚ_[2] 2 ℂ :=
    HeckeCosetModule.single ℂ (HeckeCoset.mk K₂ K₂ ⟨diag2 π 1 0, Submonoid.mem_top _⟩) 1
  let ν : Multiplicative (Fin 2 → ℤ) :=
    Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then 1 else 0
  have hne : Equiv.swap (0 : Fin 2) 1 • ν ≠ ν := by
    intro h
    have h0 := congrArg (fun x : Multiplicative (Fin 2 → ℤ) ↦ Multiplicative.toAdd x 0) h
    simp [ν] at h0
  have hval : (satakeOrbitalMap ℚ_[2] 2 f).coeff ν = (sqrtResCardUnit ℚ_[2] : ℂ) := by
    have hs := gl2_sum_satake_coeff hπ 1 1 0
    simpa [f, ν, K₂] using hs
  refine ⟨f, ν, hne, satakeOrbitalMap_mem_wInvariantSubalgebra ℚ_[2] 2 f,
    satakeOrbitalMap_coeff_perm ℚ_[2] 2 f (Equiv.swap 0 1) ν, ?_, ?_⟩
  · rw [hval]; exact Units.ne_zero _
  · rw [hval, sqrtResCardUnit_sq ℚ_[2], Padic.natCard_residueField]; norm_num

end SnInvariance

end NumberTheory.HyperbolaSatakeProth
