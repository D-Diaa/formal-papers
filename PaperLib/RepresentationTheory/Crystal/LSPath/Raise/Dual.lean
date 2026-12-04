module

public import PaperLib.RepresentationTheory.Crystal.PathCrystal
public import TauCeti.LinearAlgebra.RootSystem.LongestElement

import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics

/-!
# Dual Lakshmibai–Seshadri Paths

For a finite reduced integral root pairing `P : RootPairing ι ℤ M N` with base `b` and dominant
shape `λ ∈ dominantChamber P b`, right multiplication of minimal coset directions by the longest
Weyl element `w₀` and time reversal `t ↦ 1 - t` give an equivalence `PaperLib.LSPath.dualEquiv`
between `LSPath P b lam` and `LSPath P b (-(w₀ • lam))` without assuming root spanning. This
duality exchanges `TauCeti.LSPath.straight` and `PaperLib.LSPath.lowest` and realizes path
reversal `PLPath.reverse` on every piecewise-linear realization (`toPLPath_dual`,
`toRatPLPath_dual`).

## Main definitions

- `PaperLib.LSPath.lowest`: the lowest straight Lakshmibai–Seshadri path along `w₀ • λ`.
- `PaperLib.LSPath.dual`: the dual Lakshmibai–Seshadri path `π*` of shape `-(w₀ • λ)`.
- `PaperLib.LSPath.dualEquiv`: Littelmann's path duality equivalence between `LSPath P b lam` and
  `LSPath P b (-(w₀ • lam))`.

## Main results

- `PaperLib.LSPath.length_lowest`, `PaperLib.LSPath.dir_lowest`, `PaperLib.LSPath.time_lowest`,
  `PaperLib.LSPath.toPLPath_lowest`.
- `PaperLib.LSPath.length_dual`, `PaperLib.LSPath.dir_dual`, `PaperLib.LSPath.time_dual`,
  `PaperLib.LSPath.duration_dual`.
- `PaperLib.LSPath.dual_straight`, `PaperLib.LSPath.dual_lowest`.
- `PaperLib.LSPath.toPLPath_dual`, `PaperLib.LSPath.endpoint_toPLPath_dual`,
  `PaperLib.LSPath.toRatPLPath_dual`.
- `PaperLib.LSPath.dualEquiv_apply`, `PaperLib.LSPath.toRatPLPath_dualEquiv_symm`.

## References

- P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. (2) 142 (1995),
  499–525, DOI: 10.2307/2118553.
- J. Hong and S.-J. Kang, *Introduction to Quantum Groups and Crystal Bases*, GSM 42, AMS, 2002.
-/

public section

open TauCeti TauCeti.LSPath RootPairing

namespace PaperLib.LSPath

section Dual

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

private theorem conj_longestElement_mem_parabolic_wallIndices
    (hlam : lam ∈ P.dominantChamber b) (p : P.weylGroup) :
    longestElement P b * p * longestElement P b ∈
      (weylCoxeterSystem P b).parabolic (P.wallIndices b (-(longestElement P b • lam))) ↔
      p ∈ (weylCoxeterSystem P b).parabolic (P.wallIndices b lam) := by
  have := P.flip_isReduced
  have hlam' : -(longestElement P b • lam) ∈ P.dominantChamber b :=
    neg_smul_mem_dominantChamber_longestElement hlam
  rw [P.parabolic_wallIndices_eq_stabilizer b hlam', P.parabolic_wallIndices_eq_stabilizer b hlam,
    MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
  simp only [mul_smul, smul_neg, neg_inj, smul_smul_longestElement]
  exact ⟨fun h ↦ by simpa [smul_smul_longestElement] using congrArg (longestElement P b • ·) h,
    fun h ↦ by rw [h]⟩

private theorem minimalCosetRep_mul_longestElement_smul
    (hlam : lam ∈ P.dominantChamber b) (u : P.weylGroup) :
    (weylCoxeterSystem P b).minimalCosetRep
      (P.wallIndices b (-(longestElement P b • lam))) (u * longestElement P b) •
        (-(longestElement P b • lam)) = -(u • lam) := by
  have := P.flip_isReduced
  have hlam' : -(longestElement P b • lam) ∈ P.dominantChamber b :=
    neg_smul_mem_dominantChamber_longestElement hlam
  have hmem := (weylCoxeterSystem P b).inv_mul_minimalCosetRep_mem
    (P.wallIndices b (-(longestElement P b • lam))) (u * longestElement P b)
  rw [(inv_mul_mem_parabolic_wallIndices_iff hlam').mp hmem, mul_smul, smul_neg, smul_neg,
    smul_smul_longestElement]

private theorem bondGcd_reverseMul_longestElement
    (hlam : lam ∈ P.dominantChamber b)
    (C : (weylCoxeterSystem P b).MinimalCosetRepChain (P.wallIndices b lam)) :
    bondGcd (-(longestElement P b • lam))
      (C.reverseMul (P.isLongest_longestElement b)
        (conj_longestElement_mem_parabolic_wallIndices hlam)) = bondGcd lam C := by
  have := P.flip_isReduced
  set C' := C.reverseMul (P.isLongest_longestElement b)
    (conj_longestElement_mem_parabolic_wallIndices hlam)
  have hlen : C'.length = C.length :=
    _root_.CoxeterSystem.MinimalCosetRepChain.length_reverseMul _ _ C
  have hbond (i : Fin C.length) :
      (P.reflectionBond b
        ((C' (Fin.cast hlen.symm i).castSucc).1 • (-(longestElement P b • lam)))
        ((C' (Fin.cast hlen.symm i).succ).1 • (-(longestElement P b • lam)))).natAbs =
      (P.reflectionBond b ((C (Fin.rev i).castSucc).1 • lam)
        ((C (Fin.rev i).succ).1 • lam)).natAbs := by
    have h1 := _root_.CoxeterSystem.MinimalCosetRepChain.reverseMul_apply
      (P.isLongest_longestElement b) (conj_longestElement_mem_parabolic_wallIndices hlam) C
      (Fin.cast hlen.symm i).castSucc
    have h2 := _root_.CoxeterSystem.MinimalCosetRepChain.reverseMul_apply
      (P.isLongest_longestElement b) (conj_longestElement_mem_parabolic_wallIndices hlam) C
      (Fin.cast hlen.symm i).succ
    have hr1 : Fin.rev (⟨((Fin.cast hlen.symm i).castSucc : ℕ), by omega⟩ : Fin (C.length + 1)) =
        (Fin.rev i).succ := by ext; simp [Fin.val_rev]; omega
    have hr2 : Fin.rev (⟨((Fin.cast hlen.symm i).succ : ℕ), by omega⟩ : Fin (C.length + 1)) =
        (Fin.rev i).castSucc := by ext; simp [Fin.val_rev]
    rw [h1, h2, hr1, hr2, minimalCosetRep_mul_longestElement_smul hlam,
      minimalCosetRep_mul_longestElement_smul hlam]
    obtain ⟨β, ⟨hβ, hβx⟩, -⟩ :=
      existsUnique_isPos_reflection_smul_eq_of_minimalCosetRepCovBy hlam
        (C.minimalCosetRepCovBy (Fin.rev i))
    have hne := smul_ne_smul_of_minimalCosetRepCovBy hlam (C.minimalCosetRepCovBy (Fin.rev i))
    have hβx' : P.reflection β (-((C (Fin.rev i).succ).1 • lam)) =
        -((C (Fin.rev i).castSucc).1 • lam) := by rw [map_neg, ← hβx, P.reflection_same]
    have hne' : -((C (Fin.rev i).castSucc).1 • lam) ≠ -((C (Fin.rev i).succ).1 • lam) :=
      fun hxy ↦ hne (neg_inj.mp hxy).symm
    rw [P.reflectionBond_eq_neg_coroot' hβ hβx' hne', map_neg, neg_neg,
      P.reflectionBond_eq_coroot' hβ hβx hne]
  refine Nat.dvd_antisymm (dvd_bondGcd_iff.mpr fun j ↦ ?_) (dvd_bondGcd_iff.mpr fun i ↦ ?_)
  · have hb := hbond (Fin.rev j); rw [Fin.rev_rev] at hb
    exact hb ▸ bondGcd_dvd (C := C') (Fin.cast hlen.symm (Fin.rev j))
  · have hb := hbond (Fin.cast hlen i)
    rw [show Fin.cast hlen.symm (Fin.cast hlen i) = i by ext; rfl] at hb
    exact hb.symm ▸ bondGcd_dvd (C := C) (Fin.rev (Fin.cast hlen i))

private theorem isAChain_one_sub_reverseMul_longestElement
    (hlam : lam ∈ P.dominantChamber b) {a : ℚ}
    {C : (weylCoxeterSystem P b).MinimalCosetRepChain (P.wallIndices b lam)}
    (hC : IsAChain a lam C) :
    IsAChain (1 - a) (-(longestElement P b • lam))
      (C.reverseMul (P.isLongest_longestElement b)
        (conj_longestElement_mem_parabolic_wallIndices hlam)) := by
  rw [isAChain_iff_den_dvd_bondGcd] at hC ⊢
  have hden : (1 - a).den = a.den := by
    have h1 : (1 + -a).den = (-a).den := by simp [add_comm]
    rw [sub_eq_add_neg, h1, Rat.neg_den]
  rwa [hden, bondGcd_reverseMul_longestElement hlam]

variable (lam) in
/-- The **lowest straight** Lakshmibai–Seshadri path `t ↦ t • (w₀ • λ)` of shape `λ`, with the
single minimal coset direction representing `w₀ W_λ`. -/
noncomputable def lowest : LSPath P b lam where
  length := 0
  dir _ := ⟨(weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) (longestElement P b),
    (weylCoxeterSystem P b).isMinimalCosetRep_minimalCosetRep _ _⟩
  time := ![0, 1]
  time_zero := rfl
  time_last := rfl
  strictMono_time := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; simp
  dir_succ_ne j := j.elim0
  exists_isAChain j := j.elim0

/-- `PaperLib.LSPath.lowest` has zero internal breaks. -/
@[simp]
theorem length_lowest : (lowest lam : LSPath P b lam).length = 0 := (rfl)

/-- The unique direction of `PaperLib.LSPath.lowest` is the minimal coset representative of `w₀`.
-/
@[simp]
theorem dir_lowest (j : Fin ((lowest lam : LSPath P b lam).length + 1)) :
    ((lowest lam : LSPath P b lam).dir j).1 =
      (weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) (longestElement P b) := (rfl)

/-- The break times of `PaperLib.LSPath.lowest` are `0` and `1`. -/
@[simp]
theorem time_lowest (k : Fin ((lowest lam : LSPath P b lam).length + 2)) :
    (lowest lam : LSPath P b lam).time k = k.val := by
  have hk : k.1 < 2 := by simpa [length_lowest] using k.2
  rcases (show k.1 = 0 ∨ k.1 = 1 by omega) with h0 | h1
  · obtain rfl : k = 0 := Fin.ext h0
    exact (lowest lam : LSPath P b lam).time_zero.trans (by simp)
  · obtain rfl : k = Fin.last _ := Fin.ext (by simp [length_lowest, h1])
    exact (lowest lam : LSPath P b lam).time_last.trans (by simp [length_lowest])

/-- The **dual Lakshmibai–Seshadri path** `π*` of shape `λ* = -(w₀ • λ)` associated to a
Lakshmibai–Seshadri path `π = (τ₀, …, τ_l; a₀, …, a_{l+1})` of dominant shape `λ`: its minimal
coset directions represent `τ_{l - j} w₀ W_{λ*}` and its break times are `1 - a_{l + 1 - k}`. -/
noncomputable def dual (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    LSPath P b (-(longestElement P b • lam)) where
  length := π.length
  dir j := ⟨(weylCoxeterSystem P b).minimalCosetRep
      (P.wallIndices b (-(longestElement P b • lam)))
      ((π.dir (Fin.rev j)).1 * longestElement P b),
    (weylCoxeterSystem P b).isMinimalCosetRep_minimalCosetRep _ _⟩
  time k := 1 - π.time (Fin.rev k)
  time_zero := by simp [Fin.rev_zero, π.time_last]
  time_last := by simp [Fin.rev_last, π.time_zero]
  strictMono_time := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    simp only [sub_lt_sub_iff_left]
    exact π.strictMono_time (by simp [Fin.lt_def, Fin.val_rev]; omega)
  dir_succ_ne j h := by
    have hw₀ := P.isLongest_longestElement b
    have hJK := conj_longestElement_mem_parabolic_wallIndices hlam
    have hinj := congrArg (fun x ↦ (weylCoxeterSystem P b).minimalCosetRep
      (P.wallIndices b lam) (x.1 * longestElement P b)) h
    dsimp only at hinj
    rw [hw₀.minimalCosetRep_mul_minimalCosetRep_mul hJK (π.dir _).2,
      hw₀.minimalCosetRep_mul_minimalCosetRep_mul hJK (π.dir _).2,
      Fin.rev_succ, Fin.rev_castSucc] at hinj
    exact π.dir_succ_ne (Fin.rev j) (Subtype.ext hinj.symm)
  exists_isAChain j := by
    obtain ⟨C, hhead, hlast, hC⟩ := π.exists_isAChain (Fin.rev j)
    refine ⟨C.reverseMul (P.isLongest_longestElement b)
      (conj_longestElement_mem_parabolic_wallIndices hlam), ?_, ?_, ?_⟩
    · exact Subtype.ext (by
        rw [_root_.CoxeterSystem.MinimalCosetRepChain.head_reverseMul, hlast, Fin.rev_castSucc])
    · exact Subtype.ext (by
        rw [_root_.CoxeterSystem.MinimalCosetRepChain.last_reverseMul, hhead, Fin.rev_succ])
    · rw [show 1 - π.time (Fin.rev j.castSucc.succ) = 1 - π.time (Fin.rev j).castSucc.succ by
        congr 2; ext; simp [Fin.val_rev]; omega]
      exact isAChain_one_sub_reverseMul_longestElement hlam hC

/-- Path duality preserves the number of internal breaks. -/
@[simp]
theorem length_dual (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    (dual hlam π).length = π.length := (rfl)

/-- The `j`-th direction of `PaperLib.LSPath.dual` is the minimal coset representative of
`τ_{l - j} w₀`. -/
@[simp]
theorem dir_dual (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam)
    (j : Fin ((dual hlam π).length + 1)) :
    ((dual hlam π).dir j).1 = (weylCoxeterSystem P b).minimalCosetRep
      (P.wallIndices b (-(longestElement P b • lam)))
      ((π.dir (Fin.rev (Fin.cast (by rw [length_dual]) j))).1 * longestElement P b) := (rfl)

/-- The `k`-th break time of `PaperLib.LSPath.dual` is `1 - a_{l + 1 - k}`. -/
@[simp]
theorem time_dual (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam)
    (k : Fin ((dual hlam π).length + 2)) :
    (dual hlam π).time k = 1 - π.time (Fin.rev (Fin.cast (by rw [length_dual]) k)) := (rfl)

/-- Path duality reverses the sequence of segment durations. -/
@[simp]
theorem duration_dual (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam)
    (j : Fin ((dual hlam π).length + 1)) :
    (dual hlam π).duration j = π.duration (Fin.rev (Fin.cast (by rw [length_dual]) j)) := by
  set j' : Fin (π.length + 1) := Fin.cast (by rw [length_dual]) j
  have hj_lt : j.1 < π.length + 1 := by rw [← length_dual hlam π]; exact j.2
  rw [duration_def, duration_def, time_dual, time_dual,
    show Fin.rev (Fin.cast (by rw [length_dual]) j.succ) = (Fin.rev j').castSucc by
      ext; simp [j', Fin.val_rev],
    show Fin.rev (Fin.cast (by rw [length_dual]) j.castSucc) = (Fin.rev j').succ by
      ext; simp [j', Fin.val_rev]; omega]
  ring

/-- The dual of the highest straight path of shape `λ` is the lowest straight path of shape
`-(w₀ • λ)`. -/
@[simp]
theorem dual_straight (hlam : lam ∈ P.dominantChamber b) :
    dual hlam (straight lam : LSPath P b lam) = lowest (-(longestElement P b • lam)) := by
  refine ext (List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_)
    (List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_)
  · simp only [List.length_ofFn, length_dual, length_straight] at hk₁
    obtain rfl : k = 0 := by omega
    simp only [List.getElem_ofFn]; apply Subtype.ext
    rw [dir_dual, dir_lowest, dir_straight, one_mul]
  · simp only [List.length_ofFn, length_dual, length_straight] at hk₁
    simp only [List.getElem_ofFn, time_dual, time_lowest]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [Fin.rev, length_straight]

/-- The dual of the lowest straight path of shape `λ` is the highest straight path of shape
`-(w₀ • λ)`. -/
@[simp]
theorem dual_lowest (hlam : lam ∈ P.dominantChamber b) :
    dual hlam (lowest lam : LSPath P b lam) = straight (-(longestElement P b • lam)) := by
  have := P.flip_isReduced
  have hlam' : -(longestElement P b • lam) ∈ P.dominantChamber b :=
    neg_smul_mem_dominantChamber_longestElement hlam
  rw [eq_straight_iff_dir_zero_eq_one, dir_dual, dir_lowest]
  refine eq_of_isMinimalCosetRep_of_smul_eq hlam'
    ((weylCoxeterSystem P b).isMinimalCosetRep_minimalCosetRep _ _)
    ((weylCoxeterSystem P b).isMinimalCosetRep_one _) ?_
  rw [minimalCosetRep_mul_longestElement_smul hlam, one_smul]
  exact congrArg (-·) ((inv_mul_mem_parabolic_wallIndices_iff hlam).mp
    ((weylCoxeterSystem P b).inv_mul_minimalCosetRep_mem (P.wallIndices b lam)
      (longestElement P b)))

section ToPLPath

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V]

/-- The piecewise-linear realization of `PaperLib.LSPath.lowest` is the straight path along
`f (w₀ • λ)`. -/
@[simp]
theorem toPLPath_lowest (hlam : lam ∈ P.dominantChamber b) (f : M →+ V) :
    (lowest lam : LSPath P b lam).toPLPath 𝕜 f =
      PLPath.straight 𝕜 (f (longestElement P b • lam)) := by
  have := P.flip_isReduced
  have heq := (inv_mul_mem_parabolic_wallIndices_iff hlam).mp
    ((weylCoxeterSystem P b).inv_mul_minimalCosetRep_mem (P.wallIndices b lam) (longestElement P b))
  rw [toPLPath_def, timed_def, PLPath.straight_def]; congr 1
  refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
  simp only [List.length_map, List.length_ofFn, length_lowest] at hk₁
  obtain rfl : k = 0 := by omega
  have hd : (lowest lam : LSPath P b lam).duration 0 = 1 := by
    rw [duration_def, Fin.succ_zero_eq_one, Fin.castSucc_zero, time_lowest, time_lowest]; norm_num
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_zero]
  change ((lowest lam : LSPath P b lam).duration 0 : 𝕜) •
      f (((lowest lam : LSPath P b lam).dir 0).1 • lam) = f (longestElement P b • lam)
  rw [hd, Rat.cast_one, one_smul, dir_lowest, heq]

/-- The piecewise-linear realization of the dual Lakshmibai–Seshadri path `π*` is the reversed
path `(π.toPLPath 𝕜 f).reverse`. -/
@[simp]
theorem toPLPath_dual (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) (f : M →+ V) :
    (dual hlam π).toPLPath 𝕜 f = (π.toPLPath 𝕜 f).reverse := by
  rw [toPLPath_def, toPLPath_def, PLPath.reverse_ofSegments]; congr 1
  refine List.ext_getElem (by simp [timed_def]) fun k hk1 _ ↦ ?_
  have hk : k < π.length + 1 := by simpa [timed_def] using hk1
  simp only [timed_def, List.getElem_map, List.getElem_ofFn, List.getElem_reverse,
    List.length_map, List.length_ofFn]
  rw [duration_dual, dir_dual, minimalCosetRep_mul_longestElement_smul hlam, map_neg, smul_neg]
  have hrev : Fin.rev (Fin.cast (by rw [length_dual]) (⟨k, by rw [length_dual]; exact hk⟩ :
      Fin ((dual hlam π).length + 1))) = ⟨π.length + 1 - 1 - k, by omega⟩ := by
    ext; simp [Fin.val_rev]
  rw [hrev]

/-- The endpoint of the realized dual Lakshmibai–Seshadri path `π*` is the negation of the
endpoint of `π`. -/
theorem endpoint_toPLPath_dual (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam)
    (f : M →+ V) :
    ((dual hlam π).toPLPath 𝕜 f).endpoint = -(π.toPLPath 𝕜 f).endpoint := by
  rw [toPLPath_dual, PLPath.endpoint_reverse]

end ToPLPath

/-- The canonical rational realization of `PaperLib.LSPath.dual` is `(toRatPLPath π).reverse`. -/
@[simp]
theorem toRatPLPath_dual (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    toRatPLPath (dual hlam π) = (toRatPLPath π).reverse := by
  rw [toRatPLPath_def, toRatPLPath_def, toPLPath_dual]

private theorem toRatPLPath_eq_rec {lam₁ lam₂ : M} (h : lam₁ = lam₂) (π : LSPath P b lam₁) :
    toRatPLPath (h ▸ π : LSPath P b lam₂) = toRatPLPath π := by subst h; rfl

private noncomputable def dualInv (hlam : lam ∈ P.dominantChamber b)
    (π' : LSPath P b (-(longestElement P b • lam))) : LSPath P b lam :=
  have := P.flip_isReduced
  (show -(longestElement P b • -(longestElement P b • lam)) = lam by
    rw [smul_neg, neg_neg, smul_smul_longestElement]) ▸
    dual (neg_smul_mem_dominantChamber_longestElement hlam) π'

private theorem toRatPLPath_dualInv (hlam : lam ∈ P.dominantChamber b)
    (π' : LSPath P b (-(longestElement P b • lam))) :
    toRatPLPath (dualInv hlam π') = (toRatPLPath π').reverse := by
  dsimp only [dualInv]; rw [toRatPLPath_eq_rec, toRatPLPath_dual]

/-- Littelmann's path duality `π ↦ π*` as an equivalence between Lakshmibai–Seshadri paths of
dominant shape `λ` and those of opposite dominant shape `-(w₀ • λ)`. -/
noncomputable def dualEquiv (hlam : lam ∈ P.dominantChamber b) :
    LSPath P b lam ≃ LSPath P b (-(longestElement P b • lam)) where
  toFun := dual hlam
  invFun := dualInv hlam
  left_inv π := toRatPLPath_injective hlam (by
    rw [toRatPLPath_dualInv, toRatPLPath_dual, PLPath.reverse_reverse])
  right_inv π' := by
    have := P.flip_isReduced
    exact toRatPLPath_injective (neg_smul_mem_dominantChamber_longestElement hlam)
      (by rw [toRatPLPath_dual, toRatPLPath_dualInv, PLPath.reverse_reverse])

/-- `PaperLib.LSPath.dualEquiv` acts forward by `PaperLib.LSPath.dual`. -/
@[simp]
theorem dualEquiv_apply (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    dualEquiv hlam π = dual hlam π := (rfl)

/-- The inverse of `PaperLib.LSPath.dualEquiv` realizes path reversal on `toRatPLPath`. -/
@[simp]
theorem toRatPLPath_dualEquiv_symm (hlam : lam ∈ P.dominantChamber b)
    (π' : LSPath P b (-(longestElement P b • lam))) :
    toRatPLPath ((dualEquiv hlam).symm π') = (toRatPLPath π').reverse :=
  toRatPLPath_dualInv hlam π'

end Dual

end PaperLib.LSPath
