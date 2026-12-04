module

public import PaperLib.RingTheory.Ideal.SemistarOperation.Basic
public import PaperLib.RingTheory.MultiplicativeIdeal.StarOperation

/-!
# Restriction of Semistar Operations to Classical Star Operations

For an integral domain $R$ with fraction field $K$, a `(semi)star` operation
`s : PaperLib.RingTheory.SemistarOperation R K` (i.e., `s.IsSemistar`, meaning `s 1 = 1`) preserves
fractional ideals and therefore restricts to a classical Krull–Gilmer star operation
`FractionalIdeal.StarOperation R K` on `FractionalIdeal R⁰ K`. This module establishes that
restriction together with the agreement of the divisorial $v_R$- and finitary $t_R$-semistar
operations with `FractionalIdeal.vClosure` and `FractionalIdeal.tStarOperation` on all fractional
ideals.

## Main definitions

- `PaperLib.RingTheory.SemistarOperation.toStarOperation`: restriction of a `(semi)star` operation
  `s` (`s.IsSemistar`) to `FractionalIdeal.StarOperation R K`.

## Main results

- `PaperLib.RingTheory.SemistarOperation.coe_toStarOperation_apply`: pointwise formula
  `(s.toStarOperation hs I : Submodule R K) = s (I : Submodule R K)`.
- `PaperLib.RingTheory.SemistarOperation.isFinitary_toStarOperation_of_isNoetherianRing`:
  over a Noetherian domain, `s.toStarOperation hs` is finitary.
- `PaperLib.RingTheory.vSemistarOperation_coe_fractionalIdeal`: on every fractional ideal `I`,
  `vSemistarOperation R K` agrees with `FractionalIdeal.vClosure R K`.
- `PaperLib.RingTheory.tSemistarOperation_coe_fractionalIdeal`: on every fractional ideal `I`,
  `tSemistarOperation R K` agrees with `FractionalIdeal.tStarOperation R K`.

## References

- A. Okabe and R. Matsuda, *Semistar-operations on integral domains*, Math. J. Toyama Univ.
  **17** (1994), 1–21.
- M. Fontana and K. A. Loper, *Nagata rings, Kronecker function rings, and related semistar
  operations*, Comm. Algebra **31** (2003), 4775–4805.
- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972.
-/

public section

open scoped nonZeroDivisors Pointwise

namespace PaperLib.RingTheory

section StarRestriction

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

namespace SemistarOperation

private lemma isFractional_map_of_isSemistar {s : SemistarOperation R K} (hs : s.IsSemistar)
    (I : FractionalIdeal R⁰ K) : IsFractional R⁰ (s (I : Submodule R K)) := by
  obtain ⟨a, ha0, haI⟩ := I.isFractional
  refine ⟨a, ha0, fun y hy ↦ ?_⟩
  have hle : (algebraMap R K a) • (I : Submodule R K) ≤ 1 := by
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨r, hr⟩ := haI w hw
    rw [Algebra.smul_def] at hr
    exact Submodule.mem_one.mpr
      ⟨r, by simpa only [DistribSMul.toLinearMap_apply, smul_eq_mul] using hr⟩
  have hy' : algebraMap R K a • y ∈ s ((algebraMap R K a) • (I : Submodule R K)) := by
    rw [s.map_smul]
    exact Submodule.smul_mem_pointwise_smul y (algebraMap R K a) (s (I : Submodule R K)) hy
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp ((s.mono hle).trans_eq (isSemistar_iff.mp hs) hy')
  rw [smul_eq_mul, ← Algebra.smul_def] at hr
  exact ⟨r, hr⟩

private noncomputable def starOpFun (s : SemistarOperation R K) (hs : s.IsSemistar)
    (I : FractionalIdeal R⁰ K) : FractionalIdeal R⁰ K :=
  ⟨s (I : Submodule R K), isFractional_map_of_isSemistar hs I⟩

/-- Restricting a `(semi)star` operation (`s.IsSemistar`) to `FractionalIdeal R⁰ K` yields a
`FractionalIdeal.StarOperation R K`. -/
noncomputable def toStarOperation (s : SemistarOperation R K) (hs : s.IsSemistar) :
    FractionalIdeal.StarOperation R K where
  toClosureOperator := ClosureOperator.mk' (starOpFun s hs)
    (fun _ _ h ↦ FractionalIdeal.coeToSubmodule_le_coeToSubmodule.mp
      (s.mono (FractionalIdeal.coeToSubmodule_le_coeToSubmodule.mpr h)))
    (fun I ↦ FractionalIdeal.coeToSubmodule_le_coeToSubmodule.mp (s.le_self (I : Submodule R K)))
    (fun I ↦ le_of_eq (Subtype.ext (s.idempotent (I : Submodule R K))))
  map_one' := FractionalIdeal.coeToSubmodule_injective (by
    change s ↑(1 : FractionalIdeal R⁰ K) = ↑(1 : FractionalIdeal R⁰ K)
    rw [FractionalIdeal.coeToSubmodule_one, isSemistar_iff.mp hs])
  map_spanSingleton_mul' x I := FractionalIdeal.coeToSubmodule_injective (by
    change s ((FractionalIdeal.spanSingleton R⁰ x * I : FractionalIdeal R⁰ K) : Submodule R K) =
      ((FractionalIdeal.spanSingleton R⁰ x * starOpFun s hs I : FractionalIdeal R⁰ K) :
        Submodule R K)
    rw [FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_spanSingleton,
      FractionalIdeal.coeToSubmodule_mul,
      FractionalIdeal.coeToSubmodule_spanSingleton, s.map_spanSingleton_mul]
    rfl)

/-- Applying `s.toStarOperation hs` to a fractional ideal `I` agrees pointwise with `s`. -/
@[simp, grind =] theorem coe_toStarOperation_apply (s : SemistarOperation R K)
    (hs : s.IsSemistar) (I : FractionalIdeal R⁰ K) :
    (s.toStarOperation hs I : Submodule R K) = s (I : Submodule R K) := by rfl

/-- Over a Noetherian domain $R$, `s.toStarOperation hs` is finitary. -/
theorem isFinitary_toStarOperation_of_isNoetherianRing [IsNoetherianRing R]
    {s : SemistarOperation R K} (hs : s.IsSemistar) : (s.toStarOperation hs).IsFinitary :=
  FractionalIdeal.StarOperation.isFinitary_of_isNoetherianRing (s.toStarOperation hs)

end SemistarOperation

/-- On every fractional ideal `I`, `vSemistarOperation R K` agrees with `FractionalIdeal.vClosure`.
-/
theorem vSemistarOperation_coe_fractionalIdeal (I : FractionalIdeal R⁰ K) :
    vSemistarOperation R K (I : Submodule R K) =
      ((FractionalIdeal.vClosure R K I : FractionalIdeal R⁰ K) : Submodule R K) := by
  by_cases hI : I = 0
  · rw [hI, FractionalIdeal.coeToSubmodule_zero, SemistarOperation.map_bot,
      FractionalIdeal.vClosure_zero, FractionalIdeal.coeToSubmodule_zero]
  · ext x
    rw [vSemistarOperation_apply, vSemistarFun_def, Submodule.mem_iInf]
    simp only [Submodule.mem_iInf, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.mem_vClosure_iff_forall_le_spanSingleton hI]
    refine forall_congr' fun c ↦ ?_
    rw [Submodule.smul_one_eq_span, ← FractionalIdeal.coeToSubmodule_le_coeToSubmodule,
      FractionalIdeal.coeToSubmodule_spanSingleton, ← FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.coeToSubmodule_spanSingleton]

/-- On every fractional ideal `I`, `tSemistarOperation R K` agrees with
`FractionalIdeal.tStarOperation R K`. -/
theorem tSemistarOperation_coe_fractionalIdeal (I : FractionalIdeal R⁰ K) :
    tSemistarOperation R K (I : Submodule R K) =
      ((FractionalIdeal.tStarOperation R K I : FractionalIdeal R⁰ K) : Submodule R K) := by
  ext x
  rw [tSemistarOperation_def, SemistarOperation.mem_finitary_iff,
    FractionalIdeal.tStarOperation_def, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.StarOperation.mem_finitary_iff]
  constructor
  · rintro ⟨F, hFI, hFFG, hxF⟩
    let J : FractionalIdeal R⁰ K := ⟨F, FractionalIdeal.isFractional_of_le hFI⟩
    refine ⟨J, hFI, hFFG, ?_⟩
    rwa [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.vStarOperation_apply,
      ← FractionalIdeal.vClosure_apply, ← vSemistarOperation_coe_fractionalIdeal]
  · rintro ⟨J, hJI, hJFG, hxJ⟩
    refine ⟨(J : Submodule R K), hJI, hJFG, ?_⟩
    rwa [vSemistarOperation_coe_fractionalIdeal, FractionalIdeal.vClosure_apply,
      FractionalIdeal.mem_coeToSubmodule]

end StarRestriction

end PaperLib.RingTheory
