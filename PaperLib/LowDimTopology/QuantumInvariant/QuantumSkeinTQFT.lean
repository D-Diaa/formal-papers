/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.KnotTheory.TorusSkein.ColoredJones
public import PaperLib.LowDimTopology.GeneralisedTriangulation.VertexLink
public import PaperLib.LowDimTopology.QuantumInvariant.TuraevViro.RacahWigner
public import PaperLib.LowDimTopology.QuantumInvariant.TuraevViro.SixJSystem
public import PaperLib.RepresentationTheory.Character.CharacterVariety.Sl2TraceRing
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.KnotTheory.PDCode.Kauffman

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.QuantumGroups.QuantumInteger.Chebyshev

/-!
# Surface Skein Algebras, Chebyshev–Frobenius Maps, and Reshetikhin–Turaev / Turaev–Viro TQFTs

This module develops the quantum topology bridge from Kauffman bracket surface skein algebras and
colored Jones polynomials to `(2 + 1)`-dimensional Reshetikhin–Turaev surgery invariants and
Turaev–Viro state-sum invariants of compact `3`-manifolds:

1. **Chebyshev–Frobenius homomorphism and classical character-variety specialization**:
   For every unit `q : Rˣ` and integer `N : ℤ`, rescaled Chebyshev polynomials `T_N` of the first
   kind induce an `R`-algebra homomorphism
   `chebyshevFrobeniusHom : TorusSkein R (q ^ (N ^ 2)) →ₐ[R] TorusSkein R q` that is
   `SL₂(ℤ)`-equivariant, functorial under composition, and lands in the center
   `Subalgebra.center R (TorusSkein R q)` whenever `q ^ (2 * N) = 1` (Bonahon–Wong). At `q = 1`,
   `TorusSkein R 1` is canonically `R`-algebra isomorphic to the `SL₂(R)` trace algebra
   `PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R` (Bullock–Przytycki–Sikora).
2. **Colored Jones polynomials and Reshetikhin–Turaev Kirby surgery invariants**:
   From `KnotSkeinPairing` and `framingTwist`, we construct the level-`r` Kirby–Lickorish color
   `kirbyOmega`, the unnormalized surgery bracket `kirbySurgeryBracket`, the `±1`-framed unknot
   Gauss sums `kirbyGaussSumPos` and `kirbyGaussSumNeg`, and the normalized Reshetikhin–Turaev
   surgery invariant `reshetikhinTuraevKnotSurgery`, proving its colored-Jones state expansion,
   `(S¹ × S²)` `0`-surgery evaluation, and Kirby `K1` blow-up/blow-down invariance.
3. **Turaev–Viro `(2 + 1)`-TQFT state sums on `GeneralisedTriangulation n 3`**:
   We define global edge colorings and the state-sum partition function `turaevViroStateSum` on
   `3`-dimensional triangulations, prove functoriality under ring homomorphisms and palette
   equivalences, construct the disjoint union of triangulations with monoidal multiplicativity
   `TV(T₁ ⊔ T₂) = TV(T₁) * TV(T₂)`, specialize to level-`r` quantum `𝔰𝔩₂` at
   `turaevViroRoot r = exp(π i / r)`, and state the Turaev–Viro topological invariance theorem.

## Main declarations

- `PaperLib.QuantumSkein.chebyshevFrobeniusHom`,
  `PaperLib.QuantumSkein.chebyshevFrobeniusHom_mem_center`,
  `PaperLib.QuantumSkein.exists_not_mem_center_chebyshevFrobeniusHom`,
  `PaperLib.QuantumSkein.torusSkeinOneAlgEquivTraceRing`.
- `PaperLib.QuantumSkein.kirbyQuantumDim`, `PaperLib.QuantumSkein.kirbyTotalDimSq`,
  `PaperLib.QuantumSkein.kirbyOmega`, `PaperLib.QuantumSkein.kirbySurgeryBracket`,
  `PaperLib.QuantumSkein.kirbySurgeryBracket_eq_sum_coloredJones`,
  `PaperLib.QuantumSkein.kirbyGaussSumPos`, `PaperLib.QuantumSkein.kirbyGaussSumNeg`,
  `PaperLib.QuantumSkein.reshetikhinTuraevKnotSurgery`.
- `PaperLib.QuantumSkein.tetrahedronGlobalEdge`, `PaperLib.QuantumSkein.turaevViroStateSum`,
  `PaperLib.QuantumSkein.disjointUnionTriangulation`,
  `PaperLib.QuantumSkein.turaevViroStateSum_disjointUnion`,
  `PaperLib.QuantumSkein.turaevViroQuantumDimSq`, `PaperLib.QuantumSkein.turaevViroQuantumSl2`,
  `PaperLib.QuantumSkein.IsClosedThreeManifoldTriangulation`,
  `PaperLib.QuantumSkein.turaevViroQuantumSl2_eq_of_homeomorph`.
-/

public section

open Polynomial Finset KnotTheory LowDimTopology PaperLib TuraevViro

namespace PaperLib.QuantumSkein

/-! ### 1. Chebyshev–Frobenius Homomorphism and Classical Character-Variety Isomorphism -/

section ChebyshevFrobenius

variable (R : Type*) [CommRing R] (q : Rˣ) (N : ℤ)

/-- Underlying `R`-linear map of the Chebyshev–Frobenius homomorphism
`TorusSkein R (q ^ (N ^ 2)) →ₗ[R] TorusSkein R q`, sending `(m, l)_T` to `(N m, N l)_T`. -/
noncomputable def chebyshevFrobeniusLinear :
    TorusSkein R (q ^ (N ^ 2)) →ₗ[R] TorusSkein R q :=
  TorusSkein.liftLinear (R := R) (q := q ^ (N ^ 2))
    (1 : TorusSkein R q)
    (fun m l ↦ TorusSkein.curve R q (N * m) (N * l))
    (fun m l ↦ by rw [mul_neg, mul_neg, TorusSkein.curve_neg])
    (by simp [TorusSkein.emptyLink_eq_one])

@[simp]
theorem chebyshevFrobeniusLinear_one :
    chebyshevFrobeniusLinear R q N 1 = 1 := by
  rw [← TorusSkein.emptyLink_eq_one, chebyshevFrobeniusLinear, TorusSkein.liftLinear_emptyLink]

@[simp]
theorem chebyshevFrobeniusLinear_curve (m l : ℤ) :
    chebyshevFrobeniusLinear R q N (TorusSkein.curve R (q ^ (N ^ 2)) m l) =
      TorusSkein.curve R q (N * m) (N * l) := by
  simp [chebyshevFrobeniusLinear]

theorem chebyshevFrobeniusLinear_map_mul (x y : TorusSkein R (q ^ (N ^ 2))) :
    chebyshevFrobeniusLinear R q N (x * y) =
      chebyshevFrobeniusLinear R q N x * chebyshevFrobeniusLinear R q N y := by
  let lhs : TorusSkein R (q ^ (N ^ 2)) →ₗ[R] TorusSkein R (q ^ (N ^ 2)) →ₗ[R] TorusSkein R q :=
    LinearMap.compr₂ (TorusSkein.mulBilin R (q ^ (N ^ 2))) (chebyshevFrobeniusLinear R q N)
  let rhs : TorusSkein R (q ^ (N ^ 2)) →ₗ[R] TorusSkein R (q ^ (N ^ 2)) →ₗ[R] TorusSkein R q :=
    (TorusSkein.mulBilin R q).comp (chebyshevFrobeniusLinear R q N) |>.compl₂
      (chebyshevFrobeniusLinear R q N)
  suffices h : lhs = rhs from DFunLike.congr_fun (DFunLike.congr_fun h x) y
  apply TorusSkein.linearMap_ext
  · apply TorusSkein.linearMap_ext
    · simp [lhs, rhs, TorusSkein.emptyLink_eq_one, ← TorusSkein.mul_def]
    · intro u v
      simp [lhs, rhs, TorusSkein.emptyLink_eq_one, ← TorusSkein.mul_def]
  · intro m l
    apply TorusSkein.linearMap_ext
    · simp [lhs, rhs, TorusSkein.emptyLink_eq_one, ← TorusSkein.mul_def]
    · intro u v
      simp only [lhs, rhs, LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        ← TorusSkein.mul_def, TorusSkein.curve_mul_curve, map_add,
        chebyshevFrobeniusLinear_curve]
      have hexp1 : (q ^ (N ^ 2)) ^ (m * v - u * l) = q ^ (N * m * (N * v) - N * u * (N * l)) := by
        rw [← zpow_mul]
        congr 1
        ring
      have hexp2 : (q ^ (N ^ 2)) ^ (-(m * v - u * l)) =
          q ^ (-(N * m * (N * v) - N * u * (N * l))) := by
        rw [← zpow_mul]
        congr 1
        ring
      rw [hexp1, hexp2, Units.smul_def, Units.smul_def, map_smul, map_smul, ← Units.smul_def,
        ← Units.smul_def, chebyshevFrobeniusLinear_curve, chebyshevFrobeniusLinear_curve,
        ← mul_add N m u, ← mul_add N l v, ← mul_sub N m u, ← mul_sub N l v]

/-- **Bonahon–Wong Chebyshev–Frobenius Homomorphism** on the torus Kauffman bracket skein algebra:
evaluating the `N`-th rescaled Chebyshev polynomial `Polynomial.Chebyshev.C R N` on curve
generators defines an `R`-algebra homomorphism `TorusSkein R (q ^ (N ^ 2)) →ₐ[R] TorusSkein R q`. -/
noncomputable def chebyshevFrobeniusHom :
    TorusSkein R (q ^ (N ^ 2)) →ₐ[R] TorusSkein R q :=
  AlgHom.ofLinearMap (chebyshevFrobeniusLinear R q N)
    (chebyshevFrobeniusLinear_one R q N)
    (chebyshevFrobeniusLinear_map_mul R q N)

@[simp, grind =]
theorem chebyshevFrobeniusHom_curve (m l : ℤ) :
    chebyshevFrobeniusHom R q N (TorusSkein.curve R (q ^ (N ^ 2)) m l) =
      TorusSkein.curve R q (N * m) (N * l) :=
  chebyshevFrobeniusLinear_curve R q N m l

/-- On every slope `(m, l)`, `chebyshevFrobeniusHom` evaluates the rescaled Chebyshev polynomial
`Polynomial.Chebyshev.C R N` of the first kind at `curve R q m l`. -/
theorem chebyshevFrobeniusHom_eq_aeval_chebyshev_C (m l : ℤ) :
    chebyshevFrobeniusHom R q N (TorusSkein.curve R (q ^ (N ^ 2)) m l) =
      Polynomial.aeval (TorusSkein.curve R q m l) (Polynomial.Chebyshev.C R N) := by
  rw [chebyshevFrobeniusHom_curve, TorusSkein.aeval_chebyshev_C_curve]

/-- `SL₂(ℤ)` mapping-class-group equivariance of `chebyshevFrobeniusHom`. -/
theorem chebyshevFrobeniusHom_sl2Act (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x : TorusSkein R (q ^ (N ^ 2))) :
    chebyshevFrobeniusHom R q N (TorusSkein.sl2Act R (q ^ (N ^ 2)) γ x) =
      TorusSkein.sl2Act R q γ (chebyshevFrobeniusHom R q N x) := by
  revert x
  suffices h : (chebyshevFrobeniusHom R q N).comp (TorusSkein.sl2AlgHom R (q ^ (N ^ 2)) γ) =
      (TorusSkein.sl2AlgHom R q γ).comp (chebyshevFrobeniusHom R q N) by
    intro x
    change chebyshevFrobeniusHom R q N (TorusSkein.sl2AlgHom R (q ^ (N ^ 2)) γ x) =
      TorusSkein.sl2AlgHom R q γ (chebyshevFrobeniusHom R q N x)
    exact DFunLike.congr_fun h x
  apply TorusSkein.algHom_ext
  intro m l
  simp only [AlgHom.comp_apply, TorusSkein.sl2AlgHom_curve, chebyshevFrobeniusHom_curve]
  congr 1 <;> ring

/-- **Bonahon–Wong Central Image Theorem** for `TorusSkein`: when `q ^ (2 * N) = 1`, the image of
`chebyshevFrobeniusHom R q N` lies inside the center `Subalgebra.center R (TorusSkein R q)`. -/
theorem chebyshevFrobeniusHom_mem_center (hq : q ^ (2 * N) = 1)
    (x : TorusSkein R (q ^ (N ^ 2))) :
    chebyshevFrobeniusHom R q N x ∈ Subalgebra.center R (TorusSkein R q) := by
  have hcurve_comm : ∀ m l u v : ℤ,
      TorusSkein.curve R q u v * TorusSkein.curve R q (N * m) (N * l) =
        TorusSkein.curve R q (N * m) (N * l) * TorusSkein.curve R q u v := by
    intro m l u v
    rw [TorusSkein.curve_mul_curve, TorusSkein.curve_mul_curve]
    set k : ℤ := m * v - u * l
    have hexp_lhs : u * (N * l) - N * m * v = -(N * k) := by simp [k]; ring
    have hexp_rhs : N * m * v - u * (N * l) = N * k := by simp [k]; ring
    have hpow_eq : q ^ (-(N * k)) = q ^ (N * k) := by
      have hsq : q ^ (2 * (N * k)) = 1 := by
        rw [show 2 * (N * k) = (2 * N) * k by ring, zpow_mul, hq, one_zpow]
      calc q ^ (-(N * k))
          = q ^ (-(N * k)) * q ^ (2 * (N * k)) := by rw [hsq, mul_one]
        _ = q ^ (-(N * k) + 2 * (N * k)) := (zpow_add _ _ _).symm
        _ = q ^ (N * k) := by congr 1; ring
    have hneg_curve : TorusSkein.curve R q (u - N * m) (v - N * l) =
        TorusSkein.curve R q (N * m - u) (N * l - v) := by
      rw [← TorusSkein.curve_neg R q (u - N * m) (v - N * l)]
      congr 1 <;> ring
    rw [hexp_lhs, hexp_rhs, neg_neg, hpow_eq, add_comm u (N * m), add_comm v (N * l), hneg_curve]
  have hmem_curve : ∀ m l : ℤ,
      TorusSkein.curve R q (N * m) (N * l) ∈ Subalgebra.center R (TorusSkein R q) := by
    intro m l
    rw [Subalgebra.mem_center_iff]
    intro y
    let L₁ : TorusSkein R q →ₗ[R] TorusSkein R q :=
      (TorusSkein.mulBilin R q).flip (TorusSkein.curve R q (N * m) (N * l))
    let L₂ : TorusSkein R q →ₗ[R] TorusSkein R q :=
      TorusSkein.mulBilin R q (TorusSkein.curve R q (N * m) (N * l))
    have hL : L₁ = L₂ := by
      apply TorusSkein.linearMap_ext
      · simp [L₁, L₂, TorusSkein.emptyLink_eq_one]
      · intro u v
        simpa [L₁, L₂, ← TorusSkein.mul_def] using hcurve_comm m l u v
    exact DFunLike.congr_fun hL y
  let S_pre : Submodule R (TorusSkein R (q ^ (N ^ 2))) :=
    (Subalgebra.center R (TorusSkein R q)).toSubmodule.comap
      (chebyshevFrobeniusHom R q N).toLinearMap
  change x ∈ S_pre
  have htop : S_pre = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨c, rfl⟩ := (TorusSkein.ofQuotient R (q ^ (N ^ 2))).surjective z
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change TorusSkein.mkQ R (q ^ (N ^ 2)) f ∈ S_pre
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | single p r =>
      have hsr : Finsupp.single p r = r • Finsupp.single p (1 : R) := by simp
      rw [hsr, map_smul]
      refine Submodule.smul_mem _ r ?_
      cases p with
      | inl u =>
        cases u
        rw [← TorusSkein.emptyLink_def, TorusSkein.emptyLink_eq_one]
        change chebyshevFrobeniusHom R q N 1 ∈ Subalgebra.center R (TorusSkein R q)
        rw [map_one]
        exact Subalgebra.one_mem _
      | inr ml =>
        rw [← TorusSkein.curve_def]
        change chebyshevFrobeniusHom R q N (TorusSkein.curve R (q ^ (N ^ 2)) ml.1 ml.2) ∈
          Subalgebra.center R (TorusSkein R q)
        rw [chebyshevFrobeniusHom_curve]
        exact hmem_curve ml.1 ml.2
  rw [htop]
  exact Submodule.mem_top

/-- Sharpness witness for `chebyshevFrobeniusHom_mem_center`: dropping the root-of-unity condition
`q ^ (2 * N) = 1` fails over `ℚ` at `q = 2` and `N = 1`, where `chebyshevFrobeniusHom ℚ 2 1` sends
the meridian outside the center of `TorusSkein ℚ 2`. -/
theorem exists_not_mem_center_chebyshevFrobeniusHom :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    q ^ (2 * (1 : ℤ)) ≠ 1 ∧
      chebyshevFrobeniusHom ℚ q 1 (TorusSkein.meridian ℚ (q ^ ((1 : ℤ) ^ 2))) ∉
        Subalgebra.center ℚ (TorusSkein ℚ q) := by
  intro q
  refine ⟨?_, ?_⟩
  · intro h
    have hval := congrArg Units.val h
    norm_num [q] at hval
  · intro hmem
    rw [Subalgebra.mem_center_iff] at hmem
    have hcomm := hmem (TorusSkein.longitude ℚ q)
    rw [TorusSkein.meridian_def, chebyshevFrobeniusHom_curve, one_mul, one_mul,
      TorusSkein.longitude_def, TorusSkein.curve_mul_curve, TorusSkein.curve_mul_curve] at hcomm
    let φ : TorusSkein ℚ q →ₗ[ℚ] ℚ :=
      TorusSkein.liftLinear (R := ℚ) (q := q) 0
        (fun m l ↦ if (m = 1 ∧ l = 1) ∨ (m = -1 ∧ l = -1) then 1 else 0)
        (fun m l ↦ by split_ifs <;> first | rfl | omega)
        (by simp)
    have hval := congrArg φ hcomm
    simp only [map_add, map_smul, φ, TorusSkein.liftLinear_curve, Units.smul_def,
      smul_eq_mul] at hval
    norm_num [q] at hval

/-- **Bullock–Przytycki–Sikora Classical Torus Skein Isomorphism**: at `q = 1`, the Kauffman
bracket torus skein algebra `TorusSkein R 1` is canonically isomorphic as a commutative `R`-algebra
to `PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R`. -/
noncomputable def torusSkeinOneAlgEquivTraceRing :
    TorusSkein R 1 ≃ₐ[R] PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R := by
  let toFunLinear : TorusSkein R 1 →ₗ[R]
      PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R :=
    TorusSkein.liftLinear (R := R) (q := 1)
      (1 : PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R)
      (fun m l ↦ PaperLib.CharacterVariety.trGen (Multiplicative.ofAdd (m, l)))
      (fun m l ↦ by
        have hinv : Multiplicative.ofAdd (-m, -l) = (Multiplicative.ofAdd (m, l))⁻¹ := rfl
        rw [hinv, PaperLib.CharacterVariety.trGen_inv])
      (by
        have hone : Multiplicative.ofAdd ((0 : ℤ), (0 : ℤ)) = 1 := rfl
        rw [hone, PaperLib.CharacterVariety.trGen_one, Algebra.smul_def, map_ofNat, mul_one])
  have hmul : ∀ x y : TorusSkein R 1, toFunLinear (x * y) = toFunLinear x * toFunLinear y := by
    let lhs : TorusSkein R 1 →ₗ[R] TorusSkein R 1 →ₗ[R]
        PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R :=
      LinearMap.compr₂ (TorusSkein.mulBilin R 1) toFunLinear
    let rhs : TorusSkein R 1 →ₗ[R] TorusSkein R 1 →ₗ[R]
        PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R :=
      (LinearMap.mul R (PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R)).comp
          toFunLinear
        |>.compl₂ toFunLinear
    suffices h : lhs = rhs from fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun h x) y
    apply TorusSkein.linearMap_ext
    · apply TorusSkein.linearMap_ext
      · simp [lhs, rhs, toFunLinear]
      · intro u v; simp [lhs, rhs, toFunLinear]
    · intro m l
      apply TorusSkein.linearMap_ext
      · simp [lhs, rhs, toFunLinear]
      · intro u v
        simp only [lhs, rhs, LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
          LinearMap.mul_apply', ← TorusSkein.mul_def, TorusSkein.curve_mul_curve, one_zpow,
          one_smul, map_add, toFunLinear, TorusSkein.liftLinear_curve,
          PaperLib.CharacterVariety.trGen_mul]
        rfl
  let toAlg : TorusSkein R 1 →ₐ[R]
      PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R :=
    AlgHom.ofLinearMap toFunLinear
      (by simp [toFunLinear, ← TorusSkein.emptyLink_eq_one]) hmul
  have hcomm_one : ∀ x y : TorusSkein R 1, x * y = y * x := by
    have hflip : TorusSkein.mulBilin R 1 = (TorusSkein.mulBilin R 1).flip :=
      TorusSkein.linearMap_ext
        (TorusSkein.linearMap_ext (by simp) fun u v ↦ by simp)
        fun m l ↦ TorusSkein.linearMap_ext (by simp) fun u v ↦ by
          simp only [LinearMap.flip_apply, ← TorusSkein.mul_def, TorusSkein.curve_mul_curve,
            one_zpow, one_smul, add_comm m u, add_comm l v]
          rw [← TorusSkein.curve_neg R 1 (u - m) (v - l)]
          congr 2 <;> ring
    exact fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hflip x) y
  let _ : CommRing (TorusSkein R 1) := { TorusSkein.instRing R 1 with mul_comm := hcomm_one }
  let invAlg : PaperLib.CharacterVariety.TraceRing (Multiplicative (ℤ × ℤ)) R →ₐ[R]
      TorusSkein R 1 :=
    PaperLib.CharacterVariety.TraceRing.liftAlg (A := R)
      (fun g : Multiplicative (ℤ × ℤ) ↦ TorusSkein.curve R 1 g.toAdd.1 g.toAdd.2)
      (by simp [TorusSkein.emptyLink_eq_one, Algebra.smul_def, map_ofNat])
      (fun g₁ g₂ ↦ by
        simp [TorusSkein.curve_mul_curve, ← sub_eq_add_neg])
  refine AlgEquiv.ofAlgHom toAlg invAlg ?_ ?_
  · apply PaperLib.CharacterVariety.TraceRing.algHom_ext
    intro g
    simp [toAlg, invAlg, toFunLinear]
  · apply TorusSkein.algHom_ext
    intro m l
    simp [toAlg, invAlg, toFunLinear]

end ChebyshevFrobenius

/-! ### 2. Colored Jones Polynomials and Reshetikhin–Turaev Kirby Surgery Invariants -/

section ReshetikhinTuraev

variable (R : Type*) [CommRing R] (q : Rˣ)

/-- Quantum dimension `Δ_k(q) = (-1)^k [k + 1]_{q²}` of the `(k + 1)`-dimensional irreducible
representation in the Kauffman bracket skein normalization, realized as `(unknotPairing R q)`'s
colored Jones evaluation at `k + 1`. -/
noncomputable def kirbyQuantumDim (k : ℕ) : R :=
  (unknotPairing R q).coloredJones ((k : ℤ) + 1)

theorem kirbyQuantumDim_def (k : ℕ) :
    kirbyQuantumDim R q k = (unknotPairing R q).coloredJones ((k : ℤ) + 1) := by
  rfl

@[simp, grind =]
theorem kirbyQuantumDim_zero : kirbyQuantumDim R q 0 = 1 := by
  simp [kirbyQuantumDim_def]

theorem kirbyQuantumDim_one :
    kirbyQuantumDim R q 1 = -(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) := by
  rw [kirbyQuantumDim_def, coloredJones_unknotPairing]
  norm_num [Polynomial.Chebyshev.S_one]

/-- Squared total quantum dimension `𝒟_r² = ∑_{k=0}^{r-2} Δ_k(q)²` at level `r`. -/
noncomputable def kirbyTotalDimSq (r : ℕ) : R :=
  ∑ k ∈ Finset.range (r - 1), kirbyQuantumDim R q k ^ 2

theorem kirbyTotalDimSq_def (r : ℕ) :
    kirbyTotalDimSq R q r = ∑ k ∈ Finset.range (r - 1), kirbyQuantumDim R q k ^ 2 := by
  rfl

/-- Level-`r` **Kirby–Lickorish surgery element** `Ω_r = ∑_{k=0}^{r-2} Δ_k(q) S_k(X)` in the
solid-torus skein algebra `R[X]`. -/
noncomputable def kirbyOmega (r : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (r - 1), kirbyQuantumDim R q k • Polynomial.Chebyshev.S R k

theorem kirbyOmega_def (r : ℕ) :
    kirbyOmega R q r =
      ∑ k ∈ Finset.range (r - 1), kirbyQuantumDim R q k • Polynomial.Chebyshev.S R k := by
  rfl

/-- Unnormalized Lickorish–Reshetikhin–Turaev Kirby surgery bracket `⟨K(f), Ω_r⟩` of a framed knot
skein pairing `K` with integer surgery framing `f ∈ ℤ` at level `r`. -/
noncomputable def kirbySurgeryBracket {M_K : Type*} [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K] (r : ℕ) (K : KnotSkeinPairing R q M_K) (f : ℤ) : R :=
  K.pair K.emptyLink (framingTwist R q f (kirbyOmega R q r))

theorem kirbySurgeryBracket_def {M_K : Type*} [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K] (r : ℕ) (K : KnotSkeinPairing R q M_K) (f : ℤ) :
    kirbySurgeryBracket R q r K f =
      K.pair K.emptyLink (framingTwist R q f (kirbyOmega R q r)) := by
  rfl

/-- Explicit expansion of `kirbySurgeryBracket` as a finite state sum of colored Jones evaluations
weighted by quantum dimensions and quadratic framing twists `(-q)^{f (k(k+2))}`. -/
theorem kirbySurgeryBracket_eq_sum_coloredJones {M_K : Type*} [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K] (r : ℕ) (K : KnotSkeinPairing R q M_K) (f : ℤ) :
    kirbySurgeryBracket R q r K f =
      ∑ k ∈ Finset.range (r - 1),
        kirbyQuantumDim R q k *
          (((-q) ^ (f * (((k : ℤ) + 1) ^ 2 - 1)) : Rˣ) : R) *
          K.coloredJones ((k : ℤ) + 1) := by
  rw [kirbySurgeryBracket_def, kirbyOmega_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htw : framingTwist R q f (Polynomial.Chebyshev.S R k) =
      ((-q) ^ (f * (((k : ℤ) + 1) ^ 2 - 1)) : Rˣ) •
        Polynomial.Chebyshev.S R (((k : ℤ) + 1) - 1) := by
    simpa [add_sub_cancel_right] using framingTwist_chebyshev_S R q f ((k : ℤ) + 1)
  rw [LinearMap.map_smul, LinearMap.map_smul, htw, Units.smul_def, LinearMap.map_smul,
    smul_eq_mul, smul_eq_mul, ← K.coloredJones_def ((k : ℤ) + 1), ← mul_assoc]

/-- Positive Kirby Gauss sum `κ_+(q, r) = ⟨U_{+1}, Ω_r⟩` of the `+1`-framed unknot. -/
noncomputable def kirbyGaussSumPos (r : ℕ) : R :=
  kirbySurgeryBracket R q r (unknotPairing R q) 1

/-- Negative Kirby Gauss sum `κ_-(q, r) = ⟨U_{-1}, Ω_r⟩` of the `-1`-framed unknot. -/
noncomputable def kirbyGaussSumNeg (r : ℕ) : R :=
  kirbySurgeryBracket R q r (unknotPairing R q) (-1)

/-- Zero-framed surgery on the unknot (`S¹ × S²`) evaluates `kirbySurgeryBracket` to the squared
total quantum dimension `𝒟_r² = ∑_{k=0}^{r-2} Δ_k(q)²`. -/
theorem kirbySurgeryBracket_unknot_zero (r : ℕ) :
    kirbySurgeryBracket R q r (unknotPairing R q) 0 = kirbyTotalDimSq R q r := by
  rw [kirbySurgeryBracket_eq_sum_coloredJones, kirbyTotalDimSq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [kirbyQuantumDim_def, sq]

/-- Normalized **Reshetikhin–Turaev `3`-manifold invariant** of integer `f`-surgery on a knot `K`
over a field `F`, normalized by the `±1`-unknot Gauss sums so that `±1`-surgery on the unknot
(`S³`) evaluates to `1`. -/
noncomputable def reshetikhinTuraevKnotSurgery {F : Type*} [Field F] (q : Fˣ) (r : ℕ)
    {M_K : Type*} [AddCommGroup M_K] [Module F M_K] [Module (TorusSkein F q)ᵐᵒᵖ M_K]
    (K : KnotSkeinPairing F q M_K) (f : ℤ) : F :=
  if 0 < f then kirbySurgeryBracket F q r K f / kirbyGaussSumPos F q r
  else if f < 0 then kirbySurgeryBracket F q r K f / kirbyGaussSumNeg F q r
  else kirbySurgeryBracket F q r K 0

/-- Kirby `K1` blow-down normalization (`+1`-framed unknot): whenever `κ_+(q, r) ≠ 0`,
`+1`-surgery on the unknot (`S³`) has Reshetikhin–Turaev invariant `1`. -/
theorem reshetikhinTuraevKnotSurgery_unknot_one {F : Type*} [Field F] (q : Fˣ) (r : ℕ)
    (hκ : kirbyGaussSumPos F q r ≠ 0) :
    reshetikhinTuraevKnotSurgery q r (unknotPairing F q) 1 = 1 := by
  rw [reshetikhinTuraevKnotSurgery, ite_eq_left (by decide : (0 : ℤ) < 1), ← kirbyGaussSumPos,
    div_self hκ]

/-- Kirby `K1` blow-down normalization (`-1`-framed unknot): whenever `κ_-(q, r) ≠ 0`,
`-1`-surgery on the unknot (`S³`) has Reshetikhin–Turaev invariant `1`. -/
theorem reshetikhinTuraevKnotSurgery_unknot_neg_one {F : Type*} [Field F] (q : Fˣ) (r : ℕ)
    (hκ : kirbyGaussSumNeg F q r ≠ 0) :
    reshetikhinTuraevKnotSurgery q r (unknotPairing F q) (-1) = 1 := by
  rw [reshetikhinTuraevKnotSurgery, ite_eq_right (by decide : ¬ (0 : ℤ) < -1),
    ite_eq_left (by decide : (-1 : ℤ) < 0), ← kirbyGaussSumNeg, div_self hκ]

/-- Invariance of `reshetikhinTuraevKnotSurgery` under unit rescalings of the skein pairing. -/
theorem reshetikhinTuraevKnotSurgery_rescale {F : Type*} [Field F] (q : Fˣ) (r : ℕ)
    {M_K : Type*} [AddCommGroup M_K] [Module F M_K] [Module (TorusSkein F q)ᵐᵒᵖ M_K]
    [SMulCommClass F (TorusSkein F q)ᵐᵒᵖ M_K]
    (K : KnotSkeinPairing F q M_K) (u : Fˣ) (f : ℤ) :
    reshetikhinTuraevKnotSurgery q r (K.rescale u) f =
      reshetikhinTuraevKnotSurgery q r K f := by
  have hbr : ∀ m : ℤ,
      kirbySurgeryBracket F q r (K.rescale u) m = kirbySurgeryBracket F q r K m := by
    intro m
    simp only [kirbySurgeryBracket_eq_sum_coloredJones, K.coloredJones_rescale u]
  simp [reshetikhinTuraevKnotSurgery, hbr]

end ReshetikhinTuraev

/-! ### 3. Turaev–Viro State-Sum `(2 + 1)`-TQFT on `3`-Manifold Triangulations -/

section TuraevViroStateSum

/-- Standard two-element vertex sets `{0,1}, {1,2}, {0,2}, {2,3}, {0,3}, {1,3}` of the six edges
of a `3`-simplex in the Turaev–Viro column-opposite indexing. -/
def tetrahedralEdgeVertices : Fin 6 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}
  | 3 => {2, 3}
  | 4 => {0, 3}
  | 5 => {1, 3}

theorem card_tetrahedralEdgeVertices (a : Fin 6) :
    (tetrahedralEdgeVertices a).card = 2 := by
  fin_cases a <;> decide

theorem tetrahedralEdgeVertices_injective : Function.Injective tetrahedralEdgeVertices := by
  decide

/-- The `1`-subsimplex `(s, e_a)` inside tetrahedron `s : Fin n` corresponding to local edge
index `a : Fin 6`. -/
def tetrahedronSubsimplex (n : ℕ) (s : Fin n) (a : Fin 6) : Subsimplex n 3 1 :=
  ⟨s, tetrahedralEdgeVertices a, card_tetrahedralEdgeVertices a⟩

/-- Global edge class in `T.Face 1` of local edge `a : Fin 6` of tetrahedron `s : Fin n`. -/
def tetrahedronGlobalEdge {n : ℕ} (T : GeneralisedTriangulation n 3) (s : Fin n) (a : Fin 6) :
    T.Face 1 :=
  Quotient.mk (T.faceSetoid 1) (tetrahedronSubsimplex n s a)

/-- Scoped classical decidable equality on `T.Face k` enabling finite colour-space sums
`∑ φ : T.Face 1 → C, ...` within `PaperLib.QuantumSkein`. -/
noncomputable scoped instance instDecidableEqFace {n d : ℕ}
    (T : GeneralisedTriangulation n d) (k : ℕ) : DecidableEq (T.Face k) :=
  Classical.decEq _

/-- **Turaev–Viro State-Sum Partition Function** of a `3`-dimensional generalised triangulation
`T : GeneralisedTriangulation n 3` with palette `C`, edge weight `w : C → R`, tetrahedral `6j`
tensor `G : C^6 → R`, and per-vertex normalization factor `invDimSq : R` (`𝒟⁻²`). -/
noncomputable def turaevViroStateSum {C R : Type*} [Fintype C] [CommSemiring R]
    (w : C → R) (G : C → C → C → C → C → C → R) (invDimSq : R)
    {n : ℕ} (T : GeneralisedTriangulation n 3) : R :=
  invDimSq ^ T.faceNumber 0 *
    ∑ φ : T.Face 1 → C,
      (∏ e : T.Face 1, w (φ e)) *
        ∏ s : Fin n, TuraevViro.applySixTuple G (fun a ↦ φ (tetrahedronGlobalEdge T s a))

theorem turaevViroStateSum_def {C R : Type*} [Fintype C] [CommSemiring R]
    (w : C → R) (G : C → C → C → C → C → C → R) (invDimSq : R)
    {n : ℕ} (T : GeneralisedTriangulation n 3) :
    turaevViroStateSum w G invDimSq T =
      invDimSq ^ T.faceNumber 0 *
        ∑ φ : T.Face 1 → C,
          (∏ e : T.Face 1, w (φ e)) *
            ∏ s : Fin n, TuraevViro.applySixTuple G (fun a ↦ φ (tetrahedronGlobalEdge T s a)) := by
  rfl

/-- Empty `3`-dimensional triangulation (`0` tetrahedra), representing the empty closed
`3`-manifold `∅`. -/
def emptyThreeTriangulation : GeneralisedTriangulation 0 3 where
  gluing s := Fin.elim0 s
  symm' s := Fin.elim0 s
  ne_self' s := Fin.elim0 s

/-- On a `0`-tetrahedron triangulation, the Turaev–Viro state sum evaluates to `1` (`TQFT` unit
law `Z(∅) = 1`). -/
@[simp, grind =]
theorem turaevViroStateSum_empty {C R : Type*} [Fintype C] [CommSemiring R]
    (w : C → R) (G : C → C → C → C → C → C → R) (invDimSq : R)
    (T : GeneralisedTriangulation 0 3) :
    turaevViroStateSum w G invDimSq T = 1 := by
  have hempty0 : IsEmpty (Subsimplex 0 3 0) := ⟨fun x ↦ Fin.elim0 x.simplex⟩
  have hempty1 : IsEmpty (Subsimplex 0 3 1) := ⟨fun x ↦ Fin.elim0 x.simplex⟩
  have _ : IsEmpty (T.Face 0) := ⟨fun q ↦ Quotient.inductionOn q fun x ↦ hempty0.false x⟩
  have _ : IsEmpty (T.Face 1) := ⟨fun q ↦ Quotient.inductionOn q fun x ↦ hempty1.false x⟩
  have hf0 : T.faceNumber 0 = 0 := Fintype.card_eq_zero
  rw [turaevViroStateSum_def, hf0, pow_zero, one_mul]
  let _ : Unique (T.Face 1 → C) := Pi.uniqueOfIsEmpty _
  rw [Finset.univ_unique (α := T.Face 1 → C), Finset.sum_singleton]
  simp

/-- Ring-homomorphism functoriality of `turaevViroStateSum`. -/
theorem turaevViroStateSum_map {C R S : Type*} [Fintype C] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (w : C → R) (G : C → C → C → C → C → C → R) (invDimSq : R)
    {n : ℕ} (T : GeneralisedTriangulation n 3) :
    f (turaevViroStateSum w G invDimSq T) =
      turaevViroStateSum (fun c ↦ f (w c))
        (fun i j k l m p ↦ f (G i j k l m p)) (f invDimSq) T := by
  simp [turaevViroStateSum_def, map_mul, map_pow, map_sum, map_prod, TuraevViro.applySixTuple_def]

/-- Palette-bijection invariance of `turaevViroStateSum`. -/
theorem turaevViroStateSum_compEquiv {C C' R : Type*} [Fintype C] [Fintype C'] [CommSemiring R]
    (e : C' ≃ C) (w : C → R) (G : C → C → C → C → C → C → R) (invDimSq : R)
    {n : ℕ} (T : GeneralisedTriangulation n 3) :
    turaevViroStateSum (fun c ↦ w (e c))
        (fun i j k l m p ↦ G (e i) (e j) (e k) (e l) (e m) (e p)) invDimSq T =
      turaevViroStateSum w G invDimSq T := by
  rw [turaevViroStateSum_def, turaevViroStateSum_def]
  congr 1
  rw [← Equiv.sum_comp ((Equiv.refl (T.Face 1)).arrowCongr e)]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  simp [Equiv.arrowCongr_apply, TuraevViro.applySixTuple_def]

/-- Disjoint union `T₁ ⊔ T₂ : GeneralisedTriangulation (n₁ + n₂) d` of two generalised
triangulations, placing the simplices of `T₁` and `T₂` along `finSumFinEquiv`. -/
def disjointUnionTriangulation {n₁ n₂ d : ℕ}
    (T₁ : GeneralisedTriangulation n₁ d) (T₂ : GeneralisedTriangulation n₂ d) :
    GeneralisedTriangulation (n₁ + n₂) d where
  gluing s f :=
    match finSumFinEquiv.symm s with
    | Sum.inl s₁ =>
      (T₁.gluing s₁ f).map fun g ↦ ⟨finSumFinEquiv (Sum.inl g.simplex), g.perm⟩
    | Sum.inr s₂ =>
      (T₂.gluing s₂ f).map fun g ↦ ⟨finSumFinEquiv (Sum.inr g.simplex), g.perm⟩
  symm' s f g hg := by
    cases hs : finSumFinEquiv.symm s with
    | inl s₁ =>
      simp only [hs, Option.map_eq_some_iff] at hg
      obtain ⟨g₁, hg₁, rfl⟩ := hg
      have hsym := T₁.symm' s₁ f g₁ hg₁
      have hs_eq : finSumFinEquiv (Sum.inl s₁ : Fin n₁ ⊕ Fin n₂) = s := by
        rw [← hs, finSumFinEquiv.apply_symm_apply]
      dsimp only
      rw [finSumFinEquiv.symm_apply_apply]
      dsimp only
      rw [hsym, Option.map_some, hs_eq]
    | inr s₂ =>
      simp only [hs, Option.map_eq_some_iff] at hg
      obtain ⟨g₂, hg₂, rfl⟩ := hg
      have hsym := T₂.symm' s₂ f g₂ hg₂
      have hs_eq : finSumFinEquiv (Sum.inr s₂ : Fin n₁ ⊕ Fin n₂) = s := by
        rw [← hs, finSumFinEquiv.apply_symm_apply]
      dsimp only
      rw [finSumFinEquiv.symm_apply_apply]
      dsimp only
      rw [hsym, Option.map_some, hs_eq]
  ne_self' s f g hg := by
    cases hs : finSumFinEquiv.symm s with
    | inl s₁ =>
      simp only [hs, Option.map_eq_some_iff] at hg
      obtain ⟨g₁, hg₁, rfl⟩ := hg
      have hne := T₁.ne_self' s₁ f g₁ hg₁
      intro hself
      apply hne
      have h1 : finSumFinEquiv (Sum.inl g₁.simplex : Fin n₁ ⊕ Fin n₂) = s ∧ g₁.perm f = f := by
        simpa [Prod.ext_iff] using hself
      have h2 : (Sum.inl g₁.simplex : Fin n₁ ⊕ Fin n₂) = Sum.inl s₁ := by
        rw [← finSumFinEquiv.symm_apply_apply (Sum.inl g₁.simplex : Fin n₁ ⊕ Fin n₂), h1.1, hs]
      exact Prod.ext (Sum.inl.inj h2) h1.2
    | inr s₂ =>
      simp only [hs, Option.map_eq_some_iff] at hg
      obtain ⟨g₂, hg₂, rfl⟩ := hg
      have hne := T₂.ne_self' s₂ f g₂ hg₂
      intro hself
      apply hne
      have h1 : finSumFinEquiv (Sum.inr g₂.simplex : Fin n₁ ⊕ Fin n₂) = s ∧ g₂.perm f = f := by
        simpa [Prod.ext_iff] using hself
      have h2 : (Sum.inr g₂.simplex : Fin n₁ ⊕ Fin n₂) = Sum.inr s₂ := by
        rw [← finSumFinEquiv.symm_apply_apply (Sum.inr g₂.simplex : Fin n₁ ⊕ Fin n₂), h1.1, hs]
      exact Prod.ext (Sum.inr.inj h2) h1.2

private def subsimplexSumEquiv {n₁ n₂ d k : ℕ} :
    Subsimplex n₁ d k ⊕ Subsimplex n₂ d k ≃ Subsimplex (n₁ + n₂) d k where
  toFun
    | Sum.inl a => ⟨finSumFinEquiv (Sum.inl a.simplex), a.vertices, a.card_eq⟩
    | Sum.inr b => ⟨finSumFinEquiv (Sum.inr b.simplex), b.vertices, b.card_eq⟩
  invFun c :=
    match finSumFinEquiv.symm c.simplex with
    | Sum.inl s₁ => Sum.inl ⟨s₁, c.vertices, c.card_eq⟩
    | Sum.inr s₂ => Sum.inr ⟨s₂, c.vertices, c.card_eq⟩
  left_inv
    | Sum.inl a => by simp
    | Sum.inr b => by simp
  right_inv := fun ⟨s, v, hc⟩ ↦ by
    dsimp only
    rcases hs : finSumFinEquiv.symm s with s₁ | s₂ <;>
    · dsimp only
      rw [← hs, finSumFinEquiv.apply_symm_apply]

private theorem faceStep_disjointUnion_iff {n₁ n₂ d k : ℕ}
    (T₁ : GeneralisedTriangulation n₁ d) (T₂ : GeneralisedTriangulation n₂ d)
    (x y : Subsimplex n₁ d k ⊕ Subsimplex n₂ d k) :
    (disjointUnionTriangulation T₁ T₂).FaceStep k (subsimplexSumEquiv x) (subsimplexSumEquiv y) ↔
      match x, y with
      | Sum.inl a₁, Sum.inl b₁ => T₁.FaceStep k a₁ b₁
      | Sum.inr a₂, Sum.inr b₂ => T₂.FaceStep k a₂ b₂
      | _, _ => False := by
  cases x with
  | inl a₁ =>
    cases y with
    | inl b₁ =>
      constructor
      · rintro ⟨f, g, hg, hfa, hb⟩
        dsimp only [subsimplexSumEquiv, Equiv.coe_fn_mk, disjointUnionTriangulation] at hg hfa hb
        rw [finSumFinEquiv.symm_apply_apply] at hg
        dsimp only at hg
        rw [Option.map_eq_some_iff] at hg
        obtain ⟨g₁, hg₁, rfl⟩ := hg
        have hb_s : b₁.simplex = g₁.simplex :=
          Sum.inl.inj (finSumFinEquiv.injective (congrArg Subsimplex.simplex hb))
        have hb_v : b₁.vertices = a₁.vertices.map g₁.perm.toEmbedding :=
          congrArg Subsimplex.vertices hb
        refine ⟨f, g₁, hg₁, hfa, ?_⟩
        cases b₁; congr
      · rintro ⟨f, g₁, hg₁, hfa, rfl⟩
        refine ⟨f, ⟨finSumFinEquiv (Sum.inl g₁.simplex), g₁.perm⟩, ?_, hfa, rfl⟩
        dsimp only [subsimplexSumEquiv, Equiv.coe_fn_mk, disjointUnionTriangulation]
        rw [finSumFinEquiv.symm_apply_apply]
        dsimp only
        rw [Option.map_eq_some_iff]
        exact ⟨g₁, hg₁, rfl⟩
    | inr b₂ =>
      simp only [iff_false]
      rintro ⟨f, g, hg, -, hb⟩
      dsimp only [subsimplexSumEquiv, Equiv.coe_fn_mk, disjointUnionTriangulation] at hg hb
      rw [finSumFinEquiv.symm_apply_apply] at hg
      dsimp only at hg
      rw [Option.map_eq_some_iff] at hg
      obtain ⟨g₁, -, rfl⟩ := hg
      exact nomatch finSumFinEquiv.injective (congrArg Subsimplex.simplex hb)
  | inr a₂ =>
    cases y with
    | inl b₁ =>
      simp only [iff_false]
      rintro ⟨f, g, hg, -, hb⟩
      dsimp only [subsimplexSumEquiv, Equiv.coe_fn_mk, disjointUnionTriangulation] at hg hb
      rw [finSumFinEquiv.symm_apply_apply] at hg
      dsimp only at hg
      rw [Option.map_eq_some_iff] at hg
      obtain ⟨g₂, -, rfl⟩ := hg
      exact nomatch finSumFinEquiv.injective (congrArg Subsimplex.simplex hb)
    | inr b₂ =>
      constructor
      · rintro ⟨f, g, hg, hfa, hb⟩
        dsimp only [subsimplexSumEquiv, Equiv.coe_fn_mk, disjointUnionTriangulation] at hg hfa hb
        rw [finSumFinEquiv.symm_apply_apply] at hg
        dsimp only at hg
        rw [Option.map_eq_some_iff] at hg
        obtain ⟨g₂, hg₂, rfl⟩ := hg
        have hb_s : b₂.simplex = g₂.simplex :=
          Sum.inr.inj (finSumFinEquiv.injective (congrArg Subsimplex.simplex hb))
        have hb_v : b₂.vertices = a₂.vertices.map g₂.perm.toEmbedding :=
          congrArg Subsimplex.vertices hb
        refine ⟨f, g₂, hg₂, hfa, ?_⟩
        cases b₂; congr
      · rintro ⟨f, g₂, hg₂, hfa, rfl⟩
        refine ⟨f, ⟨finSumFinEquiv (Sum.inr g₂.simplex), g₂.perm⟩, ?_, hfa, rfl⟩
        dsimp only [subsimplexSumEquiv, Equiv.coe_fn_mk, disjointUnionTriangulation]
        rw [finSumFinEquiv.symm_apply_apply]
        dsimp only
        rw [Option.map_eq_some_iff]
        exact ⟨g₂, hg₂, rfl⟩

private theorem faceRel_disjointUnion_iff {n₁ n₂ d k : ℕ}
    (T₁ : GeneralisedTriangulation n₁ d) (T₂ : GeneralisedTriangulation n₂ d)
    (x y : Subsimplex n₁ d k ⊕ Subsimplex n₂ d k) :
    (disjointUnionTriangulation T₁ T₂).FaceRel k (subsimplexSumEquiv x) (subsimplexSumEquiv y) ↔
      match x, y with
      | Sum.inl a₁, Sum.inl b₁ => T₁.FaceRel k a₁ b₁
      | Sum.inr a₂, Sum.inr b₂ => T₂.FaceRel k a₂ b₂
      | _, _ => False := by
  let Rsum : (Subsimplex n₁ d k ⊕ Subsimplex n₂ d k) →
      (Subsimplex n₁ d k ⊕ Subsimplex n₂ d k) → Prop :=
    fun u v ↦ match u, v with
      | Sum.inl a₁, Sum.inl b₁ => T₁.FaceRel k a₁ b₁
      | Sum.inr a₂, Sum.inr b₂ => T₂.FaceRel k a₂ b₂
      | _, _ => False
  have hrefl : ∀ u, Rsum u u := by
    rintro (a₁ | a₂)
    · exact Relation.EqvGen.refl a₁
    · exact Relation.EqvGen.refl a₂
  have hsymm : ∀ {u v}, Rsum u v → Rsum v u := by
    rintro (a₁ | a₂) (b₁ | b₂) h
    · exact Relation.EqvGen.symm _ _ h
    · exact False.elim h
    · exact False.elim h
    · exact Relation.EqvGen.symm _ _ h
  have htrans : ∀ {u v w}, Rsum u v → Rsum v w → Rsum u w := by
    rintro (a₁ | a₂) (b₁ | b₂) (c₁ | c₂) h₁ h₂
    · exact Relation.EqvGen.trans _ _ _ h₁ h₂
    · exact False.elim h₂
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · exact Relation.EqvGen.trans _ _ _ h₁ h₂
  constructor
  · intro h
    have h' : ∀ c d' : Subsimplex (n₁ + n₂) d k,
        (disjointUnionTriangulation T₁ T₂).FaceRel k c d' →
          Rsum (subsimplexSumEquiv.symm c) (subsimplexSumEquiv.symm d') := by
      intro c d' hcd
      induction hcd with
      | rel u v huv =>
        have hstep := (faceStep_disjointUnion_iff T₁ T₂
          (subsimplexSumEquiv.symm u) (subsimplexSumEquiv.symm v)).mp
          (by simpa using huv)
        rcases h1 : subsimplexSumEquiv.symm u with a₁ | a₂ <;>
          rcases h2 : subsimplexSumEquiv.symm v with b₁ | b₂
        · rw [h1, h2] at hstep; exact Relation.EqvGen.rel _ _ hstep
        · rw [h1, h2] at hstep; exact hstep
        · rw [h1, h2] at hstep; exact hstep
        · rw [h1, h2] at hstep; exact Relation.EqvGen.rel _ _ hstep
      | refl u => exact hrefl _
      | symm u v _ ih => exact hsymm ih
      | trans u v w _ _ ih₁ ih₂ => exact htrans ih₁ ih₂
    simpa using h' (subsimplexSumEquiv x) (subsimplexSumEquiv y) h
  · rcases x with a₁ | a₂ <;> rcases y with b₁ | b₂
    · intro h
      induction h with
      | rel u v huv =>
        exact Relation.EqvGen.rel _ _
          ((faceStep_disjointUnion_iff T₁ T₂ (Sum.inl u) (Sum.inl v)).mpr huv)
      | refl u => exact Relation.EqvGen.refl _
      | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    · exact False.elim
    · exact False.elim
    · intro h
      induction h with
      | rel u v huv =>
        exact Relation.EqvGen.rel _ _
          ((faceStep_disjointUnion_iff T₁ T₂ (Sum.inr u) (Sum.inr v)).mpr huv)
      | refl u => exact Relation.EqvGen.refl _
      | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private def faceDisjointUnionInvAux {n₁ n₂ d k : ℕ}
    (T₁ : GeneralisedTriangulation n₁ d) (T₂ : GeneralisedTriangulation n₂ d) :
    Subsimplex n₁ d k ⊕ Subsimplex n₂ d k → T₁.Face k ⊕ T₂.Face k
  | Sum.inl a₁ => Sum.inl (Quotient.mk (T₁.faceSetoid k) a₁)
  | Sum.inr a₂ => Sum.inr (Quotient.mk (T₂.faceSetoid k) a₂)

/-- Equivalence between `k`-faces of `T₁ ⊔ T₂` and the disjoint sum `T₁.Face k ⊕ T₂.Face k`. -/
def faceDisjointUnionEquiv {n₁ n₂ d : ℕ}
    (T₁ : GeneralisedTriangulation n₁ d) (T₂ : GeneralisedTriangulation n₂ d) (k : ℕ) :
    T₁.Face k ⊕ T₂.Face k ≃ (disjointUnionTriangulation T₁ T₂).Face k where
  toFun
    | Sum.inl q₁ =>
      Quotient.liftOn q₁
        (fun a₁ ↦ Quotient.mk ((disjointUnionTriangulation T₁ T₂).faceSetoid k)
          (subsimplexSumEquiv (Sum.inl a₁)))
        (fun a₁ b₁ h ↦ Quotient.sound ((faceRel_disjointUnion_iff T₁ T₂
          (Sum.inl a₁) (Sum.inl b₁)).mpr h))
    | Sum.inr q₂ =>
      Quotient.liftOn q₂
        (fun a₂ ↦ Quotient.mk ((disjointUnionTriangulation T₁ T₂).faceSetoid k)
          (subsimplexSumEquiv (Sum.inr a₂)))
        (fun a₂ b₂ h ↦ Quotient.sound ((faceRel_disjointUnion_iff T₁ T₂
          (Sum.inr a₂) (Sum.inr b₂)).mpr h))
  invFun q :=
    Quotient.liftOn q
      (fun c ↦ faceDisjointUnionInvAux T₁ T₂ (subsimplexSumEquiv.symm c))
      (fun c₁ c₂ h ↦ by
        have hrel : (disjointUnionTriangulation T₁ T₂).FaceRel k
            (subsimplexSumEquiv (subsimplexSumEquiv.symm c₁))
            (subsimplexSumEquiv (subsimplexSumEquiv.symm c₂)) := by
          rw [subsimplexSumEquiv.apply_symm_apply, subsimplexSumEquiv.apply_symm_apply]
          exact h
        have h' := (faceRel_disjointUnion_iff T₁ T₂
          (subsimplexSumEquiv.symm c₁) (subsimplexSumEquiv.symm c₂)).mp hrel
        rcases hs1 : subsimplexSumEquiv.symm c₁ with a₁ | a₂ <;>
          rcases hs2 : subsimplexSumEquiv.symm c₂ with b₁ | b₂ <;>
          simp only [faceDisjointUnionInvAux]
        · rw [hs1, hs2] at h'; exact congrArg Sum.inl (Quotient.sound h')
        · rw [hs1, hs2] at h'; exact False.elim h'
        · rw [hs1, hs2] at h'; exact False.elim h'
        · rw [hs1, hs2] at h'; exact congrArg Sum.inr (Quotient.sound h'))
  left_inv
    | Sum.inl q₁ => Quotient.inductionOn q₁ fun a₁ ↦
      congrArg (faceDisjointUnionInvAux T₁ T₂) (subsimplexSumEquiv.symm_apply_apply (Sum.inl a₁))
    | Sum.inr q₂ => Quotient.inductionOn q₂ fun a₂ ↦
      congrArg (faceDisjointUnionInvAux T₁ T₂) (subsimplexSumEquiv.symm_apply_apply (Sum.inr a₂))
  right_inv q := Quotient.inductionOn q fun c ↦ by
    have key (x : Subsimplex n₁ d k ⊕ Subsimplex n₂ d k) :
        (match faceDisjointUnionInvAux T₁ T₂ x with
        | Sum.inl q₁ =>
          Quotient.liftOn q₁
            (fun a₁ ↦ (Quotient.mk ((disjointUnionTriangulation T₁ T₂).faceSetoid k)
              (subsimplexSumEquiv (Sum.inl a₁)) : (disjointUnionTriangulation T₁ T₂).Face k))
            (fun a₁ b₁ h ↦ Quotient.sound ((faceRel_disjointUnion_iff T₁ T₂
              (Sum.inl a₁) (Sum.inl b₁)).mpr h))
        | Sum.inr q₂ =>
          Quotient.liftOn q₂
            (fun a₂ ↦ (Quotient.mk ((disjointUnionTriangulation T₁ T₂).faceSetoid k)
              (subsimplexSumEquiv (Sum.inr a₂)) : (disjointUnionTriangulation T₁ T₂).Face k))
            (fun a₂ b₂ h ↦ Quotient.sound ((faceRel_disjointUnion_iff T₁ T₂
              (Sum.inr a₂) (Sum.inr b₂)).mpr h))) =
        Quotient.mk ((disjointUnionTriangulation T₁ T₂).faceSetoid k) (subsimplexSumEquiv x) := by
      cases x <;> rfl
    exact (key (subsimplexSumEquiv.symm c)).trans
      (congrArg (Quotient.mk ((disjointUnionTriangulation T₁ T₂).faceSetoid k))
        (subsimplexSumEquiv.apply_symm_apply c))

theorem faceNumber_disjointUnion {n₁ n₂ d : ℕ}
    (T₁ : GeneralisedTriangulation n₁ d) (T₂ : GeneralisedTriangulation n₂ d) (k : ℕ) :
    (disjointUnionTriangulation T₁ T₂).faceNumber k = T₁.faceNumber k + T₂.faceNumber k := by
  change Fintype.card _ = Fintype.card _ + Fintype.card _
  rw [← Fintype.card_congr (faceDisjointUnionEquiv T₁ T₂ k), Fintype.card_sum]

/-- **Monoidal `(2 + 1)`-TQFT Multiplicativity**: the Turaev–Viro state sum factors
multiplicatively across disjoint unions of `3`-dimensional triangulations. -/
theorem turaevViroStateSum_disjointUnion {C R : Type*} [Fintype C] [CommSemiring R]
    (w : C → R) (G : C → C → C → C → C → C → R) (invDimSq : R)
    {n₁ n₂ : ℕ} (T₁ : GeneralisedTriangulation n₁ 3) (T₂ : GeneralisedTriangulation n₂ 3) :
    turaevViroStateSum w G invDimSq (disjointUnionTriangulation T₁ T₂) =
      turaevViroStateSum w G invDimSq T₁ * turaevViroStateSum w G invDimSq T₂ := by
  rw [turaevViroStateSum_def, turaevViroStateSum_def, turaevViroStateSum_def,
    faceNumber_disjointUnion T₁ T₂ 0, pow_add]
  let eFace := faceDisjointUnionEquiv T₁ T₂ 1
  let eColor : (T₁.Face 1 → C) × (T₂.Face 1 → C) ≃
      ((disjointUnionTriangulation T₁ T₂).Face 1 → C) :=
    (Equiv.sumArrowEquivProdArrow (T₁.Face 1) (T₂.Face 1) C).symm.trans
      (eFace.arrowCongr (Equiv.refl C))
  have hsum :
      (∑ φ : (disjointUnionTriangulation T₁ T₂).Face 1 → C,
        (∏ e : (disjointUnionTriangulation T₁ T₂).Face 1, w (φ e)) *
          ∏ s : Fin (n₁ + n₂),
            TuraevViro.applySixTuple G
              (fun a ↦ φ (tetrahedronGlobalEdge (disjointUnionTriangulation T₁ T₂) s a))) =
      (∑ φ₁ : T₁.Face 1 → C,
        (∏ e₁ : T₁.Face 1, w (φ₁ e₁)) *
          ∏ s₁ : Fin n₁,
            TuraevViro.applySixTuple G (fun a ↦ φ₁ (tetrahedronGlobalEdge T₁ s₁ a))) *
      (∑ φ₂ : T₂.Face 1 → C,
        (∏ e₂ : T₂.Face 1, w (φ₂ e₂)) *
          ∏ s₂ : Fin n₂,
            TuraevViro.applySixTuple G (fun a ↦ φ₂ (tetrahedronGlobalEdge T₂ s₂ a))) := by
    rw [← Equiv.sum_comp eColor, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun φ₁ _ ↦ Finset.sum_congr rfl fun φ₂ _ ↦ ?_
    have hprod_edge :
        (∏ e : (disjointUnionTriangulation T₁ T₂).Face 1, w (eColor (φ₁, φ₂) e)) =
          (∏ e₁ : T₁.Face 1, w (φ₁ e₁)) * (∏ e₂ : T₂.Face 1, w (φ₂ e₂)) := by
      rw [← Equiv.prod_comp eFace, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun e₁ _ ↦ ?_
        simp [eColor, Equiv.arrowCongr_apply]
      · refine Finset.prod_congr rfl fun e₂ _ ↦ ?_
        simp [eColor, Equiv.arrowCongr_apply]
    have hprod_tet :
        (∏ s : Fin (n₁ + n₂),
          TuraevViro.applySixTuple G
            (fun a ↦ eColor (φ₁, φ₂)
              (tetrahedronGlobalEdge (disjointUnionTriangulation T₁ T₂) s a))) =
        (∏ s₁ : Fin n₁,
          TuraevViro.applySixTuple G (fun a ↦ φ₁ (tetrahedronGlobalEdge T₁ s₁ a))) *
        (∏ s₂ : Fin n₂,
          TuraevViro.applySixTuple G (fun a ↦ φ₂ (tetrahedronGlobalEdge T₂ s₂ a))) := by
      rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun s₁ _ ↦ ?_
        congr 1; funext a
        have hedge : tetrahedronGlobalEdge (disjointUnionTriangulation T₁ T₂)
            (finSumFinEquiv (Sum.inl s₁ : Fin n₁ ⊕ Fin n₂)) a =
            eFace (Sum.inl (tetrahedronGlobalEdge T₁ s₁ a)) :=
          rfl
        rw [hedge]
        simp [eColor, Equiv.arrowCongr_apply]
      · refine Finset.prod_congr rfl fun s₂ _ ↦ ?_
        congr 1; funext a
        have hedge : tetrahedronGlobalEdge (disjointUnionTriangulation T₁ T₂)
            (finSumFinEquiv (Sum.inr s₂ : Fin n₁ ⊕ Fin n₂)) a =
            eFace (Sum.inr (tetrahedronGlobalEdge T₂ s₂ a)) :=
          rfl
        rw [hedge]
        simp [eColor, Equiv.arrowCongr_apply]
    rw [hprod_edge, hprod_tet]
    ring
  rw [hsum]
  ring

/-- Squared total quantum dimension `𝒟_r² = ∑_{i=0}^{r-2} w_i²` of the level-`r` quantum `𝔰𝔩₂`
Turaev–Viro system at `q = exp(π i / r)`. -/
noncomputable def turaevViroQuantumDimSq (r : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (r - 1),
    TuraevViro.turaevViroWeight (TuraevViro.turaevViroRoot r) i ^ 2

theorem turaevViroQuantumDimSq_def (r : ℕ) :
    turaevViroQuantumDimSq r =
      ∑ i ∈ Finset.range (r - 1),
        TuraevViro.turaevViroWeight (TuraevViro.turaevViroRoot r) i ^ 2 := by
  rfl

/-- At level `r = 3` (`q = exp(π i / 3)`), the squared total quantum dimension equals `2`. -/
theorem turaevViroQuantumDimSq_three : turaevViroQuantumDimSq 3 = 2 := by
  rw [turaevViroQuantumDimSq_def]
  have h1 : TauCeti.quantumInteger (TuraevViro.turaevViroRoot 3) (1 : ℕ) = 1 := by
    rw [TuraevViro.quantumInteger_turaevViroRoot_natCast (by decide) 1, TauCeti.qInt_one,
      Complex.ofReal_one]
  have h2 : TauCeti.quantumInteger (TuraevViro.turaevViroRoot 3) (2 : ℕ) = 1 := by
    rw [TuraevViro.quantumInteger_turaevViroRoot_natCast (by decide) 2, TauCeti.qInt_two,
      Nat.cast_ofNat, Real.cos_pi_div_three]
    norm_num
  have hw0 : TuraevViro.turaevViroWeight (TuraevViro.turaevViroRoot 3) 0 = 1 := by
    rw [TuraevViro.turaevViroWeight_def, pow_zero, one_mul,
      show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by decide, h1]
  have hw1 : TuraevViro.turaevViroWeight (TuraevViro.turaevViroRoot 3) 1 = -1 := by
    rw [TuraevViro.turaevViroWeight_def, pow_one,
      show ((1 : ℕ) : ℤ) + 1 = ((2 : ℕ) : ℤ) by decide, h2, mul_one]
  change ∑ i ∈ Finset.range 2,
      TuraevViro.turaevViroWeight (TuraevViro.turaevViroRoot 3) i ^ 2 = 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, hw0, hw1]
  norm_num

/-- Level-`r` **Quantum `𝔰𝔩₂` Turaev–Viro Invariant** `TV_r(T) ∈ ℂ` of a `3`-dimensional
triangulation `T : GeneralisedTriangulation n 3` on palette `Fin (r - 1)` at
`q = exp(π i / r)`. -/
noncomputable def turaevViroQuantumSl2 (r : ℕ) {n : ℕ} (T : GeneralisedTriangulation n 3) : ℂ :=
  turaevViroStateSum
    (fun c : Fin (r - 1) ↦ TuraevViro.turaevViroWeight (TuraevViro.turaevViroRoot r) c.val)
    (fun i j k l m p : Fin (r - 1) ↦
      TuraevViro.racahSixJ r (TuraevViro.turaevViroRoot r) i.val j.val k.val l.val m.val p.val)
    (turaevViroQuantumDimSq r)⁻¹
    T

theorem turaevViroQuantumSl2_def (r : ℕ) {n : ℕ} (T : GeneralisedTriangulation n 3) :
    turaevViroQuantumSl2 r T =
      turaevViroStateSum
        (fun c : Fin (r - 1) ↦ TuraevViro.turaevViroWeight (TuraevViro.turaevViroRoot r) c.val)
        (fun i j k l m p : Fin (r - 1) ↦
          TuraevViro.racahSixJ r (TuraevViro.turaevViroRoot r)
            i.val j.val k.val l.val m.val p.val)
        (turaevViroQuantumDimSq r)⁻¹
        T := by
  rfl

/-- Predicate characterizing a closed `3`-manifold triangulation: `T` is facet-closed,
face-injective, and the vertex link of every `0`-face has geometric realization homeomorphic to
the `2`-sphere `S²`. -/
def IsClosedThreeManifoldTriangulation {n : ℕ} (T : GeneralisedTriangulation n 3) : Prop :=
  T.IsFacetClosed ∧ T.IsFaceInjective ∧
    ∀ v : T.Face 0,
      Nonempty ((T.vertexLink v).GeometricCarrier ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem isClosedThreeManifoldTriangulation_iff {n : ℕ} (T : GeneralisedTriangulation n 3) :
    IsClosedThreeManifoldTriangulation T ↔
      T.IsFacetClosed ∧ T.IsFaceInjective ∧
        ∀ v : T.Face 0,
          Nonempty ((T.vertexLink v).GeometricCarrier ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rfl

/-- Base-case witness under standard Lean axioms: `emptyThreeTriangulation` is a valid closed
`3`-manifold triangulation with `TV_r(∅) = 1`. -/
theorem isClosedThreeManifoldTriangulation_empty :
    IsClosedThreeManifoldTriangulation emptyThreeTriangulation := by
  refine ⟨?_, ?_, ?_⟩
  · rw [GeneralisedTriangulation.isFacetClosed_iff]
    intro s; exact Fin.elim0 s
  · rw [GeneralisedTriangulation.isFaceInjective_iff]
    intro _ _ s; exact Fin.elim0 s
  · intro v
    exact Quotient.inductionOn v fun a ↦ Fin.elim0 a.simplex

@[simp, grind =]
theorem turaevViroQuantumSl2_empty (r : ℕ) :
    turaevViroQuantumSl2 r emptyThreeTriangulation = 1 :=
  turaevViroStateSum_empty _ _ _ _

/-- Explicit closed `2`-tetrahedron triangulation obtained by doubling a `3`-simplex along all
four boundary facets via the identity permutation. -/
def doubleTetrahedronTriangulation : GeneralisedTriangulation 2 3 where
  gluing s _ := some ⟨if s = 0 then 1 else 0, 1⟩
  symm' s f g hg := by
    simp only [Option.some.injEq] at hg
    subst hg
    fin_cases s
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_ne_zero, Option.some.injEq,
        FacetGluing.mk.injEq, true_and]
      exact Equiv.ext fun _ ↦ rfl
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Option.some.injEq,
        FacetGluing.mk.injEq, true_and]
      exact Equiv.ext fun _ ↦ rfl
  ne_self' s f g hg := by
    simp only [Option.some.injEq] at hg
    subst hg
    intro hself
    have hs := congrArg Prod.fst hself
    fin_cases s <;> simp at hs

/-- Sharpness witness under standard Lean axioms: dropping the homeomorphism hypothesis fails
between `doubleTetrahedronTriangulation` (nonempty geometric realization) and
`emptyThreeTriangulation` (empty geometric realization), which take distinct state sums on the
trivial `Fin 1` Turaev–Viro `6j`-system at vertex factor `1 / 2`. -/
theorem turaevViroStateSum_doubleTetrahedron_sharpness :
    TuraevViro.IsTuraevViroSystem (fun _ : Fin 1 ↦ (1 : ℚ)) (fun _ _ _ _ _ _ ↦ (1 : ℚ)) ∧
    IsEmpty (doubleTetrahedronTriangulation.GeometricCarrier ≃ₜ
      emptyThreeTriangulation.GeometricCarrier) ∧
    turaevViroStateSum (fun _ : Fin 1 ↦ (1 : ℚ)) (fun _ _ _ _ _ _ ↦ (1 : ℚ)) (1 / 2 : ℚ)
      doubleTetrahedronTriangulation ≠
    turaevViroStateSum (fun _ : Fin 1 ↦ (1 : ℚ)) (fun _ _ _ _ _ _ ↦ (1 : ℚ)) (1 / 2 : ℚ)
      emptyThreeTriangulation := by
  refine ⟨?_, ⟨fun e ↦ ?_⟩, ?_⟩
  · rw [TuraevViro.isTuraevViroSystem_def, TuraevViro.isTetrahedrallySymmetric_def,
      TuraevViro.isBiedenharnElliott_def]
    refine ⟨fun _ _ _ _ _ _ _ ↦ by rw [TuraevViro.applySixTuple_def], fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    rw [TuraevViro.biedenharnElliottLHS_def, TuraevViro.biedenharnElliottRHS_def]
    simp
  · have pt : doubleTetrahedronTriangulation.GeometricCarrier :=
      Quotient.mk _ ((0 : Fin 2), LowDimTopology.stdVertex 3 0)
    exact Quotient.inductionOn (e pt) fun p ↦ Fin.elim0 p.1
  · rw [turaevViroStateSum_empty, turaevViroStateSum_def]
    rw [Finset.univ_unique (α := doubleTetrahedronTriangulation.Face 1 → Fin 1),
      Finset.sum_singleton]
    have h1 : (∏ _ : doubleTetrahedronTriangulation.Face 1, (1 : ℚ)) *
        (∏ s : Fin 2, TuraevViro.applySixTuple (fun _ _ _ _ _ _ : Fin 1 ↦ (1 : ℚ))
          (fun a ↦ (default : doubleTetrahedronTriangulation.Face 1 → Fin 1)
            (tetrahedronGlobalEdge doubleTetrahedronTriangulation s a))) = 1 := by
      simp [TuraevViro.applySixTuple_def]
    rw [h1, mul_one]
    have _ : Nonempty (doubleTetrahedronTriangulation.Face 0) :=
      ⟨Quotient.mk _ ⟨0, {0}, rfl⟩⟩
    have hfpos : 0 < doubleTetrahedronTriangulation.faceNumber 0 := Fintype.card_pos
    exact (pow_lt_one₀ (by norm_num) (by norm_num) hfpos.ne').ne

/-- **Turaev–Viro Topological Invariance Theorem** (V. G. Turaev and O. Ya. Viro, *State sum
invariants of `3`-manifolds and quantum `6j`-symbols*, Topology **31** (1992), no. 4, 865–902,
Theorem 1.4.A; E. E. Moise, Ann. of Math. (2) **56** (1952), 96–114; U. Pachner, European J.
Combin. **12** (1991), 129–145): for every integer level `r ≥ 3`, the quantum `𝔰𝔩₂` Turaev–Viro
state sum `turaevViroQuantumSl2 r T` is a topological invariant of closed `3`-manifolds, taking
equal values on any two closed `3`-manifold triangulations with homeomorphic geometric
realizations. -/
megatheorem turaevViroQuantumSl2_eq_of_homeomorph {r n₁ n₂ : ℕ} (hr : 3 ≤ r)
    {T₁ : GeneralisedTriangulation n₁ 3} {T₂ : GeneralisedTriangulation n₂ 3}
    (hT₁ : IsClosedThreeManifoldTriangulation T₁)
    (hT₂ : IsClosedThreeManifoldTriangulation T₂)
    (hHomeo : Nonempty (T₁.GeometricCarrier ≃ₜ T₂.GeometricCarrier)) :
    turaevViroQuantumSl2 r T₁ = turaevViroQuantumSl2 r T₂

/-- Disjoint-union topological congruence of the quantum `𝔰𝔩₂` Turaev–Viro `(2 + 1)`-TQFT
invariant across homeomorphic closed `3`-manifold summands. -/
@[megatheorem_corollary]
theorem turaevViroQuantumSl2_disjointUnion_congr {r n₁ n₂ m₁ m₂ : ℕ} (hr : 3 ≤ r)
    {T₁ : GeneralisedTriangulation n₁ 3} {T₁' : GeneralisedTriangulation m₁ 3}
    {T₂ : GeneralisedTriangulation n₂ 3} {T₂' : GeneralisedTriangulation m₂ 3}
    (hT₁ : IsClosedThreeManifoldTriangulation T₁)
    (hT₁' : IsClosedThreeManifoldTriangulation T₁')
    (hT₂ : IsClosedThreeManifoldTriangulation T₂)
    (hT₂' : IsClosedThreeManifoldTriangulation T₂')
    (h₁ : Nonempty (T₁.GeometricCarrier ≃ₜ T₁'.GeometricCarrier))
    (h₂ : Nonempty (T₂.GeometricCarrier ≃ₜ T₂'.GeometricCarrier)) :
    turaevViroQuantumSl2 r (disjointUnionTriangulation T₁ T₂) =
      turaevViroQuantumSl2 r (disjointUnionTriangulation T₁' T₂') := by
  rw [turaevViroQuantumSl2_def, turaevViroStateSum_disjointUnion,
    ← turaevViroQuantumSl2_def, ← turaevViroQuantumSl2_def,
    turaevViroQuantumSl2_eq_of_homeomorph hr hT₁ hT₁' h₁,
    turaevViroQuantumSl2_eq_of_homeomorph hr hT₂ hT₂' h₂,
    turaevViroQuantumSl2_def, turaevViroQuantumSl2_def, ← turaevViroStateSum_disjointUnion,
    ← turaevViroQuantumSl2_def]

end TuraevViroStateSum

end PaperLib.QuantumSkein

