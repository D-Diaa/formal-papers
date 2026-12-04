module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombCoordinateRing.CombRing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombCoordinateRing.ComponentRing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombCoordinateRing.GlobalSections
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.RegularSequenceLift

import Mathlib.Algebra.BigOperators.Field

/-!
# Affine Charts, Chart Gluing, and Component Linear Forms of Rational Combs

For an aligned nodal rational comb `C : RationalComb k r s`, this module constructs:

1. **Affine chart evaluation maps and ideals** `evChartComp`, `evU0Comp`, `evU1Comp`, `evU0`,
   `evU1`, `compIdeal0`, `compIdeal1`, `combIdeal0`, `combIdeal1`;
2. **Chart gluing isomorphism** `chartGlueEquiv` between `(P₀)_{X_{r-1}}` and `(P₁)_{Y₀}`,
   together with compatibility of component and comb ideals on `U₀ ∩ U₁`;
3. **Component linear forms** `linForm`, `chartDenom`, `compLin` and constructive surjectivity
   of `evU0Comp C α` onto `compChart0 C α` and `evU1Comp C α` onto `compChart1 C α`.

## Main declarations

* `AlgebraicGeometry.map_iInf_localization_away`, `AlgebraicGeometry.map_ker_localization_away`:
  commutation of principal localization with finite ideal infima and homomorphism kernels.
* `AlgebraicGeometry.chart0Last`, `AlgebraicGeometry.chart1Zero`,
  `AlgebraicGeometry.chartGlueEquiv`, `AlgebraicGeometry.chartGlueEquiv_X`: overlap localization
  gluing `k`-algebra isomorphism between `U₀ ∩ U₁` viewed from `U₀` and from `U₁`.
* `AlgebraicGeometry.homCoord`, `AlgebraicGeometry.homCoord_ne_one_of_ne`,
  `AlgebraicGeometry.evChartComp`, `AlgebraicGeometry.evU0Comp`, `AlgebraicGeometry.evU1Comp`,
  `AlgebraicGeometry.evU0`, `AlgebraicGeometry.evU1`, `AlgebraicGeometry.compIdeal0`,
  `AlgebraicGeometry.compIdeal1`, `AlgebraicGeometry.combIdeal0`, `AlgebraicGeometry.combIdeal1`,
  `AlgebraicGeometry.combIdeal0_eq_iInf`, `AlgebraicGeometry.combIdeal1_eq_iInf`: affine chart
  coordinates, evaluation homomorphisms, and defining ideals on `U₀` and `U₁`.
* `AlgebraicGeometry.evU0CompLoc`, `AlgebraicGeometry.evU1CompLoc`,
  `AlgebraicGeometry.evU1CompLoc_comp_chartGlueEquiv`,
  `AlgebraicGeometry.map_compIdeal0_chartGlueEquiv`,
  `AlgebraicGeometry.map_combIdeal0_chartGlueEquiv`: compatibility of localized component
  evaluations and defining ideals under `chartGlueEquiv`.
* `AlgebraicGeometry.linForm`, `AlgebraicGeometry.chartDenom`, `AlgebraicGeometry.compLin`,
  `AlgebraicGeometry.sum_G_mul_linForm`, `AlgebraicGeometry.evChartComp_compLin`,
  `AlgebraicGeometry.evU0Comp_surjective`, `AlgebraicGeometry.evU1Comp_surjective`: inverse-matrix
  affine linear forms and surjectivity of component chart evaluations onto `compChart0` and
  `compChart1`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section LocalizationHelpers

/-- Extending a finite infimum of ideals along localization away from a single element commutes
with `⨅`. -/
theorem map_iInf_localization_away {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (s : A) (I : ι → Ideal A) :
    Ideal.map (algebraMap A (Localization.Away s)) (⨅ α : ι, I α) =
      ⨅ α : ι, Ideal.map (algebraMap A (Localization.Away s)) (I α) := by
  classical
  let _ := Fintype.ofFinite ι
  apply le_antisymm
  · exact le_iInf fun α ↦ Ideal.map_mono (iInf_le I α)
  · intro x hx
    rw [Submodule.mem_iInf] at hx
    obtain ⟨kb, b, hb⟩ := IsLocalization.Away.surj s x
    have hpow : ∀ α : ι, ∃ N : ℕ, s ^ N * b ∈ I α := by
      intro α
      obtain ⟨⟨⟨aα, haα⟩, ⟨sα, hsα⟩⟩, hmul⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s)
          (Localization.Away s)).mp (hx α)
      obtain ⟨mα, hmα_eq⟩ := hsα
      have hmα : x * algebraMap A (Localization.Away s) s ^ mα =
          algebraMap A (Localization.Away s) aα := by
        simpa [← hmα_eq, map_pow, mul_comm] using hmul
      have heq : algebraMap A (Localization.Away s) (s ^ mα * b) =
          algebraMap A (Localization.Away s) (s ^ kb * aα) := by
        simp only [map_mul, map_pow]
        rw [← hb]
        calc algebraMap A (Localization.Away s) s ^ mα *
              (x * algebraMap A (Localization.Away s) s ^ kb)
            = algebraMap A (Localization.Away s) s ^ kb *
                (x * algebraMap A (Localization.Away s) s ^ mα) := by ring
          _ = algebraMap A (Localization.Away s) s ^ kb *
                algebraMap A (Localization.Away s) aα := by rw [hmα]
      rw [IsLocalization.eq_iff_exists (Submonoid.powers s)] at heq
      obtain ⟨⟨_, k', rfl⟩, hk'⟩ := heq
      refine ⟨k' + mα, ?_⟩
      rw [pow_add, mul_assoc]
      dsimp only at hk'
      rw [hk']
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ haα)
    choose N hN using hpow
    let M : ℕ := Finset.univ.sup N
    have hMb : s ^ M * b ∈ ⨅ α : ι, I α := by
      rw [Submodule.mem_iInf]
      intro α
      have hle : N α ≤ M := Finset.le_sup (Finset.mem_univ α)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
      exact Ideal.mul_mem_left _ _ (hN α)
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.Away s)
      (⟨s ^ (M + kb), M + kb, rfl⟩ : Submonoid.powers s)
    have hx_eq : x = (u⁻¹ : _) * algebraMap A (Localization.Away s) (s ^ M * b) := by
      rw [map_mul, ← hb]
      have hu' : (u : Localization.Away s) =
          algebraMap A (Localization.Away s) s ^ M * algebraMap A (Localization.Away s) s ^ kb := by
        rw [hu]
        dsimp only
        rw [pow_add, map_mul, map_pow, map_pow]
      calc x = (u⁻¹ : _) * ((u : _) * x) := by simp [← mul_assoc]
        _ = (u⁻¹ : _) * (algebraMap A (Localization.Away s) (s ^ M) *
              (x * algebraMap A (Localization.Away s) s ^ kb)) := by
            rw [hu', map_pow]; ring
    rw [hx_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hMb)

/-- Kernel of the lifted ring homomorphism from `Localization.Away s` equals the localization
of the kernel of the base homomorphism. -/
theorem map_ker_localization_away {A B : Type*} [CommRing A] [CommRing B]
    (s : A) (f : A →+* B) (hs : IsUnit (f s)) :
    Ideal.map (algebraMap A (Localization.Away s)) (RingHom.ker f) =
      RingHom.ker (IsLocalization.Away.lift (S := Localization.Away s) (g := f) s hs) := by
  let g := IsLocalization.Away.lift (S := Localization.Away s) (g := f) s hs
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change g (algebraMap A (Localization.Away s) a) = 0
    rw [IsLocalization.Away.lift_eq]
    exact ha
  · intro x hx
    obtain ⟨m, a, ham⟩ := IsLocalization.Away.surj s x
    have ha : a ∈ RingHom.ker f := by
      change f a = 0
      have hg := congrArg g ham
      rw [map_mul, hx, zero_mul, IsLocalization.Away.lift_eq] at hg
      exact hg.symm
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.Away s)
      (⟨s ^ m, m, rfl⟩ : Submonoid.powers s)
    have hx_eq : x = (u⁻¹ : _) * algebraMap A (Localization.Away s) a := by
      have hu' : (u : Localization.Away s) = algebraMap A (Localization.Away s) s ^ m := by
        rw [hu]
        dsimp only
        rw [map_pow]
      calc x = (u⁻¹ : _) * ((u : _) * x) := by simp [← mul_assoc]
        _ = (u⁻¹ : _) * (x * algebraMap A (Localization.Away s) s ^ m) := by rw [hu']; ring
        _ = (u⁻¹ : _) * algebraMap A (Localization.Away s) a := by rw [ham]
    rw [hx_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha)

end LocalizationHelpers

section ChartGluing

/-- The last coordinate index `r - 1` of `Fin r`, corresponding to `Xᵣ / X₀` on `U₀`. -/
def chart0Last {r : ℕ} (hr : 1 ≤ r) : Fin r :=
  ⟨r - 1, by omega⟩

/-- The first coordinate index `0` of `Fin r`, corresponding to `X₀ / Xᵣ` on `U₁`. -/
def chart1Zero {r : ℕ} (hr : 1 ≤ r) : Fin r :=
  ⟨0, by omega⟩

/-- Canonical `k`-algebra isomorphism between the coordinate rings of `U₀ ∩ U₁` viewed from
`U₀ = {X₀ ≠ 0}` and from `U₁ = {Xᵣ ≠ 0}`. -/
noncomputable def chartGlueEquiv (k : Type*) [Field k] {r : ℕ} (hr : 1 ≤ r) :
    Localization.Away (MvPolynomial.X (chart0Last hr) : MvPolynomial (Fin r) k) ≃ₐ[k]
      Localization.Away (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k) := by
  let xLast : MvPolynomial (Fin r) k := MvPolynomial.X (chart0Last hr)
  let yZero : MvPolynomial (Fin r) k := MvPolynomial.X (chart1Zero hr)
  let fwdBase : MvPolynomial (Fin r) k →ₐ[k] Localization.Away yZero :=
    MvPolynomial.aeval fun i : Fin r ↦
      if h : i.val + 1 < r then
        algebraMap (MvPolynomial (Fin r) k) (Localization.Away yZero)
          (MvPolynomial.X (⟨i.val + 1, h⟩ : Fin r)) * IsLocalization.Away.invSelf yZero
      else
        IsLocalization.Away.invSelf yZero
  let bwdBase : MvPolynomial (Fin r) k →ₐ[k] Localization.Away xLast :=
    MvPolynomial.aeval fun i : Fin r ↦
      if h : i.val = 0 then
        IsLocalization.Away.invSelf xLast
      else
        algebraMap (MvPolynomial (Fin r) k) (Localization.Away xLast)
          (MvPolynomial.X (⟨i.val - 1, by omega⟩ : Fin r)) * IsLocalization.Away.invSelf xLast
  have hmul_x : algebraMap (MvPolynomial (Fin r) k) (Localization.Away xLast) xLast *
      IsLocalization.Away.invSelf xLast = 1 := IsLocalization.Away.mul_invSelf xLast
  have hmul_y : algebraMap (MvPolynomial (Fin r) k) (Localization.Away yZero) yZero *
      IsLocalization.Away.invSelf yZero = 1 := IsLocalization.Away.mul_invSelf yZero
  have hfwd_unit : IsUnit (fwdBase xLast) := by
    have hnot : ¬ ((chart0Last hr).val + 1 < r) := by simp [chart0Last]; omega
    have heq : fwdBase xLast = IsLocalization.Away.invSelf yZero := by
      simp [fwdBase, xLast, hnot]
    rw [heq]
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap _ _ yZero, by rw [mul_comm]; exact hmul_y⟩
  have hbwd_unit : IsUnit (bwdBase yZero) := by
    have heq : bwdBase yZero = IsLocalization.Away.invSelf xLast := by
      simp [bwdBase, yZero, chart1Zero]
    rw [heq]
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap _ _ xLast, by rw [mul_comm]; exact hmul_x⟩
  let fwd : Localization.Away xLast →ₐ[k] Localization.Away yZero :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away xLast) (f := fwdBase) xLast hfwd_unit
  let bwd : Localization.Away yZero →ₐ[k] Localization.Away xLast :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away yZero) (f := bwdBase) yZero hbwd_unit
  have hbwd_invY : bwd (IsLocalization.Away.invSelf yZero) = algebraMap _ _ xLast := by
    have h1 : bwd (algebraMap _ _ yZero) * bwd (IsLocalization.Away.invSelf yZero) = 1 := by
      rw [← map_mul, hmul_y, map_one]
    have h2 : bwd (algebraMap _ _ yZero) = IsLocalization.Away.invSelf xLast := by
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      simp [bwdBase, yZero, chart1Zero]
    rw [h2] at h1
    calc bwd (IsLocalization.Away.invSelf yZero)
        = (algebraMap _ _ xLast * IsLocalization.Away.invSelf xLast) *
            bwd (IsLocalization.Away.invSelf yZero) := by rw [hmul_x, one_mul]
      _ = algebraMap _ _ xLast *
            (IsLocalization.Away.invSelf xLast * bwd (IsLocalization.Away.invSelf yZero)) := by
          ring
      _ = algebraMap _ _ xLast := by rw [h1, mul_one]
  have hfwd_invX : fwd (IsLocalization.Away.invSelf xLast) = algebraMap _ _ yZero := by
    have h1 : fwd (algebraMap _ _ xLast) * fwd (IsLocalization.Away.invSelf xLast) = 1 := by
      rw [← map_mul, hmul_x, map_one]
    have hnot : ¬ ((chart0Last hr).val + 1 < r) := by simp [chart0Last]; omega
    have h2 : fwd (algebraMap _ _ xLast) = IsLocalization.Away.invSelf yZero := by
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      simp [fwdBase, xLast, hnot]
    rw [h2] at h1
    calc fwd (IsLocalization.Away.invSelf xLast)
        = (algebraMap _ _ yZero * IsLocalization.Away.invSelf yZero) *
            fwd (IsLocalization.Away.invSelf xLast) := by rw [hmul_y, one_mul]
      _ = algebraMap _ _ yZero *
            (IsLocalization.Away.invSelf yZero * fwd (IsLocalization.Away.invSelf xLast)) := by
          ring
      _ = algebraMap _ _ yZero := by rw [h1, mul_one]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers yZero)
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change fwd (bwd (algebraMap _ _ (MvPolynomial.X i))) = algebraMap _ _ (MvPolynomial.X i)
    have hbwd_x : bwd (algebraMap _ _ (MvPolynomial.X i)) = bwdBase (MvPolynomial.X i) :=
      IsLocalization.Away.lift_eq yZero hbwd_unit (MvPolynomial.X i)
    rw [hbwd_x]
    by_cases hi : i.val = 0
    · have hi0 : i = chart1Zero hr := Fin.ext hi
      subst hi0
      simp only [bwdBase, MvPolynomial.aeval_X, chart1Zero, ↓reduceDIte]
      exact hfwd_invX
    · simp only [bwdBase, MvPolynomial.aeval_X, hi, ↓reduceDIte, map_mul, hfwd_invX]
      have hfwd_x : fwd (algebraMap _ _ (MvPolynomial.X (⟨i.val - 1, by omega⟩ : Fin r))) =
          fwdBase (MvPolynomial.X (⟨i.val - 1, by omega⟩ : Fin r)) :=
        IsLocalization.Away.lift_eq xLast hfwd_unit _
      rw [hfwd_x]
      have hlt : i.val - 1 + 1 < r := by have := i.isLt; omega
      simp only [fwdBase, MvPolynomial.aeval_X, hlt, ↓reduceDIte]
      have hfin : (⟨i.val - 1 + 1, hlt⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
      rw [hfin, mul_assoc, mul_comm (IsLocalization.Away.invSelf yZero), hmul_y, mul_one]
  · apply IsLocalization.algHom_ext (Submonoid.powers xLast)
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change bwd (fwd (algebraMap _ _ (MvPolynomial.X i))) = algebraMap _ _ (MvPolynomial.X i)
    have hfwd_x : fwd (algebraMap _ _ (MvPolynomial.X i)) = fwdBase (MvPolynomial.X i) :=
      IsLocalization.Away.lift_eq xLast hfwd_unit (MvPolynomial.X i)
    rw [hfwd_x]
    by_cases hlt : i.val + 1 < r
    · simp only [fwdBase, MvPolynomial.aeval_X, hlt, ↓reduceDIte, map_mul, hbwd_invY]
      have hbwd_x : bwd (algebraMap _ _ (MvPolynomial.X (⟨i.val + 1, hlt⟩ : Fin r))) =
          bwdBase (MvPolynomial.X (⟨i.val + 1, hlt⟩ : Fin r)) :=
        IsLocalization.Away.lift_eq yZero hbwd_unit _
      rw [hbwd_x]
      have hne : (⟨i.val + 1, hlt⟩ : Fin r).val ≠ 0 := by simp
      simp only [bwdBase, MvPolynomial.aeval_X, hne, ↓reduceDIte]
      have hfin : (⟨(⟨i.val + 1, hlt⟩ : Fin r).val - 1, by omega⟩ : Fin r) = i :=
        Fin.ext (by simp)
      rw [hfin, mul_assoc, mul_comm (IsLocalization.Away.invSelf xLast), hmul_x, mul_one]
    · have hil : i = chart0Last hr := Fin.ext (by have := i.isLt; simp [chart0Last]; omega)
      subst hil
      simp only [fwdBase, MvPolynomial.aeval_X, hlt, ↓reduceDIte]
      exact hbwd_invY

/-- Action of `chartGlueEquiv k hr` on each affine coordinate generator `X i` of `U₀`: it sends
`X i` to `Y_{i+1} / Y₀` when `i.val + 1 < r`, and `X_{r-1}` to `1 / Y₀`. -/
theorem chartGlueEquiv_X (k : Type*) [Field k] {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    chartGlueEquiv k hr
      (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart0Last hr) : MvPolynomial (Fin r) k))
        (MvPolynomial.X i)) =
      if h : i.val + 1 < r then
        algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k))
          (MvPolynomial.X (⟨i.val + 1, h⟩ : Fin r)) *
          IsLocalization.Away.invSelf (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k)
      else
        IsLocalization.Away.invSelf (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k) := by
  simp [chartGlueEquiv, IsLocalization.Away.lift_eq]

end ChartGluing

section AffineCharts

variable {k : Type*} [Field k] {r s : ℕ}

/-- The `l`-th homogeneous coordinate restricted to the standard affine chart `{X_{row0} ≠ 0}`,
with `homCoord r row0 row0 = 1` and `homCoord r row0 (row0.succAbove i) = X i`. -/
noncomputable def homCoord (r : ℕ) (row0 l : Fin (r + 1)) : MvPolynomial (Fin r) k :=
  if h : l = row0 then 1
  else if hlt : l.val < row0.val then MvPolynomial.X ⟨l.val, by omega⟩
  else MvPolynomial.X ⟨l.val - 1, by
    have := l.isLt
    have hne : l.val ≠ row0.val := fun heq ↦ h (Fin.ext heq)
    omega⟩

/-- On the affine chart `{X_{row0} ≠ 0}`, the `row0`-th homogeneous coordinate evaluates to `1`. -/
@[simp]
theorem homCoord_self (r : ℕ) (row0 : Fin (r + 1)) :
    (homCoord r row0 row0 : MvPolynomial (Fin r) k) = 1 := by
  simp [homCoord]

/-- On the affine chart `{X_{row0} ≠ 0}`, the `(row0.succAbove i)`-th homogeneous coordinate is
the affine variable `X i`. -/
@[simp]
theorem homCoord_succAbove (r : ℕ) (row0 : Fin (r + 1)) (i : Fin r) :
    (homCoord r row0 (row0.succAbove i) : MvPolynomial (Fin r) k) = MvPolynomial.X i := by
  by_cases hlt : i.castSucc < row0
  · rw [Fin.succAbove_of_castSucc_lt row0 i hlt]
    have hne : i.castSucc ≠ row0 := ne_of_lt hlt
    have hval : i.val < row0.val := hlt
    simp [homCoord, hne, hval]
  · rw [Fin.succAbove_of_le_castSucc row0 i (not_lt.mp hlt)]
    have hle : row0.val ≤ i.val := not_lt.mp hlt
    have hne : i.succ ≠ row0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hval : ¬ (i.val + 1 < row0.val) := by omega
    simp [homCoord, hne, hval]

/-- On `U₀ = {X₀ ≠ 0}`, the `i.succ`-th homogeneous coordinate is the affine variable `X i`. -/
theorem homCoord_zero_succ (r : ℕ) (i : Fin r) :
    (homCoord r 0 i.succ : MvPolynomial (Fin r) k) = MvPolynomial.X i := by
  simpa using homCoord_succAbove (k := k) r 0 i

/-- On `U₁ = {Xᵣ ≠ 0}`, the `i.castSucc`-th homogeneous coordinate is the affine variable `X i`. -/
theorem homCoord_last_castSucc (r : ℕ) (i : Fin r) :
    (homCoord r (Fin.last r) i.castSucc : MvPolynomial (Fin r) k) = MvPolynomial.X i := by
  simpa using homCoord_succAbove (k := k) r (Fin.last r) i

/-- Non-degeneracy witness for `homCoord`: over any field `k`, whenever `l ≠ row0`, the
restricted homogeneous coordinate `homCoord r row0 l` is an affine indeterminate and hence
differs from `1` (contrasting with `homCoord_self`, where `homCoord r row0 row0 = 1`). -/
theorem homCoord_ne_one_of_ne (r : ℕ) (row0 l : Fin (r + 1)) (hl : l ≠ row0) :
    (homCoord r row0 l : MvPolynomial (Fin r) k) ≠ 1 := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
  rw [homCoord_succAbove]
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin r ↦ (0 : k))) h
  simp at h0

/-- Evaluation of `MvPolynomial (Fin r) k` on component `α` in chart `{X_{row0} ≠ 0}` inside
`RatFunc k`. -/
noncomputable def evChartComp (C : RationalComb k r s) (α : Fin (s + 1)) (row0 : Fin (r + 1)) :
    MvPolynomial (Fin r) k →ₐ[k] RatFunc k :=
  MvPolynomial.aeval fun i : Fin r ↦
    algebraMap k[X] (RatFunc k) (compPoly C α (row0.succAbove i)) /
      algebraMap k[X] (RatFunc k) (compPoly C α row0)

/-- Evaluation of `MvPolynomial (Fin r) k` on component `α` in chart `U₀ = {X₀ ≠ 0}`. -/
noncomputable def evU0Comp (C : RationalComb k r s) (α : Fin (s + 1)) :
    MvPolynomial (Fin r) k →ₐ[k] RatFunc k :=
  evChartComp C α 0

/-- Evaluation of `MvPolynomial (Fin r) k` on component `α` in chart `U₁ = {Xᵣ ≠ 0}`. -/
noncomputable def evU1Comp (C : RationalComb k r s) (α : Fin (s + 1)) :
    MvPolynomial (Fin r) k →ₐ[k] RatFunc k :=
  evChartComp C α (Fin.last r)

/-- Evaluation of `MvPolynomial (Fin r) k` on the whole comb `C` in chart `U₀ = {X₀ ≠ 0}`. -/
noncomputable def evU0 (C : RationalComb k r s) :
    MvPolynomial (Fin r) k →ₐ[k] (Fin (s + 1) → RatFunc k) :=
  AlgHom.pi (fun α ↦ evU0Comp C α)

/-- Evaluation of `MvPolynomial (Fin r) k` on the whole comb `C` in chart `U₁ = {Xᵣ ≠ 0}`. -/
noncomputable def evU1 (C : RationalComb k r s) :
    MvPolynomial (Fin r) k →ₐ[k] (Fin (s + 1) → RatFunc k) :=
  AlgHom.pi (fun α ↦ evU1Comp C α)

/-- Defining ideal of component `R_α ∩ U₀` inside `MvPolynomial (Fin r) k`. -/
noncomputable def compIdeal0 (C : RationalComb k r s) (α : Fin (s + 1)) :
    Ideal (MvPolynomial (Fin r) k) :=
  RingHom.ker (evU0Comp C α).toRingHom

/-- Defining ideal of component `R_α ∩ U₁` inside `MvPolynomial (Fin r) k`. -/
noncomputable def compIdeal1 (C : RationalComb k r s) (α : Fin (s + 1)) :
    Ideal (MvPolynomial (Fin r) k) :=
  RingHom.ker (evU1Comp C α).toRingHom

/-- Defining ideal of the comb `C₀ ∩ U₀` inside `MvPolynomial (Fin r) k`. -/
noncomputable def combIdeal0 (C : RationalComb k r s) : Ideal (MvPolynomial (Fin r) k) :=
  RingHom.ker (evU0 C).toRingHom

/-- Defining ideal of the comb `C₀ ∩ U₁` inside `MvPolynomial (Fin r) k`. -/
noncomputable def combIdeal1 (C : RationalComb k r s) : Ideal (MvPolynomial (Fin r) k) :=
  RingHom.ker (evU1 C).toRingHom

/-- Evaluating `homCoord r row0 l` on component `α` in chart `{X_{row0} ≠ 0}` yields the ratio
`compPoly C α l / compPoly C α row0` whenever `compPoly C α row0 ≠ 0`. -/
@[simp]
theorem evChartComp_homCoord (C : RationalComb k r s) (α : Fin (s + 1)) (row0 : Fin (r + 1))
    (hrow : compPoly C α row0 ≠ 0) (l : Fin (r + 1)) :
    evChartComp C α row0 (homCoord r row0 l) =
      algebraMap k[X] (RatFunc k) (compPoly C α l) /
        algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
  by_cases hl : l = row0
  · subst hl
    rw [homCoord_self, map_one, div_self (RatFunc.algebraMap_ne_zero hrow)]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
    rw [homCoord_succAbove]
    simp [evChartComp]

/-- On component `α` in chart `U₀`, `evU0Comp C α` sends the variable `X i` to
`combCoord C i.succ α`. -/
@[simp]
theorem evU0Comp_X (C : RationalComb k r s) (α : Fin (s + 1)) (i : Fin r) :
    evU0Comp C α (MvPolynomial.X i) = combCoord C i.succ α := by
  rw [evU0Comp, evChartComp, MvPolynomial.aeval_X, Fin.succAbove_zero, ← compF_def, combCoord_apply]

/-- On component `α` in chart `U₁`, `evU1Comp C α` sends the variable `X i` to
`combCoord1 C i.castSucc α`. -/
@[simp]
theorem evU1Comp_X (C : RationalComb k r s) (α : Fin (s + 1)) (i : Fin r) :
    evU1Comp C α (MvPolynomial.X i) = combCoord1 C i.castSucc α := by
  rw [evU1Comp, evChartComp, MvPolynomial.aeval_X, Fin.succAbove_last, ← compG_def]
  rfl

/-- Componentwise evaluation of `evU0 C f` at component `α` equals `evU0Comp C α f`. -/
@[simp]
theorem evU0_apply (C : RationalComb k r s) (f : MvPolynomial (Fin r) k) (α : Fin (s + 1)) :
    evU0 C f α = evU0Comp C α f :=
  rfl

/-- Componentwise evaluation of `evU1 C f` at component `α` equals `evU1Comp C α f`. -/
@[simp]
theorem evU1_apply (C : RationalComb k r s) (f : MvPolynomial (Fin r) k) (α : Fin (s + 1)) :
    evU1 C f α = evU1Comp C α f :=
  rfl

/-- On the full comb `C` in chart `U₀`, `evU0 C` sends the variable `X i` to
`combCoord C i.succ`. -/
@[simp]
theorem evU0_X (C : RationalComb k r s) (i : Fin r) :
    evU0 C (MvPolynomial.X i) = combCoord C i.succ := by
  ext α; exact evU0Comp_X C α i

/-- On the full comb `C` in chart `U₁`, `evU1 C` sends the variable `X i` to
`combCoord1 C i.castSucc`. -/
@[simp]
theorem evU1_X (C : RationalComb k r s) (i : Fin r) :
    evU1 C (MvPolynomial.X i) = combCoord1 C i.castSucc := by
  ext α; exact evU1Comp_X C α i

/-- For `1 ≤ r`, `evU0 C` sends the last chart variable `X (chart0Last hr)` to `combT C`. -/
theorem evU0_X_chart0Last (hr : 1 ≤ r) (C : RationalComb k r s) :
    evU0 C (MvPolynomial.X (chart0Last hr)) = combT C := by
  rw [evU0_X, combT_def]
  congr 1
  ext
  simp [chart0Last]
  omega

/-- For `1 ≤ r`, `evU1 C` sends the first chart variable `X (chart1Zero hr)` to `combTInv C`. -/
theorem evU1_X_chart1Zero (hr : 1 ≤ r) (C : RationalComb k r s) :
    evU1 C (MvPolynomial.X (chart1Zero hr)) = combTInv C := by
  rw [evU1_X]
  rfl

/-- The defining ideal `combIdeal0 C` of `C₀ ∩ U₀` is the intersection of the component ideals
`compIdeal0 C α`. -/
theorem combIdeal0_eq_iInf (C : RationalComb k r s) :
    combIdeal0 C = ⨅ α : Fin (s + 1), compIdeal0 C α := by
  ext f
  simp [combIdeal0, compIdeal0, RingHom.mem_ker, funext_iff]

/-- The defining ideal `combIdeal1 C` of `C₀ ∩ U₁` is the intersection of the component ideals
`compIdeal1 C α`. -/
theorem combIdeal1_eq_iInf (C : RationalComb k r s) :
    combIdeal1 C = ⨅ α : Fin (s + 1), compIdeal1 C α := by
  ext f
  simp [combIdeal1, compIdeal1, RingHom.mem_ker, funext_iff]

/-- Every polynomial evaluated via `evU0 C` lands in the glued coordinate algebra `combChart0 C`. -/
theorem evU0_mem_combChart0 (C : RationalComb k r s) (f : MvPolynomial (Fin r) k) :
    evU0 C f ∈ combChart0 C := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : evU0 C (MvPolynomial.C c) = algebraMap k (Fin (s + 1) → RatFunc k) c := by
      ext α; simp [evU0Comp, evChartComp]
    rw [hc]
    exact (combChart0 C).algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact (combChart0 C).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, evU0_X]
    exact (combChart0 C).mul_mem hp (combCoord_mem_combChart0 C i.succ)

/-- Every polynomial evaluated via `evU1 C` lands in the glued coordinate algebra `combChart1 C`. -/
theorem evU1_mem_combChart1 (C : RationalComb k r s) (f : MvPolynomial (Fin r) k) :
    evU1 C f ∈ combChart1 C := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : evU1 C (MvPolynomial.C c) = algebraMap k (Fin (s + 1) → RatFunc k) c := by
      ext α; simp [evU1Comp, evChartComp]
    rw [hc]
    exact (combChart1 C).algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact (combChart1 C).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, evU1_X]
    exact (combChart1 C).mul_mem hp (combCoord1_mem_combChart1 C i.castSucc)

/-- Localized evaluation on `U₀ ∩ U₁` from `U₀` into `RatFunc k` for component `α`. -/
noncomputable def evU0CompLoc (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1)) :
    Localization.Away (MvPolynomial.X (chart0Last hr) : MvPolynomial (Fin r) k) →ₐ[k] RatFunc k :=
  IsLocalization.Away.liftAlgHom
    (S := Localization.Away (MvPolynomial.X (chart0Last hr) : MvPolynomial (Fin r) k))
    (f := evU0Comp C α) (MvPolynomial.X (chart0Last hr)) (by
      have h : evU0Comp C α (MvPolynomial.X (chart0Last hr)) = combT C α := by
        rw [← evU0_apply, evU0_X_chart0Last hr C]
      rw [h]
      exact isUnit_iff_exists_inv.mpr ⟨combTInv C α, congrFun (combT_mul_combTInv C) α⟩)

/-- Localized evaluation on `U₀ ∩ U₁` from `U₁` into `RatFunc k` for component `α`. -/
noncomputable def evU1CompLoc (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1)) :
    Localization.Away (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k) →ₐ[k] RatFunc k :=
  IsLocalization.Away.liftAlgHom
    (S := Localization.Away (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k))
    (f := evU1Comp C α) (MvPolynomial.X (chart1Zero hr)) (by
      have h : evU1Comp C α (MvPolynomial.X (chart1Zero hr)) = combTInv C α := by
        rw [← evU1_apply, evU1_X_chart1Zero hr C]
      rw [h]
      exact isUnit_iff_exists_inv.mpr ⟨combT C α, congrFun (combTInv_mul_combT C) α⟩)

/-- On the overlap `U₀ ∩ U₁`, the chart gluing isomorphism `chartGlueEquiv k hr` intertwines the
localized component evaluation maps `evU0CompLoc hr C α` and `evU1CompLoc hr C α`. -/
theorem evU1CompLoc_comp_chartGlueEquiv (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1)) :
    (evU1CompLoc hr C α).comp (chartGlueEquiv k hr).toAlgHom = evU0CompLoc hr C α := by
  let xLast : MvPolynomial (Fin r) k := MvPolynomial.X (chart0Last hr)
  let yZero : MvPolynomial (Fin r) k := MvPolynomial.X (chart1Zero hr)
  have hmulT : combT C α * combTInv C α = 1 := congrFun (combT_mul_combTInv C) α
  have hinvY : evU1CompLoc hr C α (IsLocalization.Away.invSelf yZero) = combT C α := by
    have h1 : evU1CompLoc hr C α (algebraMap _ _ yZero) *
        evU1CompLoc hr C α (IsLocalization.Away.invSelf yZero) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have h2 : evU1CompLoc hr C α (algebraMap _ _ yZero) = combTInv C α := by
      rw [evU1CompLoc, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      change evU1 C yZero α = combTInv C α
      rw [evU1_X_chart1Zero hr C]
    rw [h2] at h1
    calc evU1CompLoc hr C α (IsLocalization.Away.invSelf yZero)
        = (combT C α * combTInv C α) * evU1CompLoc hr C α (IsLocalization.Away.invSelf yZero) := by
          rw [hmulT, one_mul]
      _ = combT C α * (combTInv C α * evU1CompLoc hr C α (IsLocalization.Away.invSelf yZero)) := by
          ring
      _ = combT C α := by rw [h1, mul_one]
  apply IsLocalization.algHom_ext (Submonoid.powers xLast)
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply]
  change evU1CompLoc hr C α (chartGlueEquiv k hr (algebraMap _ _ (MvPolynomial.X i))) =
    evU0CompLoc hr C α (algebraMap _ _ (MvPolynomial.X i))
  have h0 : evU0CompLoc hr C α
      (algebraMap (MvPolynomial (Fin r) k) (Localization.Away xLast) (MvPolynomial.X i)) =
      evU0Comp C α (MvPolynomial.X i) := by
    rw [evU0CompLoc, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
  rw [h0, evU0Comp_X, chartGlueEquiv_X]
  by_cases hlt : i.val + 1 < r
  · simp only [hlt, ↓reduceDIte, map_mul]
    have h1 : evU1CompLoc hr C α
        (algebraMap (MvPolynomial (Fin r) k) (Localization.Away yZero)
          (MvPolynomial.X (⟨i.val + 1, hlt⟩ : Fin r))) =
        evU1Comp C α (MvPolynomial.X (⟨i.val + 1, hlt⟩ : Fin r)) := by
      rw [evU1CompLoc, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
    rw [h1, evU1Comp_X]
    change combCoord1 C (⟨i.val + 1, hlt⟩ : Fin r).castSucc α *
        evU1CompLoc hr C α (IsLocalization.Away.invSelf yZero) = _
    rw [hinvY]
    have hcoord := congrFun (combTInv_mul_combCoord C i.succ) α
    have hfin : (⟨i.val + 1, hlt⟩ : Fin r).castSucc = i.succ := Fin.ext rfl
    rw [hfin]
    calc combCoord1 C i.succ α * combT C α
        = (combTInv C α * combCoord C i.succ α) * combT C α := by rw [← hcoord]; rfl
      _ = (combT C α * combTInv C α) * combCoord C i.succ α := by ring
      _ = combCoord C i.succ α := by rw [hmulT, one_mul]
  · simp only [hlt, ↓reduceDIte]
    have hfin : i.succ = Fin.last r := Fin.ext (by have := i.isLt; simp; omega)
    rw [hfin, ← combT_def]
    exact hinvY

/-- Under `chartGlueEquiv k hr`, the localized `U₀`-ideal of component `α` maps onto its localized
`U₁`-ideal. -/
theorem map_compIdeal0_chartGlueEquiv (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1)) :
    Ideal.map (chartGlueEquiv k hr).toRingHom
      (Ideal.map (algebraMap _ _) (compIdeal0 C α)) =
    Ideal.map (algebraMap _ _) (compIdeal1 C α) := by
  have hker0 : Ideal.map (algebraMap _ _) (compIdeal0 C α) =
      RingHom.ker (evU0CompLoc hr C α).toRingHom :=
    map_ker_localization_away (MvPolynomial.X (chart0Last hr)) (evU0Comp C α).toRingHom (by
      change IsUnit (evU0Comp C α (MvPolynomial.X (chart0Last hr)))
      rw [← evU0_apply, evU0_X_chart0Last hr C]
      exact isUnit_iff_exists_inv.mpr ⟨combTInv C α, congrFun (combT_mul_combTInv C) α⟩)
  have hker1 : Ideal.map (algebraMap _ _) (compIdeal1 C α) =
      RingHom.ker (evU1CompLoc hr C α).toRingHom :=
    map_ker_localization_away (MvPolynomial.X (chart1Zero hr)) (evU1Comp C α).toRingHom (by
      change IsUnit (evU1Comp C α (MvPolynomial.X (chart1Zero hr)))
      rw [← evU1_apply, evU1_X_chart1Zero hr C]
      exact isUnit_iff_exists_inv.mpr ⟨combT C α, congrFun (combTInv_mul_combT C) α⟩)
  rw [hker0, hker1]
  ext y
  rw [Ideal.mem_map_iff_of_surjective (chartGlueEquiv k hr).toRingHom
    (chartGlueEquiv k hr).surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change evU0CompLoc hr C α x = 0 at hx
    change evU1CompLoc hr C α (chartGlueEquiv k hr x) = 0
    have hcomp := AlgHom.congr_fun (evU1CompLoc_comp_chartGlueEquiv hr C α) x
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
    exact hcomp.trans hx
  · intro hy
    change evU1CompLoc hr C α y = 0 at hy
    refine ⟨(chartGlueEquiv k hr).symm y, ?_, (chartGlueEquiv k hr).apply_symm_apply y⟩
    change evU0CompLoc hr C α ((chartGlueEquiv k hr).symm y) = 0
    have hcomp := AlgHom.congr_fun (evU1CompLoc_comp_chartGlueEquiv hr C α)
      ((chartGlueEquiv k hr).symm y)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at hcomp
    exact hcomp.symm.trans hy

/-- Under `chartGlueEquiv k hr`, the localized `U₀`-ideal of the whole comb `C` maps onto its
localized `U₁`-ideal. -/
theorem map_combIdeal0_chartGlueEquiv (hr : 1 ≤ r) (C : RationalComb k r s) :
    Ideal.map (chartGlueEquiv k hr).toRingHom
      (Ideal.map (algebraMap _ _) (combIdeal0 C)) =
    Ideal.map (algebraMap _ _) (combIdeal1 C) := by
  rw [combIdeal0_eq_iInf, combIdeal1_eq_iInf,
    map_iInf_localization_away, map_iInf_localization_away]
  ext y
  rw [Ideal.mem_map_iff_of_surjective (chartGlueEquiv k hr).toRingHom
    (chartGlueEquiv k hr).surjective, Submodule.mem_iInf]
  constructor
  · rintro ⟨x, hx, rfl⟩ α
    rw [Submodule.mem_iInf] at hx
    rw [← map_compIdeal0_chartGlueEquiv hr C α]
    exact Ideal.mem_map_of_mem _ (hx α)
  · intro hy
    refine ⟨(chartGlueEquiv k hr).symm y, ?_, (chartGlueEquiv k hr).apply_symm_apply y⟩
    rw [Submodule.mem_iInf]
    intro α
    have hyα := hy α
    rw [← map_compIdeal0_chartGlueEquiv hr C α,
      Ideal.mem_map_iff_of_surjective (chartGlueEquiv k hr).toRingHom
        (chartGlueEquiv k hr).surjective] at hyα
    obtain ⟨x, hx, hxy⟩ := hyα
    rwa [← (chartGlueEquiv k hr).injective
      (hxy.trans ((chartGlueEquiv k hr).apply_symm_apply y).symm)]

end AffineCharts

section ComponentLinearForms

variable {k : Type*} [Field k] {r s : ℕ}

/-- The `j`-th affine linear form `L_{G, row0, j} = ∑_l G⁻¹_{j, l} * homCoord r row0 l` cutting
out the Veronese coordinate `u^{r-j} v^j / X_{row0}` on chart `{X_{row0} ≠ 0}`. -/
noncomputable def linForm (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (row0 j : Fin (r + 1)) :
    MvPolynomial (Fin r) k :=
  ∑ l : Fin (r + 1), MvPolynomial.C (G⁻¹ j l) * homCoord r row0 l

/-- Denominator linear form `∑_j G_{row0, j} * homCoord r col0 j` in Veronese coordinates on
the chart `D(L_{G, row0, col0})`. -/
noncomputable def chartDenom (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (row0 col0 : Fin (r + 1)) :
    MvPolynomial (Fin r) k :=
  ∑ j : Fin (r + 1), MvPolynomial.C (G row0 j) * homCoord r col0 j

/-- The `j`-th affine linear form of component `α` on chart `{X_{row0} ≠ 0}`. -/
noncomputable def compLin (C : RationalComb k r s) (α : Fin (s + 1)) (row0 j : Fin (r + 1)) :
    MvPolynomial (Fin r) k :=
  linForm (C.comp α) row0 j

/-- Unfolding equation for `linForm G row0 j`. -/
theorem linForm_def (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (row0 j : Fin (r + 1)) :
    linForm G row0 j = ∑ l : Fin (r + 1), MvPolynomial.C (G⁻¹ j l) * homCoord r row0 l :=
  rfl

/-- Unfolding equation for `chartDenom G row0 col0`. -/
theorem chartDenom_def (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (row0 col0 : Fin (r + 1)) :
    chartDenom G row0 col0 = ∑ j : Fin (r + 1), MvPolynomial.C (G row0 j) * homCoord r col0 j :=
  rfl

/-- Unfolding equation for `compLin C α row0 j` as `linForm (C.comp α) row0 j`. -/
theorem compLin_def (C : RationalComb k r s) (α : Fin (s + 1)) (row0 j : Fin (r + 1)) :
    compLin C α row0 j = linForm (C.comp α) row0 j :=
  rfl

/-- For an invertible matrix `G` (`G.det ≠ 0`), applying `G` to the affine linear forms
`linForm G row0` recovers every restricted homogeneous coordinate `homCoord r row0 l`. -/
theorem sum_G_mul_linForm {G : Matrix (Fin (r + 1)) (Fin (r + 1)) k} (hG : G.det ≠ 0)
    (row0 l : Fin (r + 1)) :
    ∑ j : Fin (r + 1), MvPolynomial.C (G l j) * linForm G row0 j = homCoord r row0 l := by
  have hmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG)
  calc ∑ j : Fin (r + 1), MvPolynomial.C (G l j) * linForm G row0 j
      = ∑ j : Fin (r + 1), ∑ m : Fin (r + 1),
          MvPolynomial.C (G l j * G⁻¹ j m) * homCoord r row0 m := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [linForm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← mul_assoc, ← map_mul]
    _ = ∑ m : Fin (r + 1), MvPolynomial.C ((G * G⁻¹) l m) * homCoord r row0 m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    _ = ∑ m : Fin (r + 1), MvPolynomial.C ((1 : Matrix _ _ k) l m) * homCoord r row0 m := by
        rw [hmul]
    _ = homCoord r row0 l := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro m _ hml; simp [Matrix.one_apply_ne (Ne.symm hml)]
        · intro h; exact absurd (Finset.mem_univ l) h

/-- For an invertible matrix `G` (`G.det ≠ 0`), pairing the `row0`-th row of `G` with
`linForm G row0` sums to `1`. -/
theorem sum_G_row0_mul_linForm {G : Matrix (Fin (r + 1)) (Fin (r + 1)) k} (hG : G.det ≠ 0)
    (row0 : Fin (r + 1)) :
    ∑ j : Fin (r + 1), MvPolynomial.C (G row0 j) * linForm G row0 j = 1 := by
  rw [sum_G_mul_linForm hG row0 row0, homCoord_self]

private theorem finset_sum_poly_coeff {ι : Type*} (t : Finset ι) (f : ι → k[X]) (n : ℕ) :
    (∑ i ∈ t, f i).coeff n = ∑ i ∈ t, (f i).coeff n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha _ => simp [Finset.sum_insert ha]

/-- On component `α` in chart `{X_{row0} ≠ 0}` (with `compPoly C α row0 ≠ 0`), the linear form
`compLin C α row0 j` evaluates to the monomial ratio `X^j / compPoly C α row0`. -/
theorem evChartComp_compLin (C : RationalComb k r s) (α : Fin (s + 1)) (row0 : Fin (r + 1))
    (hrow : compPoly C α row0 ≠ 0) (j : Fin (r + 1)) :
    evChartComp C α row0 (compLin C α row0 j) =
      algebraMap k[X] (RatFunc k) (Polynomial.X ^ j.val) /
        algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
  have hmul : (C.comp α)⁻¹ * C.comp α = 1 :=
    Matrix.nonsing_inv_mul (C.comp α) (isUnit_iff_ne_zero.mpr (C.comp_det_ne_zero α))
  simp only [compLin, linForm, map_sum, map_mul, evChartComp_homCoord C α row0 hrow]
  have hC : ∀ c : k, evChartComp C α row0 (MvPolynomial.C c) = algebraMap k (RatFunc k) c :=
    fun c ↦ by simp [evChartComp]
  simp_rw [hC, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have hpoly : ∑ l : Fin (r + 1), Polynomial.C ((C.comp α)⁻¹ j l) * compPoly C α l =
      Polynomial.X ^ j.val := by
    ext n
    rw [finset_sum_poly_coeff, Polynomial.coeff_X_pow]
    simp only [Polynomial.coeff_C_mul, compPoly_coeff]
    by_cases hlt : n < r + 1
    · simp only [hlt, ↓reduceDIte]
      have hsum : ∑ l : Fin (r + 1), (C.comp α)⁻¹ j l * C.comp α l ⟨n, hlt⟩ =
          ((C.comp α)⁻¹ * C.comp α) j ⟨n, hlt⟩ := rfl
      rw [hsum, hmul]
      by_cases hnj : n = j.val
      · have hfin : (⟨n, hlt⟩ : Fin (r + 1)) = j := Fin.ext hnj
        simp only [hnj, ↓reduceIte]
        rw [hfin, Matrix.one_apply_eq]
      · have hne : j ≠ ⟨n, hlt⟩ := fun h ↦ hnj (congrArg Fin.val h).symm
        simp only [hnj, ↓reduceIte]
        rw [Matrix.one_apply_ne hne]
    · simp only [hlt, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      have hne : n ≠ j.val := fun h ↦ hlt (h ▸ j.isLt)
      simp only [hne, ↓reduceIte]
  rw [← hpoly, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by rw [map_mul]; rfl

private theorem evChartComp_surjective (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0) (N : ℕ) (P : k[X])
    (hdeg : P.natDegree ≤ N * r) :
    ∃ p : MvPolynomial (Fin r) k,
      evChartComp C α row0 p =
        algebraMap k[X] (RatFunc k) P /
          (algebraMap k[X] (RatFunc k) (compPoly C α row0)) ^ N := by
  have hmon : ∀ (M m : ℕ), m ≤ M * r → ∃ p : MvPolynomial (Fin r) k,
      evChartComp C α row0 p = algebraMap k[X] (RatFunc k) (Polynomial.X ^ m) /
        (algebraMap k[X] (RatFunc k) (compPoly C α row0)) ^ M := by
    intro M
    induction M with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨1, by simp⟩
    | succ M ih =>
      intro m hm
      let q := min m r
      have hrem_le : m - q ≤ M * r := by
        simp only [q]
        by_cases hmr : m ≤ r
        · rw [min_eq_left hmr]; omega
        · rw [min_eq_right (le_of_not_ge hmr)]; rw [Nat.succ_mul] at hm; omega
      obtain ⟨p₁, hp₁⟩ := ih (m - q) hrem_le
      refine ⟨compLin C α row0 ⟨q, by omega⟩ * p₁, ?_⟩
      rw [map_mul, hp₁, evChartComp_compLin C α row0 hrow ⟨q, by omega⟩, div_mul_div_comm,
        ← map_mul, ← pow_add, Nat.add_sub_cancel' (min_le_left m r), ← pow_succ']
  rw [P.as_sum_range_C_mul_X_pow]
  have hterm : ∀ m ∈ Finset.range (P.natDegree + 1), ∃ p : MvPolynomial (Fin r) k,
      evChartComp C α row0 p =
        algebraMap k[X] (RatFunc k) (Polynomial.C (P.coeff m) * Polynomial.X ^ m) /
          (algebraMap k[X] (RatFunc k) (compPoly C α row0)) ^ N := by
    intro m hm
    have hm_le : m ≤ N * r := by
      have := Finset.mem_range.mp hm
      omega
    obtain ⟨p, hp⟩ := hmon N m hm_le
    refine ⟨MvPolynomial.C (P.coeff m) * p, ?_⟩
    have hC : evChartComp C α row0 (MvPolynomial.C (P.coeff m)) =
        algebraMap k (RatFunc k) (P.coeff m) := by simp [evChartComp]
    rw [map_mul, hC, hp, map_mul, mul_div_assoc]
    rfl
  choose pm hpm using hterm
  refine ⟨∑ m ∈ (Finset.range (P.natDegree + 1)).attach, pm m.1 m.2, ?_⟩
  rw [map_sum, map_sum, Finset.sum_div]
  rw [← Finset.sum_attach (Finset.range (P.natDegree + 1))]
  exact Finset.sum_congr rfl fun m _ ↦ hpm m.1 m.2

/-- The `U₀`-chart evaluation `evU0Comp C α` surjects onto the component affine coordinate ring
`compChart0 C α`. -/
theorem evU0Comp_surjective (C : RationalComb k r s) (α : Fin (s + 1)) :
    ∀ f ∈ compChart0 C α, ∃ p : MvPolynomial (Fin r) k, evU0Comp C α p = f := by
  rintro f ⟨N, P, hdeg, rfl⟩
  simpa [evU0Comp, compF_def] using
    evChartComp_surjective C α 0 (compF_ne_zero C α) N P hdeg

/-- The `U₁`-chart evaluation `evU1Comp C α` surjects onto the component affine coordinate ring
`compChart1 C α`. -/
theorem evU1Comp_surjective (C : RationalComb k r s) (α : Fin (s + 1)) :
    ∀ f ∈ compChart1 C α, ∃ p : MvPolynomial (Fin r) k, evU1Comp C α p = f := by
  rintro f ⟨N, P, hdeg, rfl⟩
  simpa [evU1Comp, compG_def] using
    evChartComp_surjective C α (Fin.last r) (compG_ne_zero C α) N P hdeg

end ComponentLinearForms

end AlgebraicGeometry
